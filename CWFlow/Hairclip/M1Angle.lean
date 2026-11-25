import CWFlow.Hairclip.GSUnique

/-!
# WP-11 (b), tools: tangent angles, evenness of `k`, the one-period lemma

Generic lemmas for the tip arc (`M1TipArc.lean`), `author_items.tex` Theorem 9 (b) proof ("both tangent angles
are continuous in `x`, so the turning of `Γ` over `[−X₀, X₀]` equals that of `S₁` plus `δ(X₀) − δ(−X₀)`"; "by
evenness of `k`"):

* `eq_cexp_integral`: a solution of `F′ = i F g` is `F(x) = e^{i∫_{x₀}^x g} F(x₀)` (the tangent angle is the
  integral of the curvature);
* `eq_of_cexp_eq`: two continuous angle functions with the same `e^{i·}` on an interval agree up to a constant
  (here: are equal, given one point);
* `Shrinker.k_neg`, `Shrinker.turning_neg`: `k` is even, so `∫_{−X}^0 k = ∫_0^X k` (from `Shrinker.sym`);
* `abs_arg_le`: `|arg z| ≤ c₂/(1 − c₁)` when `Re z ≥ 1 − c₁ > 0`, `|Im z| ≤ c₂` (the angle `δ = arctan(u′/(1 − ku))`);
* `sub_le_two_pi_of_far`: an arc `[a, b]` of a `2π`-periodic curve with length `≤ L`, starting within `R₀` of `0`,
  has `b − a ≤ 2π` if the curve has a point at distance `> L + R₀` from `0`.
-/

open Set Function Filter MeasureTheory
open scoped Topology ComplexConjugate Real

noncomputable section

namespace CWFlow.Hairclip.M1

open CWFlow.Curve

/-! ### Angle functions -/

/-- **The angle is the integral of the angular speed.** If `F′ = i F g` with `g` continuous, then
`F(x) = e^{i ∫_{x₀}^x g} F(x₀)`. -/
theorem eq_cexp_integral {F : ℝ → ℂ} {g : ℝ → ℝ} (hg : Continuous g)
    (hF : ∀ x, HasDerivAt F (Complex.I * F x * (g x : ℂ)) x) (x₀ x : ℝ) :
    F x = Complex.exp (Complex.I * ((∫ y in x₀..x, g y : ℝ) : ℂ)) * F x₀ := by
  set G : ℝ → ℝ := fun x => ∫ y in x₀..x, g y with hGdef
  have hG : ∀ x, HasDerivAt G (g x) x := fun x => (hg.integral_hasStrictDerivAt x₀ x).hasDerivAt
  set H : ℝ → ℂ := fun x => Complex.exp (-(Complex.I * (G x : ℂ))) * F x with hH
  have hHd : ∀ x, HasDerivAt H 0 x := by
    intro x
    have h1 : HasDerivAt (fun x => -(Complex.I * (G x : ℂ))) (-(Complex.I * (g x : ℂ))) x :=
      ((hG x).ofReal_comp.const_mul Complex.I).neg
    refine ((h1.cexp).mul (hF x)).congr_deriv ?_
    ring
  have hconst : H x = H x₀ :=
    is_const_of_deriv_eq_zero (fun x => (hHd x).differentiableAt) (fun x => (hHd x).deriv) x x₀
  have hG0 : G x₀ = 0 := by simp [hGdef]
  simp only [hH, hG0, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul] at hconst
  calc F x = Complex.exp (Complex.I * (G x : ℂ)) * (Complex.exp (-(Complex.I * (G x : ℂ))) * F x) := by
        rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    _ = _ := by rw [hconst]

/-- **Uniqueness of continuous angles.** If `f` is continuous on `[[a, b]]` and `e^{i f(x)} = e^{i f(a)}` on
`[[a, b]]`, then `f(b) = f(a)` (else `f` would take the value `f(a) ± π` in between). -/
theorem eq_of_cexp_eq {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (uIcc a b))
    (he : ∀ x ∈ uIcc a b, Complex.exp (Complex.I * (f x : ℂ)) = Complex.exp (Complex.I * (f a : ℂ))) :
    f b = f a := by
  -- `f x − f a ∈ 2πℤ`
  have hZ : ∀ x ∈ uIcc a b, ∃ n : ℤ, f x = f a + n * (2 * π) := by
    intro x hx
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (he x hx)
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  -- no value `f a ± π`
  have hno : ∀ x ∈ uIcc a b, f x ≠ f a + π ∧ f x ≠ f a - π := by
    intro x hx
    obtain ⟨n, hn⟩ := hZ x hx
    constructor
    · intro h
      have : (n : ℝ) * 2 = 1 := by nlinarith [Real.pi_pos]
      have h2 : (2 * n : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * n : ℝ) = 1)
      omega
    · intro h
      have : (n : ℝ) * 2 = -1 := by nlinarith [Real.pi_pos]
      have h2 : (2 * n : ℤ) = -1 := by exact_mod_cast (by linarith : (2 * n : ℝ) = -1)
      omega
  obtain ⟨n, hn⟩ := hZ b right_mem_uIcc
  by_contra hne
  have hIVT := intermediate_value_uIcc hf
  rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
  · have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn0
    have hmem : f a - π ∈ uIcc (f a) (f b) := by
      rw [uIcc_of_ge (by nlinarith [Real.pi_pos])]
      constructor <;> nlinarith [Real.pi_pos]
    obtain ⟨x, hx, hfx⟩ := hIVT hmem
    exact (hno x hx).2 hfx
  · exact hne (by simp [hn, hn0])
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    have hmem : f a + π ∈ uIcc (f a) (f b) := by
      rw [uIcc_of_le (by nlinarith [Real.pi_pos])]
      constructor <;> nlinarith [Real.pi_pos]
    obtain ⟨x, hx, hfx⟩ := hIVT hmem
    exact (hno x hx).1 hfx

/-! ### Evenness of the curvature of `S₁` -/

end CWFlow.Hairclip.M1

namespace CWFlow.Hairclip.Shrinker

open CWFlow.Curve CWFlow.Hairclip.M1

variable (S : Shrinker)

/-- `k` is even (`author_items.tex:205`, input (S3): "`k` is even"; here derived from `Shrinker.sym`). -/
theorem k_neg (x : ℝ) : S.k (-x) = S.k x := by
  have h1 : HasDerivAt (fun y => S.T (-y)) (-((S.k (-x) : ℂ) * S.nu (-x))) x := by
    have hg : HasDerivAt (Neg.neg : ℝ → ℝ) (-1) x := hasDerivAt_neg x
    have := HasDerivAt.scomp x (S.hasDerivAt_T (-x)) hg
    simpa [Function.comp_def] using this
  have h2a : HasDerivAt (fun y => conj (S.T y)) (conj ((S.k x : ℂ) * S.nu x)) x := by
    have := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt x (S.hasDerivAt_T x)
    simpa [Function.comp_def] using this
  have h2 : HasDerivAt (fun y => -conj (S.T y)) (-conj ((S.k x : ℂ) * S.nu x)) x := h2a.neg
  have h3 : (fun y => S.T (-y)) = fun y => -conj (S.T y) := funext S.T_neg
  rw [h3] at h1
  have := h1.unique h2
  rw [neg_inj, map_mul, Complex.conj_ofReal, ← S.nu_neg] at this
  have hν : S.nu (-x) ≠ 0 := by rw [← norm_ne_zero_iff, S.norm_nu]; norm_num
  exact_mod_cast mul_right_cancel₀ hν this

/-- `θ₁(−X) − θ₁(0) = −(θ₁(X) − θ₁(0))`. -/
theorem turning_neg (X : ℝ) : S.turning (-X) = -S.turning X := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := X) S.k
  simp only [S.k_neg, neg_zero] at h
  simp only [turning]
  rw [h, intervalIntegral.integral_symm]

/-- The tangent of `S₁` is `T(x) = e^{i θ₁(x)} T(0)` with `θ₁(x) − θ₁(0) = ∫_0^x k`. -/
theorem T_eq_exp (x : ℝ) : S.T x = Complex.exp (Complex.I * (S.turning x : ℂ)) * S.T 0 :=
  eq_cexp_integral S.continuous_k
    (fun y => (S.hasDerivAt_T y).congr_deriv (by simp only [nu]; ring)) 0 x

end CWFlow.Hairclip.Shrinker

namespace CWFlow.Hairclip.M1

open CWFlow.Curve

/-! ### The angle `δ = arg((1 − ku) + i u′)` -/

/-- `|arg z| ≤ c₂/(1 − c₁)` if `Re z ≥ 1 − c₁ > 0` and `|Im z| ≤ c₂` (`|δ| ≤ arctan(c₂/(1 − c₁)) ≤ c₂/(1 − c₁)`,
`author_items.tex` Thm 9 (b) proof). -/
theorem abs_arg_le {z : ℂ} {c₁ c₂ : ℝ} (hc₁ : c₁ < 1) (hre : 1 - c₁ ≤ z.re) (him : |z.im| ≤ c₂) :
    |Complex.arg z| ≤ c₂ / (1 - c₁) := by
  have hre0 : 0 < z.re := by linarith
  have hlt : |Complex.arg z| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre0)
  have htan : Real.tan (Complex.arg z) = z.im / z.re := Complex.tan_arg z
  have hbound : |z.im| / z.re ≤ c₂ / (1 - c₁) :=
    div_le_div₀ (by linarith [abs_nonneg z.im]) him (by linarith) hre
  rcases le_or_gt 0 (Complex.arg z) with h | h
  · rw [abs_of_nonneg h] at hlt ⊢
    calc Complex.arg z ≤ Real.tan (Complex.arg z) := Real.le_tan h hlt
      _ = z.im / z.re := htan
      _ ≤ |z.im| / z.re := div_le_div_of_nonneg_right (le_abs_self _) hre0.le
      _ ≤ _ := hbound
  · rw [abs_of_neg h] at hlt ⊢
    calc -Complex.arg z ≤ Real.tan (-Complex.arg z) := Real.le_tan (by linarith) hlt
      _ = (-z.im) / z.re := by rw [Real.tan_neg, htan]; ring
      _ ≤ |z.im| / z.re := div_le_div_of_nonneg_right (neg_le_abs _) hre0.le
      _ ≤ _ := hbound

/-! ### One period -/

/-- **The tip arc is at most one period** (M1 v2, F-2: `b − a ≤ 2π`). Let `c` be `C¹` and `2π`-periodic,
`∫_a^b |c′| ≤ L`, `‖c(a)‖ ≤ R₀`, and let `c` have a point at distance `> L + R₀` from `0`. Then `b − a ≤ 2π`: else
every point of the curve is `c(θ′)` with `θ′ ∈ [a, a + 2π] ⊆ [a, b]`, at distance `≤ L` from `c(a)`. -/
theorem sub_le_two_pi_of_far {c : ℝ → ℂ} (hc : ContDiff ℝ 1 c) (hper : Periodic c (2 * π)) {a b L R₀ : ℝ}
    (hL : (∫ θ in a..b, ‖deriv c θ‖) ≤ L) (ha : ‖c a‖ ≤ R₀)
    (hfar : ∃ θ, L + R₀ < ‖c θ‖) : b - a ≤ 2 * π := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨θs, hθs⟩ := hfar
  have hpi : 0 < 2 * π := by positivity
  set n : ℤ := ⌊(θs - a) / (2 * π)⌋
  set θ' : ℝ := θs - n * (2 * π)
  have hn1 : (n : ℝ) ≤ (θs - a) / (2 * π) := Int.floor_le _
  have hn2 : (θs - a) / (2 * π) < n + 1 := Int.lt_floor_add_one _
  have h1 : a ≤ θ' := by
    have := (le_div_iff₀ hpi).1 hn1; simp only [θ']; linarith
  have h2 : θ' ≤ b := by
    have := (div_lt_iff₀ hpi).1 hn2; simp only [θ']; nlinarith
  have hcθ : c θ' = c θs := hper.sub_int_mul_eq n
  have hd : Continuous (deriv c) := hc.continuous_deriv le_rfl
  have hdiff : Differentiable ℝ c := hc.differentiable one_ne_zero
  have hFTC : ∫ θ in a..θ', deriv c θ = c θ' - c a :=
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hdiff x) (hd.intervalIntegrable _ _)
  have hn : ‖c θ' - c a‖ ≤ ∫ θ in a..θ', ‖deriv c θ‖ := by
    rw [← hFTC]; exact intervalIntegral.norm_integral_le_integral_norm h1
  have hmono : ∫ θ in a..θ', ‖deriv c θ‖ ≤ ∫ θ in a..b, ‖deriv c θ‖ :=
    intervalIntegral.integral_mono_interval le_rfl h1 h2
      (Eventually.of_forall fun _ => norm_nonneg _) (hd.norm.intervalIntegrable _ _)
  have : ‖c θs‖ ≤ ‖c a‖ + L := by
    rw [← hcθ]
    calc ‖c θ'‖ = ‖(c θ' - c a) + c a‖ := by rw [sub_add_cancel]
      _ ≤ ‖c θ' - c a‖ + ‖c a‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  linarith

/-! ## Axiom audit -/

/-- info: 'CWFlow.Hairclip.M1.eq_cexp_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eq_cexp_integral
/-- info: 'CWFlow.Hairclip.M1.eq_of_cexp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eq_of_cexp_eq
/-- info: 'CWFlow.Hairclip.Shrinker.turning_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.Shrinker.turning_neg
/-- info: 'CWFlow.Hairclip.Shrinker.T_eq_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.Shrinker.T_eq_exp
/-- info: 'CWFlow.Hairclip.M1.abs_arg_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abs_arg_le
/-- info: 'CWFlow.Hairclip.M1.sub_le_two_pi_of_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sub_le_two_pi_of_far

end CWFlow.Hairclip.M1
