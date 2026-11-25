import CWFlow.Hairclip.M1Angle

/-!
# WP-11 (b): the tip arc from (GS) and the turning of `S₁`

`writeup/lean_plan/PLAN.md`, WP-11 (b); `author_items/author_items.tex` Theorem 9 (b) and its proof (`:194`,
`:211–216`); `M1_REPORT_v2.md` F-2 (`b − a ≤ 2π`), F-7 (`ℓ = 20.53`, arc `|x| ≤ X₀`).

Setting: a smooth regular `2π`-periodic curve `c` (the rescaled slice `Γ(τ, ·)`, in the lift parameter) with a tip
chart `(u, θ)` on `|x| ≤ 60` (`GSWith S c θ₀ XS c₁ c₂`, `Hairclip/DefsChart.lean`): `c(θ(x)) = S₁(x) + u(x)ν(x)`,
`|k u| ≤ c₁ < 1`, `|u′| ≤ c₂`. For `0 ≤ X < 60`, with `a, b` the end points of `θ([−X, X])`:

* **turning** (`tipArc_of_GS`): `|∫_a^b κ_c |c′|| ≥ 2 |θ₁(X) − θ₁(0)| − 2 c₂/(1 − c₁)`, where `θ₁(X) − θ₁(0) = ∫_0^X k`
  (`Shrinker.turning`). Proof as in the text: the tangent of `x ↦ S₁ + uν` is `T((1 − ku) + iu′)`, at angle
  `δ = arg((1 − ku) + iu′)` to `T`; the tangent angle of `c` along the chart is `θ₁ + δ` up to a constant
  (`eq_of_cexp_eq`, applied to twice the angle difference, which removes the sign of `θ′`), and `k` is even;
* **length**: `∫_a^b |c′| ≤ 2X M` for `M² ≥ (1 + c₁)² + c₂²` (substitution `θ = θ(x)`);
* **position**: `|c| ≤ D + X + c₁/k(0) + c₂ X` on `[a, b]`, `D = |S₁(0)|`;
* **one period**: `b − a ≤ 2π`, given one point of `c` farther than `2XM + D + X + c₁/k(0) + c₂X` from `0`
  (`sub_le_two_pi_of_far`; in the application the far point comes from the ray chart of member G).

No smoothness of `u` or `θ` beyond `C¹` is used (the curvature is that of `c`).
-/

open Set Function Filter MeasureTheory
open scoped Topology Real ContDiff

noncomputable section

namespace CWFlow.Hairclip.M1

open CWFlow.Curve CWFlow.Hairclip.Step3

/-- `ρ(x) = (1 − k u) + i u′`: the tangent of `x ↦ Ψ(x, u(x))` in the frame `(T, ν)` of `S₁`. -/
def rhoChart (S : Shrinker) (u : ℝ → ℝ) (x : ℝ) : ℂ :=
  ((1 - S.k x * u x : ℝ) : ℂ) + Complex.I * ((derivWithin u (Icc (-XS) XS) x : ℝ) : ℂ)

theorem XS_eq : XS = 60 := rfl

theorem hasDerivAt_of_contDiffOn_Icc {f : ℝ → ℝ} {X x : ℝ} (hf : ContDiffOn ℝ 1 f (Icc (-X) X))
    (hx : x ∈ Ioo (-X) X) : HasDerivAt f (derivWithin f (Icc (-X) X) x) x := by
  have hn : Icc (-X) X ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hd : DifferentiableAt ℝ f x :=
    ((hf.differentiableOn one_ne_zero) x (Ioo_subset_Icc_self hx)).differentiableAt hn
  rw [derivWithin_of_mem_nhds hn]; exact hd.hasDerivAt

section chart

variable {S : Shrinker} {c : ℝ → ℂ} {u θ : ℝ → ℝ}

/-- The chain rule along the chart: `θ′(x) c′(θ(x)) = T(x) ρ(x)` at interior points. -/
theorem chart_deriv (hc : ContDiff ℝ ∞ c) (hch : IsTipChart S c XS u θ) {x : ℝ} (hx : x ∈ Ioo (-XS) XS) :
    ((derivWithin θ (Icc (-XS) XS) x : ℝ) : ℂ) * deriv c (θ x) = S.T x * rhoChart S u x := by
  have hn : Icc (-XS) XS ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hθ := hasDerivAt_of_contDiffOn_Icc hch.θ_contDiffOn hx
  have hu := hasDerivAt_of_contDiffOn_Icc hch.u_contDiffOn hx
  have hcd : Differentiable ℝ c := hc.differentiable (by simp)
  have h1 : HasDerivAt (fun y => c (θ y)) (derivWithin θ (Icc (-XS) XS) x • deriv c (θ x)) x :=
    HasDerivAt.scomp x (hcd (θ x)).hasDerivAt hθ
  have hν : HasDerivAt S.nu (Complex.I * ((S.k x : ℂ) * S.nu x)) x :=
    (S.hasDerivAt_T x).const_mul Complex.I
  have h2 : HasDerivAt (fun y => S.Psi y (u y)) (deriv S.Γ x + (((derivWithin u (Icc (-XS) XS) x : ℝ) : ℂ) *
      S.nu x + (u x : ℂ) * (Complex.I * ((S.k x : ℂ) * S.nu x)))) x :=
    (S.differentiable_Γ x).hasDerivAt.add (hu.ofReal_comp.mul hν)
  have heq : (fun y => c (θ y)) =ᶠ[𝓝 x] fun y => S.Psi y (u y) :=
    Filter.eventually_of_mem hn fun y hy => hch.graph y hy
  have := h1.unique (h2.congr_of_eventuallyEq heq)
  rw [Complex.real_smul] at this
  rw [this]
  simp only [rhoChart, Shrinker.nu, Shrinker.T]
  push_cast
  linear_combination ((u x : ℂ) * (S.k x : ℂ) * deriv S.Γ x) * Complex.I_sq

/-- `|θ′| |c′(θ)| = |ρ|`. -/
theorem chart_norm (hc : ContDiff ℝ ∞ c) (hch : IsTipChart S c XS u θ) {x : ℝ} (hx : x ∈ Ioo (-XS) XS) :
    |derivWithin θ (Icc (-XS) XS) x| * ‖deriv c (θ x)‖ = ‖rhoChart S u x‖ := by
  have := congrArg norm (chart_deriv hc hch hx)
  rwa [norm_mul, norm_mul, S.norm_T, one_mul, Complex.norm_real, Real.norm_eq_abs] at this

theorem rhoChart_re (x : ℝ) : (rhoChart S u x).re = 1 - S.k x * u x := by simp [rhoChart]

theorem rhoChart_im (x : ℝ) : (rhoChart S u x).im = derivWithin u (Icc (-XS) XS) x := by simp [rhoChart]

/-- `|ρ| ≤ M` if `(1 + c₁)² + c₂² ≤ M²`. -/
theorem norm_rhoChart_le {c₁ c₂ M : ℝ} {x : ℝ} (hc₁ : c₁ < 1) (hku : |S.k x * u x| ≤ c₁)
    (hu' : |derivWithin u (Icc (-XS) XS) x| ≤ c₂) (hM : 0 ≤ M) (hM2 : (1 + c₁) ^ 2 + c₂ ^ 2 ≤ M ^ 2) :
    ‖rhoChart S u x‖ ≤ M := by
  have e : rhoChart S u x = ((1 - S.k x * u x : ℝ) : ℂ) + ((derivWithin u (Icc (-XS) XS) x : ℝ) : ℂ) *
      Complex.I := by simp only [rhoChart]; ring
  have h2 : ‖rhoChart S u x‖ ^ 2 ≤ M ^ 2 := by
    rw [Complex.sq_norm, e, Complex.normSq_add_mul_I]
    have h1 := abs_le.1 hku
    have h3 : derivWithin u (Icc (-XS) XS) x ^ 2 ≤ c₂ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu' 2
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hM two_ne_zero).1 h2

end chart

/-! ### The tip arc -/

theorem abs_integral_min_max (g : ℝ → ℝ) (a b : ℝ) :
    |∫ x in min a b..max a b, g x| = |∫ x in a..b, g x| := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, intervalIntegral.integral_symm, abs_neg]

/-- **WP-11 (b), the tip arc** (general constants; `author_items.tex` Thm 9 (b) proof). See the module doc. -/
theorem tipArc_of_GS (S : Shrinker) {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (hreg : ∀ θ, deriv c θ ≠ 0)
    (hper : Periodic c (2 * π)) {θ₀ c₁ c₂ X M : ℝ} (hGS : GSWith S c θ₀ XS c₁ c₂) (hc₁ : c₁ < 1)
    (hX0 : 0 ≤ X) (hX : X < 60) (hM : 0 ≤ M) (hM2 : (1 + c₁) ^ 2 + c₂ ^ 2 ≤ M ^ 2) (hk0 : 0 < S.k 0)
    (hfar : ∃ θ, 2 * X * M + (S.D + X + c₁ / S.k 0 + c₂ * X) < ‖c θ‖) :
    ∃ a b : ℝ, a ≤ b ∧ b - a ≤ 2 * π ∧ (∫ θ in a..b, ‖deriv c θ‖) ≤ 2 * X * M ∧
      2 * |S.turning X| - 2 * (c₂ / (1 - c₁)) ≤ |∫ θ in a..b, curv c θ * ‖deriv c θ‖| ∧
      ∀ θ ∈ Icc a b, ‖c θ‖ ≤ S.D + X + c₁ / S.k 0 + c₂ * X := by
  obtain ⟨u, θ, hch, hθ0, hku, hu'⟩ := hGS
  set I60 : Set ℝ := Icc (-XS) XS with hI60
  have hXS : XS = 60 := rfl
  -- the interval `[−X, X]` lies in the interior of the chart
  have hsubX : Icc (-X) X ⊆ Ioo (-XS) XS := fun x hx => ⟨by rw [hXS]; linarith [hx.1], by rw [hXS]; linarith [hx.2]⟩
  have hsub60 : Ioo (-XS) XS ⊆ I60 := Ioo_subset_Icc_self
  have hu60 : uIcc (-X) X = Icc (-X) X := uIcc_of_le (by linarith)
  -- continuity data
  have hcd1 : ContDiff ℝ 1 c := hc.of_le (by simp)
  have hdc : Continuous (deriv c) := hcd1.continuous_deriv le_rfl
  have hnc : Continuous fun y => ‖deriv c y‖ := hdc.norm
  have hg : Continuous fun y => curv c y * ‖deriv c y‖ := (contDiff_curv hc hreg).continuous.mul hnc
  have hθc : ContinuousOn θ I60 := hch.θ_contDiffOn.continuousOn
  have hθ'c : ContinuousOn (derivWithin θ I60) I60 :=
    hch.θ_contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc (by rw [hXS]; norm_num)) le_rfl
  have hu'c : ContinuousOn (derivWithin u I60) I60 :=
    hch.u_contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc (by rw [hXS]; norm_num)) le_rfl
  have huc : ContinuousOn u I60 := hch.u_contDiffOn.continuousOn
  have hρc : ContinuousOn (rhoChart S u) I60 := by
    unfold rhoChart
    refine ContinuousOn.add (Complex.continuous_ofReal.comp_continuousOn ?_)
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hu'c))
    exact continuousOn_const.sub (S.continuous_k.continuousOn.mul huc)
  have hre : ∀ x ∈ I60, 1 - c₁ ≤ (rhoChart S u x).re := fun x hx => by
    rw [rhoChart_re]; linarith [(abs_le.1 (hku x hx)).2]
  have hδ : ∀ x ∈ I60, |Complex.arg (rhoChart S u x)| ≤ c₂ / (1 - c₁) := fun x hx =>
    abs_arg_le hc₁ (hre x hx) (by rw [rhoChart_im]; exact hu' x hx)
  have hargc : ContinuousOn (fun x => Complex.arg (rhoChart S u x)) I60 := fun x hx =>
    (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (by linarith [hre x hx])))).comp_continuousWithinAt
      (hρc x hx)
  -- the tangent angle `φ` of `c`
  set U : ℝ → ℂ := fun y => deriv c y / ((‖deriv c y‖ : ℝ) : ℂ) with hU
  set φ : ℝ → ℝ := fun y => ∫ z in θ₀..y, curv c z * ‖deriv c z‖ with hφ
  have hUφ : ∀ y, U y = Complex.exp (Complex.I * (φ y : ℂ)) * U θ₀ := fun y =>
    eq_cexp_integral hg (fun y => hasDerivAt_unitTangent hc hreg y) θ₀ y
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun y =>
    (hg.integral_hasStrictDerivAt θ₀ y).hasDerivAt.continuousAt
  have htc : Continuous S.turning := continuous_iff_continuousAt.2 fun y =>
    (S.continuous_k.integral_hasStrictDerivAt 0 y).hasDerivAt.continuousAt
  have hU0 : U θ₀ ≠ 0 := by
    rw [← norm_ne_zero_iff]; simp only [hU]; rw [norm_unitTangent (hreg θ₀)]; norm_num
  -- the angle difference `f = φ ∘ θ − θ₁ − δ`
  set f : ℝ → ℝ := fun x => φ (θ x) - S.turning x - Complex.arg (rhoChart S u x) with hf
  have key : ∀ x ∈ Ioo (-XS) XS,
      Complex.exp (Complex.I * ((2 * f x : ℝ) : ℂ)) * U θ₀ ^ 2 = S.T 0 ^ 2 := by
    intro x hx
    set R : ℝ := derivWithin θ I60 x * ‖deriv c (θ x)‖
    set ρ := rhoChart S u x
    set E1 := Complex.exp (Complex.I * (φ (θ x) : ℂ))
    set E2 := Complex.exp (Complex.I * (S.turning x : ℂ))
    set E3 := Complex.exp ((Complex.arg ρ : ℂ) * Complex.I)
    have hcU : deriv c (θ x) = ((‖deriv c (θ x)‖ : ℝ) : ℂ) * U (θ x) := by
      simp only [hU]
      rw [mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.2 (hreg (θ x)))]
    have hmain : (R : ℂ) * E1 * U θ₀ = ((‖ρ‖ : ℝ) : ℂ) * E2 * E3 * S.T 0 := by
      have h := chart_deriv hc hch hx
      rw [hcU, hUφ (θ x), S.T_eq_exp x, ← Complex.norm_mul_exp_arg_mul_I (rhoChart S u x)] at h
      simp only [R]; push_cast
      linear_combination h
    have hsq : (R : ℂ) ^ 2 * E1 ^ 2 * U θ₀ ^ 2 = ((‖ρ‖ : ℝ) : ℂ) ^ 2 * E2 ^ 2 * E3 ^ 2 * S.T 0 ^ 2 := by
      have := congrArg (fun z => z ^ 2) hmain
      simp only [mul_pow] at this
      exact this
    have hR : (R : ℂ) ^ 2 = ((‖ρ‖ : ℝ) : ℂ) ^ 2 := by
      have h := chart_norm hc hch hx
      have : R ^ 2 = ‖ρ‖ ^ 2 := by
        simp only [R, ρ]; rw [← h, mul_pow, mul_pow, sq_abs]
      exact_mod_cast this
    have hρ0 : ((‖ρ‖ : ℝ) : ℂ) ^ 2 ≠ 0 := by
      have : 0 < ‖ρ‖ := norm_pos_iff.2 fun h0 => by
        have := hre x (hsub60 hx); rw [show rhoChart S u x = ρ from rfl, h0] at this
        simp at this; linarith
      exact pow_ne_zero 2 (by exact_mod_cast this.ne')
    have hE : Complex.exp (Complex.I * ((2 * f x : ℝ) : ℂ)) * E2 ^ 2 * E3 ^ 2 = E1 ^ 2 := by
      simp only [E1, E2, E3, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      simp only [hf]; push_cast; ring
    have hE0 : E2 ^ 2 * E3 ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 (Complex.exp_ne_zero _))
      (pow_ne_zero 2 (Complex.exp_ne_zero _))
    have : ((‖ρ‖ : ℝ) : ℂ) ^ 2 * (E2 ^ 2 * E3 ^ 2) *
        (Complex.exp (Complex.I * ((2 * f x : ℝ) : ℂ)) * U θ₀ ^ 2) =
        ((‖ρ‖ : ℝ) : ℂ) ^ 2 * (E2 ^ 2 * E3 ^ 2) * S.T 0 ^ 2 := by
      calc _ = (R : ℂ) ^ 2 * (Complex.exp (Complex.I * ((2 * f x : ℝ) : ℂ)) * E2 ^ 2 * E3 ^ 2) *
            U θ₀ ^ 2 := by rw [hR]; ring
        _ = (R : ℂ) ^ 2 * E1 ^ 2 * U θ₀ ^ 2 := by rw [hE]
        _ = _ := by rw [hsq]; ring
    exact mul_left_cancel₀ (mul_ne_zero hρ0 hE0) this
  -- `f(±X) = f(0)`
  have hfc : ContinuousOn f (Icc (-X) X) := by
    have h1 : ContinuousOn (fun x => φ (θ x)) I60 := hφc.comp_continuousOn hθc
    exact ((h1.sub htc.continuousOn).sub hargc).mono (hsubX.trans hsub60)
  have hfend : ∀ b ∈ Icc (-X) X, f b = f 0 := by
    intro b hb
    have hsubb : uIcc 0 b ⊆ Icc (-X) X := uIcc_subset_Icc ⟨by linarith, hX0⟩ hb
    have h2 := eq_of_cexp_eq (f := fun x => 2 * f x) (a := 0) (b := b)
      ((continuousOn_const.mul hfc).mono hsubb) fun x hx => by
        have k1 := key x (hsubX (hsubb hx))
        have k0 := key 0 (hsubX ⟨by linarith, hX0⟩)
        exact mul_right_cancel₀ (pow_ne_zero 2 hU0) (k1.trans k0.symm)
    have h2' : 2 * f b = 2 * f 0 := h2
    linarith
  have hfX := hfend X ⟨by linarith, le_rfl⟩
  have hfmX := hfend (-X) ⟨le_rfl, by linarith⟩
  -- the turning integral
  have hint : ∫ y in θ (-X)..θ X, curv c y * ‖deriv c y‖ = φ (θ X) - φ (θ (-X)) := by
    simp only [hφ]
    rw [intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  have hturn : 2 * |S.turning X| - 2 * (c₂ / (1 - c₁)) ≤ |∫ y in θ (-X)..θ X, curv c y * ‖deriv c y‖| := by
    rw [hint]
    have e : φ (θ X) - φ (θ (-X)) = 2 * S.turning X + Complex.arg (rhoChart S u X) -
        Complex.arg (rhoChart S u (-X)) := by
      have h1 : φ (θ X) = f X + S.turning X + Complex.arg (rhoChart S u X) := by simp only [hf]; ring
      have h2 : φ (θ (-X)) = f (-X) + S.turning (-X) + Complex.arg (rhoChart S u (-X)) := by
        simp only [hf]; ring
      rw [h1, h2, S.turning_neg, hfX, hfmX]; ring
    rw [e]
    have hA := abs_le.1 (hδ X (hsub60 (hsubX ⟨by linarith, le_rfl⟩)))
    have hB := abs_le.1 (hδ (-X) (hsub60 (hsubX ⟨le_rfl, by linarith⟩)))
    rcases abs_cases (S.turning X) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; exact le_abs.2 (Or.inl (by linarith))
    · rw [h]; exact le_abs.2 (Or.inr (by linarith))
  -- the length
  have hlen : |∫ y in θ (-X)..θ X, ‖deriv c y‖| ≤ 2 * X * M := by
    have hsubst := intervalIntegral.integral_comp_mul_deriv'' (f := θ) (f' := derivWithin θ I60)
      (g := fun y => ‖deriv c y‖) (a := -X) (b := X) (by rw [hu60]; exact hθc.mono (hsubX.trans hsub60))
      (fun x hx => by
        have hx' : x ∈ Icc (-X) X := by
          rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hx; exact Ioo_subset_Icc_self hx
        exact (hasDerivAt_of_contDiffOn_Icc hch.θ_contDiffOn (hsubX hx')).hasDerivWithinAt)
      (by rw [hu60]; exact hθ'c.mono (hsubX.trans hsub60)) hnc.continuousOn
    rw [← hsubst, ← Real.norm_eq_abs]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := -X) (b := X) (C := M)
      (f := fun x => ((fun y => ‖deriv c y‖) ∘ θ) x * derivWithin θ I60 x) fun x hx => by
        have hx' : x ∈ Icc (-X) X := by
          rw [uIoc_of_le (by linarith)] at hx; exact Ioc_subset_Icc_self hx
        have hx60 := hsubX hx'
        have hcn := chart_norm hc hch hx60
        rw [← hI60] at hcn
        simp only [Function.comp, norm_mul, Real.norm_eq_abs, abs_norm]
        rw [mul_comm, hcn]
        exact norm_rhoChart_le hc₁ (hku x (hsub60 hx60)) (hu' x (hsub60 hx60)) hM hM2
    calc _ ≤ M * |X - -X| := hb
      _ = 2 * X * M := by rw [abs_of_nonneg (by linarith)]; ring
  -- the position
  have hpos : ∀ y ∈ uIcc (θ (-X)) (θ X), ‖c y‖ ≤ S.D + X + c₁ / S.k 0 + c₂ * X := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := intermediate_value_uIcc (hθc.mono (hu60 ▸ hsubX.trans hsub60)) hy
    rw [hu60] at hx
    have hx60 := hsub60 (hsubX hx)
    have h0 : (0 : ℝ) ∈ I60 := ⟨by rw [hXS]; norm_num, by rw [hXS]; norm_num⟩
    rw [hch.graph x hx60]
    have hΓ : ‖S.Γ x‖ ≤ S.D + |x| := by
      have := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun z _ => S.differentiable_Γ z) (fun z _ => (S.unit z).le) (mem_univ 0) (mem_univ x)
      rw [sub_zero, Real.norm_eq_abs, one_mul] at this
      have := norm_sub_norm_le (S.Γ x) (S.Γ 0)
      simp only [Shrinker.D]; linarith
    have hu1 : |u x| ≤ |u 0| + c₂ * |x| := by
      have := (convex_Icc (-XS) XS).norm_image_sub_le_of_norm_derivWithin_le
        (hch.u_contDiffOn.differentiableOn one_ne_zero) (fun z hz => by rw [Real.norm_eq_abs]; exact hu' z hz)
        h0 hx60
      rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at this
      have := abs_sub_abs_le_abs_sub (u x) (u 0)
      linarith
    have hu0 : |u 0| ≤ c₁ / S.k 0 := by
      rw [le_div_iff₀ hk0]
      have := hku 0 h0
      rw [abs_mul, abs_of_pos hk0] at this
      linarith
    have hx' : |x| ≤ X := abs_le.2 ⟨hx.1, hx.2⟩
    calc ‖S.Psi x (u x)‖ ≤ ‖S.Γ x‖ + ‖(u x : ℂ) * S.nu x‖ := norm_add_le _ _
      _ = ‖S.Γ x‖ + |u x| := by rw [norm_mul, S.norm_nu, mul_one, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by
        have hc₂ : 0 ≤ c₂ := (abs_nonneg _).trans (hu' 0 h0)
        have := mul_le_mul_of_nonneg_left hx' hc₂
        linarith
  -- assemble on `[a, b] = [min, max]`
  set a := min (θ (-X)) (θ X)
  set b := max (θ (-X)) (θ X)
  have hmem : ∀ y ∈ Icc a b, y ∈ uIcc (θ (-X)) (θ X) := fun y hy => by rwa [uIcc]
  have hL : (∫ y in a..b, ‖deriv c y‖) ≤ 2 * X * M :=
    (le_abs_self _).trans (by rw [abs_integral_min_max]; exact hlen)
  refine ⟨a, b, min_le_max, ?_, hL, by rw [abs_integral_min_max]; exact hturn, fun y hy => hpos y (hmem y hy)⟩
  exact sub_le_two_pi_of_far hcd1 hper hL (hpos a (hmem a ⟨le_rfl, min_le_max⟩)) hfar

/-! ## Axiom audit -/

/-- info: 'CWFlow.Hairclip.M1.tipArc_of_GS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tipArc_of_GS

end CWFlow.Hairclip.M1
