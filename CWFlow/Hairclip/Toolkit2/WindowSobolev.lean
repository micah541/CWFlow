import CWFlow.Hairclip.Toolkit.Sobolev

/-!
# Toolkit II (WP-18b), part 3: Sobolev sup on an interval of length `ℓ` (window Sobolev)

`writeup/lean_plan/PLAN_CORE_v2.md`, WP-18b. Sources (`LU:` = `lemmaU/bulk/fix27_texts_v44/lemmaU_v44.tex`,
`SA:` = `lemmaU/bulk/fix27_texts_v44/lemmaS_A_v44.tex`):

* `LU:240` (Lemma "sup-free cubic and quartic bounds", first claim): `sup_I G² ≤ ‖G‖²/ℓ + 2‖G‖‖G′‖` on an interval
  `I` of length `ℓ`. Here `sq_le_mean_add` (with `wl2` norms, `W = 1`) and `sq_le_of_energy` (with energy bounds
  `∫G² ≤ B₀`, `∫G′² ≤ B₁`: `G² ≤ B₀/ℓ + 2√(B₀B₁)`).
* `LU:374` (Lemma "window Sobolev", `lem:W`): `|v| ≤ S₀(B) = (B₀/(w_min ℓ₁) + 2√(B₀B₁)/w_min)^{1/2}` is
  `abs_le_of_energy` with `B_k/w_min` as the unweighted energy bounds (the covering by windows and the objects of
  Lemma U stay in WP-25).
* `SA:108, 331` (`S^v_0`, `S^v_1` on `[ln 28, ln 60]`): the same lemma with `E^u_k = (60/28)E_k`.
* `LU:240` (second claim): `G = Ξ^{1/2}u`, `G′ = Ξ^{1/2}(u′ + ½(Ξ′/Ξ)u)` (`hasDerivAt_sqrt_mul`) and
  `G′² ≤ 2Ξu′² + (L²/2)Ξu²` pointwise when `|Ξ′| ≤ LΞ` (`sq_G1_le`); integrated, `‖G′‖² ≤ 2∫Ξu′² + (L²/2)∫Ξu²`.

`G` is continuous on `[a, b]`, differentiable inside with a derivative `G₁` continuous on `[a, b]`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Toolkit2

open CWFlow.Hairclip.Toolkit CWFlow.Hairclip.K6

/-- A point where `G²` is at most its mean. -/
theorem exists_sq_le_mean {G : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hG : ContinuousOn G (Icc a b)) :
    ∃ x0 ∈ Icc a b, G x0 ^ 2 ≤ (∫ x in a..b, G x ^ 2) / (b - a) := by
  obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) (hG.pow 2)
  refine ⟨x0, hx0, ?_⟩
  rw [le_div_iff₀ (sub_pos.mpr hab)]
  have h1 : (∫ _x in a..b, G x0 ^ 2) ≤ ∫ x in a..b, G x ^ 2 :=
    intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
      ((hG.pow 2).intervalIntegrable_of_Icc hab.le) fun x hx => hmin hx
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  linarith

/-- FTC for `G²` on `[p, q] ⊆ [a, b]`. -/
theorem sq_sub_sq_eq_integral {G G1 : ℝ → ℝ} {a b p q : ℝ} (hG : ContinuousOn G (Icc a b))
    (hG1 : ContinuousOn G1 (Icc a b)) (dG : ∀ z ∈ Ioo a b, HasDerivAt G (G1 z) z) (hap : a ≤ p)
    (hpq : p ≤ q) (hqb : q ≤ b) :
    G q ^ 2 - G p ^ 2 = ∫ z in p..q, 2 * (G z * G1 z) := by
  have hs : Icc p q ⊆ Icc a b := Icc_subset_Icc hap hqb
  symm
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun z => G z ^ 2) hpq
    ((hG.mono hs).pow 2) (fun z hz => ?_) (((hG.mono hs).mul (hG1.mono hs)).const_smul (2 : ℝ)
      |>.intervalIntegrable_of_Icc hpq)
  have hz' : z ∈ Ioo a b := ⟨hap.trans_lt hz.1, hz.2.trans_le hqb⟩
  exact ((dG z hz').pow 2).congr_deriv (by simp only [Nat.cast_ofNat]; ring)

/-- `|G(q)² − G(p)²| ≤ 2‖G‖‖G₁‖` (norms on `[a, b]`, `W = 1`) for `a ≤ p ≤ q ≤ b`. -/
theorem abs_sq_sub_sq_le {G G1 : ℝ → ℝ} {a b p q : ℝ} (hG : ContinuousOn G (Icc a b))
    (hG1 : ContinuousOn G1 (Icc a b)) (dG : ∀ z ∈ Ioo a b, HasDerivAt G (G1 z) z) (hap : a ≤ p)
    (hpq : p ≤ q) (hqb : q ≤ b) :
    |G q ^ 2 - G p ^ 2| ≤ 2 * (wl2 (fun _ => 1) a b G * wl2 (fun _ => 1) a b G1) := by
  rw [sq_sub_sq_eq_integral hG hG1 dG hap hpq hqb, intervalIntegral.integral_const_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h1 : |∫ z in p..q, G z * G1 z| ≤ ∫ z in p..q, (1 : ℝ) * |G z * G1 z| := by
    refine (intervalIntegral.abs_integral_le_integral_abs hpq).trans (le_of_eq ?_)
    simp
  exact h1.trans (integral_W_abs_mul_le_sub hap hpq hqb (fun _ _ => zero_le_one) continuousOn_const hG hG1)

/-- **Sobolev sup on an interval of length `ℓ = b − a`** (`LU:240`): `G(x)² ≤ ‖G‖²/ℓ + 2‖G‖‖G′‖`. -/
theorem sq_le_mean_add {G G1 : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hG : ContinuousOn G (Icc a b))
    (hG1 : ContinuousOn G1 (Icc a b)) (dG : ∀ z ∈ Ioo a b, HasDerivAt G (G1 z) z) :
    ∀ x ∈ Icc a b, G x ^ 2 ≤ (∫ z in a..b, G z ^ 2) / (b - a)
      + 2 * (wl2 (fun _ => 1) a b G * wl2 (fun _ => 1) a b G1) := by
  intro x hx
  obtain ⟨x0, hx0, hm⟩ := exists_sq_le_mean hab hG
  rcases le_total x0 x with h | h
  · have := abs_sq_sub_sq_le hG hG1 dG hx0.1 h hx.2
    have := le_abs_self (G x ^ 2 - G x0 ^ 2)
    linarith
  · have := abs_sq_sub_sq_le hG hG1 dG hx.1 h hx0.2
    have := neg_abs_le (G x0 ^ 2 - G x ^ 2)
    linarith

/-- `wl2 1 a b G ≤ √B` from `∫ G² ≤ B`. -/
theorem wl2_one_le_sqrt {G : ℝ → ℝ} {a b B : ℝ} (h : (∫ z in a..b, G z ^ 2) ≤ B) :
    wl2 (fun _ => 1) a b G ≤ √B := by
  unfold wl2
  exact Real.sqrt_le_sqrt (by simpa using h)

/-- **Sobolev sup with energy bounds**: `∫_a^b G² ≤ B₀`, `∫_a^b G₁² ≤ B₁` give
`G(x)² ≤ B₀/(b − a) + 2√(B₀B₁)` on `[a, b]`. -/
theorem sq_le_of_energy {G G1 : ℝ → ℝ} {a b B0 B1 : ℝ} (hab : a < b) (hG : ContinuousOn G (Icc a b))
    (hG1 : ContinuousOn G1 (Icc a b)) (dG : ∀ z ∈ Ioo a b, HasDerivAt G (G1 z) z)
    (hB0 : (∫ z in a..b, G z ^ 2) ≤ B0) (hB1 : (∫ z in a..b, G1 z ^ 2) ≤ B1) :
    ∀ x ∈ Icc a b, G x ^ 2 ≤ B0 / (b - a) + 2 * √(B0 * B1) := by
  intro x hx
  have h := sq_le_mean_add hab hG hG1 dG x hx
  have hI0 : 0 ≤ ∫ z in a..b, G z ^ 2 := intervalIntegral.integral_nonneg hab.le fun _ _ => sq_nonneg _
  have hB00 : 0 ≤ B0 := hI0.trans hB0
  have h1 : (∫ z in a..b, G z ^ 2) / (b - a) ≤ B0 / (b - a) :=
    div_le_div_of_nonneg_right hB0 (sub_pos.mpr hab).le
  have h2 : wl2 (fun _ => 1) a b G * wl2 (fun _ => 1) a b G1 ≤ √B0 * √B1 :=
    mul_le_mul (wl2_one_le_sqrt hB0) (wl2_one_le_sqrt hB1) (wl2_nonneg _ _ _ _) (Real.sqrt_nonneg _)
  rw [Real.sqrt_mul hB00]
  linarith

/-- `|G(x)| ≤ (B₀/(b − a) + 2√(B₀B₁))^{1/2}` (the form `S₀(B)`, `S₁(B)` of `LU:374` and `S^v_k` of `SA:331`). -/
theorem abs_le_of_energy {G G1 : ℝ → ℝ} {a b B0 B1 : ℝ} (hab : a < b) (hG : ContinuousOn G (Icc a b))
    (hG1 : ContinuousOn G1 (Icc a b)) (dG : ∀ z ∈ Ioo a b, HasDerivAt G (G1 z) z)
    (hB0 : (∫ z in a..b, G z ^ 2) ≤ B0) (hB1 : (∫ z in a..b, G1 z ^ 2) ≤ B1) :
    ∀ x ∈ Icc a b, |G x| ≤ √(B0 / (b - a) + 2 * √(B0 * B1)) :=
  fun x hx => Real.abs_le_sqrt (sq_le_of_energy hab hG hG1 dG hB0 hB1 x hx)

/-! ### `G = Ξ^{1/2} u` -/

/-- `G′ = Ξ^{1/2}(u′ + ½(Ξ′/Ξ)u)` (`LU:240`). -/
theorem hasDerivAt_sqrt_mul {Ξ Ξ1 u u1 : ℝ → ℝ} {x : ℝ} (hΞ : 0 < Ξ x) (dΞ : HasDerivAt Ξ (Ξ1 x) x)
    (du : HasDerivAt u (u1 x) x) :
    HasDerivAt (fun z => √(Ξ z) * u z) (√(Ξ x) * (u1 x + Ξ1 x / (2 * Ξ x) * u x)) x := by
  have hs : 0 < √(Ξ x) := Real.sqrt_pos.mpr hΞ
  have hss : Ξ x = √(Ξ x) ^ 2 := (Real.sq_sqrt hΞ.le).symm
  refine ((dΞ.sqrt hΞ.ne').mul du).congr_deriv ?_
  set r := √(Ξ x)
  rw [hss]
  field_simp
  ring

/-- `G′² ≤ 2Ξu′² + (L²/2)Ξu²` when `|Ξ′| ≤ LΞ` (`LU:240`). -/
theorem sq_G1_le {Ξx Ξ1x ux u1x L : ℝ} (hΞ : 0 < Ξx) (hL : |Ξ1x| ≤ L * Ξx) :
    (√Ξx * (u1x + Ξ1x / (2 * Ξx) * ux)) ^ 2 ≤ 2 * (Ξx * u1x ^ 2) + L ^ 2 / 2 * (Ξx * ux ^ 2) := by
  rw [mul_pow, Real.sq_sqrt hΞ.le]
  set q := Ξ1x / (2 * Ξx)
  have hq : |q| ≤ L / 2 := by
    simp only [q, abs_div, abs_mul, abs_of_pos hΞ, abs_two]
    rw [div_le_iff₀ (by positivity)]; linarith
  have hq2 : q ^ 2 ≤ (L / 2) ^ 2 := by
    have := sq_le_sq' (neg_le_of_abs_le hq) (le_of_abs_le hq); simpa using this
  have h1 : (u1x + q * ux) ^ 2 ≤ 2 * u1x ^ 2 + 2 * (q ^ 2 * ux ^ 2) := by
    nlinarith [sq_nonneg (u1x - q * ux)]
  have h2 : q ^ 2 * ux ^ 2 ≤ (L / 2) ^ 2 * ux ^ 2 := mul_le_mul_of_nonneg_right hq2 (sq_nonneg _)
  have h3 : Ξx * (u1x + q * ux) ^ 2 ≤ Ξx * (2 * u1x ^ 2 + 2 * ((L / 2) ^ 2 * ux ^ 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) hΞ.le
  nlinarith

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Toolkit2.sq_le_mean_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sq_le_mean_add
/-- info: 'CWFlow.Hairclip.Toolkit2.sq_le_of_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sq_le_of_energy
/-- info: 'CWFlow.Hairclip.Toolkit2.abs_le_of_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abs_le_of_energy
/-- info: 'CWFlow.Hairclip.Toolkit2.hasDerivAt_sqrt_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasDerivAt_sqrt_mul
/-- info: 'CWFlow.Hairclip.Toolkit2.sq_G1_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sq_G1_le

end CWFlow.Hairclip.Toolkit2
