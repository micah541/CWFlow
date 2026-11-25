import CWFlow.Curve.Energy

/-!
# Endgame (M1), part 2: turning of an arc forces curvature (Mathlib + `Curve/Energy`)

`author_items.tex` Theorem 9(b), proof: an arc of length `≤ L` whose total turning `|∫ κ ds|` is at least `Θ`
carries a point with `|κ| ≥ Θ/L`, and `∫ κ² ds ≥ Θ²/L` on it (Cauchy–Schwarz). Stated for a smooth regular
parametrised curve `c : ℝ → ℂ` and a parameter interval `[a, b]`, with `ds = |c'| dθ`.
`integral_le_bendingEnergy` (M1 v2, review F-2): for a `2π`-periodic curve and an arc with `b − a ≤ 2π`,
`∫_a^b κ² ds ≤ ∫ κ² ds` (the whole curve), so the arc bound is a bound on `bendingEnergy`.
-/

open Set intervalIntegral Real
open scoped ContDiff

noncomputable section

namespace CWFlow.Curve

variable {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (hreg : ∀ θ, deriv c θ ≠ 0)
include hc hreg

/-- An arc of length `≤ L` turning by at least `Θ` has a point with `|κ| ≥ Θ/L`. -/
theorem exists_abs_curv_ge_of_turning {a b L Θ : ℝ} (hab : a ≤ b) (hL : 0 < L)
    (hlen : ∫ θ in a..b, ‖deriv c θ‖ ≤ L) (hturn : Θ ≤ |∫ θ in a..b, curv c θ * ‖deriv c θ‖|) :
    ∃ θ ∈ Icc a b, Θ / L ≤ |curv c θ| := by
  have hk : Continuous (curv c) := (contDiff_curv hc hreg).continuous
  have hw : Continuous fun x => ‖deriv c x‖ := (contDiff_w hc hreg).continuous
  obtain ⟨θ₀, hθ₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab) (hk.abs.continuousOn)
  refine ⟨θ₀, hθ₀, ?_⟩
  set M := |curv c θ₀| with hM
  have hM0 : 0 ≤ M := abs_nonneg _
  have h1 : |∫ θ in a..b, curv c θ * ‖deriv c θ‖| ≤ ∫ θ in a..b, |curv c θ * ‖deriv c θ‖| :=
    abs_integral_le_integral_abs hab
  have h2 : ∫ θ in a..b, |curv c θ * ‖deriv c θ‖| ≤ ∫ θ in a..b, M * ‖deriv c θ‖ := by
    refine integral_mono_on hab ((hk.mul hw).abs.intervalIntegrable _ _)
      ((continuous_const.mul hw).intervalIntegrable _ _) fun x hx => ?_
    rw [abs_mul, abs_norm]
    exact mul_le_mul_of_nonneg_right (hmax hx) (norm_nonneg _)
  have h3 : ∫ θ in a..b, M * ‖deriv c θ‖ = M * ∫ θ in a..b, ‖deriv c θ‖ := integral_const_mul _ _
  have h4 : M * ∫ θ in a..b, ‖deriv c θ‖ ≤ M * L := mul_le_mul_of_nonneg_left hlen hM0
  rw [div_le_iff₀ hL]
  linarith

/-- The same arc carries `∫ κ² ds ≥ Θ²/L` (Cauchy–Schwarz). -/
theorem integral_curv_sq_ge_of_turning {a b L Θ : ℝ} (hab : a ≤ b) (hL : 0 < L) (hΘ : 0 ≤ Θ)
    (hlen : ∫ θ in a..b, ‖deriv c θ‖ ≤ L) (hturn : Θ ≤ |∫ θ in a..b, curv c θ * ‖deriv c θ‖|) :
    Θ ^ 2 / L ≤ ∫ θ in a..b, curv c θ ^ 2 * ‖deriv c θ‖ := by
  have hk : Continuous (curv c) := (contDiff_curv hc hreg).continuous
  have hw : Continuous fun x => ‖deriv c x‖ := (contDiff_w hc hreg).continuous
  have hcs := sq_integral_mul_le hab hk (continuous_const : Continuous fun _ : ℝ => (1 : ℝ)) hw
    (fun x => norm_nonneg _)
  simp only [mul_one, one_pow, one_mul] at hcs
  set E := ∫ θ in a..b, curv c θ ^ 2 * ‖deriv c θ‖ with hE
  set ℓw := ∫ θ in a..b, ‖deriv c θ‖ with hℓw
  have hE0 : 0 ≤ E := integral_nonneg hab fun x _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)
  have hΘ2 : Θ ^ 2 ≤ (∫ θ in a..b, curv c θ * ‖deriv c θ‖) ^ 2 :=
    calc Θ ^ 2 ≤ |∫ θ in a..b, curv c θ * ‖deriv c θ‖| ^ 2 := pow_le_pow_left₀ hΘ hturn 2
      _ = (∫ θ in a..b, curv c θ * ‖deriv c θ‖) ^ 2 := sq_abs _
  have : Θ ^ 2 ≤ E * L := by
    calc Θ ^ 2 ≤ E * ℓw := hΘ2.trans hcs
      _ ≤ E * L := mul_le_mul_of_nonneg_left hlen hE0
  rw [div_le_iff₀ hL]
  linarith

/-- For a `2π`-periodic curve, an arc of parameter length `b − a ≤ 2π` carries at most the whole bending energy. -/
theorem integral_le_bendingEnergy (hcp : Function.Periodic c (2 * π)) {a b : ℝ} (hab : a ≤ b)
    (hba : b - a ≤ 2 * π) :
    ∫ θ in a..b, curv c θ ^ 2 * ‖deriv c θ‖ ≤ bendingEnergy c := by
  have hk : Continuous (curv c) := (contDiff_curv hc hreg).continuous
  have hw : Continuous fun x => ‖deriv c x‖ := (contDiff_w hc hreg).continuous
  have hf : Continuous fun θ => curv c θ ^ 2 * ‖deriv c θ‖ := (hk.pow 2).mul hw
  have hper : Function.Periodic (fun θ => curv c θ ^ 2 * ‖deriv c θ‖) (2 * π) := fun x => by
    have h1 : curv c (x + 2 * π) = curv c x := periodic_curv hc hreg hcp x
    have h2 : ‖deriv c (x + 2 * π)‖ = ‖deriv c x‖ := periodic_w hc hreg hcp x
    show curv c (x + 2 * π) ^ 2 * ‖deriv c (x + 2 * π)‖ = curv c x ^ 2 * ‖deriv c x‖
    rw [h1, h2]
  calc ∫ θ in a..b, curv c θ ^ 2 * ‖deriv c θ‖ ≤ ∫ θ in a..a + 2 * π, curv c θ ^ 2 * ‖deriv c θ‖ :=
        integral_mono_interval le_rfl hab (by linarith)
          (Filter.Eventually.of_forall fun x => by
            show (0 : ℝ) ≤ curv c x ^ 2 * ‖deriv c x‖
            positivity)
          (hf.intervalIntegrable _ _)
    _ = ∫ θ in (0 : ℝ)..0 + 2 * π, curv c θ ^ 2 * ‖deriv c θ‖ := hper.intervalIntegral_add_eq a 0
    _ = bendingEnergy c := by rw [zero_add]; rfl

end CWFlow.Curve
