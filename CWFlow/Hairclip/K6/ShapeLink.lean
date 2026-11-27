import CWFlow.Hairclip.K6.HairT2

/-!
# K6: from `∫_IR ρ g²`, `∫_IR ρ g′²` to the shape variables `W₁² = ‖w̃′‖²_ρ`, `B² = ‖w̃″‖²_ρ`

`ei_lemma_v4c_v44.tex:77` ("on IR `‖1_IR f‖_W ≤ …`, `g^{(j)} = w̃^{(j+1)}`") and `:130` (`≤ a_f W₁² + b_f B²`):
the `ρ`-norms of WP-8 (`DefsEnergy.shapeRhoSq`) are half-line integrals over `[0, 32 − σ_tip]` of nonnegative
integrands, which contain IR when `σ_tip ≤ 15.75`.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.K6

open CWFlow.Hairclip.Step3

theorem rho_IR_le_half_line (S : Shrinker) (hσ : S.sigmaTip ≤ 15.75) {f F : ℝ → ℝ}
    (hfF : ∀ x ∈ Icc xIR0 xIR1, F x = f x)
    (hint : IntervalIntegrable (fun x => rho x * F x ^ 2) volume 0 S.xChi1) :
    ∫ x in xIR0..xIR1, rho x * f x ^ 2 ≤ normRhoSq S F := by
  have hab : xIR0 ≤ xIR1 := by norm_num [xIR0, xIR1]
  have e : ∫ x in xIR0..xIR1, rho x * f x ^ 2 = ∫ x in xIR0..xIR1, rho x * F x ^ 2 := by
    refine integral_congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    simp only [hfF x hx]
  rw [e, normRhoSq]
  refine integral_mono_interval (by norm_num [xIR0]) hab (by unfold Shrinker.xChi1; norm_num [xIR1]; linarith)
    (Filter.Eventually.of_forall fun x => mul_nonneg (rho_pos x).le (sq_nonneg _)) hint

/-- **`T₂` on IR, level 0, in the shape variables** (`ei:130`): `≤ a_f W₁² + b_f B²` when `g = w̃′`, `g′ = w̃″` on IR. -/
theorem t2_IR_shape (S : Shrinker) (N : NumK6.T2IR S) (hσ : S.sigmaTip ≤ 15.75) {w g0 g1 g2 g3 : ℝ → ℝ}
    (hg : Jet3 xIR0 xIR1 g0 g1 g2 g3)
    (h1 : ∀ x ∈ Icc xIR0 xIR1, iteratedDeriv 1 (wTilde S w) x = g0 x)
    (h2 : ∀ x ∈ Icc xIR0 xIR1, iteratedDeriv 2 (wTilde S w) x = g1 x)
    (i1 : IntervalIntegrable (fun x => rho x * iteratedDeriv 1 (wTilde S w) x ^ 2) volume 0 S.xChi1)
    (i2 : IntervalIntegrable (fun x => rho x * iteratedDeriv 2 (wTilde S w) x ^ 2) volume 0 S.xChi1) :
    -∫ x in xIR0..xIR1, wW x * (zeta x * g0 x) * commHair S x (g0 x) (g1 x) (g2 x) (g3 x)
      ≤ 0.06955503763448807 * shapeRhoSq S w 1 + 0.03935891543587019 * shapeRhoSq S w 2 := by
  have h := t2_IR_hair_le S N hg
  have e1 := rho_IR_le_half_line S hσ h1 i1
  have e2 := rho_IR_le_half_line S hσ h2 i2
  unfold shapeRhoSq
  linarith

/-- info: 'CWFlow.Hairclip.K6.t2_IR_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t2_IR_shape

end CWFlow.Hairclip.K6
