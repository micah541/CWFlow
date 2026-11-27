import CWFlow.Hairclip.SA.Hyp

/-!
# `RampChartI`: the ramp chart with integrable chart terms (G1 finding F-3)

Records `writeup/lean_wp/G1_FIX/`; review `writeup/lean_wp/G1_CONV/REVIEW_G1.md` §1 F-3, option (a).

`RampChart` (`SA/Hyp.lean`, RC1-reviewed, **not edited**) bounds `∫ W(σ + yShift) (χ^add_k)² dσ ≤ X_k`, but `χ^add_k`
is an arbitrary function: for a non-integrable `χ_k` Lean's integral is `0` and the bound says nothing. The conversion
lemma needs the integral over a sub-interval of the chart range, so it needs integrability. `RampChartI` is
`RampChart`'s body plus the conjunct
`∀ k, IntervalIntegrable (fun σ => wW (σ + yShift) * W.χ k σ ^ 2) volume (14 − 2⁻¹⁹) (28 + 2⁻¹⁹)` inside the same
existential (it cannot be added from outside, `RampChart` is `∃ W, …`). For the real chart `χ_k` is continuous, so the
conjunct costs nothing at discharge (REVIEW_G1 F-3). `rampChart_of_rampChartI` forgets it.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA

/-- **The ramp chart with integrable chart terms** (`RampChart` + F-3 conjunct). The first three conjuncts are
`RampChart`'s, verbatim. -/
def RampChartI (D : SlowData) (B : BSData) (τ : ℝ) : Prop :=
  ∃ W : ChartW,
    (∀ y ∈ Icc (14 : ℝ) 28, ∃ σ ∈ Icc (14 - ws19) (28 + ws19), W.Y σ = y) ∧
    (∀ σ ∈ Icc (14 - ws19) (28 + ws19),
      HasDerivAt W.Y (W.dY σ) σ ∧ 0 < W.dY σ ∧ ChartIdAt D B τ W σ ∧
      |W.Y σ - σ| ≤ eR ∧ |W.Y σ / (σ * W.dY σ) - 1| ≤ epsR ∧
      (∀ m : ℕ, m ≤ 3 →
        W.dY σ * (σ / W.Y σ) ^ (2 * m) * wW (W.Y σ + yShift) / wW (σ + yShift) ≤ 1 + rhoR) ∧
      (∀ k : Fin 4, |W.χ k σ| ≤ chiRamp k) ∧
      |W.β22 σ| ≤ b22R ∧ |W.β32 σ| ≤ b32R ∧ |W.β33 σ| ≤ b33R ∧ |sDer 1 W.β22 (Real.log σ)| ≤ db22R) ∧
    (∀ k : Fin 4, ∫ σ in (14 - ws19)..(28 + ws19), wW (σ + yShift) * W.χ k σ ^ 2 ≤ XRamp k) ∧
    (∀ k : Fin 4, IntervalIntegrable (fun σ => wW (σ + yShift) * W.χ k σ ^ 2) volume (14 - ws19) (28 + ws19))

set_option pp.parens true in
#print RampChartI

/-- `RampChartI → RampChart` (drop the integrability conjunct). -/
theorem rampChart_of_rampChartI {D : SlowData} {B : BSData} {τ : ℝ} (h : RampChartI D B τ) : RampChart D B τ := by
  obtain ⟨W, h1, h2, h3, _⟩ := h
  exact ⟨W, h1, h2, h3⟩

/-- info: 'CWFlow.Hairclip.Step3.SA.rampChart_of_rampChartI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rampChart_of_rampChartI

end CWFlow.Hairclip.Step3.SA
