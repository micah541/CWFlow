import CWFlow.Hairclip.SAD1.ConvStatement2

/-!
# WP-23a unit U7, version 3: the conversion lemma with the sliver hypothesis on the used domain (R-1, R-4)

Records `writeup/lean_wp/CONV_FIX2/`. Review `writeup/lean_wp/R_CONV/REVIEW_CONV.md` R-1, R-4. The files
`ConvStatement.lean`, `ConvStatement2.lean`, `ConvCore.lean` are **unchanged**; this file only adds.

* **R-1.** `ConvCoreStatement` asks the sliver sups `G` on the whole chart range `σ ∈ [14 − 2⁻¹⁹, 28 + 2⁻¹⁹]`; the
  certified values there (`f12_sliver` `F1.G_new`) are larger than the chain's `G_old` by up to `8.3·10⁻³` and break
  the `10⁻⁹` pads. The proof uses `G` only where `14 ≤ Y(σ)`. `ConvCoreStatement3` asks it **only there**:
  `∀ σ ∈ [14 − 2⁻¹⁹, 28 + 2⁻¹⁹], 14 ≤ W.Y σ → |D^i(1/ζ(σ + c)) − δ_{i0}| ≤ G i`. Where the chart witness is
  existential (`ConvRampStatement3`), the domain is stated as `σ ∈ [14 − eR, 28 + 2⁻¹⁹]`, which contains every chart
  point with `Y ≥ 14` because `|Y − σ| ≤ eR` (`RampChart`). This is the domain of `f12_sliver` `F1.G_needed`
  (`e_ramp = n1_chart ramp.e`).
* **R-4.** `ConvRampStatement2` asks `G` for `i ≤ 3`; here `i ≤ k`, as in the core.

The conclusion and every other hypothesis are those of `ConvCoreStatement` / `ConvRampStatement2` verbatim, so the new
statements are **stronger than the old ones and imply them** (`convCore3_imp`, `convRamp3_imp`): the hypotheses
are weaker, the conclusions equal.
-/

open Set Real MeasureTheory intervalIntegral Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.Conv

/-- **The shift-parametric core, version 3** (R-1, R-4): `ConvCoreStatement` with the sliver hypothesis required only
at chart points with `14 ≤ W.Y σ` (and for `i ≤ k`, unchanged). -/
def ConvCoreStatement3 : Prop :=
  ∀ (c ct ρ b22 b32 b33 : ℝ) (dWv : ℕ → ℝ) (X : Fin 4 → ℝ) (k : Fin 4) (F : ℝ → ℝ) (tab G : ℕ → ℝ) (η : ℝ)
    (z w d : ℝ → ℝ) (W : ChartW),
    xIR0 ≤ 13 + c → 29 + c ≤ xOR1 →
    (∀ y ∈ Icc (14 : ℝ) 28, 0 ≤ F y) → ContinuousOn F (Icc (14 : ℝ) 28) →
    (∀ y ∈ Icc (14 : ℝ) 28, ∀ m : ℕ, m ≤ k → F y * y ^ (2 * (m : ℤ) - 1) / wW (y + ct) ≤ tab m) →
    (∀ i : ℕ, i ≤ k → ∀ σ ∈ Icc (14 - ws19) (28 + ws19), 14 ≤ W.Y σ →
      |sDer i (fun σ' => (Step3.zeta (σ' + c))⁻¹) (Real.log σ) - (if i = 0 then 1 else 0)| ≤ G i) →
    (∀ y ∈ Icc (14 : ℝ) 28, ∃ σ ∈ Icc (14 - ws19) (28 + ws19), W.Y σ = y) →
    (∀ σ ∈ Icc (14 - ws19) (28 + ws19),
      HasDerivAt W.Y (W.dY σ) σ ∧ 0 < W.dY σ ∧ ChartIdC c z w d W σ ∧
      (∀ m : ℕ, m ≤ k → W.dY σ * (σ / W.Y σ) ^ (2 * m) * wW (W.Y σ + ct) / wW (σ + c) ≤ 1 + ρ) ∧
      |W.β22 σ| ≤ b22 ∧ |W.β32 σ| ≤ b32 ∧ |W.β33 σ| ≤ b33) →
    IntervalIntegrable (fun σ => wW (σ + c) * W.χ k σ ^ 2) volume (14 - ws19) (28 + ws19) →
    (∫ σ in (14 - ws19)..(28 + ws19), wW (σ + c) * W.χ k σ ^ 2) ≤ X k →
    ContDiffOn ℝ 3 d (Ioo 13 29) →
    (∀ m : ℕ, m ≤ k → (∫ σ in (14 - ws19)..(28 + ws19), wW (σ + c) * iteratedDeriv m d σ ^ 2) ≤ dWv m) →
    ContDiffOn ℝ 4 w (Icc xIR0 xOR1) → 0 < η →
    (∫ s in (Real.log 14)..(Real.log 28), F (Real.exp s) * sDer k z s ^ 2)
      ≤ (1 + η) * convWg ρ b22 b32 b33 tab (fun m => VSq w m) G k + (1 + η⁻¹) * convDg ρ dWv X tab k

set_option pp.parens true in
#print ConvCoreStatement3

/-- **The conversion lemma in the Lean reading, version 3** (R-1, R-4): `ConvRampStatement2` with `G` asked for
`i ≤ k` on `σ ∈ [14 − eR, 28 + 2⁻¹⁹]` (the `f12_sliver` `G_needed` domain). The Lean reading `σ = x − yShift` is
kept only for comparison; its `RampChartI` hypothesis has no certified discharge (REVIEW_CONV R-2: route (a), the
true reading, is `ConvTrue.lean`). -/
def ConvRampStatement3 : Prop :=
  ∀ (D : SlowData) (B : BSData) (τ : ℝ) (k : Fin 4) (F : ℝ → ℝ) (tab G : ℕ → ℝ) (η : ℝ),
    (∀ y ∈ Icc (14 : ℝ) 28, 0 ≤ F y) → ContinuousOn F (Icc (14 : ℝ) 28) →
    (∀ y ∈ Icc (14 : ℝ) 28, ∀ m : ℕ, m ≤ k → F y * y ^ (2 * (m : ℤ) - 1) / wW (y + yShift) ≤ tab m) →
    (∀ i : ℕ, i ≤ k → ∀ σ ∈ Icc (14 - eR) (28 + ws19),
      |sDer i (fun σ' => (Step3.zeta (σ' + yShift))⁻¹) (Real.log σ) - (if i = 0 then 1 else 0)| ≤ G i) →
    RampChartI D B τ → DProfFacts D → |B.alpha τ| ≤ alpha1 →
    ContDiffOn ℝ 4 (B.w D τ) (Icc xIR0 xOR1) → 0 < η →
    (∫ s in (Real.log 14)..(Real.log 28), F (Real.exp s) * sDer k (B.vA τ) s ^ 2)
      ≤ (1 + η) * convW tab (fun m => VSq (B.w D τ) m) G k + (1 + η⁻¹) * convD tab k

set_option pp.parens true in
#print ConvRampStatement3

/-- The version-3 core implies the version-2 core (its hypotheses are weaker, the conclusions are equal). -/
theorem convCore3_imp (h : ConvCoreStatement3) : ConvCoreStatement := by
  intro c ct ρ b22 b32 b33 dWv X k F tab G η z w d W hc0 hc1 hF0 hFc htab hG hcov hpt hχi hχ hd hdW hw hη
  exact h c ct ρ b22 b32 b33 dWv X k F tab G η z w d W hc0 hc1 hF0 hFc htab
    (fun i hi σ hσ _ => hG i hi σ hσ) hcov hpt hχi hχ hd hdW hw hη

theorem eR_le_ws19 : eR ≤ ws19 := by norm_num [eR, ws19]

/-- The version-3 ramp statement implies the version-2 one. -/
theorem convRamp3_imp (h : ConvRampStatement3) : ConvRampStatement2 := by
  intro D B τ k F tab G η hF0 hFc htab hG hRC hDP hα hw hη
  have hk3 : (k : ℕ) ≤ 3 := Nat.lt_succ_iff.mp k.isLt
  refine h D B τ k F tab G η hF0 hFc htab (fun i hi σ hσ => hG i (hi.trans hk3) σ ?_) hRC hDP hα hw hη
  exact ⟨le_trans (by linarith [eR_le_ws19]) hσ.1, hσ.2⟩

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Conv.convCore3_imp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms convCore3_imp
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Conv.convRamp3_imp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms convRamp3_imp

end CWFlow.Hairclip.Step3.SA.D1.Conv
