import CWFlow.Hairclip.SAD1.ConvStatement2

/-!
# The ramp chart and the profile difference in the **true reading** (REVIEW_CONV R-2, route (a))

Records `writeup/lean_wp/CONV_FIX2/`. Reviews `lean_wp/G1_CONV/REVIEW_G1.md` F-4, `lean_wp/R_CONV/REVIEW_CONV.md` R-2.

The chart lemma (`chart_lemma_body_v44.tex:19`) and its certificate (`C/n1/n1_chart.py`, true reading
`x = σ − σ_tip`) use the `S₁` arclength `σ`, so `x = σ + c` with `c = −σ_tip`, which is only enclosed. The Lean
objects of `SA/Hyp.lean` (`ChartIdAt`, `RampChart`, `DProfFacts`, RC1-reviewed, **unchanged**) fix `c = yShift`
(the Lean reading). This file restates them with the chart shift `c` as a parameter; at `c = yShift` they are the old
ones (`rampChartC_yShift_iff`, `dProfFactsC_yShift_iff`, `dProfC_yShift`), so nothing is weakened: the true-reading
objects are the old objects at a different, certified, shift.

* `dProfC D α c y = α(ψ̂₃′(y + c) − 1.3056 y^p) + α² ĥ₂′(y + c)` (`d_c` of REVIEW_CONV R-2; certified by
  `step4/p2/v33/b0_dprof.py` over the whole `σ_tip` ball: jets at `y − STIP`, weight with the `X0` ball).
* `DProfFactsC c D`: `DProfFacts` for `d_c`, weight `W(y + c)`.
* `RampChartC c D B τ`: `RampChartI` with `ChartIdC c … (dProfC D α c)` and `c` in both weights of the weight
  transfer and in the `χ` integrals (`n1_chart.py:132`: same shift `X0 = 2.2490776515 ∪ (−STIP)` in numerator and
  denominator; `:136, 163` the `χ` integrals with the same ball).
* `TipEncl S`: `−σ_tip ∈ [2.2490776505754, 2.2490776515195]` (`step4/p2/t9h/s1chart.py:18–22`: `TT` ball
  `[10.249077650575472, 10.249077651519443]`, radius ×1.000001; `σ_tip = 8 − TT`). Both decimals are outward.
-/

open Set Real MeasureTheory intervalIntegral
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.TR

open Conv

/-! ### The tip enclosure and the mixed-shift constant -/

/-- Lower end of the enclosure of `−σ_tip` (outward decimal below `2.249077650575472`; `s1chart.py:18–22`). -/
def tipLo : ℝ := 22490776505754 / 10 ^ 13
/-- Upper end of the enclosure of `−σ_tip` (outward decimal above `2.249077651519443`; `s1chart.py:18–22`). -/
def tipHi : ℝ := 22490776515195 / 10 ^ 13
/-- The certified enclosure of the tip arclength: `tipLo ≤ −σ_tip ≤ tipHi`. -/
def TipEncl (S : Shrinker) : Prop := tipLo ≤ -S.sigmaTip ∧ -S.sigmaTip ≤ tipHi

/-- The mixed-shift table-weight constant `4.8·10⁻¹²` (REVIEW_CONV R-2: `W(y + yShift)/W(y + c) ≤ 1 + 4.8e-12` for
`c ∈ (yShift, tipHi]`). -/
def kapMix : ℝ := 48 / 10 ^ 13

/-- The mixed-shift factor at the chart shift `c`: `0` when `c ≤ yShift` (the `yShift` tables are valid at `c`
exactly), `kapMix` otherwise. -/
def mixK (c : ℝ) : ℝ := if c ≤ yShift then 0 else kapMix

/-- `1 + ρ` of the true-reading instance: `(1 + ρ_meas)(1 + mixK c)`. -/
def rhoT (c : ℝ) : ℝ := (1 + rhoR) * (1 + mixK c) - 1

theorem tipEncl_bounds {S : Shrinker} (h : TipEncl S) : -2.25 ≤ S.sigmaTip ∧ S.sigmaTip ≤ -2.249 := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · have : -S.sigmaTip ≤ 2.25 := h2.trans (by norm_num [tipHi])
    linarith
  · have : (2.249 : ℝ) ≤ -S.sigmaTip := le_trans (by norm_num [tipLo]) h1
    linarith

/-! ### The profile difference at chart shift `c` -/

/-- `d_c(α, y) = α(ψ̂₃′(y + c) − 1.3056 y^p) + α² ĥ₂′(y + c)`. -/
def dProfC (D : SlowData) (α c y : ℝ) : ℝ :=
  α * (deriv D.psi3 (y + c) - cU * y ^ pExp) + α ^ 2 * deriv D.h2 (y + c)

theorem dProfC_yShift (D : SlowData) (α : ℝ) : dProfC D α yShift = dProf D α := rfl

/-- `d_c ∈ C³` on `y > 0` (from `SlowData.psi3_contDiff`, `SlowData.h2_contDiff`). -/
theorem dProfC_contDiffOn (D : SlowData) (α c : ℝ) : ContDiffOn ℝ 3 (dProfC D α c) (Ioi 0) := by
  have hψ : ContDiff ℝ 3 (deriv D.psi3) := (show ContDiff ℝ (3 + 1) D.psi3 from D.psi3_contDiff).deriv'
  have hh : ContDiff ℝ 3 (deriv D.h2) := (show ContDiff ℝ (3 + 1) D.h2 from D.h2_contDiff).deriv'
  have h1 : ContDiffOn ℝ 3 (fun y => deriv D.psi3 (y + c)) (Ioi 0) :=
    (hψ.comp (contDiff_id.add contDiff_const)).contDiffOn
  have h2 : ContDiffOn ℝ 3 (fun y => deriv D.h2 (y + c)) (Ioi 0) :=
    (hh.comp (contDiff_id.add contDiff_const)).contDiffOn
  have h3 : ContDiffOn ℝ 3 (fun y : ℝ => y ^ pExp) (Ioi 0) := fun y hy =>
    (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hy)).contDiffWithinAt
  show ContDiffOn ℝ 3 (fun y => α * (deriv D.psi3 (y + c) - cU * y ^ pExp) + α ^ 2 * deriv D.h2 (y + c)) _
  exact (contDiffOn_const.mul (h1.sub (contDiffOn_const.mul h3))).add (contDiffOn_const.mul h2)

/-- **The `d` tables at chart shift `c`** (`DProfFacts` with `dProfC D α c` and the weight `W(y + c)`). -/
structure DProfFactsC (c : ℝ) (D : SlowData) : Prop where
  ramp : ∀ α : ℝ, |α| ≤ alpha1 → ∀ k : Fin 4, ∀ y ∈ Icc (14 - ws19) (28 + ws19),
    |sDer k (dProfC D α c) (Real.log y)| ≤ dRamp k
  core : ∀ α : ℝ, |α| ≤ alpha1 → ∀ k : Fin 4, ∀ y ∈ Icc (28 : ℝ) 60, |sDer k (dProfC D α c) (Real.log y)| ≤ dCore k
  wnorm : ∀ α : ℝ, |α| ≤ alpha1 → ∀ m : Fin 4,
    ∫ y in (14 - ws19)..(28 + ws19), wW (y + c) * iteratedDeriv m (dProfC D α c) y ^ 2 ≤ dWram m

/-- At `c = yShift`, `DProfFactsC` is `DProfFacts`. -/
theorem dProfFactsC_yShift_iff (D : SlowData) : DProfFactsC yShift D ↔ DProfFacts D :=
  ⟨fun h => ⟨h.ramp, h.core, h.wnorm⟩, fun h => ⟨h.ramp, h.core, h.wnorm⟩⟩

/-! ### The ramp chart at chart shift `c` -/

/-- **The ramp chart at chart shift `c`** (`RampChartI` with `x = σ + c` throughout: identity `ChartIdC c` with
`d_c`, both weights of the weight transfer at `+ c`, the `χ` integrals with `W(σ + c)`). The literals are those of
`RampChart` (`n1_chart_fin13v4c.json` `ramp`), which `n1_chart.py` certifies in the true reading `c = −σ_tip`. -/
def RampChartC (c : ℝ) (D : SlowData) (B : BSData) (τ : ℝ) : Prop :=
  ∃ W : ChartW,
    (∀ y ∈ Icc (14 : ℝ) 28, ∃ σ ∈ Icc (14 - ws19) (28 + ws19), W.Y σ = y) ∧
    (∀ σ ∈ Icc (14 - ws19) (28 + ws19),
      HasDerivAt W.Y (W.dY σ) σ ∧ 0 < W.dY σ ∧ ChartIdC c (B.vA τ) (B.w D τ) (dProfC D (B.alpha τ) c) W σ ∧
      |W.Y σ - σ| ≤ eR ∧ |W.Y σ / (σ * W.dY σ) - 1| ≤ epsR ∧
      (∀ m : ℕ, m ≤ 3 →
        W.dY σ * (σ / W.Y σ) ^ (2 * m) * wW (W.Y σ + c) / wW (σ + c) ≤ 1 + rhoR) ∧
      (∀ k : Fin 4, |W.χ k σ| ≤ chiRamp k) ∧
      |W.β22 σ| ≤ b22R ∧ |W.β32 σ| ≤ b32R ∧ |W.β33 σ| ≤ b33R ∧ |sDer 1 W.β22 (Real.log σ)| ≤ db22R) ∧
    (∀ k : Fin 4, ∫ σ in (14 - ws19)..(28 + ws19), wW (σ + c) * W.χ k σ ^ 2 ≤ XRamp k) ∧
    (∀ k : Fin 4, IntervalIntegrable (fun σ => wW (σ + c) * W.χ k σ ^ 2) volume (14 - ws19) (28 + ws19))

set_option pp.parens true in
#print RampChartC

/-- At `c = yShift`, `RampChartC` is `RampChartI` (the Lean reading). -/
theorem rampChartC_yShift_iff (D : SlowData) (B : BSData) (τ : ℝ) : RampChartC yShift D B τ ↔ RampChartI D B τ :=
  Iff.rfl

/-- The true-reading chart forgets to `RampChart` **at the shift `c`** only; there is no implication to the Lean
reading (that is the point of route (a)). -/
theorem rampChartC_yShift_imp {D : SlowData} {B : BSData} {τ : ℝ} (h : RampChartC yShift D B τ) :
    RampChart D B τ := rampChart_of_rampChartI ((rampChartC_yShift_iff D B τ).1 h)

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.TR.tipEncl_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tipEncl_bounds
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.TR.dProfC_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dProfC_contDiffOn
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.TR.dProfFactsC_yShift_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dProfFactsC_yShift_iff
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.TR.rampChartC_yShift_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rampChartC_yShift_iff

end CWFlow.Hairclip.Step3.SA.D1.TR
