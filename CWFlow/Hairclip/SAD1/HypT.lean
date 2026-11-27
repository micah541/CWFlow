import CWFlow.Hairclip.SAD1.ChartTrue
import CWFlow.Hairclip.SAD1.JetsR

/-!
# `SAHypT`: the hypotheses of Proposition A:prop:level in the **true reading** (REVIEW_CONV R-2, route (a))

Records `writeup/lean_wp/CONV_FIX2/`. `SA/Hyp.lean` (`SAHyp`, RC1-reviewed) is **unchanged**.

`SAHypT S D B τ' N2` has every field of `SAHyp` verbatim (same names, same statements), except:

* `chart : ∀ τ ∈ [τ₁, τ′], RampChart D B τ` (Lean reading, not certified: G1 F-4) is replaced by
  `chart : ∀ τ ∈ [τ₁, τ′], RampChartC (−S.sigmaTip) D B τ` (true reading, `n1_chart`; includes the F-3 integrability);
* `dprof : DProfFacts D` is replaced by `dprof : DProfFactsC (−S.sigmaTip) D` (`b0_dprof` covers the whole tip ball);
* one field is added: `tip : TipEncl S` (`−σ_tip ∈ [2.2490776505754, 2.2490776515195]`, a step-1 certified fact),
  which the mixed-shift table factor needs (`ConvTrue.lean`).

At a hypothetical `σ_tip = −yShift` the two structures would carry the same chart and `d` data
(`rampChartC_yShift_iff`, `dProfFactsC_yShift_iff`); `σ_tip = −yShift` is not known (and `TipEncl` admits it).
-/

open Set Real MeasureTheory intervalIntegral
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1

open TR

/-- **The hypotheses of Proposition A:prop:level, true reading.** Fields as `SAHyp` (`SA/Hyp.lean`), with `chart`,
`dprof` at the chart shift `c = −σ_tip` and the tip enclosure `tip` added. -/
structure SAHypT (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ) : Prop where
  le : B.τ₁ ≤ τ'
  smooth : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2))
    (Icc B.τ₁ τ' ×ˢ Icc (Real.log 14) (Real.log 700))
  u_smooth : ContDiffOn ℝ ∞ B.u (Icc B.τ₁ τ' ×ˢ Icc (-XS) XS)
  alpha_smooth : ContDiffOn ℝ ∞ B.alpha (Icc B.τ₁ τ')
  alpha_le : ∀ τ ∈ Icc B.τ₁ τ', |B.alpha τ| ≤ alpha1
  alpha_mod : ∃ lt : ℝ, |lt + pExp / 4| ≤ DL ∧
    ∀ τ ∈ Ioo B.τ₁ τ', |deriv B.alpha τ - lt * B.alpha τ| ≤ betabar
  ab : ∀ τ ∈ Icc B.τ₁ τ', |B.a τ| ≤ abar ∧ |B.b τ| ≤ abar
  slope : ∃ cθ : ℝ, |cθ| ≤ 1 ∧ ∀ τ ∈ Ioo B.τ₁ τ', ∀ s ∈ Ioo (Real.log 14) (Real.log 700),
    SlopeEqAt (B.a τ) (B.b τ) cθ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2)) τ s
  box_ramp : ∀ τ ∈ Icc B.τ₁ τ', ∀ y ∈ Icc (14 : ℝ) 28, BoxAt B (1 / 20) (52 / 100) (1 / 50) (52 / 100) τ y
  box_core : ∀ τ ∈ Icc B.τ₁ τ', ∀ y ∈ Icc (28 : ℝ) 60, BoxAt B (11 / 100) (52 / 100) (1 / 50) (52 / 100) τ y
  box_seg : ∀ τ ∈ Icc B.τ₁ τ', ∀ y ∈ Icc (60 : ℝ) 350, BoxAt B (3 / 20) (13 / 25) (161 / 1000) (61 / 100) τ y
  box_out : ∀ τ ∈ Icc B.τ₁ τ', ∀ y ∈ Icc (350 : ℝ) 700, BoxAt B (1 / 2) 1 (331 / 500) (1166 / 1000) τ y
  outer : ∀ τ ∈ Icc B.τ₁ τ', ∀ k : Fin 3, outerL2 (B.vA τ) k ≤ N2 k
  hjw_int : ∀ m ∈ ({0, 1, 2, 4} : Finset ℕ),
    IntervalIntegrable (fun τ => VSq (B.w D τ) m) volume B.τ₁ τ'
  hjw : ∀ m ∈ ({0, 1, 2, 4} : Finset ℕ), ∀ τa T : ℝ, Window B.τ₁ τ' τa T →
    ∫ τ in τa..τa + T, VSq (B.w D τ) m ≤ Jm m * (1 + kappaJ) + sm m * T
  sigmaTip : S.sigmaTip ≤ 32
  lam_peak : ∀ τ ∈ Icc B.τ₁ τ', LamOf S D (B.alpha τ) (B.uAt τ) ≤ peak ^ 2
  interp : ∀ τ ∈ Icc B.τ₁ τ', ∀ m ∈ ({1, 3} : Finset ℕ),
    VSq (B.w D τ) m ≤ √(VSq (B.w D τ) (m - 1) * VSq (B.w D τ) (m + 1)) + c1W * VSq (B.w D τ) (m - 1)
  chart : ∀ τ ∈ Icc B.τ₁ τ', RampChartC (-S.sigmaTip) D B τ
  dprof : DProfFactsC (-S.sigmaTip) D
  tip : TipEncl S

set_option pp.parens true in
#print SAHypT

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

/-- `SAHypT → SAReg` (the regularity part used by the jets). -/
theorem SAHypT.toReg (h : SAHypT S D B τ' N2) : SAReg B τ' := ⟨h.le, h.smooth, h.alpha_smooth⟩

/-- Under `SAHypT`, `w(τ, ·)` is `C⁴` on `[xIR0, xOR1]` (the proof of `Conv.w_contDiffOn_of_SAHyp`, which uses
only `u_smooth`). -/
theorem SAHypT.w_contDiffOn (h : SAHypT S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    ContDiffOn ℝ 4 (B.w D τ) (Icc xIR0 xOR1) := by
  have hmap : MapsTo (fun x : ℝ => (τ, x)) (Icc xIR0 xOR1) (Icc B.τ₁ τ' ×ˢ Icc (-XS) XS) := fun x hx =>
    ⟨hτ, ⟨by have := hx.1; norm_num [xIR0, XS] at this ⊢; linarith,
      by have := hx.2; norm_num [xOR1, XS] at this ⊢; linarith⟩⟩
  have hu : ContDiffOn ℝ 4 (fun x => B.u (τ, x)) (Icc xIR0 xOR1) :=
    (h.u_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn hmap).of_le (WithTop.coe_le_coe.2 le_top)
  show ContDiffOn ℝ 4 (fun x => B.u (τ, x) - B.alpha τ * D.psi3 x - B.alpha τ ^ 2 * D.h2 x) _
  exact (hu.sub (contDiffOn_const.mul D.psi3_contDiff.contDiffOn)).sub
    (contDiffOn_const.mul D.h2_contDiff.contDiffOn)

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.SAHypT.toReg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SAHypT.toReg
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.SAHypT.w_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SAHypT.w_contDiffOn

end CWFlow.Hairclip.Step3.SA.D1
