import CWFlow.Hairclip.ModM.FromHyp
import CWFlow.Hairclip.ModM.NlPairGam

/-!
# Unit M, F-2 wiring (REVIEW_UNITM_M6b F-2): the three exports on `ModHyp2`

`ModHyp2` is `ModHyp` with `nl : NlPair` replaced by `nl0 : NumNl0` and `f3r : F3Reg D Bf` (`NlPairGam.lean`).
The three consumer-facing exports `ModBounds`, `ModBoundsR2`, `ModFine` are restated with `ModHyp2` (and the extra
finite set `Bf` of the `f₃` regularity) and proved through `ModHyp2.toModHyp` (which calls `nlPair_of_modC3`).
The top-level hypotheses of the exports are now `NumNl0 + F3Reg` in place of `NlPair`. The conclusions are those of
`modBounds_statement`, `modBoundsR2_statement`, `modFine_statement` (`Statement.lean`) unchanged.

Records: `writeup/lean_wp/UNITM_M3/`.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

/-- **Export 1 on `ModHyp2`.** -/
def modBounds2_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B Bf : Finset ℝ) (α a b β : ℝ) (w : ℝ → ℝ) (P : EISup),
    ModHyp2 S D modC eiC e02C B Bf α a b β w → SupHyp w P → |α| ≤ 2.5e-4 →
      ModBounds eiC α a b β (normsOf S w) P

/-- **Export 2 on `ModHyp2`.** -/
def modBoundsR2_2_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B Bf : Finset ℝ) (α a b β : ℝ) (w : ℝ → ℝ),
    ModHyp2 S D modC eiC e02C B Bf α a b β w → |α| ≤ 2.5e-4 →
      |β| ≤ (eiC.BETA0 + eiC.BETA0_dlead + eiC.BETA1 * |α|) * (normsOf S w).A + eiC.QB * Qs (normsOf S w)
          + eiC.BETAF * Fn eiC |α| + modC.stripBR2 ∧
        Real.sqrt (a ^ 2 + b ^ 2) ≤ (eiC.CAB0 + eiC.CAB0_dlead + eiC.MAB * |α|) * (normsOf S w).A
          + eiC.QAB * Qs (normsOf S w) + eiC.PHIAB * Fn eiC |α| + modC.stripABR2

/-- **Export 3 on `ModHyp2`.** -/
def modFine2_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B Bf : Finset ℝ) (α a b β : ℝ) (w : ℝ → ℝ) (P : EISup) (y1 y2 : ℝ),
    ModHyp2 S D modC eiC e02C B Bf α a b β w → SupHyp w P → |α| ≤ 2.5e-4 →
    y1 * ipRho S (f1 S) (f1 S) + y2 * ipRho S (f2 S) (f1 S) = ipRho S (LAt S (wTilde S w)) (f1 S) →
    y1 * ipRho S (f1 S) (f2 S) + y2 * ipRho S (f2 S) (f2 S) = ipRho S (LAt S (wTilde S w)) (f2 S) →
      |β - Lin2 (gvOf S D (0, 0, 0)) (msOf S D α a b β w 0 0 0 0)|
          ≤ (eiC.BETA0_dlead + eiC.BETA1 * |α|) * (normsOf S w).A + eiC.QB * Qs (normsOf S w) + BTs eiC |α| P
            + eiC.BETAF * Fn eiC |α| ∧
        Real.sqrt ((a - y1) ^ 2 + (b - y2) ^ 2)
          ≤ (e02C.DAB + eiC.CAB0_dlead + eiC.MAB * |α|) * (normsOf S w).A + eiC.QAB * Qs (normsOf S w)
            + ABs eiC |α| P + eiC.PHIAB * Fn eiC |α|

theorem modBounds2_holds : modBounds2_statement := by
  intro S D B Bf α a b β w P H hP hα
  exact modBounds_holds S D B α a b β w P H.toModHyp hP hα

theorem modBoundsR2_2_holds : modBoundsR2_2_statement := by
  intro S D B Bf α a b β w H hα
  exact modBoundsR2_holds S D B α a b β w H.toModHyp hα

theorem modFine2_holds : modFine2_statement := by
  intro S D B Bf α a b β w P y1 y2 H hP hα hy1 hy2
  exact modFine_holds S D B α a b β w P y1 y2 H.toModHyp hP hα hy1 hy2

/-- info: 'CWFlow.Hairclip.ModM.modBounds2_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modBounds2_holds

/-- info: 'CWFlow.Hairclip.ModM.modBoundsR2_2_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modBoundsR2_2_holds

/-- info: 'CWFlow.Hairclip.ModM.modFine2_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modFine2_holds

end CWFlow.Hairclip.ModM
