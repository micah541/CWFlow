import CWFlow.Hairclip.ModM.Exports2
import CWFlow.Hairclip.ModM.E02Hair
import CWFlow.Hairclip.E02S.All

/-!
# Unit M (M3), REVIEW_UNITM_S1b F-1 (a), (b): the hair block statement, `ModHyp` from the E02 hypothesis list,
and the hair assembly lemma

* **F-1 (b)** `modHyp_of_E02`: under the hypothesis list of `E02S.E02_hair_statement` (`E02Common`, `E02Num`,
  `E0Box`, `H8Box`, `JetBox16`) plus the numeric/structural inputs of unit M that the list does not contain
  (`NumMod`, `NumNl0`, `F3Reg`, `NumEIT`, `Continuous D.f3`), the full `ModHyp` holds at `modC, eiC, e02C`
  (and `ModHyp2`). The state fields come from the list: `valid ← EIBox.Bf`, `d1core ← EIBox.Bc`,
  `ebox ← JetBox16 + H8Box + E0Box`; `ModArith` is the closed theorem `modArith_hair`; `NlPair` is
  `nlPair_of_modC3`. `H8Box` is needed (for `ebox` on `[16.25, x_χ₀]`), so E2 is available only in the combined form.
* **F-1 (a)** `E02_hair_block_statement`: `E02S.E02_hair_statement` with these extra hypotheses
  (`ModHairNum`), and its assembly from the E02S pieces (`E0_split`, `E0_lin`, `E0_comm`, `E0_nl_hair`; `E2_split`,
  `E2_lin`, `E2_comm`, `E2_nl`) and the two hair modulation statements of `E02Hair.lean`:
  `E02_hair_block_of_mod`.
* `E02S` aliases for the nonlinear pieces (R_WP20 N-1): `E02S.E0_nl'`, `E02S.E0_nl_hair'`, `E02S.E2_nl'`.

Records: `writeup/lean_wp/UNITM_M3/`.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.E02S

/-- Alias (R_WP20 N-1) of `NlJ.E0_nl`. -/
theorem E0_nl' : E0_nl_statement := NlJ.E0_nl
/-- Alias (R_WP20 N-1) of `NlJ.E0_nl_hair`. -/
alias E0_nl_hair' := NlJ.E0_nl_hair
/-- Alias (R_WP20 N-1) of `E2N.E2_nl`. -/
theorem E2_nl' : E2_nl_statement := E2N.E2_nl

end CWFlow.Hairclip.E02S

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

/-- The numeric and structural inputs of unit M that the E02 hypothesis list does not contain. -/
structure ModHairNum (S : Shrinker) (D : SlowData) (B Bf : Finset ℝ) : Prop where
  num : NumMod S D modC e02C
  nl0 : NumNl0 S D modC
  /-- structural [hand] (the even extension of `f₃`) -/
  f3r : F3Reg D Bf
  e0m : NumModE0 S D modC
  numT : NumEIT S D B eiC
  f3c : Continuous D.f3

theorem xChi0_le {S : Shrinker} (hlo : -2.25 ≤ S.sigmaTip) : S.xChi0 ≤ 31.25 := by unfold Shrinker.xChi0; linarith
theorem xChi1_le {S : Shrinker} (hlo : -2.25 ≤ S.sigmaTip) : S.xChi1 ≤ 34.25 := by unfold Shrinker.xChi1; linarith
theorem xChi0_ge {S : Shrinker} (hhi : S.sigmaTip ≤ -2.249) : 31.249 ≤ S.xChi0 := by unfold Shrinker.xChi0; linarith

/-- `EBox` from `E0Box + H8Box + JetBox16` (F-1 (b)). -/
theorem ebox_of {S : Shrinker} {α : ℝ} {w : ℝ → ℝ} (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249)
    (h0 : E0Box α w) (h8 : H8Box α w) (hJ : JetBox16 w) : EBox S α w := by
  have c0 := xChi0_le hlo; have c1 := xChi1_le hlo; have c0' := xChi0_ge hhi
  refine ⟨h0.1.trans (by norm_num), fun x hx => ?_, fun x hx => h0.2 x ⟨by linarith [hx.1], hx.2.trans c1⟩⟩
  rcases le_total x 16.25 with h | h
  · exact (hJ x ⟨hx.1, h⟩).1.trans (by norm_num)
  · exact (h8.1.2 x ⟨by unfold xIR1; linarith, hx.2.trans c0⟩).1

/-- **F-1 (b)**: `ModHyp2` from the E02 hypothesis list and `ModHairNum`. -/
theorem modHyp2_of_E02 {S : Shrinker} {D : SlowData} {B Bf : Finset ℝ} {α a b β : ℝ} {w : ℝ → ℝ} {P : EISup}
    {R : E02Sup} (hC : E02Common S D B eiC e02C α a b β w P R) (hN : E02Num S D e02C) (h0 : E0Box α w)
    (h8 : H8Box α w) (hJ : JetBox16 w) (hM : ModHairNum S D B Bf) :
    ModHyp2 S D modC eiC e02C B Bf α a b β w :=
  { arith := modArith_hair, num := hM.num, spec := hC.spec, e0t := hN.t, e0n := hN.n, nl0 := hM.nl0,
    f3r := hM.f3r, tipLo := hC.tipLo, tipHi := hC.tipHi, reg := hC.reg, tip := hC.tip, f3c := hM.f3c,
    cons := hC.cons, modEq := hC.modEq, valid := hC.box.Bf, e0box := h0, jet16 := hJ,
    agmin := hC.arith.2.2.2.2.2.2.1, ebox := ebox_of hC.tipLo hC.tipHi h0 h8 hJ, numT := hM.numT,
    d1core := fun x hx => hC.box.Bc x ⟨by unfold xIR1; linarith [hx.1],
      hx.2.trans ((xChi0_le hC.tipLo).trans (by unfold xOR1; norm_num))⟩ }

/-- **F-1 (b)**: `ModHyp` from the E02 hypothesis list and `ModHairNum`. -/
theorem modHyp_of_E02 {S : Shrinker} {D : SlowData} {B Bf : Finset ℝ} {α a b β : ℝ} {w : ℝ → ℝ} {P : EISup}
    {R : E02Sup} (hC : E02Common S D B eiC e02C α a b β w P R) (hN : E02Num S D e02C) (h0 : E0Box α w)
    (h8 : H8Box α w) (hJ : JetBox16 w) (hM : ModHairNum S D B Bf) : ModHyp S D modC eiC e02C B α a b β w :=
  (modHyp2_of_E02 hC hN h0 h8 hJ hM).toModHyp

/-- **The hair block statement** (F-1 (a)): `E02S.E02_hair_statement` with the unit-M inputs `ModHairNum`. -/
def E02_hair_block_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B Bf : Finset ℝ) (α a b β : ℝ) (w : ℝ → ℝ) (P : EISup) (R : E02Sup),
    E02Common S D B eiC e02C α a b β w P R → NumEIW S eiC → E02Num S D e02C → E0Box α w → H8Box α w →
    E2Box α w → JetBox16 w → ModHairNum S D B Bf →
      pairE0 S D α a b β w
          ≤ -neg0 e02C (normsOf S w) + R0p e02C eiC |α| (normsOf S w) P R + forcE0 e02C eiC |α| (normsOf S w) ∧
        pairE2 S D α a b β w
          ≤ -neg2 (normsOf S w) + R2p e02C eiC |α| (normsOf S w) P R + forcE2 e02C eiC |α| (normsOf S w)

/-- **Hair assembly lemma** (F-1 (a)): split + lin + comm + nl (E02S, proved) + the two hair modulation
statements. -/
theorem E02_hair_block_of_mod (h0m : E0_mod_hair_statement) (h2m : E2_mod_hair_statement) :
    E02_hair_block_statement := by
  intro S D B Bf α a b β w P R hC hW hN h0 h8 h2 hJ hM
  have hag : 0 < e02C.AG_MIN := hC.arith.2.2.2.2.2.2.1
  have H := modHyp_of_E02 hC hN h0 h8 hJ hM
  constructor
  · rw [E0_split S D B e02C α a b β w hC.tipLo hC.tipHi hC.reg hC.tip hN.t hag h0]
    have e1 := E0_lin S D B eiC e02C α a b β w P R hC
    have e2 := E0_comm S D B eiC e02C α a b β w P R hC hW hN.t
    have e3 := NlJ.E0_nl_hair S D B α a b β w P R hC hN.t h0 h8 hJ
    have e4 := h0m S D B α a b β w P H hM.e0m hC.sup hC.box
    rw [← E0_rhs_sum]; linarith
  · rw [E2_split S D B e02C α a b β w hC.tipLo hC.tipHi hC.reg hC.tip hN.t hag h0]
    have e1 := E2_lin S D B eiC e02C α a b β w P R hC hN.g
    have e2 := E2_comm S D B eiC e02C α a b β w P R hC hN.t
    have e3 := E2N.E2_nl S D B eiC e02C α a b β w P R hC hN.e2 hN.t h0 h2 hJ
    have e4 := h2m S D B α a b β w P H hM.e0m hC.sup hC.box
    rw [← E2_rhs_sum]; linarith

/-- info: 'CWFlow.Hairclip.ModM.modHyp2_of_E02' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modHyp2_of_E02

/-- info: 'CWFlow.Hairclip.ModM.modHyp_of_E02' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modHyp_of_E02

/-- info: 'CWFlow.Hairclip.ModM.E02_hair_block_of_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms E02_hair_block_of_mod

set_option pp.parens true in
#print E02_hair_block_statement
#print ModHairNum

end CWFlow.Hairclip.ModM
