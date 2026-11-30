import CWFlow.Hairclip.ModM.E02Block
import CWFlow.Hairclip.ModM.E0Mod2

/-!
# Unit M (M3b, task 4): **the E02 hair block, proved** (version 2: with `NumModFF`, RM5 F-1)

`ModHairNum2 = ModHairNum + NumModFF S D modC`; `E02_hair_block2_statement` is `E02_hair_block_statement` with
`ModHairNum2` in place of `ModHairNum` (nothing else changed). `E02_hair_block2` proves it: the assembly of
`E02Block.E02_hair_block_of_mod` with `E0_mod_hair2` (this round) and `E2_mod_hair` (UNITM_M3).
Hypotheses of the final theorem: certified Num fields (`NumEIW`, `E02Num`, `NumMod`, `NumNl0`, `NumModE0`,
`NumEIT`, `NumModFF`, and inside `E02Common`: `NumSpectral`, `E02Arith`), structural (`F3Reg`, `Continuous D.f3`, tip
enclosure, `EIReg`, `E02Tip`) and state hypotheses (`Constraints`, `ModEq`, `ModBounds`, sups, boxes).
Records: `writeup/lean_wp/UNITM_M3b/`.
-/

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

/-- `ModHairNum` plus the fixed-function `E`-row fields `NumModFF` (RM5 F-1). -/
structure ModHairNum2 (S : Shrinker) (D : SlowData) (B Bf : Finset ℝ) extends ModHairNum S D B Bf : Prop where
  ff : NumModFF S D modC

/-- **The hair block statement, version 2.** -/
def E02_hair_block2_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B Bf : Finset ℝ) (α a b β : ℝ) (w : ℝ → ℝ) (P : EISup) (R : E02Sup),
    E02Common S D B eiC e02C α a b β w P R → NumEIW S eiC → E02Num S D e02C → E0Box α w → H8Box α w →
    E2Box α w → JetBox16 w → ModHairNum2 S D B Bf →
      pairE0 S D α a b β w
          ≤ -neg0 e02C (normsOf S w) + R0p e02C eiC |α| (normsOf S w) P R + forcE0 e02C eiC |α| (normsOf S w) ∧
        pairE2 S D α a b β w
          ≤ -neg2 (normsOf S w) + R2p e02C eiC |α| (normsOf S w) P R + forcE2 e02C eiC |α| (normsOf S w)

/-- **The E02 hair block, proved** (version 2). -/
theorem E02_hair_block2 : E02_hair_block2_statement := by
  intro S D B Bf α a b β w P R hC hW hN h0 h8 h2 hJ hM
  have hag : 0 < e02C.AG_MIN := hC.arith.2.2.2.2.2.2.1
  have H := modHyp_of_E02 hC hN h0 h8 hJ hM.toModHairNum
  constructor
  · rw [E0_split S D B e02C α a b β w hC.tipLo hC.tipHi hC.reg hC.tip hN.t hag h0]
    have e1 := E0_lin S D B eiC e02C α a b β w P R hC
    have e2 := E0_comm S D B eiC e02C α a b β w P R hC hW hN.t
    have e3 := NlJ.E0_nl_hair S D B α a b β w P R hC hN.t h0 h8 hJ
    have e4 := E0_mod_hair2 S D B α a b β w P H hM.e0m hM.ff hC.sup hC.box
    rw [← E0_rhs_sum]; linarith
  · rw [E2_split S D B e02C α a b β w hC.tipLo hC.tipHi hC.reg hC.tip hN.t hag h0]
    have e1 := E2_lin S D B eiC e02C α a b β w P R hC hN.g
    have e2 := E2_comm S D B eiC e02C α a b β w P R hC hN.t
    have e3 := E2N.E2_nl S D B eiC e02C α a b β w P R hC hN.e2 hN.t h0 h2 hJ
    have e4 := E2_mod_hair S D B α a b β w P H hM.e0m hC.sup hC.box
    rw [← E2_rhs_sum]; linarith

/-- info: 'CWFlow.Hairclip.ModM.E02_hair_block2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms E02_hair_block2

set_option pp.parens true in
#print E02_hair_block2_statement
set_option pp.parens true in
#print E0_mod_hair2_statement
#print ModHairNum2

end CWFlow.Hairclip.ModM
