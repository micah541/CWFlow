import CWFlow.Hairclip.SAD1.PW2Num
import CWFlow.Hairclip.SAD1.PW2Base
import CWFlow.Hairclip.SAD1.PW2Sum
import CWFlow.Hairclip.SAD1.PW2Cut
import CWFlow.Hairclip.SAD1.PW2OutInt
import CWFlow.Hairclip.SAD1.Asm2LB
import CWFlow.Hairclip.SAD1.Asm2Forc
import CWFlow.Hairclip.SAD1.Asm2Lit
import CWFlow.Hairclip.SAD1.Asm2Main

/-!
# D1_L2 (fork M): **`PW2` at level 2 for every `SAHypT` instance, and `SA_level_atT SAlit 2`**

Records `writeup/lean_wp/D1_L2/` (LOG_M.md, COORD.md). New file. `pw2_of_specs` (`PW2Main2`) instantiated with the units:
`B.sumSpec2_holds`, `B.baseSpec2_C/S/O` (fork B), `C1.l4Spec2_holds`, `C1.L4_int2` (fork C1), `C2.s33Spec_holds` (fork C2) with
`S33_int`, `reg2_of` (`PW2Reg`), `D1.cutRampSpec2_holds` (fork D1), `D3.cutOutSpec2_holds` (fork D3), the cross term
`Asm2.crossSpec2_EA` (WP23b_X), and the numeric facts `nums2` (`PW2Num`, exact; `ln 2` only via `Real.log_two_gt_d9`).
Then `SA_level_atT_2` through `Asm2.SA_level_atT_2_of_PW2` with `A.levelBound2Spec_holds`, `A.forcing2Spec_holds` (fork A)
and `S.src2_Src2_all` (fork D2).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW2.M

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

/-- **PW2 at level 2** (`Asm2Stmt.PW2`) for every `SAHypT` instance, from `NumD1` and `NumD1L2`. -/
theorem pw2_holds (hN : NumD1.NumD1) (hN2 : NumD1L2.NumD1L2) (h : SAHypT S D B τ' N2) :
    Asm2.PW2 B τ' N2 (Asm2.src2 B) :=
  pw2_of_specs PW2.B.sumSpec2_holds PW2.B.baseSpec2_C PW2.B.baseSpec2_S PW2.B.baseSpec2_O C1.l4Spec2_holds C2.s33Spec_holds
    (fun S D B τ' N2 h hlt τ hτ => C1.L4_int2 S D B τ' N2 h hlt τ hτ)
    (fun _ _ _ _ _ h hlt _ hτ => S33_int h hlt hτ)
    (reg2_of hN2 n_hYc n_hYr n_hYs n_hYo n_ha n_hb n_hc n_hd n_hF n_hU)
    D1.cutRampSpec2_holds D3.cutOutSpec2_holds nums2 hN hN2 h

/-- **`SA_level_atT SAlit 2`** ((D1) at level 2, true reading), from `NumD1` and `NumD1L2`. -/
theorem SA_level_atT_2 (hN : NumD1.NumD1) (hN2 : NumD1L2.NumD1L2) : SA_level_atT SAlit 2 :=
  Asm2.SA_level_atT_2_of_PW2 Asm2.A.levelBound2Spec_holds Asm2.A.forcing2Spec_holds hN hN2
    (fun S D B τ' N2 h => Asm2.S.src2_Src2_all hN hN2 S D B τ' N2 h) (fun _ _ _ _ _ h => pw2_holds hN hN2 h)

set_option pp.parens true in
#check @SA_level_atT_2

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.M.pw2_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pw2_holds
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.M.SA_level_atT_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SA_level_atT_2

end CWFlow.Hairclip.Step3.SA.D1.PW2.M
