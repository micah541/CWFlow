import CWFlow.Hairclip.SAD1.PW1Main2
import CWFlow.Hairclip.SAD1.PW1Base
import CWFlow.Hairclip.SAD1.PW1Sum
import CWFlow.Hairclip.SAD1.PW1L4Main
import CWFlow.Hairclip.SAD1.PW1Cut
import CWFlow.Hairclip.SAD1.PW1Out
import CWFlow.Hairclip.SAD1.Asm1Lit

/-!
# D1_L1: **`PW1` at level 1 for every `SAHypT` instance, and `SA_level_atT SAlit 1`**

Records `writeup/lean_wp/D1_L1/`. New file. `pw1_of_specs` (`PW1Main2`) instantiated with the units:
`sumSpec_holds`, `baseSpec_C/S/O` (unit B), `l4Spec_holds`, `L4_int` and the region lemmas (unit C), `cutRampSpec_holds`,
`cutOutSpec_holds` (unit D), and the numeric facts `nums1` (exact `norm_num`; `ln 2` only through
`Real.log_two_gt_d9`). Then `SA_level_atT_1` through `Asm1.SA_level_atT_1_of_PW1` (Asm1 unit).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW1

open PW0 (Th Ghat aS aO FaC FbC FaS FbS FaO FbO Ab00 Ab01 Ab02 At02 Ab10 Ab11 At11 Ab20 Ab21 Ab22 At22)

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

/-- The exact arithmetic of the level-1 tree: unfold every constant, `norm_num`. -/
macro "nums_tac" : tactic => `(tactic| norm_num [YC0bC, YC1bC, YC2bC, YC0bS, YC1bS, YC2bS, YC0bO, YC1bO, YC2bO, UbC, UbS, UbO, YC0f1, YC1f1, YC2f1, g01₁, g11₁, g12₁, g22₁, Ab00, Ab01, Ab02, At02, Ab10, Ab11, At11, Ab20, Ab21, Ab22, At22, Ab12, At12z2, At12z3, FaC, FbC, FaS, FbS, FaO, FbO, pExp, ac, aS, aO, WC1, WS1, WO1, d1, mu1, d2, mu2, K2, Z1o, muo, HFl, L4YO, ofoot1, YaL, Y1L, Y2L, P1a, P2a, P1b, P2b, Ghat, cp1, bcS1, bcM, bcO1, e28, Asm1.Gh11, G10, Asm1.delta13, Asm0.aminR, rExp, dl13, s01, s11, s12, s22, s13, supRho, mu01, mu12, kap10, kap11, kap12])

/-- `L4YC` with `ln 2` replaced by its lower bound `0.6931471803` (an upper bound of `L4YC`). -/
theorem L4YC_le : L4YC ≤ WC1 ^ 2 * (9 / (4 * d1) + mu1 / 2) + 25 * (13 / 25) ^ 2 / (2 * mu1)
    + 13 / 25 * (15 / 8) * WC1 / 0.6931471803 := by
  have hL := Real.log_two_gt_d9
  have hL0 := log2_pos'
  have hW : 0 < WC1 := by nums_tac
  have e : L4YC = WC1 ^ 2 * (9 / (4 * d1) + mu1 / 2) + 25 * (13 / 25) ^ 2 / (2 * mu1)
      + 13 / 25 * (15 / 8) * WC1 / Real.log 2 := by
    unfold L4YC K1 cf etap; field_simp; ring
  rw [e]
  have : 13 / 25 * (15 / 8) * WC1 / Real.log 2 ≤ 13 / 25 * (15 / 8) * WC1 / 0.6931471803 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hL.le
  linarith

theorem L4YS_le : L4YS ≤ WS1 ^ 2 * (9 / (4 * d1) + mu1 / 2) + 25 * (61 / 100) ^ 2 / (2 * mu1)
    + 13 / 25 * (15 / 8) * WS1 ^ 2 / WC1 / 0.6931471803 := by
  have hL := Real.log_two_gt_d9
  have hL0 := log2_pos'
  have hW : 0 < WC1 := by nums_tac
  have hWS : 0 < WS1 := by nums_tac
  have e : L4YS = WS1 ^ 2 * (9 / (4 * d1) + mu1 / 2) + 25 * (61 / 100) ^ 2 / (2 * mu1)
      + 13 / 25 * (15 / 8) * WS1 ^ 2 / WC1 / Real.log 2 := by
    unfold L4YS K1 cf etap; field_simp; ring
  rw [e]
  have : 13 / 25 * (15 / 8) * WS1 ^ 2 / WC1 / Real.log 2 ≤ 13 / 25 * (15 / 8) * WS1 ^ 2 / WC1 / 0.6931471803 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hL.le
  linarith

/-! ### The numeric facts (exact) -/


theorem n_yC : YC2bC + L4YC ≤ YaL := by
  refine (add_le_add le_rfl L4YC_le).trans ?_
  nums_tac

theorem n_yS : YC2bS + L4YS ≤ Y1L := by
  refine (add_le_add le_rfl L4YS_le).trans ?_
  nums_tac

theorem n_yO : YC2bO + L4YO ≤ Y2L := by
  nums_tac

theorem n_mixA : YC2bS + (WS1 ^ 2 * (9 / (4 * d1) + mu1 / 2) + 25 * (61 / 100) ^ 2 / (2 * mu1)) ≤ 1.0450335166041e2 := by
  nums_tac

theorem n_mixB : YC2bS + (WS1 ^ 2 * K2 + 25 * (61 / 100) ^ 2 / (2 * mu2)) ≤ 7.6454044284114e2 := by
  nums_tac

/-- All numeric facts of `pw1_of_specs`. -/
theorem nums1 : Nums YC0bC YC1bC YC2bC UbC YC0bS YC1bS YC2bS UbS YC0bO YC1bO YC2bO UbO L4YC L4YS L4YO ofoot1 where
  yC := n_yC
  yS := n_yS
  yO := n_yO
  yM := by nums_tac
  nn := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nums_tac
  r0 := by
    nums_tac
  q0 := by
    nums_tac
  r1 := by
    nums_tac
  r2 := by
    nums_tac
  r3 := by
    nums_tac
  r4 := by
    nums_tac
  r5 := by
    nums_tac
  r6 := by
    nums_tac
  r7 := by
    nums_tac
  c1 := by
    nums_tac
  c4 := by
    nums_tac
  c7 := by
    nums_tac
  d0 := by nums_tac
  dC := by nums_tac
  dS := by nums_tac
  dM := by nums_tac
  dO := by nums_tac
  k0 := by nums_tac
  k1 := by nums_tac
  k2 := by nums_tac

/-- **PW1 at level 1** (`Asm1Stmt.PW1`), for every `SAHypT` instance, from `NumD1`. -/
theorem pw1_holds (hN : NumD1.NumD1) (h : SAHypT S D B τ' N2) : Asm1.PW1 B τ' N2 (Asm1.src1 B) :=
  pw1_of_specs sumSpec_holds baseSpec_C baseSpec_S baseSpec_O l4Spec_holds
    (fun S D B τ' N2 h hlt τ hτ => L4_int S D B τ' N2 h hlt τ hτ)
    (fun s hs => L4_core hs.2) (fun s hs => L4_seg hs.1.le hs.2.le)
    (fun s hs => ⟨L4_mix_Y hN hs.1 hs.2 n_mixA n_mixB, L4_mix_U hs.1 hs.2⟩) (fun s hs => L4_out hs.1.le)
    cutRampSpec_holds cutOutSpec_holds nums1 hN h

/-- **`SA_level_atT SAlit 1`** (D1 at level 1, true reading), from `NumD1` alone. -/
theorem SA_level_atT_1 (hN : NumD1.NumD1) : SA_level_atT SAlit 1 :=
  Asm1.SA_level_atT_1_of_PW1 hN fun _ _ _ _ _ h => pw1_holds hN h

set_option pp.parens true in
#check @SA_level_atT_1

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.nums1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nums1
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.pw1_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pw1_holds
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.SA_level_atT_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SA_level_atT_1

end CWFlow.Hairclip.Step3.SA.D1.PW1
