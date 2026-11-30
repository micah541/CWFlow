import CWFlow.Hairclip.E02S.Statement
import CWFlow.Hairclip.E02S.B1c16

/-!
# WP-20-S2: proofs available now (part A): the right sides add up, the blocks from their pieces, `E02Arith` for the
hair clip

* `E0_rhs_sum`, `E2_rhs_sum` (review §6 item 2, "check by `ring`"): `lin + comm + nl + mod` = the block right side.
* `E0_block_of_pieces`, `E2_block_of_pieces`: the block statements follow from the split identity and the four
  sub-statements (so the blocks are proved once `E0_nl`, `E0_comm`, … are; `E0_mod`, `E2_mod` stay interfaces).
* `e02Arith_hair : E02Arith eiC e02C` (`norm_num`).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.E02S

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS

theorem R0add_split (C : E02C) (CE : EIC) (al : ℝ) (N : EINorms) (P : EISup) :
    R0add C CE al N P = R0nlAdd C al N P + R0modAdd C CE al N P := by
  unfold R0add R0nlAdd R0modAdd; ring

theorem E2add_split (C : E02C) (CE : EIC) (al : ℝ) (N : EINorms) (P : EISup) (R : E02Sup) :
    E2add C CE al N P R = (E2RM C CE al N P + E2NS C CE N P R) * Dq C N := by
  unfold E2add E2RM E2NS; ring

/-- **E0: `lin + comm + nl + mod` = the block right side** (`ring`). -/
theorem E0_rhs_sum (C : E02C) (CE : EIC) (al : ℝ) (N : EINorms) (P : EISup) (R : E02Sup) :
    rhsE0lin C N + stripE0 C CE N + rhsE0nl C CE al N P R + rhsE0mod C CE al N P
      = -neg0 C N + R0p C CE al N P R + forcE0 C CE al N := by
  rw [R0p, R0add_split]; unfold rhsE0lin rhsE0nl rhsE0mod neg0 modE0; ring

/-- **E2: `lin + comm + nl + mod` = the block right side** (`ring`). -/
theorem E2_rhs_sum (C : E02C) (CE : EIC) (al : ℝ) (N : EINorms) (P : EISup) (R : E02Sup) :
    rhsE2lin C N + rhsE2comm C N P + rhsE2nl C CE N P R + rhsE2mod C CE al N P
      = -neg2 N + R2p C CE al N P R + forcE2 C CE al N := by
  rw [R2p, E2add_split]; unfold rhsE2lin rhsE2comm rhsE2nl rhsE2mod; ring

/-- **E0 block from its pieces.** -/
theorem E0_block_of_pieces (hs : E0_split_statement) (hl : E0_lin_statement) (hc : E0_comm_statement)
    (hn : E0_nl_statement) (hm : E0_mod_statement) : E0_block_statement := by
  intro S D B CE C α a b β w P R hC hW hN h0 h8 hJ
  have hag : 0 < C.AG_MIN := hC.arith.2.2.2.2.2.2.1
  rw [hs S D B C α a b β w hC.tipLo hC.tipHi hC.reg hC.tip hN.t hag h0]
  have e1 := hl S D B CE C α a b β w P R hC
  have e2 := hc S D B CE C α a b β w P R hC hW hN.t
  have e3 := hn S D B CE C α a b β w P R hC hN.t h0 h8 hJ
  have e4 := hm S D B CE C α a b β w P R hC hN.t hN.n h0
  rw [← E0_rhs_sum]; linarith

/-- **E2 block from its pieces.** -/
theorem E2_block_of_pieces (hs : E2_split_statement) (hl : E2_lin_statement) (hc : E2_comm_statement)
    (hn : E2_nl_statement) (hm : E2_mod_statement) : E2_block_statement := by
  intro S D B CE C α a b β w P R hC hN h0 h2 hJ
  have hag : 0 < C.AG_MIN := hC.arith.2.2.2.2.2.2.1
  rw [hs S D B C α a b β w hC.tipLo hC.tipHi hC.reg hC.tip hN.t hag h0]
  have e1 := hl S D B CE C α a b β w P R hC hN.g
  have e2 := hc S D B CE C α a b β w P R hC hN.t
  have e3 := hn S D B CE C α a b β w P R hC hN.e2 hN.t h0 h2 hJ
  have e4 := hm S D B CE C α a b β w P R hC hN.t hN.n h0
  rw [← E2_rhs_sum]; linarith

/-- **The closed arithmetic holds for the verifier's constants.** -/
theorem e02Arith_hair : E02Arith eiC e02C := by
  unfold E02Arith E02Signs
  norm_num [e02C, eiC]

/-- info: 'CWFlow.Hairclip.E02S.E0_rhs_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms E0_rhs_sum
/-- info: 'CWFlow.Hairclip.E02S.E2_rhs_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms E2_rhs_sum
/-- info: 'CWFlow.Hairclip.E02S.E0_block_of_pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms E0_block_of_pieces
/-- info: 'CWFlow.Hairclip.E02S.E2_block_of_pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms E2_block_of_pieces
/-- info: 'CWFlow.Hairclip.E02S.e02Arith_hair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms e02Arith_hair

end CWFlow.Hairclip.E02S
