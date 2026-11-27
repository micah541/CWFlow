import CWFlow.Hairclip.SAProof.Int
import CWFlow.Hairclip.SAProof.LemmaD
import CWFlow.Hairclip.SAProof.CoreSobolev
import CWFlow.Hairclip.SAProof.LeafCore
import CWFlow.Hairclip.SAProof.LeafBox
import CWFlow.Hairclip.SAProof.Leaf
import CWFlow.Hairclip.SAProof.ThmAB
import CWFlow.Hairclip.SAProof.Phi
import CWFlow.Hairclip.SAProof.LemmaL

/-!
# WP-23a: index (proved parts of Lemma S(A))

Record `writeup/lean_wp/WP23a/WP23a_REPORT.md`. Proved against the RC1-reviewed statements of `SA/Statement.lean`:
`SA_int_holds`, `SA_lemmaD_holds`, `SA_coreSobolev_holds`, `SA_leaf_holds`; the interface theorem
`SA_theorem_ab_of_level` (Theorem (a), (b) **from** `SA_level_statement`, with two extra hypotheses, finding F-1);
generic Lemma A:lem:Phi (`phi_le`) and Lemma A:lem:L (ii) (`lemmaL_interp`). **Not proved: `SA_level_statement`
((D1) itself).**
-/

open CWFlow.Hairclip.Step3.SA in
/-- info: 'CWFlow.Hairclip.Step3.SA.SA_leaf_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SA_leaf_holds
