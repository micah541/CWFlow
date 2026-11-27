import CWFlow.Hairclip.EI.L0T4
import CWFlow.Hairclip.EI.L0T5Split
import CWFlow.Hairclip.EI.L0T5IR
import CWFlow.Hairclip.EI.L0T5Z1
import CWFlow.Hairclip.EI.L0T6

/-!
# WP-21a: level 0 of the `E_I` lemma, rest (`ei:132–135`): index and axiom checks

`PLAN_CORE_v2.md` WP-21a: `T₄` (`R_Q`, IR), `T₅` on `Z₁` and IR, the (I10) zone split for `T₅`, `T₆`.
The statements are in `L0Statement.lean`; the right sides are the summands of `EIS.I0`.
-/

namespace CWFlow.Hairclip.EI

/-- info: 'CWFlow.Hairclip.EI.t4_level0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t4_level0
/-- info: 'CWFlow.Hairclip.EI.t5_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t5_split
/-- info: 'CWFlow.Hairclip.EI.t5IR_level0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t5IR_level0
/-- info: 'CWFlow.Hairclip.EI.t5Z1_level0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t5Z1_level0
/-- info: 'CWFlow.Hairclip.EI.t6_level0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t6_level0

theorem wp21a_level0 : T4_level0_statement ∧ T5IR_level0_statement ∧ T5Z1_level0_statement ∧
    T5_split_statement ∧ T6_level0_statement :=
  ⟨t4_level0, t5IR_level0, t5Z1_level0, t5_split, t6_level0⟩

/-- info: 'CWFlow.Hairclip.EI.wp21a_level0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wp21a_level0

end CWFlow.Hairclip.EI
