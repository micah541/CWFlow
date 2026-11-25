import CWFlow.Hairclip.BSMembers

/-!
# WP-9: axiom check of the sanity lemmas of Definitions II

`writeup/lean_plan/PLAN.md`, acceptance test AT. The definitions of WP-9 carry no proof obligations; the lemmas below
are the ones that connect them to WP-8 (`GSat`, `Gat`) and to each other.
-/

namespace CWFlow.Hairclip.Step3

/-- info: 'CWFlow.Hairclip.Step3.HandOff.gsAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HandOff.gsAt

/-- info: 'CWFlow.Hairclip.Step3.HandOffWith.oMembersAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HandOffWith.oMembersAt

/-- info: 'CWFlow.Hairclip.Step3.MemG.gat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MemG.gat

/-- info: 'CWFlow.Hairclip.Step3.BS.inBmod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BS.inBmod

/-- info: 'CWFlow.Hairclip.Step3.UFine.of_BS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UFine.of_BS

/-- info: 'CWFlow.Hairclip.Step3.etaA_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms etaA_of_mem

/-- info: 'CWFlow.Hairclip.Step3.timeRatio_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms timeRatio_cone

end CWFlow.Hairclip.Step3
