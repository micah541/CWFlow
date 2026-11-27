import CWFlow.Hairclip.P3.Main

/-!
# WP-27: (P3′) interior regularity, all files

`P3Statement` (statements, `#print`), `Fields`, `Evolution` (Step 1), `Energy`, `EIInt` (Step 3), `Sob` (Step 2),
`Gronwall`, `StepsPt`, `StepsAlg`, `Close`, `Steps` (Steps 4–6 on a rectangle), `Glue`, `InductionA`, `InductionB`
(Step 6's induction, uniform over the class), `Step7`, `Step7Poly`, `Step7Conv` (Step 7), `Main`.
-/

namespace CWFlow.Hairclip.P3

/-- info: 'CWFlow.Hairclip.P3.P3_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms P3_holds
/-- info: 'CWFlow.Hairclip.P3.P3_uniform_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms P3_uniform_holds
/-- info: 'CWFlow.Hairclip.P3.P3_corA_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms P3_corA_holds
/-- info: 'CWFlow.Hairclip.P3.pdt_Phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pdt_Phi
/-- info: 'CWFlow.Hairclip.P3.good_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms good_all

/-- The proved statements are exactly the statement-file `def`s. -/
example : P3_statement := P3_holds
example : P3_uniform_statement := P3_uniform_holds
example : P3_corA_statement := P3_corA_holds

end CWFlow.Hairclip.P3
