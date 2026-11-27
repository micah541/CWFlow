import CWFlow.Hairclip.P3.P3Statement
import CWFlow.Hairclip.P3.Fields
import CWFlow.Hairclip.P3.Evolution
import CWFlow.Hairclip.P3.Energy
import CWFlow.Hairclip.P3.EIInt
import CWFlow.Hairclip.P3.Sob
import CWFlow.Hairclip.P3.Gronwall
import CWFlow.Hairclip.P3.StepsPt
import CWFlow.Hairclip.P3.StepsAlg
import CWFlow.Hairclip.P3.Close
import CWFlow.Hairclip.P3.Steps
import CWFlow.Hairclip.P3.Glue
import CWFlow.Hairclip.P3.InductionA
import CWFlow.Hairclip.P3.InductionB
import CWFlow.Hairclip.P3.Step7
import CWFlow.Hairclip.P3.Step7Poly
import CWFlow.Hairclip.P3.Step7Conv
import CWFlow.Hairclip.P3.Main
import CWFlow.Hairclip.P3.All
import CWFlow.Hairclip.P3.LimitSmooth
import CWFlow.Hairclip.P3.Bridge
import CWFlow.Hairclip.P3.UniformShift

/-!
# WP-27 + WP-27b: (P3′) interior regularity, every P3 module

`All.lean` (WP-27) imports `Main` only; this file (WP-27b, new; `All.lean` is not edited) imports all 21 P3 modules:
the 19 of WP-27 and `LimitSmooth` (review RC4 F-1), `Bridge` (F-2), `UniformShift` (F-7).
-/

namespace CWFlow.Hairclip.P3

/-- info: 'CWFlow.Hairclip.P3.P3_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms P3_holds
/-- info: 'CWFlow.Hairclip.P3.P3_uniform_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms P3_uniform_holds
/-- info: 'CWFlow.Hairclip.P3.P3_corA_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms P3_corA_holds
/-- info: 'CWFlow.Hairclip.P3.P3_limit_smooth_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms P3_limit_smooth_holds
/-- info: 'CWFlow.Hairclip.P3.P3_limit_exists_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms P3_limit_exists_holds
/-- info: 'CWFlow.Hairclip.P3.P3Hyp_of_graphCDF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms P3Hyp_of_graphCDF
/-- info: 'CWFlow.Hairclip.P3.P3Hyp_of_graphCDF_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms P3Hyp_of_graphCDF_closed
/-- info: 'CWFlow.Hairclip.P3.P3_of_graphCDF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms P3_of_graphCDF
/-- info: 'CWFlow.Hairclip.P3.P3_uniform_shift_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms P3_uniform_shift_holds

/-- The proved statements are exactly the statement `def`s. -/
example : P3_statement := P3_holds
example : P3_uniform_statement := P3_uniform_holds
example : P3_corA_statement := P3_corA_holds
example : P3_limit_smooth_statement := P3_limit_smooth_holds
example : P3_limit_exists_statement := P3_limit_exists_holds
example : P3_uniform_shift_statement := P3_uniform_shift_holds

end CWFlow.Hairclip.P3
