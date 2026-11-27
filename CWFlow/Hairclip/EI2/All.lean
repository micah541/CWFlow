import CWFlow.Hairclip.EI2.Statement
import CWFlow.Hairclip.EI2.T1
import CWFlow.Hairclip.EI2.EnergyV2
import CWFlow.Hairclip.EI2.Common
import CWFlow.Hairclip.EI2.HairT138
import CWFlow.Hairclip.EI2.IRT246
import CWFlow.Hairclip.EI2.ModL2
import CWFlow.Hairclip.EI2.ModL2b
import CWFlow.Hairclip.EI2.Coef9
import CWFlow.Hairclip.EI2.NlowD
import CWFlow.Hairclip.EI2.T5Prim
import CWFlow.Hairclip.EI2.T5Z1L2
import CWFlow.Hairclip.EI2.T5IRL2
import CWFlow.Hairclip.EI2.JoinL2
import CWFlow.Hairclip.EI2.Level2

/-!
# WP-21c: the `E_I` lemma at level 2 (all files)

`ei_level2 : EIS.EI_level2_statement`, `ei_lemma : EIS.EI_statement`, `ei_hair : EIS.EI_hair_statement`
(`Level2.lean`); the generic statements `T1_level2_statement`, `T8_level2_identity_statement`,
`energyV2_identity_statement` (`Statement.lean`) with proofs `t1_level2`, `t8_level2_identity`, `energyV2_identity`.
-/

namespace CWFlow.Hairclip.EI2

/-- info: 'CWFlow.Hairclip.EI2.ei_hair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ei_hair
/-- info: 'CWFlow.Hairclip.EI2.energyV2_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms energyV2_identity
/-- info: 'CWFlow.Hairclip.EI2.t1_level2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t1_level2

end CWFlow.Hairclip.EI2
