import CWFlow.Hairclip.ModM.E0Facts
import CWFlow.Hairclip.ModM.E02Hair
import CWFlow.Hairclip.ModM.ContSetM
import CWFlow.Hairclip.ModM.FFDerive

/-!
# Unit M stage 1: aggregator and axiom guards

Imports every `ModM` file (through `Bridges`, and the UNITM_S1b files `FromHyp`, `E02Hair`, `ContSetM`, `FFields`, `FFDerive`) and checks that the main theorems depend only on the standard axioms.
`modArith_hair` and `chain` have their guards in `Arith.lean`, `Chain.lean`.
-/

namespace CWFlow.Hairclip.ModM

/-- info: 'CWFlow.Hairclip.ModM.mem_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_mul

/-- info: 'CWFlow.Hairclip.ModM.mem_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_inv

/-- info: 'CWFlow.Hairclip.ModM.copos_of_ldl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms copos_of_ldl

/-- info: 'CWFlow.Hairclip.ModM.quad2_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms quad2_le

/-- info: 'CWFlow.Hairclip.ModM.sqrt_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sqrt_add_le

/-- info: 'CWFlow.Hairclip.ModM.solve3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms solve3

/-- info: 'CWFlow.Hairclip.ModM.neumann3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms neumann3

/-- info: 'CWFlow.Hairclip.ModM.xsys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms xsys

/-- info: 'CWFlow.Hairclip.ModM.neumann_U' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms neumann_U

/-- info: 'CWFlow.Hairclip.ModM.neumann_R' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms neumann_R

/-- info: 'CWFlow.Hairclip.ModM.rest_U_0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rest_U_0

/-- info: 'CWFlow.Hairclip.ModM.rest_U_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rest_U_1

/-- info: 'CWFlow.Hairclip.ModM.rest_U_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rest_U_2

/-- info: 'CWFlow.Hairclip.ModM.rest_R_0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rest_R_0

/-- info: 'CWFlow.Hairclip.ModM.rest_R_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rest_R_1

/-- info: 'CWFlow.Hairclip.ModM.rest_R_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rest_R_2

/-- info: 'CWFlow.Hairclip.ModM.fb_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fb_expand

/-- info: 'CWFlow.Hairclip.ModM.JT2_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms JT2_le

/-- info: 'CWFlow.Hairclip.ModM.la_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms la_vec

/-- info: 'CWFlow.Hairclip.ModM.lin_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lin_vec

/-- info: 'CWFlow.Hairclip.ModM.beta_U' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms beta_U

/-- info: 'CWFlow.Hairclip.ModM.betaFine_U' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms betaFine_U

/-- info: 'CWFlow.Hairclip.ModM.ab_U' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ab_U

/-- info: 'CWFlow.Hairclip.ModM.abFine_U' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abFine_U

/-- info: 'CWFlow.Hairclip.ModM.beta_R' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms beta_R

/-- info: 'CWFlow.Hairclip.ModM.betaFine_R' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms betaFine_R

/-- info: 'CWFlow.Hairclip.ModM.ab_R' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ab_R

/-- info: 'CWFlow.Hairclip.ModM.abFine_R' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abFine_R

/-- info: 'CWFlow.Hairclip.ModM.modBounds_of_pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modBounds_of_pieces

/-- info: 'CWFlow.Hairclip.ModM.modBoundsR2_of_pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modBoundsR2_of_pieces

/-- info: 'CWFlow.Hairclip.ModM.modFine_of_pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modFine_of_pieces

/-- info: 'CWFlow.Hairclip.ModM.qbl_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms qbl_le

/-- info: 'CWFlow.Hairclip.ModM.gramMem_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gramMem_of

/-- info: 'CWFlow.Hairclip.ModM.lin_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lin_of

/-- info: 'CWFlow.Hairclip.ModM.eA_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eA_of

/-- info: 'CWFlow.Hairclip.ModM.eB_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eB_of

/-- info: 'CWFlow.Hairclip.ModM.eH_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eH_of

/-- info: 'CWFlow.Hairclip.ModM.stripU_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stripU_of

/-- info: 'CWFlow.Hairclip.ModM.stripR_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stripR_of

/-- info: 'CWFlow.Hairclip.ModM.ipRho_cs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ipRho_cs

/-- info: 'CWFlow.Hairclip.ModM.cells_literals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cells_literals

/-- info: 'CWFlow.Hairclip.ModM.beta_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms beta_cells

/-- info: 'CWFlow.Hairclip.ModM.Nneed_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Nneed_mono

/-- info: 'CWFlow.Hairclip.ModM.Nneed_E' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Nneed_E

/-- info: 'CWFlow.Hairclip.ModM.Nneed_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Nneed_step

/-- info: 'CWFlow.Hairclip.ModM.H33_thm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms H33_thm

/-- info: 'CWFlow.Hairclip.ModM.OFFD_thm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms OFFD_thm

/-- info: 'CWFlow.Hairclip.ModM.ipRho_pMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ipRho_pMod

/-- info: 'CWFlow.Hairclip.ModM.sys_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sys_of

/-- info: 'CWFlow.Hairclip.ModM.lin3_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lin3_of

/-- info: 'CWFlow.Hairclip.ModM.forc_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms forc_of

/-- info: 'CWFlow.Hairclip.ModM.pieces_of_hyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pieces_of_hyp

/-- info: 'CWFlow.Hairclip.ModM.modBounds_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modBounds_holds

/-- info: 'CWFlow.Hairclip.ModM.modBoundsR2_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modBoundsR2_holds

/-- info: 'CWFlow.Hairclip.ModM.modFine_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modFine_holds

/-- info: 'CWFlow.Hairclip.ModM.contSetM_modBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contSetM_modBound

/-- info: 'CWFlow.Hairclip.ModM.row_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms row_core

/-- info: 'CWFlow.Hairclip.ModM.EA_of_FF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EA_of_FF

/-- info: 'CWFlow.Hairclip.ModM.EB_of_FF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EB_of_FF

/-- info: 'CWFlow.Hairclip.ModM.SU_of_FF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SU_of_FF

/-- info: 'CWFlow.Hairclip.ModM.Ge_fields_of_FF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ge_fields_of_FF

/-- info: 'CWFlow.Hairclip.ModM.Gf_fields_of_FF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Gf_fields_of_FF

end CWFlow.Hairclip.ModM
