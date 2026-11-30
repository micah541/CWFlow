import CWFlow.Hairclip.ModM.NlPairRed
import CWFlow.Hairclip.ModM.NlPairQRB
import CWFlow.Hairclip.ModM.NlPairNum0
import CWFlow.Hairclip.ModM.NlPairIBP1
import CWFlow.Hairclip.ModM.NlPairSmooth
import CWFlow.Hairclip.ModM.NlPairPsiReg
import CWFlow.Hairclip.ModM.NlPairFinal
import CWFlow.Hairclip.ModM.NlPairJet
import CWFlow.Hairclip.ModM.NlPairLin2

/-!
# Unit M6 (UNITM_M6): aggregator, axiom guards, and the new definitions/statements printed for review

Imports `NlPairRed` (M6a), `NlPairF3` (R-2), `NlPairQRA`, `NlPairQRB` (M6c algebra and `QRHyp → QRAt`),
`NlPairNum0` (R-3), `NlPairIBP1` (M6b Lagrange identity), `NlPairParam`, `NlPairSmooth` (QRHyp clauses
`f0, f1, s0, s0j`), `NlPairPsiReg` (`Ψ_i ∈ C³`). Records: `writeup/lean_wp/UNITM_M6/`.
-/

namespace CWFlow.Hairclip.ModM

/-- info: 'CWFlow.Hairclip.ModM.nlPair_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nlPair_reduction

/-- info: 'CWFlow.Hairclip.ModM.comp_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms comp_bound

/-- info: 'CWFlow.Hairclip.ModM.core_normsX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms core_normsX

/-- info: 'CWFlow.Hairclip.ModM.ku_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ku_bound

/-- info: 'CWFlow.Hairclip.ModM.al_pos_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms al_pos_of

/-- info: 'CWFlow.Hairclip.ModM.cubic_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cubic_cancel

/-- info: 'CWFlow.Hairclip.ModM.QR_quad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms QR_quad

/-- info: 'CWFlow.Hairclip.ModM.qrAt_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms qrAt_of

/-- info: 'CWFlow.Hairclip.ModM.qrAlg_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms qrAlg_of

/-- info: 'CWFlow.Hairclip.ModM.qrHyp_al' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms qrHyp_al

/-- info: 'CWFlow.Hairclip.ModM.numNl_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms numNl_of

/-- info: 'CWFlow.Hairclip.ModM.lin_ibp_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lin_ibp_pt

/-- info: 'CWFlow.Hairclip.ModM.iterDeriv_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms iterDeriv_param

/-- info: 'CWFlow.Hairclip.ModM.contDiffAt_deriv_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contDiffAt_deriv_param

/-- info: 'CWFlow.Hairclip.ModM.contDiffAt_Fgr01' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contDiffAt_Fgr01

/-- info: 'CWFlow.Hairclip.ModM.qrHyp_s0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms qrHyp_s0

/-- info: 'CWFlow.Hairclip.ModM.qrHyp_s0j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms qrHyp_s0j

/-- info: 'CWFlow.Hairclip.ModM.qrHyp_f0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms qrHyp_f0

/-- info: 'CWFlow.Hairclip.ModM.qrHyp_f1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms qrHyp_f1

/-- info: 'CWFlow.Hairclip.ModM.contDiffOn_PsiI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contDiffOn_PsiI

/-- info: 'CWFlow.Hairclip.ModM.qrAlg_hair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms qrAlg_hair

/-- info: 'CWFlow.Hairclip.ModM.qrHyp_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms qrHyp_of

/-- info: 'CWFlow.Hairclip.ModM.cd_PhiA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cd_PhiA

/-- info: 'CWFlow.Hairclip.ModM.N_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms N_jet

/-- info: 'CWFlow.Hairclip.ModM.nlPair_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nlPair_of

/-- info: 'CWFlow.Hairclip.ModM.nlPair_of_modC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nlPair_of_modC

/-- info: 'CWFlow.Hairclip.ModM.lam_gram2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lam_gram2

/-! ### For review -/

#print nlPair_reduction_statement
#print F3Reg
#print EJq
#print AF
#print BF
#print R1c
#print R2c
#print qc0
#print qc1
#print qc2
#print ABDiff
#print QRHyp
#print NumNl0
#print NlIntPsi
#print NumNlInt
#print Blin
#print DerivUpTo
#print Box2
#check @lin_ibp_pt
#check @qrHyp_s0j
#check @contDiffOn_PsiI
#print PhiY
#print Phi3
#print PhiA
#print PhiB
#print G1
#print G2
#check @qrAlg_hair
#check @N_jet
#check @nlPair_of
#check @nlPair_of_modC
#check @lam_gram2
#check @nlPair_reduction
#check @ku_bound
#check @al_pos_of
#check @cubic_cancel
#check @QR_quad
#check @qrAt_of
#check @qrAlg_of
#check @qrHyp_al
#check @numNl_of

end CWFlow.Hairclip.ModM
