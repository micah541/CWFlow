import CWFlow.Hairclip.ModM.NlPairPt
import CWFlow.Hairclip.ModM.NlPairLin

/-!
# Unit M stage 2 (M-S2 / M6a start): aggregator, axiom guards, and the definitions/statements printed for review

Imports `NlPairDefs`, `NlPairStmt`, `NlPairTaylor`, `NlPairPt`, `NlPairLin`. The `#print`s at the end put the
definitions and statements of stage 2 into the compile log (`UNITM_S2/logs/`), for the statement review.
-/

namespace CWFlow.Hairclip.ModM

/-- info: 'CWFlow.Hairclip.ModM.taylor_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms taylor_ball

/-- info: 'CWFlow.Hairclip.ModM.taylor2_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms taylor2_gen

/-- info: 'CWFlow.Hairclip.ModM.taylor3_van' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms taylor3_van

/-- info: 'CWFlow.Hairclip.ModM.taylor2_van' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms taylor2_van

/-- info: 'CWFlow.Hairclip.ModM.taylor1_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms taylor1_val

/-- info: 'CWFlow.Hairclip.ModM.remBox_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms remBox_nonneg

/-- info: 'CWFlow.Hairclip.ModM.qr_taylor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms qr_taylor

/-- info: 'CWFlow.Hairclip.ModM.qr_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms qr_abs_le

/-- info: 'CWFlow.Hairclip.ModM.cont_rho'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cont_rho'

/-- info: 'CWFlow.Hairclip.ModM.sq_integral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sq_integral_le

/-- info: 'CWFlow.Hairclip.ModM.lam_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lam_gram

/-- info: 'CWFlow.Hairclip.ModM.lam_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lam_one

/-- info: 'CWFlow.Hairclip.ModM.pd2_eq_pd2'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pd2_eq_pd2'

/-- info: 'CWFlow.Hairclip.ModM.pd2'_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pd2'_zero

#print FgrV
#print dF
#print shift3
#print aV
#print FX
#print dFX
#print Rr
#print D4f
#print D3f
#print YD4
#print Th
#print Pq
#print Pex
#print QR
#print Q0
#print Q1
#print Q2
#print pd2
#print gam00
#print gam01
#print gam11
#print gam02
#print gam12
#print gam22
#print tq3
#print tq2
#print tq1
#print dCf
#print Lam
#print PsiH
#print PsiI
#print L1le
#print LinL2
#print GamPt
#print RemBox
#print GamL1
#print RemL1
#print NumNl
#print PsiPair
#print NlIBP
#print QRAt
#print QRAlg
#print nlPair_reduction_statement
#print NlPair
#print NlPairV

end CWFlow.Hairclip.ModM
