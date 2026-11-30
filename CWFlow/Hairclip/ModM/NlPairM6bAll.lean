import CWFlow.Hairclip.ModM.NlPairGam

/-!
# Unit M6b aggregator: axiom guards and the new statements (for review)

Records: `writeup/lean_wp/UNITM_M6b/`. Not imported by `ModM/All.lean` (ModM is untracked; no lake build).
-/

namespace CWFlow.Hairclip.ModM

/-- info: 'CWFlow.Hairclip.ModM.BDf.bd_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BDf.bd_comp
/-- info: 'CWFlow.Hairclip.ModM.BDf.bd_of_reg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BDf.bd_of_reg
/-- info: 'CWFlow.Hairclip.ModM.bd_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bd_g
/-- info: 'CWFlow.Hairclip.ModM.flux_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flux_hasDerivAt
/-- info: 'CWFlow.Hairclip.ModM.Fgr_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Fgr_reflect
/-- info: 'CWFlow.Hairclip.ModM.Rfl_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rfl_zero
/-- info: 'CWFlow.Hairclip.ModM.Rfl_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rfl_end
/-- info: 'CWFlow.Hairclip.ModM.cont_QRJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cont_QRJ
/-- info: 'CWFlow.Hairclip.ModM.psiPair_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms psiPair_eq
/-- info: 'CWFlow.Hairclip.ModM.lam_GA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lam_GA
/-- info: 'CWFlow.Hairclip.ModM.nlIBP_hair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nlIBP_hair
/-- info: 'CWFlow.Hairclip.ModM.numNlInt_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms numNlInt_of
/-- info: 'CWFlow.Hairclip.ModM.nlIntGam_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nlIntGam_of
/-- info: 'CWFlow.Hairclip.ModM.nlPair_of_modC2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nlPair_of_modC2
/-- info: 'CWFlow.Hairclip.ModM.nlPair_of_modC3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nlPair_of_modC3
/-- info: 'CWFlow.Hairclip.ModM.ModHyp2.toModHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ModHyp2.toModHyp

-- the new statements, for review
#print S5Reg
#print NlIntGam
#print ModHyp2
#print BDf.BD
#print Rfl
#check @nlIBP_hair
#check @numNlInt_of
#check @nlIntGam_of
#check @nlPair_of_modC2
#check @nlPair_of_modC3
#check @ModHyp2.toModHyp
#check @flux_hasDerivAt
#check @bd_g
#check @Fgr_reflect

end CWFlow.Hairclip.ModM
