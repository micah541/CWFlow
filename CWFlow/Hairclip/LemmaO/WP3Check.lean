import CWFlow.Hairclip.LemmaO.E3

/-!
# WP-3 axiom checks

Every theorem of `E3L2`, `E3Slice`, `E3Ibp`, `E3` depends only on `[propext, Classical.choice, Quot.sound]`;
`E3_holds` proves `E3_statement` of `OStatement.lean` (unchanged).
-/

namespace CWFlow.Hairclip.LemmaO

/-- `E3_statement` as stated in `OStatement.lean` (WP-1) is proved. -/
example : E3_statement := E3_holds

/-- info: 'CWFlow.Hairclip.LemmaO.l2_le_of_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms l2_le_of_abs_le
/-- info: 'CWFlow.Hairclip.LemmaO.l2_le_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms l2_le_const
/-- info: 'CWFlow.Hairclip.LemmaO.l2_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms l2_add_le
/-- info: 'CWFlow.Hairclip.LemmaO.abs_integral_le_of_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abs_integral_le_of_abs_le
/-- info: 'CWFlow.Hairclip.LemmaO.integral_mul_sq_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms integral_mul_sq_ge
/-- info: 'CWFlow.Hairclip.LemmaO.l2_le_l2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms l2_le_l2
/-- info: 'CWFlow.Hairclip.LemmaO.C1On.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms C1On.sub
/-- info: 'CWFlow.Hairclip.LemmaO.C1On.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms C1On.mul
/-- info: 'CWFlow.Hairclip.LemmaO.e3_algebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms e3_algebra
/-- info: 'CWFlow.Hairclip.LemmaO.slice_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slice_bound
/-- info: 'CWFlow.Hairclip.LemmaO.hasDerivWithinAt_iteratedDerivWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasDerivWithinAt_iteratedDerivWithin
/-- info: 'CWFlow.Hairclip.LemmaO.c1On_iteratedDerivWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms c1On_iteratedDerivWithin
/-- info: 'CWFlow.Hairclip.LemmaO.integral_ibp2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms integral_ibp2
/-- info: 'CWFlow.Hairclip.LemmaO.c1On_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms c1On_cutoff
/-- info: 'CWFlow.Hairclip.LemmaO.c1On_cutoff1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms c1On_cutoff1
/-- info: 'CWFlow.Hairclip.LemmaO.contDiff_coefA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contDiff_coefA
/-- info: 'CWFlow.Hairclip.LemmaO.contDiff_coefB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contDiff_coefB
/-- info: 'CWFlow.Hairclip.LemmaO.continuous_coefC1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms continuous_coefC1
/-- info: 'CWFlow.Hairclip.LemmaO.continuous_coefC2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms continuous_coefC2
/-- info: 'CWFlow.Hairclip.LemmaO.continuous_coefC3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms continuous_coefC3
/-- info: 'CWFlow.Hairclip.LemmaO.continuous_coefC4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms continuous_coefC4
/-- info: 'CWFlow.Hairclip.LemmaO.pdt_pdx_iterate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pdt_pdx_iterate
/-- info: 'CWFlow.Hairclip.LemmaO.E3_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms E3_holds

end CWFlow.Hairclip.LemmaO
