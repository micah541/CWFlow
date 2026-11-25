import CWFlow.Hairclip.LemmaO.OStatement
import CWFlow.Hairclip.LemmaO.Coef
import CWFlow.Hairclip.LemmaO.OneD
import CWFlow.Hairclip.LemmaO.CutoffL2

/-!
# WP-1: aggregate and axiom checks

Imports every WP-1 file; each headline theorem depends only on `[propext, Classical.choice, Quot.sound]`
(checked by `#guard_msgs`). Statements of Theorem O and Props. 2–3 are in `OStatement.lean` (no proofs).
-/

/-- info: 'CWFlow.Hairclip.LemmaO.coef_lemma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.coef_lemma
/-- info: 'CWFlow.Hairclip.LemmaO.hasDerivWithinAt_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.hasDerivWithinAt_G
/-- info: 'CWFlow.Hairclip.LemmaO.hasDerivWithinAt_Gx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.hasDerivWithinAt_Gx
/-- info: 'CWFlow.Hairclip.LemmaO.hasDerivAt_coefA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.hasDerivAt_coefA
/-- info: 'CWFlow.Hairclip.LemmaO.hasDerivAt_coefB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.hasDerivAt_coefB
/-- info: 'CWFlow.Hairclip.LemmaO.hasDerivAt_coefA1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.hasDerivAt_coefA1
/-- info: 'CWFlow.Hairclip.LemmaO.hasDerivAt_coefB1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.hasDerivAt_coefB1
/-- info: 'CWFlow.Hairclip.LemmaO.hasDerivAt_coefC2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.hasDerivAt_coefC2
/-- info: 'CWFlow.Hairclip.LemmaO.contDiff_sstep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.contDiff_sstep
/-- info: 'CWFlow.Hairclip.LemmaO.hasDerivAt_sstep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.hasDerivAt_sstep
/-- info: 'CWFlow.Hairclip.LemmaO.hasDerivAt_sstep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.hasDerivAt_sstep1
/-- info: 'CWFlow.Hairclip.LemmaO.sstep1_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.sstep1_le
/-- info: 'CWFlow.Hairclip.LemmaO.abs_sstep2_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.abs_sstep2_le
/-- info: 'CWFlow.Hairclip.LemmaO.integral_sstep1_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.integral_sstep1_sq
/-- info: 'CWFlow.Hairclip.LemmaO.sstep_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.sstep_nonneg
/-- info: 'CWFlow.Hairclip.LemmaO.sstep_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.sstep_le_one
/-- info: 'CWFlow.Hairclip.LemmaO.contDiff_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.contDiff_cutoff
/-- info: 'CWFlow.Hairclip.LemmaO.hasDerivAt_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.hasDerivAt_cutoff
/-- info: 'CWFlow.Hairclip.LemmaO.hasDerivAt_cutoff1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.hasDerivAt_cutoff1
/-- info: 'CWFlow.Hairclip.LemmaO.abs_cutoff1_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.abs_cutoff1_le
/-- info: 'CWFlow.Hairclip.LemmaO.abs_cutoff2_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.abs_cutoff2_le
/-- info: 'CWFlow.Hairclip.LemmaO.cutoff1_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.cutoff1_ne_zero
/-- info: 'CWFlow.Hairclip.LemmaO.cutoff_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.cutoff_eq_one
/-- info: 'CWFlow.Hairclip.LemmaO.cutoff_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.cutoff_eq_zero
/-- info: 'CWFlow.Hairclip.LemmaO.zetaE_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.zetaE_eq_zero
/-- info: 'CWFlow.Hairclip.LemmaO.zetaQ_eq_one_of_zetaP_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.zetaQ_eq_one_of_zetaP_ne
/-- info: 'CWFlow.Hairclip.LemmaO.zetaE_eq_one_of_zetaQ_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.zetaE_eq_one_of_zetaQ_ne
/-- info: 'CWFlow.Hairclip.LemmaO.integral_cutoff1_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.integral_cutoff1_sq
/-- info: 'CWFlow.Hairclip.LemmaO.integral_zetaP_deriv_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.integral_zetaP_deriv_sq
/-- info: 'CWFlow.Hairclip.LemmaO.integral_abs_mul_le_l2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.integral_abs_mul_le_l2
/-- info: 'CWFlow.Hairclip.LemmaO.sq_le_l2_mul_l2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.sq_le_l2_mul_l2
/-- info: 'CWFlow.Hairclip.LemmaO.integral_pow_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.integral_pow_four_le
/-- info: 'CWFlow.Hairclip.LemmaO.l2_mul_le_ibp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.l2_mul_le_ibp
/-- info: 'CWFlow.Hairclip.LemmaO.sq_le_avg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.sq_le_avg
/-- info: 'CWFlow.Hairclip.LemmaO.l2_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.l2_mul_le
/-- info: 'CWFlow.Hairclip.LemmaO.le_of_sq_le_quad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.le_of_sq_le_quad
