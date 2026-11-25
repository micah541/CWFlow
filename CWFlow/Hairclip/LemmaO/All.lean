import CWFlow.Hairclip.LemmaO.Defs
import CWFlow.Hairclip.LemmaO.OStatement
import CWFlow.Hairclip.LemmaO.Coef
import CWFlow.Hairclip.LemmaO.Smoothstep
import CWFlow.Hairclip.LemmaO.OneD
import CWFlow.Hairclip.LemmaO.CutoffL2
import CWFlow.Hairclip.LemmaO.CutoffEnergy
import CWFlow.Hairclip.LemmaO.Partials
import CWFlow.Hairclip.LemmaO.Annulus
import CWFlow.Hairclip.LemmaO.E1Core
import CWFlow.Hairclip.LemmaO.E1
import CWFlow.Hairclip.LemmaO.E3L2
import CWFlow.Hairclip.LemmaO.E3Slice
import CWFlow.Hairclip.LemmaO.E3Ibp
import CWFlow.Hairclip.LemmaO.E3
import CWFlow.Hairclip.LemmaO.NumbersCore
import CWFlow.Hairclip.LemmaO.NumbersCone
import CWFlow.Hairclip.LemmaO.NumbersFar
import CWFlow.Hairclip.LemmaO.NumbersHeadline
import CWFlow.Hairclip.LemmaO.WP1Check
import CWFlow.Hairclip.LemmaO.WP3Check
import CWFlow.Hairclip.LemmaO.OCoreStatement
import CWFlow.Hairclip.LemmaO.Interp
import CWFlow.Hairclip.LemmaO.OCore
import CWFlow.Hairclip.LemmaO.OCoreHolds
import CWFlow.Hairclip.LemmaO.Mean
import CWFlow.Hairclip.LemmaO.OFull

/-!
# Lemma O: everything (WP-4)

Imports every Lemma O file (WP-1, 2, 3, 4, 5) and checks the headline results:

* `lemmaO_core_holds : lemmaO_core_statement` — Theorem O, the part step 3 consumes (`|g_x| ≤ C₁√t`,
  `|g_xx| ≤ C₂√t`, `∫_{-1}^{1} g_xxx² ≤ C₃t`; constants independent of `t₁`);
* `lemmaO_holds : lemmaO_statement` — Theorem O as stated in WP-1 (adds `|g| ≤ C₀√t`), with
  `mean_holds : mean_statement` (Lemma 4), `E1_holds`, `E3_holds` (Props. 2, 3);
* `lemmaO_cone`, `lemmaO_far` — the hair-clip instances with WP-5's kernel-checked constants.

Application (R1 item 2.3): on every closed sub-interval `[s, s + t₁]` of the flow's time interval; `t₁` is a
duration in cylinder units, and `C₁, C₂, C₃` do not depend on it (only `C₀` does).
-/

namespace CWFlow.Hairclip.LemmaO

example : lemmaO_core_statement := lemmaO_core_holds
example : lemmaO_statement := lemmaO_holds
example : mean_statement := mean_holds
example : E1_statement := E1_holds
example : E3_statement := E3_holds

end CWFlow.Hairclip.LemmaO

/-- info: 'CWFlow.Hairclip.LemmaO.lemmaO_core_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.lemmaO_core_holds

/-- info: 'CWFlow.Hairclip.LemmaO.lemmaO_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.lemmaO_holds

/-- info: 'CWFlow.Hairclip.LemmaO.mean_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.mean_holds

/-- info: 'CWFlow.Hairclip.LemmaO.C0_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.C0_bound

/-- info: 'CWFlow.Hairclip.LemmaO.E1_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.E1_holds

/-- info: 'CWFlow.Hairclip.LemmaO.E3_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.E3_holds

/-- info: 'CWFlow.Hairclip.LemmaO.lemmaO_core_of_E1_E3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.lemmaO_core_of_E1_E3

/-- info: 'CWFlow.Hairclip.LemmaO.lemmaO_core_of_lemmaO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.lemmaO_core_of_lemmaO

/-- info: 'CWFlow.Hairclip.LemmaO.interp_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.interp_core

/-- info: 'CWFlow.Hairclip.LemmaO.lemmaO_core_numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.lemmaO_core_numeric

/-- info: 'CWFlow.Hairclip.LemmaO.lemmaO_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.lemmaO_cone

/-- info: 'CWFlow.Hairclip.LemmaO.lemmaO_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.lemmaO_far

/-- info: 'CWFlow.Hairclip.LemmaO.lemmaO_numbers_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.lemmaO_numbers_cone

/-- info: 'CWFlow.Hairclip.LemmaO.lemmaO_numbers_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.lemmaO_numbers_far

/-- info: 'CWFlow.Hairclip.LemmaO.linEnergy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.linEnergy_le

/-- info: 'CWFlow.Hairclip.LemmaO.l2_Gop_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.l2_Gop_le

/-- info: 'CWFlow.Hairclip.LemmaO.Params.CsBound.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.Params.CsBound.mono
