import CWFlow.Hairclip.Gauge.Persist
import CWFlow.Hairclip.Gauge.Reflect

/-!
# WP-6 (graph gauge): headline results and axiom checks

* Lemma O1: `graphGauge : graphGauge_statement` (and `graphGauge_refl`, `graphFn_spec`, `dx_one_graphFn`);
* Lemma O2: `arcUnique`, `arcExtend`, `arcPersist`;
* reusable chart: `Chart.invCoord_local`, `Chart.invCoord_contDiffOn` (`Chart/IFT1D.lean`), and the generic
  arc lemmas `Chart.MonoArc.{glue, unique, step, extend, persist}`;
* `isCDF_stdCurve`: curve diffusion in cylinder units.
-/

namespace CWFlow.Hairclip.Gauge

/-- The four statements of WP-6, proved. -/
theorem wp6_all : graphGauge_statement ∧ arcUnique_statement ∧ arcExtend_statement ∧ arcPersist_statement :=
  ⟨graphGauge, arcUnique, arcExtend, arcPersist⟩

/-- info: 'CWFlow.Hairclip.Gauge.wp6_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wp6_all
/-- info: 'CWFlow.Hairclip.Gauge.graphGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms graphGauge
/-- info: 'CWFlow.Hairclip.Gauge.arcUnique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms arcUnique
/-- info: 'CWFlow.Hairclip.Gauge.arcExtend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms arcExtend
/-- info: 'CWFlow.Hairclip.Gauge.arcPersist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms arcPersist
/-- info: 'CWFlow.Hairclip.Gauge.graphGauge_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms graphGauge_refl
/-- info: 'CWFlow.Hairclip.Gauge.graphFn_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms graphFn_spec
/-- info: 'CWFlow.Hairclip.Gauge.dx_one_graphFn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dx_one_graphFn
/-- info: 'CWFlow.Hairclip.Gauge.isCDF_stdCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isCDF_stdCurve
/-- info: 'CWFlow.Hairclip.Chart.invCoord_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.Chart.invCoord_local
/-- info: 'CWFlow.Hairclip.Chart.invCoord_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.Chart.invCoord_contDiffOn
/-- info: 'CWFlow.Hairclip.Chart.MonoArc.persist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.Chart.MonoArc.persist

end CWFlow.Hairclip.Gauge
