import CWFlow.Hairclip.NormalChartMain
import CWFlow.Hairclip.NormalChartLocal

/-!
# WP-15, assembled: the normal-graph chart over `S₁` (K5)

`writeup/lean_plan/PLAN.md` WP-15; source `v44/U1_regularity_v44.tex:120–134`. Records `writeup/lean_wp/WP15/`.

* `NormalChart.normalGraphChart : normalGraphChart_statement` (headline; concludes WP-16's hypothesis
  `GraphOp.NormalGraphChartAt`, including `u_τ = (J/al_g)⟨Γ_τ, N_g⟩`);
* `NormalChart.normalCoords_local : normalCoords_local_statement`;
* `NormalChart.frameCurve_smooth : frameCurve_smooth_statement`.
-/

namespace CWFlow.Hairclip.NormalChart

theorem wp15_all : normalGraphChart_statement ∧ normalCoords_local_statement ∧ frameCurve_smooth_statement :=
  ⟨normalGraphChart, normalCoords_local, frameCurve_smooth⟩

/-- info: 'CWFlow.Hairclip.NormalChart.normalGraphChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms normalGraphChart

/-- info: 'CWFlow.Hairclip.NormalChart.normalCoords_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms normalCoords_local

/-- info: 'CWFlow.Hairclip.NormalChart.frameCurve_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms frameCurve_smooth

/-- info: 'CWFlow.Hairclip.NormalChart.wp15_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wp15_all

end CWFlow.Hairclip.NormalChart
