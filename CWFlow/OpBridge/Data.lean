import CWFlow.OpBridge.Smooth

/-!
# A chart operator as Mantegazza–Martinazzi data

`opData g hop : ShortTime.MMData 𝓘(ℝ, E) M 2` is the scalar equation of a chart operator (`OpBridge/Defs.lean`)
in the form of Mantegazza–Martinazzi, built exactly like `Bridge.cwData`. The fields are proved in
`OpBridge/Fields.lean` and `OpBridge/Smooth.lean`.
-/

open Set Filter Bundle
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle ShortTime ShortTime.HFlow CWFlow.JetRec
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open CWFlow.Bridge ContinuousLinearMap
open scoped InnerProductSpace RealInnerProductSpace Topology ContDiff Manifold

noncomputable section

set_option linter.unusedSectionVars false

namespace CWFlow.OpBridge

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] [SigmaCompactSpace M]

/-- **The scalar equation of a chart operator as Mantegazza–Martinazzi data.** -/
def opData (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {op : ChartOp E M} (hop : IsChartOp op) :
    MMData 𝓘(ℝ, E) M 2 where
  T₀ := 1
  T₀_pos := one_pos
  dom := mmDom g op
  Ef := fun _ => mmEf g op
  b := mmb g op
  dom_relOpen := mmDom_relOpen hop 1
  Ef_lower := fun _ => mmEf_lower g op
  b_lower := mmb_lower g op
  Ef_symm := fun _ => mmEf_symm g op
  Ef_pos := fun _ _ _ _ _ hζ _ hξ => mmEf_pos hop hζ hξ
  Ef_smooth := fun x₀ _ i j => contMDiffOn_mmEf hop 1 x₀ i j
  b_smooth := contMDiffOn_mmb hop 1

/-- info: 'CWFlow.OpBridge.opData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms opData

end CWFlow.OpBridge
