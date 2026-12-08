import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Chart bridges for curves in a manifold modelled on `E` (P15d)

* `hasMFDerivWithinAt_of_chart`: a chart-derivative statement gives `HasMFDerivWithinAt`.
* `hasDerivWithinAt_of_hasMFDerivWithinAt`: converse, in any chart `p` (tangentCoordChange form).
-/

open Set Function Bundle
open scoped Topology ContDiff Manifold

namespace CWFlow.Ham

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

omit [IsManifold 𝓘(ℝ, E) 1 M] in
theorem hasMFDerivWithinAt_of_chart (γ : ℝ → M) (S : Set ℝ) (t : ℝ) (v : E)
    (hc : ContinuousWithinAt γ S t)
    (hd : HasDerivWithinAt (fun s => extChartAt 𝓘(ℝ, E) (γ t) (γ s)) v S t) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ S t ((1 : ℝ →L[ℝ] ℝ).smulRight v) := by
  refine ⟨hc, ?_⟩
  simp only [writtenInExtChartAt]
  simp
  exact hd.hasFDerivWithinAt

theorem hasDerivWithinAt_of_hasMFDerivWithinAt (γ : ℝ → M) (S : Set ℝ) (t : ℝ) (v : E)
    (p : M) (hsrc : γ t ∈ (chartAt E p).source)
    (hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ S t ((1 : ℝ →L[ℝ] ℝ).smulRight v)) :
    HasDerivWithinAt (fun s => extChartAt 𝓘(ℝ, E) p (γ s))
      (tangentCoordChange 𝓘(ℝ, E) (γ t) p (γ t) v) S t := by
  have hcomp := HasMFDerivWithinAt.comp t
    (hasMFDerivWithinAt_extChartAt (I := 𝓘(ℝ, E)) (s := (univ : Set M)) hsrc) hd
    (subset_preimage_univ)
  rw [hasMFDerivWithinAt_iff_hasFDerivWithinAt] at hcomp
  have hraw := mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℝ, E)) hsrc
  have h2 : HasFDerivWithinAt (𝕜 := ℝ) (E := ℝ) (F := E) (fun s => extChartAt 𝓘(ℝ, E) p (γ s))
      ((tangentCoordChange 𝓘(ℝ, E) (γ t) p (γ t) : E →L[ℝ] E).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight v)) S t := by
    rw [← hraw]; exact hcomp
  simpa using h2.hasDerivWithinAt

end CWFlow.Ham

/-- info: 'CWFlow.Ham.hasDerivWithinAt_of_hasMFDerivWithinAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CWFlow.Ham.hasDerivWithinAt_of_hasMFDerivWithinAt
