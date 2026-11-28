import CWFlow.AK.Flow

/-!
# Normal families in an almost Kähler manifold (tier 2, blueprint Claim `claim33`)

`IsNormalFamilyAK A T G`: like `IsFlowAK` (`AK/Flow.lean`) except that the time derivative, read in a pair of
charts, is the velocity `velH` plus a tangent vector `DX(c)`. The graph family of a scalar solution is one
(`AK/GraphFamily.lean`), and Claim 3.3 (`AK/NormalFlowAK.lean`) reparametrizes one into a flow.
-/

open Set Filter
open scoped ContDiff Matrix Topology Manifold

namespace CWFlow.AK

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]

/-- A smooth family of Lagrangian immersions on `[0, T]` whose time derivative, read in every pair of charts, is
`velH` plus a tangent vector (blueprint Claim `claim33`, hypothesis `(∂ₜG)^⊥ = vel[G]`). -/
structure IsNormalFamilyAK (A : AKMfd ι N) (T : ℝ) (G : ℝ → M → N) : Prop where
  continuousOn : ContinuousOn (fun q : ℝ × M => G q.1 q.2) (Icc 0 T ×ˢ univ)
  smooth : ∀ α p, ContDiffOn ℝ ∞ (flowRepAK (n := n) (ι := ι) G α p) (flowDomAK (n := n) (ι := ι) T G α p)
  lag : ∀ t ∈ Icc 0 T, IsLagImmAK (n := n) A (G t)
  vel : ∀ t ∈ Icc 0 T, ∀ α p, ∀ y ∈ chartDomF (n := n) (ι := ι) (G t) α p,
    ∃ c : EuclideanSpace ℝ (Fin n),
      HasDerivWithinAt (fun s => flowRepAK (n := n) (ι := ι) G α p (s, y))
        (velH (A.d p) (chartMap (n := n) (G t) α p) y + fderiv ℝ (chartMap (n := n) (G t) α p) y c)
        (Icc 0 T) t

end CWFlow.AK
