import CWFlow.AK.Manifold

/-!
# The flow in an almost Kähler manifold, in charts (tier 2, blueprint Def. `def:flow`, Design `des:charts`)

A flow on `[0, T]` is a family `Φ : ℝ → M → N` of Lagrangian immersions, jointly smooth in every pair of charts,
whose time derivative read in a chart `p` of `N` is the velocity `velH = J DX(g⁻¹ d pot)` (`AK/Defs.lean`) of the
chart expression `X = chart p ∘ Φ t ∘ (chart α)⁻¹`. By Lemma `lem:inv` (ii) (`velH_target`, `velH_comp`) this does
not depend on the charts; no pullback bundle or connection on `N` is needed.

* `flowRepAK Φ α p (t, y) = chart p (Φ t ((chart α)⁻¹ y))`, `flowDomAK` its natural domain in `[0, T] × chart α`;
* `IsFlowAK A T Φ`.
-/

open Set Filter
open scoped ContDiff Matrix Topology Manifold

namespace CWFlow.AK

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]

/-- The family `Φ` read in the charts `α` of `M` and `p` of `N`, as a function of `(t, y)`. -/
noncomputable def flowRepAK (Φ : ℝ → M → N) (α : M) (p : N) (q : ℝ × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ ι :=
  chart (EuclideanSpace ℝ ι) p (Φ q.1 ((chart (EuclideanSpace ℝ (Fin n)) α).symm q.2))

/-- The domain of `flowRepAK Φ α p` over `[0, T]`: times in `[0, T]`, points of the chart target of `α` mapped by
`Φ t` into the chart source of `p`. -/
def flowDomAK (T : ℝ) (Φ : ℝ → M → N) (α : M) (p : N) : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
  {q | q.1 ∈ Icc 0 T ∧ q.2 ∈ chartDomF (ι := ι) (Φ q.1) α p}

/-- **A flow on `[0, T]`** (blueprint Def. `def:flow`): `Φ` is jointly continuous on `[0, T] × M`, jointly smooth
in every pair of charts, every `Φ t` is a Lagrangian immersion, and `∂ₜ Φ = J∇div(JH)` read in every pair of
charts. -/
structure IsFlowAK (A : AKMfd ι N) (T : ℝ) (Φ : ℝ → M → N) : Prop where
  continuousOn : ContinuousOn (fun q : ℝ × M => Φ q.1 q.2) (Icc 0 T ×ˢ univ)
  smooth : ∀ α p, ContDiffOn ℝ ∞ (flowRepAK (n := n) (ι := ι) Φ α p) (flowDomAK (n := n) (ι := ι) T Φ α p)
  lag : ∀ t ∈ Icc 0 T, IsLagImmAK (n := n) A (Φ t)
  vel : ∀ t ∈ Icc 0 T, ∀ α p, ∀ y ∈ chartDomF (n := n) (ι := ι) (Φ t) α p,
    HasDerivWithinAt (fun s => flowRepAK (n := n) (ι := ι) Φ α p (s, y)) (velH (A.d p) (chartMap (n := n) (Φ t) α p) y) (Icc 0 T) t

end CWFlow.AK
