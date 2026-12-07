import CWFlow.Tier3.CoverAKVol
import CWFlow.Tier3.GraphChartAK
import CWFlow.Tier3.ChartGraphEvolAK

/-!
# Adapters between the net world and the chart-estimate world (P14 glue)

`IsDarbouxNet D ε δ` gives `NetChartOKS A r (D.p k) (D.Υ k)` for every `k`, and `IsGraphChartAK` gives
`GraphChartDataS`.  `scaledPull = scPull` and `hpart = hpartS` by `rfl`.
-/

open Set Function Metric
open scoped ContDiff Matrix Topology Manifold

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

section Adapt

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  {A : AKMfd ι N} {r : ℝ}

theorem scaledPull_eq_scPull (d : AKData ι) (r : ℝ) (Υ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ ι) :
    scaledPull (n := n) d r Υ = scPull (n := n) d r Υ := rfl

theorem DarbouxNet.data_eq_scPull (D : DarbouxNet n A r) (k : Fin D.K) :
    D.data k = scPull (n := n) (A.d (D.p k)) r (D.Υ k) := rfl

theorem hpart_eq_hpartS (y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : hpart y = hpartS y := rfl

theorem netChartOKS_of_isDarbouxNet (D : DarbouxNet n A r) {ε δ : ℝ} (hD : IsDarbouxNet D ε δ)
    (k : Fin D.K) : NetChartOKS A r (D.p k) (D.Υ k) where
  maps_target := hD.maps_target k
  injOn := hD.injOn k
  smooth := hD.smooth k
  bijective := hD.bijective k
  darboux := hD.darboux k

variable {F : M → N}

theorem graphChartDataS_of_isGraphChartAK {D : DarbouxNet n A r} {k : Fin D.K} {c₀ δ : ℝ} {p : M}
    {y₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)} {σ : EuclideanSpace ℝ (Fin n) → M}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsGraphChartAK D k F c₀ δ p y₀ σ φ) :
    GraphChartDataS (D.p k) (D.Υ k) F c₀ δ y₀ σ φ where
  norm_lt := h.norm_lt
  hor := h.hor
  param := h.param
  smooth := h.smooth
  graph x hx := by
    obtain ⟨h1, h2, h3, -, -, h6, h7⟩ := h.graph x hx
    exact ⟨h1, h2, h3, h6, h7⟩

end Adapt

end CWFlow.AK

/-- info: 'CWFlow.AK.graphChartDataS_of_isGraphChartAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.graphChartDataS_of_isGraphChartAK

/-- info: 'CWFlow.AK.netChartOKS_of_isDarbouxNet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.netChartOKS_of_isDarbouxNet
