import CWFlow.AK.CotDarboux

/-!
# Almost Kähler manifolds and Lagrangian immersions, in charts (tier 2, blueprint §`s:targets`)

Blueprint Def. `def:AKmfd` and Design `des:charts`: the target `N` is a manifold modelled on `W = EuclideanSpace ℝ ι`
whose almost Kähler data are given chart by chart, as `AKData` (`AK/Defs.lean`), compatible under changes of
chart (Lemma `lem:inv`). No bundle-level objects are used.

* `AKMfd ι N`: the data `d p` read in the chart at `p`; `IsAKMfd`: almost Kähler in each chart, and the data of two
  charts are related by the transition map (`IsPullback`).
* `chartMap F α p = chart p ∘ F ∘ (chart α)⁻¹` on `chartDomF F α p`, the chart expression of `F : M → N`;
  `IsLagImmAK A F`: `F` is continuous and every chart expression is a Lagrangian immersion (`IsLagH`).
* `IsWeinsteinFamily A F D Ψ`: maps `Ψ α : 𝕎 → N` on the cotangent charts of `M` (blueprint Prop.
  `prop:weinstein`): smooth, equal to `F` on the zero section, pulling the ambient data back to the Darboux data
  `D.d α`, and compatible under cotangent lifts. This is what the Weinstein step must produce: with `IsCotDarboux D`
  it feeds `isChartOp_akOp` (`AK/ChartOp.lean`), and the maps `Ψ α` turn the scalar solution back into a flow.
-/

open Set Filter
open scoped ContDiff Matrix Topology Manifold

namespace CWFlow.AK

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The target -/

section Target

variable (ι) (N : Type*) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]

/-- Almost Kähler data on `N`, given in charts: `d p` is the data read in the chart at `p`. -/
structure AKMfd where
  /-- the metric, complex structure and symplectic form, read in the chart at `p` -/
  d : N → AKData ι

variable {ι N}

/-- `A` is an almost Kähler structure on `N` (blueprint Def. `def:AKmfd`): almost Kähler data on each chart
target, related by the transition maps. -/
structure IsAKMfd (A : AKMfd ι N) : Prop where
  isAK : ∀ p : N, IsAK (A.d p) (chart (EuclideanSpace ℝ ι) p).target
  compat : ∀ p q : N, IsPullback (A.d p) (A.d q) (transition (EuclideanSpace ℝ ι) p q)
    (overlap (EuclideanSpace ℝ ι) p q)

end Target

/-! ### Maps into the target -/

section Maps

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]

/-- The chart expression `chart p ∘ F ∘ (chart α)⁻¹` of `F : M → N`. -/
noncomputable def chartMap (F : M → N) (α : M) (p : N) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι :=
  chart (EuclideanSpace ℝ ι) p ∘ F ∘ (chart (EuclideanSpace ℝ (Fin n)) α).symm

/-- The domain of the chart expression: points of the chart target of `α` mapped into the chart source of `p`. -/
def chartDomF (F : M → N) (α : M) (p : N) : Set (EuclideanSpace ℝ (Fin n)) :=
  (chart (EuclideanSpace ℝ (Fin n)) α).target ∩
    (chart (EuclideanSpace ℝ (Fin n)) α).symm ⁻¹' (F ⁻¹' (chart (EuclideanSpace ℝ ι) p).source)

/-- `F : M → N` is a Lagrangian immersion (blueprint Def. `def:AKmfd`): continuous, and a Lagrangian immersion in
every pair of charts. -/
structure IsLagImmAK (A : AKMfd ι N) (F : M → N) : Prop where
  continuous : Continuous F
  lag : ∀ (α : M) (p : N), IsLagH (A.d p) (chartMap (n := n) F α p) (chartDomF (n := n) (ι := ι) F α p)

/-- **The output of the Weinstein step** (blueprint Prop. `prop:weinstein`), read in the cotangent charts of `M`:
for each chart `α`, a map `Ψ α` from the domain `D.O α ⊆ 𝕎 ≅ T*(chart α)` to `N` which
* is continuous on `D.O α` and smooth in every chart of `N`;
* is `F` on the zero section;
* pulls the ambient data back to `D.d α`, in every chart of `N`;
* is compatible with the cotangent lifts of the changes of chart of `M` (`Ψ β ∘ cotW α β = Ψ α`). -/
structure IsWeinsteinFamily (A : AKMfd ι N) (F : M → N) (D : CotDarboux n M)
    (Ψ : M → EuclideanSpace ℝ (Fin n ⊕ Fin n) → N) : Prop where
  continuousOn : ∀ α, ContinuousOn (Ψ α) (D.O α)
  smooth : ∀ α p, ContDiffOn ℝ ∞ (chart (EuclideanSpace ℝ ι) p ∘ Ψ α)
    {w | w ∈ D.O α ∧ Ψ α w ∈ (chart (EuclideanSpace ℝ ι) p).source}
  zero_section : ∀ α, ∀ y ∈ (chart (EuclideanSpace ℝ (Fin n)) α).target,
    Ψ α (graphPt y 0) = F ((chart (EuclideanSpace ℝ (Fin n)) α).symm y)
  pullback : ∀ α p, IsPullback (D.d α) (A.d p) (chart (EuclideanSpace ℝ ι) p ∘ Ψ α)
    {w | w ∈ D.O α ∧ Ψ α w ∈ (chart (EuclideanSpace ℝ ι) p).source}
  compat : ∀ α β, ∀ w ∈ ovW D.O α β, Ψ β (cotW α β w) = Ψ α w

end Maps

end CWFlow.AK
