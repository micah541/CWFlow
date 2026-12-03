import CWFlow.AK.GraphFamily
import CWFlow.AK.NormalFlowAK
import CWFlow.AK.WeinsteinAK
import CWFlow.AK.InducedMetricAK

/-!
# Short-time existence in an almost Kähler manifold (tier 2, blueprint Target `T:exist`, Chen–Warren Prop. 3.2)

For a compact `M`, a compact almost Kähler `N` (given in charts, `IsAKMfd`) of dimension `2 dim M` and a Lagrangian
immersion `F : M → N`, there is a flow `∂ₜΦ = J∇div(JH)` on some `[0, T]`, `T > 0`, starting at `F`:
1. the Weinstein step (`exists_weinstein_AK_of_compact`) gives compatible Darboux data `D` on the cotangent charts
   and Weinstein maps `Ψ`;
2. the scalar equation has a solution `u` with `u_0 = 0` (`exists_akOp_solution`);
3. the graphs of `d u_t` under `Ψ` form a normal family (`isNormalFamilyAK_graph`);
4. Claim 3.3 removes the tangential part (`exists_flowAK_of_normal_family`).

The Riemannian metric `g` on `M` is auxiliary (it fixes the function spaces of the parabolic theory) and does not
appear in the conclusion (`exists_flowAK_of_metric`); the main statements take the metric induced by `F`
(`exists_inducedMetricAK`), so no metric is assumed.
-/

open Set Filter
open DifferentialGeometry ShortTime
open scoped ContDiff Matrix Topology Manifold

namespace CWFlow.AK

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
  [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]

/-- Short-time existence of the flow in an almost Kähler manifold, with a spray on `N` and an auxiliary metric on
`M` given. -/
theorem exists_flowAK_of_metric (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M)
    {A : AKMfd ι N} {F : M → N} {S : Spray (EuclideanSpace ℝ ι) N}
    (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) :
    ∃ T > 0, ∃ Φ : ℝ → M → N, Φ 0 = F ∧ IsFlowAK (n := n) A T Φ := by
  obtain ⟨D, Ψ, hD, hΨ⟩ := exists_weinstein_AK hdim hA hF hS
  obtain ⟨T, -, u, hu⟩ := exists_akOp_solution g hD
  obtain ⟨T', hT', hG, h0⟩ := isNormalFamilyAK_graph g hD hu hdim hA hΨ
  obtain ⟨χ, hχ0, hflow⟩ := exists_flowAK_of_normal_family hA hT' hG
  refine ⟨T', hT', fun t x => graphFamAK D Ψ g u t (χ t x), ?_, hflow⟩
  funext x
  show graphFamAK D Ψ g u 0 (χ 0 x) = F x
  rw [hχ0, h0]

/-- **Short-time existence of the flow in an almost Kähler manifold** (Chen–Warren Prop. 3.2; blueprint Target
`T:exist`), with a spray on `N` given. -/
theorem exists_flowAK {A : AKMfd ι N} {F : M → N} {S : Spray (EuclideanSpace ℝ ι) N}
    (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (hS : S.IsSpray) :
    ∃ T > 0, ∃ Φ : ℝ → M → N, Φ 0 = F ∧ IsFlowAK (n := n) A T Φ := by
  obtain ⟨g, -⟩ := exists_inducedMetricAK hA hF
  exact exists_flowAK_of_metric g hdim hA hF hS

/-- **Short-time existence in a compact almost Kähler manifold** (Chen–Warren Prop. 3.2): no spray and no metric
on `M` needed. -/
theorem exists_flowAK_of_compact [CompactSpace N] [T2Space N] {A : AKMfd ι N} {F : M → N}
    (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) :
    ∃ T > 0, ∃ Φ : ℝ → M → N, Φ 0 = F ∧ IsFlowAK (n := n) A T Φ := by
  obtain ⟨S, hS⟩ := exists_spray (EuclideanSpace ℝ ι) N
  exact exists_flowAK hdim hA hF hS

/-- info: 'CWFlow.AK.exists_flowAK_of_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_flowAK_of_compact

end CWFlow.AK
