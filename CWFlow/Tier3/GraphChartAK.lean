import CWFlow.Tier3.GraphRadiusAK

/-!
# Graph charts of a Lagrangian immersion into an almost Kähler manifold (P14h, part 1)

`IsGraphChartAK D k F c₀ δ p y₀ σ φ` packages the conclusion of `graph_radiusAK`: `σ` parametrizes an open
piece of `M` around `p` by `ball 0 6`, and in the net chart `Υ_k` the immersion is the graph of `dφ`
over the horizontal plane through the horizontal offset `y₀` (`‖y₀‖ < δ`):
`chart (D.p k) (F (σ x)) = D.Υ k (y₀ + graphH φ x)`, with `‖jet 2 φ‖ ≤ c₀`, `‖∇φ‖ ≤ δ + 6 c₀`, and
`σ '' ball 0 ρ` the connected component of `p` of the set where `|horC| < ρ`, `|verC| < 1` (read in the
flat chart `Gmap = Υ_k⁻¹ ∘ chart ∘ F` on `Wset`). `graph_chart_at` restates `graph_radiusAK`.
-/

open Set Function Metric TopologicalSpace
open scoped ContDiff Matrix Topology Manifold RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

open CWFlow.Extension

section Chart

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  {A : AKMfd ι N} {r : ℝ}

/-- A graph chart of `F` in the net chart `Υ_k`, centred at `p`, with slope `c₀` and offset `y₀`. -/
structure IsGraphChartAK (D : DarbouxNet n A r) (k : Fin D.K) (F : M → N) (c₀ δ : ℝ) (p : M)
    (y₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (σ : EuclideanSpace ℝ (Fin n) → M)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  norm_lt : ‖y₀‖ < δ
  hor : ∀ a, y₀ (Sum.inr a) = 0
  param : IsParam (ide n) (ball (0 : EuclideanSpace ℝ (Fin n)) 6) σ
  center : σ 0 = p
  smooth : ContDiffOn ℝ ∞ φ (ball (0 : EuclideanSpace ℝ (Fin n)) 6)
  graph : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6,
    F (σ x) ∈ (chart (EuclideanSpace ℝ ι) (D.p k)).source ∧
    chart (EuclideanSpace ℝ ι) (D.p k) (F (σ x)) = D.Υ k (y₀ + graphH φ x) ∧
    y₀ + graphH φ x ∈ ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10 ∧
    Gmap F (D.p k) (D.Υ k) (σ x) = y₀ + graphH φ x ∧
    horC U0 y₀ (Gmap F (D.p k) (D.Υ k) (σ x)) = x ∧
    ‖CWFlow.Interp.jet 2 φ x‖ ≤ c₀ ∧ ‖gradE φ x‖ ≤ δ + 6 * c₀
  comp : ∀ ρ, 0 < ρ → ρ ≤ 6 →
    σ '' ball (0 : EuclideanSpace ℝ (Fin n)) ρ = connectedComponentIn
      {q | q ∈ Wset F (D.p k) (D.Υ k) ∧
        ‖horC U0 y₀ (Gmap F (D.p k) (D.Υ k) q)‖ < ρ ∧
        ‖verC J0 U0 y₀ (Gmap F (D.p k) (D.Υ k) q)‖ < 1} p

variable {F : M → N}

/-- **`graph_radiusAK` as a graph chart**: every point is the centre of a graph chart in some net chart. -/
theorem graph_chart_at [CompactSpace M] [T2Space M] [T2Space N]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
    (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F)
    (hr : 0 < r) (D : DarbouxNet n A r) {ε δ K c₀ : ℝ} (hD : IsDarbouxNet D ε δ)
    (hε : 0 ≤ ε) (hsm : ((n : ℝ) + n) * ε ≤ 1 / 4) (hK0 : 0 ≤ K)
    (hK : ∀ α : M, ∀ q : N, ∀ y ∈ chartDomF (n := n) (ι := ι) F α q,
      aNormSqH (A.d q) (chartMap (n := n) F α q) y ≤ K ^ 2)
    (hc₀ : 0 < c₀) (hδ : 0 ≤ δ) (hb : δ + 6 * c₀ < 1)
    (hsmall : (n : ℝ) * δ + 6 * (cFlat n r K ε * (1 + c₀ ^ 2) ^ ((3 : ℝ) / 2)) < c₀) (p : M) :
    ∃ (k : Fin D.K) (y₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (σ : EuclideanSpace ℝ (Fin n) → M)
      (φ : EuclideanSpace ℝ (Fin n) → ℝ), IsGraphChartAK D k F c₀ δ p y₀ σ φ := by
  obtain ⟨k, z, y₀, σ, φ, hz, hsrc, hch, hy₀, hy₀inr, hy₀inl, hσ, hσ0, hφ, hgr, hcomp⟩ :=
    graph_radiusAK hdim hA hF hr D hD hε hsm hK0 hK hc₀ hδ hb hsmall p
  exact ⟨k, y₀, σ, φ, ⟨hy₀, hy₀inr, hσ, hσ0, hφ, fun x hx => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hgr x hx
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩, hcomp⟩⟩

end Chart

/-- info: 'CWFlow.AK.graph_chart_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms graph_chart_at

end CWFlow.AK
