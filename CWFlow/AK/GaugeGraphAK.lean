import CWFlow.AK.GaugePotentialAK

/-!
# A flow is a graph over its initial immersion for a short time, in an almost Kähler manifold (tier 2, UA3)

The almost Kähler version of `Flow/GaugeGraph.lean`. `exists_gauge_graphAKS` (velocity `κ • velH`) and
`exists_gauge_graphAK` (`κ = 1`): for a flow `Φ` with `Φ 0 = F` there are `δ > 0` and a jointly smooth family of
maps `ψ_t`, `ψ_0 = id`, such that `Φ_t ∘ ψ_t = graphMapAK D Ψ (κ * gaugePotAK A Φ ψ t)`, the graph of the
differential of the jointly smooth potential, with `∂ₜ(κ * gaugePotAK) = κ * potAtAK A Φ t (ψ_t ·)`.
-/

open Set Filter
open scoped ContDiff Matrix Topology Manifold

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] [CompactSpace M] [T2Space M]

/-- **A flow from `F` with velocity `κ • velH` is, for a short time and up to reparametrization, the graph of an
exact section** (the differential of `κ * gaugePotAK`). -/
theorem exists_gauge_graphAKS (hdim : Fintype.card ι = n + n) {A : AKMfd ι N} (hA : IsAKMfd A)
    {F : M → N} {D : CotDarboux n M} {Ψ : M → EuclideanSpace ℝ (Fin n ⊕ Fin n) → N}
    (hD : IsCotDarboux D) (hΨ : IsWeinsteinFamily A F D Ψ) {κ T : ℝ} (hT : 0 < T) {Φ : ℝ → M → N}
    (hΦ : IsFlowAKS (n := n) A κ T Φ) (hΦ0 : Φ 0 = F) :
    ∃ δ, 0 < δ ∧ δ ≤ T ∧ ∃ ψ : ℝ → M → M,
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, 𝔼) ∞ (fun q : ℝ × M => ψ q.1 q.2) (Icc 0 δ ×ˢ univ) ∧
      (∀ x, ψ 0 x = x) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => κ * gaugePotAK (n := n) A Φ ψ q.1 q.2) (Icc 0 δ ×ˢ univ) ∧
      (∀ t ∈ Icc (0 : ℝ) δ, ∀ x : M, HasDerivWithinAt (fun s => κ * gaugePotAK (n := n) A Φ ψ s x)
        (κ * potAtAK (n := n) A Φ t (ψ t x)) (Icc 0 δ) t) ∧
      ∀ t ∈ Icc (0 : ℝ) δ, ∀ x : M,
        (∃ α, CoversAK D (fun x => κ * gaugePotAK (n := n) A Φ ψ t x) α x) ∧
        Φ t (ψ t x) = graphMapAK D Ψ (fun x => κ * gaugePotAK (n := n) A Φ ψ t x) x := by
  obtain ⟨δ, hδ, hδT, ψ, hψ, hψ0, hloc⟩ :=
    exists_global_gaugeAK hdim hD hΨ hT hΦ.continuousOn hΦ.smooth hΦ0
  have hΦδ := hΦ.mono hδT
  have hch : ∀ x : M, ∃ (α : M) (B : Set 𝔼) (ξ : ℝ × 𝔼 → (𝔼 →L[ℝ] ℝ)), IsOpen B ∧
      B ⊆ (chart 𝔼 α).target ∧ x ∈ (chart 𝔼 α).source ∧ chart 𝔼 α x ∈ B ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × 𝔼 =>
        κ * gaugePotAK (n := n) A Φ ψ q.1 ((chart 𝔼 α).symm q.2)) (Icc 0 δ ×ˢ B) ∧
      ∀ t ∈ Icc (0 : ℝ) δ, ∀ y ∈ B,
        (graphPt y (ξ (t, y)) ∈ D.O α ∧
          Φ t (ψ t ((chart 𝔼 α).symm y)) = Ψ α (graphPt y (ξ (t, y)))) ∧
        HasFDerivAt (fun z => κ * gaugePotAK (n := n) A Φ ψ t ((chart 𝔼 α).symm z)) (ξ (t, y)) y ∧
        HasDerivWithinAt (fun s => κ * gaugePotAK (n := n) A Φ ψ s ((chart 𝔼 α).symm y))
          (κ * potAtAK (n := n) A Φ t (ψ t ((chart 𝔼 α).symm y))) (Icc 0 δ) t := by
    intro x
    obtain ⟨α, B, ξ, hBo, hBU, hxs, hxB, hξ, hξ0, hG⟩ := hloc x
    have hG' : ∀ t ∈ Icc (0 : ℝ) δ, ∀ y ∈ B, graphPt y (ξ (t, y)) ∈ D.O α ∧
        Φ t (ψ t ((chart 𝔼 α).symm y)) = Ψ α (graphPt y (ξ (t, y))) :=
      fun t ht y hy => ⟨(hG t ht y hy).2.1, (hG t ht y hy).2.2⟩
    obtain ⟨hsm, hder⟩ := gaugePot_chartAKS hdim hA hD hΨ hδ hΦδ hψ hBo hBU hξ hG' hξ0
    exact ⟨α, B, ξ, hBo, hBU, hxs, hxB, hsm, fun t ht y hy => ⟨hG' t ht y hy, hder t ht y hy⟩⟩
  -- joint smoothness
  have hfsm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => κ * gaugePotAK (n := n) A Φ ψ q.1 q.2) (Icc 0 δ ×ˢ univ) := by
    rintro ⟨t, x⟩ hq
    obtain ⟨α, B, ξ, hBo, hBU, hxs, hxB, hsm, -⟩ := hch x
    have hDo : IsOpen ((chart 𝔼 α).source ∩ chart 𝔼 α ⁻¹' B) :=
      (continuousOn_extChartAt (I := 𝓘(ℝ, 𝔼)) α).isOpen_inter_preimage
        (isOpen_extChartAt_source (I := 𝓘(ℝ, 𝔼)) α) hBo
    have c1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, ℝ × 𝔼) ∞
        (fun q : ℝ × M => ((q.1, chart 𝔼 α q.2) : ℝ × 𝔼))
        (Icc 0 δ ×ˢ ((chart 𝔼 α).source ∩ chart 𝔼 α ⁻¹' B)) := by
      have ca : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => q.1)
          (Icc 0 δ ×ˢ ((chart 𝔼 α).source ∩ chart 𝔼 α ⁻¹' B)) := contMDiffOn_fst
      have cb : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, 𝔼) ∞ (fun q : ℝ × M => chart 𝔼 α q.2)
          (Icc 0 δ ×ˢ ((chart 𝔼 α).source ∩ chart 𝔼 α ⁻¹' B)) :=
        ContMDiffOn.comp (g := chart 𝔼 α) (f := fun q : ℝ × M => q.2)
          (t := (chart 𝔼 α).source)
          (by rw [extChartAt_source]; exact contMDiffOn_extChartAt) contMDiffOn_snd
          (fun q hq => hq.2.1)
      exact ca.prodMk_space cb
    have c3 := ContMDiffOn.comp
      (g := fun q : ℝ × 𝔼 => κ * gaugePotAK (n := n) A Φ ψ q.1 ((chart 𝔼 α).symm q.2))
      (f := fun q : ℝ × M => ((q.1, chart 𝔼 α q.2) : ℝ × 𝔼))
      (contMDiffOn_iff_contDiffOn.mpr hsm) c1 (fun q hq => ⟨hq.1, hq.2.2⟩)
    have c5 : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => κ * gaugePotAK (n := n) A Φ ψ q.1 q.2)
        (Icc 0 δ ×ˢ ((chart 𝔼 α).source ∩ chart 𝔼 α ⁻¹' B)) (t, x) := by
      refine (c3 (t, x) ⟨hq.1, hxs, hxB⟩).congr (fun q hq' => ?_) ?_
      · show κ * gaugePotAK (n := n) A Φ ψ q.1 q.2 =
          κ * gaugePotAK (n := n) A Φ ψ q.1 ((chart 𝔼 α).symm (chart 𝔼 α q.2))
        rw [(chart 𝔼 α).left_inv hq'.2.1]
      · show κ * gaugePotAK (n := n) A Φ ψ t x =
          κ * gaugePotAK (n := n) A Φ ψ t ((chart 𝔼 α).symm (chart 𝔼 α x))
        rw [(chart 𝔼 α).left_inv hxs]
    exact c5.mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨univ ×ˢ ((chart 𝔼 α).source ∩ chart 𝔼 α ⁻¹' B),
      isOpen_univ.prod hDo, ⟨mem_univ _, hxs, hxB⟩, fun p hp => ⟨hp.2.1, hp.1.2⟩⟩)
  refine ⟨δ, hδ, hδT, ψ, hψ, hψ0, hfsm, fun t ht x => ?_, fun t ht x => ?_⟩
  · obtain ⟨α, B, ξ, hBo, hBU, hxs, hxB, hsm, hder⟩ := hch x
    have h := (hder t ht _ hxB).2.2
    rw [(chart 𝔼 α).left_inv hxs] at h
    exact h
  · obtain ⟨α, B, ξ, hBo, hBU, hxs, hxB, hsm, hder⟩ := hch x
    -- the slice `f_t` is smooth on `M`
    have hslice : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, ℝ) ∞
        (fun x => κ * gaugePotAK (n := n) A Φ ψ t x) := by
      intro x'
      have hc : ContMDiffAt 𝓘(ℝ, 𝔼) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) ∞ (fun y : M => ((t, y) : ℝ × M)) x' :=
        contMDiffAt_const.prodMk contMDiffAt_id
      have h := ContMDiffWithinAt.comp
        (g := fun q : ℝ × M => κ * gaugePotAK (n := n) A Φ ψ q.1 q.2)
        (f := fun y : M => ((t, y) : ℝ × M)) (s := univ) x' (hfsm (t, x') ⟨ht, mem_univ _⟩)
        hc.contMDiffWithinAt (fun y _ => ⟨ht, mem_univ _⟩)
      exact contMDiffWithinAt_univ.mp h
    have hf : ∀ β : M, ContDiffOn ℝ ∞
        (chartRep 𝔼 (fun x => κ * gaugePotAK (n := n) A Φ ψ t x) β) (chart 𝔼 β).target :=
      fun β => contMDiffOn_iff_contDiffOn.mp
        (hslice.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, 𝔼)) β))
    have hd := hder t ht _ hxB
    have hfd : fderiv ℝ (chartRep 𝔼 (fun x => κ * gaugePotAK (n := n) A Φ ψ t x) α) (chart 𝔼 α x) =
        ξ (t, chart 𝔼 α x) := hd.2.1.fderiv
    have hcov : CoversAK D (fun x => κ * gaugePotAK (n := n) A Φ ψ t x) α x := by
      refine ⟨hxs, ?_⟩
      show graphPt (chart 𝔼 α x)
        (fderiv ℝ (chartRep 𝔼 (fun x => κ * gaugePotAK (n := n) A Φ ψ t x) α) (chart 𝔼 α x)) ∈ D.O α
      rw [hfd]
      exact hd.1.1
    refine ⟨⟨α, hcov⟩, ?_⟩
    rw [graphMapAK_eq hΨ hf hcov]
    show Φ t (ψ t x) = Ψ α (graphPt (chart 𝔼 α x)
      (fderiv ℝ (chartRep 𝔼 (fun x => κ * gaugePotAK (n := n) A Φ ψ t x) α) (chart 𝔼 α x)))
    rw [hfd, ← hd.1.2, (chart 𝔼 α).left_inv hxs]

/-- info: 'CWFlow.AK.exists_gauge_graphAKS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_gauge_graphAKS

/-- **A flow from `F` is, for a short time and up to reparametrization, the graph of an exact section.** -/
theorem exists_gauge_graphAK (hdim : Fintype.card ι = n + n) {A : AKMfd ι N} (hA : IsAKMfd A)
    {F : M → N} {D : CotDarboux n M} {Ψ : M → EuclideanSpace ℝ (Fin n ⊕ Fin n) → N}
    (hD : IsCotDarboux D) (hΨ : IsWeinsteinFamily A F D Ψ) {T : ℝ} (hT : 0 < T) {Φ : ℝ → M → N}
    (hΦ : IsFlowAK (n := n) A T Φ) (hΦ0 : Φ 0 = F) :
    ∃ δ, 0 < δ ∧ δ ≤ T ∧ ∃ ψ : ℝ → M → M,
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, 𝔼) ∞ (fun q : ℝ × M => ψ q.1 q.2) (Icc 0 δ ×ˢ univ) ∧
      (∀ x, ψ 0 x = x) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => gaugePotAK (n := n) A Φ ψ q.1 q.2) (Icc 0 δ ×ˢ univ) ∧
      (∀ t ∈ Icc (0 : ℝ) δ, ∀ x : M, HasDerivWithinAt (fun s => gaugePotAK (n := n) A Φ ψ s x)
        (potAtAK (n := n) A Φ t (ψ t x)) (Icc 0 δ) t) ∧
      ∀ t ∈ Icc (0 : ℝ) δ, ∀ x : M,
        (∃ α, CoversAK D (gaugePotAK (n := n) A Φ ψ t) α x) ∧
        Φ t (ψ t x) = graphMapAK D Ψ (gaugePotAK (n := n) A Φ ψ t) x := by
  obtain ⟨δ, hδ, hδT, ψ, hψ, hψ0, h1, h2, h3⟩ :=
    exists_gauge_graphAKS hdim hA hD hΨ (κ := 1) hT hΦ.toS hΦ0
  simp only [one_mul] at h1 h2 h3
  exact ⟨δ, hδ, hδT, ψ, hψ, hψ0, h1, h2, h3⟩

/-- info: 'CWFlow.AK.exists_gauge_graphAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_gauge_graphAK

end CWFlow.AK
