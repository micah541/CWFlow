import CWFlow.Ham.ExtendChart

/-!
# Local extension of `u` near a point of the graph of `Φ` (tier 4(a), P15a)

For `t₀ ∈ [0, T]` and `x₀ ∈ M` there are an open `U ⊆ ℝ × N` containing `(t₀, Φ t₀ x₀)` and a function `g`
smooth on `U` with `g (t, Φ t x) = u t x` whenever `t ∈ [0, T]` and `(t, Φ t x) ∈ U`. The chart-level data of
`local_chart_data` give `g` on `U₀`; the graph map `(t, x) ↦ (t, Φ t x)` is a closed injective map on the compact
`[0, T] × M`, which lets us cut `U₀` down so that `(t, Φ t x) ∈ U` forces `(t, x)` to be close to `(t₀, x₀)`.
-/

open Set Filter Function
open scoped ContDiff Topology Manifold

set_option linter.unusedSectionVars false

namespace CWFlow.Ham

open CWFlow.AK

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pull back a smooth function of `(t, chart p q)` to `ℝ × N`. -/
theorem contMDiffOn_pull_chart {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N] (p : N) {W : Set (ℝ × EuclideanSpace ℝ ι)}
    {h : ℝ × EuclideanSpace ℝ ι → ℝ} (hh : ContDiffOn ℝ ∞ h W) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ ι)) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × N => h (z.1, chart (EuclideanSpace ℝ ι) p z.2))
      {z | z.2 ∈ (chart (EuclideanSpace ℝ ι) p).source ∧ (z.1, chart (EuclideanSpace ℝ ι) p z.2) ∈ W} := by
  have hψ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ ι)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ ι)) ∞
      (fun z : ℝ × N => (z.1, chart (EuclideanSpace ℝ ι) p z.2))
      {z | z.2 ∈ (chart (EuclideanSpace ℝ ι) p).source} := by
    refine contMDiff_fst.contMDiffOn.prodMk ?_
    exact (contMDiffOn_extChartAt (I := 𝓘(ℝ, EuclideanSpace ℝ ι)) (x := p)).comp
      contMDiff_snd.contMDiffOn (fun z hz => by simpa using hz)
  have hh' : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ ι)) 𝓘(ℝ, ℝ) ∞ h W := by
    have h0 : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ ι) 𝓘(ℝ, ℝ) ∞ h W := hh.contMDiffOn
    rw [← chartedSpaceSelf_prod] at h0
    rw [modelWithCornersSelf_prod] at h0
    exact h0
  exact hh'.comp (hψ.mono fun z hz => hz.1) (fun z hz => hz.2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [CompactSpace M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N] [T2Space N]

theorem local_extension_data {T : ℝ} (hT : 0 < T) {Φ : ℝ → M → N} {u : ℝ → M → ℝ}
    (hcont : ContinuousOn (fun q : ℝ × M => Φ q.1 q.2) (Icc 0 T ×ˢ univ))
    (hsm : ∀ α p, ContDiffOn ℝ ∞ (flowRepAK (n := n) (ι := ι) Φ α p) (flowDomAK (n := n) (ι := ι) T Φ α p))
    (himm : ∀ t ∈ Icc 0 T, ∀ α p, ∀ y ∈ chartDomF (n := n) (ι := ι) (Φ t) α p,
      Function.Injective (fderiv ℝ (chartMap (n := n) (ι := ι) (Φ t) α p) y))
    (hinj : ∀ t ∈ Icc 0 T, Function.Injective (Φ t))
    (hu : ∀ α : M, ContDiffOn ℝ ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) => u q.1 ((chart (EuclideanSpace ℝ (Fin n)) α).symm q.2))
      (Icc 0 T ×ˢ (chart (EuclideanSpace ℝ (Fin n)) α).target))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T) (x₀ : M) :
    ∃ U : Set (ℝ × N), IsOpen U ∧ (t₀, Φ t₀ x₀) ∈ U ∧ ∃ g : ℝ × N → ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ ι)) 𝓘(ℝ, ℝ) ∞ g U ∧
      ∀ t ∈ Icc 0 T, ∀ x, (t, Φ t x) ∈ U → g (t, Φ t x) = u t x := by
  classical
  set p₀ := Φ t₀ x₀ with hp₀
  obtain ⟨W, hW, hmemW, h, hh, hev⟩ := local_chart_data (n := n) (ι := ι) hT hcont hsm himm hu ht₀ x₀
  -- the open set `U₀` and the function `g`
  set S : Set (ℝ × N) := {z | z.2 ∈ (chart (EuclideanSpace ℝ ι) p₀).source} with hS
  have hSopen : IsOpen S := (isOpen_extChartAt_source (I := 𝓘(ℝ, EuclideanSpace ℝ ι)) p₀).preimage continuous_snd
  set ψ : ℝ × N → ℝ × EuclideanSpace ℝ ι := fun z => (z.1, chart (EuclideanSpace ℝ ι) p₀ z.2) with hψ
  have hψc : ContinuousOn ψ S :=
    continuousOn_fst.prodMk ((continuousOn_extChartAt (I := 𝓘(ℝ, EuclideanSpace ℝ ι)) p₀).comp
      continuousOn_snd (fun z hz => hz))
  have hU₀ : IsOpen (S ∩ ψ ⁻¹' W) := hψc.isOpen_inter_preimage hSopen hW
  set g : ℝ × N → ℝ := fun z => h (z.1, chart (EuclideanSpace ℝ ι) p₀ z.2) with hg
  have hgsm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ ι)) 𝓘(ℝ, ℝ) ∞ g (S ∩ ψ ⁻¹' W) :=
    contMDiffOn_pull_chart p₀ hh
  -- the neighbourhood `B` of `(t₀, x₀)` in `ℝ × M`
  have hB : ∀ᶠ z in 𝓝 (t₀, x₀), z.1 ∈ Icc 0 T →
      Φ z.1 z.2 ∈ (chart (EuclideanSpace ℝ ι) p₀).source ∧
      (z.1, chart (EuclideanSpace ℝ ι) p₀ (Φ z.1 z.2)) ∈ W ∧
      h (z.1, chart (EuclideanSpace ℝ ι) p₀ (Φ z.1 z.2)) = u z.1 z.2 := by
    have hc : ContinuousAt (fun z : ℝ × M => (z.1, chart (EuclideanSpace ℝ (Fin n)) x₀ z.2)) (t₀, x₀) :=
      continuousAt_fst.prodMk ((continuousAt_extChartAt (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x₀).comp
        continuousAt_snd)
    have h1 := hc.eventually hev
    have h2 : ∀ᶠ z in 𝓝 (t₀, x₀), z.2 ∈ (chart (EuclideanSpace ℝ (Fin n)) x₀).source :=
      continuousAt_snd.preimage_mem_nhds
        ((isOpen_extChartAt_source (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x₀).mem_nhds
          (mem_extChartAt_source x₀))
    filter_upwards [h1, h2] with z hz1 hz2 hzT
    have := hz1 hzT
    rwa [(chart (EuclideanSpace ℝ (Fin n)) x₀).left_inv hz2] at this
  obtain ⟨B₁, hB₁sub, hB₁open, hB₁mem⟩ := mem_nhds_iff.1 hB
  -- the graph map and the closed set to be removed
  set γ : ℝ × M → ℝ × N := fun z => (z.1, Φ z.1 z.2) with hγ
  have hγc : ContinuousOn γ (Icc 0 T ×ˢ univ) := continuousOn_fst.prodMk hcont
  have hK₂ : IsCompact (γ '' ((Icc 0 T ×ˢ univ) \ B₁)) :=
    ((isCompact_Icc.prod isCompact_univ).diff hB₁open).image_of_continuousOn
      (hγc.mono sdiff_subset)
  have hU₁ : IsOpen ((S ∩ ψ ⁻¹' W) \ γ '' ((Icc 0 T ×ˢ univ) \ B₁)) :=
    hU₀.sdiff hK₂.isClosed
  have hkey : ∀ t ∈ Icc 0 T, ∀ x, (t, Φ t x) ∈ (S ∩ ψ ⁻¹' W) \ γ '' ((Icc 0 T ×ˢ univ) \ B₁) →
      (t, x) ∈ B₁ := by
    intro t ht x hx
    by_contra hnot
    exact hx.2 ⟨(t, x), ⟨⟨ht, mem_univ _⟩, hnot⟩, rfl⟩
  refine ⟨_, hU₁, ?_, g, hgsm.mono sdiff_subset, ?_⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact mem_extChartAt_source p₀
    · exact hmemW
    · rintro ⟨⟨t, x⟩, ⟨⟨ht, -⟩, hnot⟩, heq⟩
      have h1 : t = t₀ := congrArg Prod.fst heq
      subst h1
      have h2 : Φ t x = Φ t x₀ := congrArg Prod.snd heq
      exact hnot (by rw [hinj t ht h2]; exact hB₁mem)
  · intro t ht x hx
    have hmem := hB₁sub (hkey t ht x hx) ht
    exact hmem.2.2

end CWFlow.Ham
