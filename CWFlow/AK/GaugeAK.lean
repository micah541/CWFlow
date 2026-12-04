import CWFlow.AK.GaugeAKLocal

/-!
# The global gauge in an almost Kähler manifold (tier 2, UA1)

The almost Kähler version of `Flow/GlobalGauge.lean`. For a smooth family `Γ : ℝ → M → N` with `Γ 0 = F` (no flow
and no Lagrangian hypothesis), for a short time `δ` there is a jointly smooth family of maps `ψ_t : M → M`,
`ψ_0 = id`, such that `Γ_t ∘ ψ_t` is a section in the Weinstein coordinates of `F`: every point has a chart `α`
and a smooth `ξ(t, y)` on a neighbourhood `B` of the point with
`Γ_t(ψ_t(φ_α⁻¹ y)) = Ψ_α(graphPt y (ξ(t, y)))`, `ξ(0, ·) = 0`.

Proof: the local gauges of `exists_local_gauge_chartAK` (one for the chart at each point) agree on overlaps,
because both solve the same equation `Γ_s(p) = Ψ(x, η)` for `(p, η)` (`IsWeinsteinFamily.compat`), start at
`(x, 0)`, and the solution is locally unique (`eqOn_of_locally_unique`). A finite subcover gives the uniform time.
-/

open Set Filter
open scoped ContDiff Matrix Topology Manifold

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]

/-- The local reparametrization read off a chart gauge `ζ`. -/
private abbrev glA (ζ : M → ℝ × 𝔼 → 𝔼) (α : M) (t : ℝ) (x : M) : M :=
  (chart 𝔼 α).symm (ζ α (t, chart 𝔼 α x))

/-- The domain in `M` of the gauge of the chart at `α`. -/
private abbrev gDom (B : M → Set 𝔼) (α : M) : Set M := (chart 𝔼 α).source ∩ chart 𝔼 α ⁻¹' B α

/-- Covectors of the chart at `α'` at `x`, read in the chart at `α`. -/
private abbrev gLA (α' α x : M) (η : 𝔼 →L[ℝ] ℝ) : 𝔼 →L[ℝ] ℝ :=
  η.comp (ContinuousLinearMap.inverse (fderiv ℝ (transition 𝔼 α' α) (chart 𝔼 α' x)))

theorem transition_chartAK {β α x : M} (hβ : x ∈ (chart 𝔼 β).source) :
    transition 𝔼 β α (chart 𝔼 β x) = chart 𝔼 α x := by
  simp only [transition, Function.comp_apply]
  rw [(chart 𝔼 β).left_inv hβ]

theorem chart_mem_overlapAK {β α x : M} (hβ : x ∈ (chart 𝔼 β).source)
    (hα : x ∈ (chart 𝔼 α).source) : chart 𝔼 β x ∈ overlap 𝔼 β α := by
  refine ⟨(chart 𝔼 β).map_source hβ, ?_⟩
  rw [mem_preimage, (chart 𝔼 β).left_inv hβ]
  exact hα

/-- The cotangent lift of the change of chart, on `graphPt`. -/
theorem cotW_graphPt {β α x : M} (hβ : x ∈ (chart 𝔼 β).source) (η : 𝔼 →L[ℝ] ℝ) :
    cotW β α (graphPt (chart 𝔼 β x) η) = graphPt (chart 𝔼 α x) (gLA β α x η) := by
  have h1 : fromW (graphPt (chart 𝔼 β x) η) = (chart 𝔼 β x, η) := fromW_toW (chart 𝔼 β x, η)
  show toW (cotLift (transition 𝔼 β α) (fromW (graphPt (chart 𝔼 β x) η))) = _
  rw [h1]
  show graphPt (transition 𝔼 β α (chart 𝔼 β x)) (η.comp _) = _
  rw [transition_chartAK hβ]

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] [CompactSpace M] [T2Space M]

/-- **The global gauge.** A smooth family `Γ` of maps `M → N` with `Γ 0 = F` is, for a short time and after a
reparametrization `ψ_t` of `M`, a section in the Weinstein coordinates of `F`. -/
theorem exists_global_gaugeAK (hdim : Fintype.card ι = n + n)
    {A : AKMfd ι N} {F : M → N} {D : CotDarboux n M}
    {Ψ : M → EuclideanSpace ℝ (Fin n ⊕ Fin n) → N}
    (hD : IsCotDarboux D) (hΨ : IsWeinsteinFamily A F D Ψ)
    {T : ℝ} (hT : 0 < T) {Γ : ℝ → M → N}
    (hc : ContinuousOn (fun q : ℝ × M => Γ q.1 q.2) (Icc 0 T ×ˢ univ))
    (hsm : ∀ α p, ContDiffOn ℝ ∞ (flowRepAK (n := n) (ι := ι) Γ α p)
      (flowDomAK (n := n) (ι := ι) T Γ α p))
    (hΓ0 : Γ 0 = F) :
    ∃ δ, 0 < δ ∧ δ ≤ T ∧ ∃ ψ : ℝ → M → M,
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, 𝔼) ∞ (fun q : ℝ × M => ψ q.1 q.2) (Icc 0 δ ×ˢ univ) ∧
      (∀ x, ψ 0 x = x) ∧
      ∀ x : M, ∃ (α : M) (B : Set 𝔼) (ξ : ℝ × 𝔼 → (𝔼 →L[ℝ] ℝ)), IsOpen B ∧ B ⊆ (chart 𝔼 α).target ∧
        x ∈ (chart 𝔼 α).source ∧ chart 𝔼 α x ∈ B ∧ ContDiffOn ℝ ∞ ξ (Icc 0 δ ×ˢ B) ∧
        (∀ y ∈ B, ξ (0, y) = 0) ∧
        ∀ t ∈ Icc (0 : ℝ) δ, ∀ y ∈ B, ψ t ((chart 𝔼 α).symm y) ∈ (chart 𝔼 α).source ∧
          graphPt y (ξ (t, y)) ∈ D.O α ∧
          Γ t (ψ t ((chart 𝔼 α).symm y)) = Ψ α (graphPt y (ξ (t, y))) := by
  classical
  have hloc := fun α : M => exists_local_gauge_chartAK hdim hD hΨ hT hc hsm hΓ0 α
  choose ε hε hεT B hBo hB0 hBU ζ ξ O A hO hA hAQ hζ hξ h0 hsol huniq using hloc
  have hDo : ∀ α, IsOpen (gDom B α) := fun α =>
    (continuousOn_extChartAt (I := 𝓘(ℝ, 𝔼)) α).isOpen_inter_preimage
      (isOpen_extChartAt_source (I := 𝓘(ℝ, 𝔼)) α) (hBo α)
  have hDα : ∀ α, α ∈ gDom B α := fun α => ⟨mem_extChartAt_source (I := 𝓘(ℝ, 𝔼)) α, hB0 α⟩
  have hloc0 : ∀ β x, x ∈ gDom B β → glA ζ β 0 x = x := by
    intro β x hx
    show (chart 𝔼 β).symm (ζ β (0, chart 𝔼 β x)) = x
    rw [(h0 β _ hx.2).1, (chart 𝔼 β).left_inv hx.1]
  -- two local gauges agree on the overlap of their domains
  have hagree : ∀ α α' x, x ∈ gDom B α → x ∈ gDom B α' → ∀ m : ℝ, m ≤ ε α → m ≤ ε α' →
      ∀ t ∈ Icc (0 : ℝ) m, glA ζ α t x = glA ζ α' t x := by
    intro α α' x hx hx' m hmα hmα' t ht
    have hcl : ∀ β, x ∈ gDom B β → m ≤ ε β →
        ContinuousOn (fun s : ℝ => glA ζ β s x) (Icc 0 m) ∧
        ContinuousOn (fun s : ℝ => ξ β (s, chart 𝔼 β x)) (Icc 0 m) := by
      intro β hβ hmβ
      have hin : MapsTo (fun s : ℝ => (s, chart 𝔼 β x)) (Icc 0 m) (Icc 0 (ε β) ×ˢ B β) :=
        fun s hs => ⟨⟨hs.1, hs.2.trans hmβ⟩, hβ.2⟩
      have hpair : ContinuousOn (fun s : ℝ => (s, chart 𝔼 β x)) (Icc 0 m) :=
        (continuous_id.prodMk continuous_const).continuousOn
      have hz := (hζ β).continuousOn.comp hpair hin
      refine ⟨?_, (hξ β).continuousOn.comp hpair hin⟩
      exact (continuousOn_extChartAt_symm (I := 𝓘(ℝ, 𝔼)) β).comp hz
        (fun s hs => (hsol β s ⟨hs.1, hs.2.trans hmβ⟩ _ hβ.2).1)
    have hL : Continuous (gLA (n := n) α' α x) := continuous_id.clm_comp continuous_const
    have hc₁ : ContinuousOn (fun s : ℝ => ((s, glA ζ α s x, ξ α (s, chart 𝔼 α x)) :
        ℝ × M × (𝔼 →L[ℝ] ℝ))) (Icc 0 m) :=
      continuousOn_id.prodMk ((hcl α hx hmα).1.prodMk (hcl α hx hmα).2)
    have hc₂ : ContinuousOn (fun s : ℝ => ((s, glA ζ α' s x, gLA α' α x (ξ α' (s, chart 𝔼 α' x))) :
        ℝ × M × (𝔼 →L[ℝ] ℝ))) (Icc 0 m) :=
      continuousOn_id.prodMk ((hcl α' hx' hmα').1.prodMk (hL.comp_continuousOn (hcl α' hx' hmα').2))
    have key := eqOn_of_locally_unique hc₁ hc₂ ?_ ?_ ht
    · have h := congrArg (fun p : ℝ × M × (𝔼 →L[ℝ] ℝ) => p.2.1) key
      exact h
    · intro t₀ ht₀
      have h1 := hsol α t₀ ⟨ht₀.1, ht₀.2.trans hmα⟩ _ hx.2
      have hp₀ : glA ζ α t₀ x ∈ (chart 𝔼 α).source := (chart 𝔼 α).map_target h1.1
      have hcp₀ : chart 𝔼 α (glA ζ α t₀ x) = ζ α (t₀, chart 𝔼 α x) := (chart 𝔼 α).right_inv h1.1
      refine ⟨{p : ℝ × M × (𝔼 →L[ℝ] ℝ) | p.2.1 ∈ (chart 𝔼 α).source ∧
        (p.1, chart 𝔼 α p.2.1) ∈ O α ∧ (chart 𝔼 α x, p.2.2) ∈ A α}, ?_, ?_⟩
      · have e1 : ∀ᶠ p : ℝ × M × (𝔼 →L[ℝ] ℝ) in 𝓝 (t₀, glA ζ α t₀ x, ξ α (t₀, chart 𝔼 α x)),
            p.2.1 ∈ (chart 𝔼 α).source :=
          (continuous_fst.comp continuous_snd).continuousAt.eventually_mem
            ((isOpen_extChartAt_source (I := 𝓘(ℝ, 𝔼)) α).mem_nhds hp₀)
        have hch : ContinuousAt (chart 𝔼 α) (glA ζ α t₀ x) :=
          (continuousOn_extChartAt (I := 𝓘(ℝ, 𝔼)) α).continuousAt
            ((isOpen_extChartAt_source (I := 𝓘(ℝ, 𝔼)) α).mem_nhds hp₀)
        have hc : ContinuousAt (fun p : ℝ × M × (𝔼 →L[ℝ] ℝ) => (p.1, chart 𝔼 α p.2.1))
            (t₀, glA ζ α t₀ x, ξ α (t₀, chart 𝔼 α x)) :=
          continuousAt_fst.prodMk (ContinuousAt.comp (g := chart 𝔼 α)
            (f := fun p : ℝ × M × (𝔼 →L[ℝ] ℝ) => p.2.1) hch
            (continuous_fst.comp continuous_snd).continuousAt)
        have e2 : ∀ᶠ p : ℝ × M × (𝔼 →L[ℝ] ℝ) in 𝓝 (t₀, glA ζ α t₀ x, ξ α (t₀, chart 𝔼 α x)),
            (p.1, chart 𝔼 α p.2.1) ∈ O α := by
          refine hc.eventually_mem ((hO α).mem_nhds ?_)
          show (t₀, chart 𝔼 α (glA ζ α t₀ x)) ∈ O α
          rw [hcp₀]
          exact h1.2.1
        have e3 : ∀ᶠ p : ℝ × M × (𝔼 →L[ℝ] ℝ) in 𝓝 (t₀, glA ζ α t₀ x, ξ α (t₀, chart 𝔼 α x)),
            (chart 𝔼 α x, p.2.2) ∈ A α :=
          (continuous_const.prodMk (continuous_snd.comp continuous_snd)).continuousAt.eventually_mem
            ((hA α).mem_nhds h1.2.2.1)
        filter_upwards [e1, e2, e3] with p a b c using ⟨a, b, c⟩
      · rintro s hs - ⟨hs2src, hs2O, hs2A⟩
        have hs2src' : glA ζ α' s x ∈ (chart 𝔼 α).source := hs2src
        have hs2O' : (s, chart 𝔼 α (glA ζ α' s x)) ∈ O α := hs2O
        have hs2A' : (chart 𝔼 α x, gLA α' α x (ξ α' (s, chart 𝔼 α' x))) ∈ A α := hs2A
        have hsα : s ∈ Icc (0 : ℝ) (ε α) := ⟨hs.1, hs.2.trans hmα⟩
        have g2 := hsol α' s ⟨hs.1, hs.2.trans hmα'⟩ _ hx'.2
        have hO1 : graphPt (chart 𝔼 α' x) (ξ α' (s, chart 𝔼 α' x)) ∈ D.O α' :=
          hAQ α' _ g2.2.2.1
        have hO2 : cotW α' α (graphPt (chart 𝔼 α' x) (ξ α' (s, chart 𝔼 α' x))) ∈ D.O α := by
          rw [cotW_graphPt hx'.1]
          exact hAQ α _ hs2A'
        have hfW : fromW (graphPt (chart 𝔼 α' x) (ξ α' (s, chart 𝔼 α' x))) =
            (chart 𝔼 α' x, ξ α' (s, chart 𝔼 α' x)) :=
            fromW_toW (n := n) (chart 𝔼 α' x, ξ α' (s, chart 𝔼 α' x))
        have hov : (fromW (graphPt (chart 𝔼 α' x) (ξ α' (s, chart 𝔼 α' x)))).1 ∈ overlap 𝔼 α' α := by
          rw [hfW]
          exact chart_mem_overlapAK hx'.1 hx.1
        have a3 := hΨ.compat α' α (graphPt (chart 𝔼 α' x) (ξ α' (s, chart 𝔼 α' x)))
          ⟨hO1, hov, hO2⟩
        have hchain : Γ s ((chart 𝔼 α).symm (chart 𝔼 α (glA ζ α' s x))) =
            Ψ α (graphPt (chart 𝔼 α x) (gLA α' α x (ξ α' (s, chart 𝔼 α' x)))) := by
          rw [(chart 𝔼 α).left_inv hs2src']
          have a2 : Γ s (glA ζ α' s x) =
              Ψ α' (graphPt (chart 𝔼 α' x) (ξ α' (s, chart 𝔼 α' x))) := g2.2.2.2
          rw [a2, ← a3, cotW_graphPt hx'.1]
        obtain ⟨u1, u2⟩ := huniq α s hsα _ hx.2 _ _ hs2O' hs2A' hchain
        have hpp : glA ζ α s x = glA ζ α' s x := by
          show (chart 𝔼 α).symm (ζ α (s, chart 𝔼 α x)) = _
          rw [← u1, (chart 𝔼 α).left_inv hs2src']
        show ((s, glA ζ α s x, ξ α (s, chart 𝔼 α x)) : ℝ × M × (𝔼 →L[ℝ] ℝ)) =
          (s, glA ζ α' s x, gLA α' α x (ξ α' (s, chart 𝔼 α' x)))
        rw [hpp, u2]
    · show ((0, glA ζ α 0 x, ξ α (0, chart 𝔼 α x)) : ℝ × M × (𝔼 →L[ℝ] ℝ)) =
        (0, glA ζ α' 0 x, gLA α' α x (ξ α' (0, chart 𝔼 α' x)))
      rw [hloc0 α x hx, hloc0 α' x hx', (h0 α _ hx.2).2, (h0 α' _ hx'.2).2]
      show ((0, x, 0) : ℝ × M × (𝔼 →L[ℝ] ℝ)) = (0, x, (0 : 𝔼 →L[ℝ] ℝ).comp _)
      rw [ContinuousLinearMap.zero_comp]
  -- a finite subcover and a uniform time
  have hmin : ∀ S : Finset M, ∃ δ, 0 < δ ∧ δ ≤ T ∧ ∀ k ∈ S, δ ≤ ε k := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨T, hT, le_rfl, by simp⟩
    | insert a s ha ih =>
      obtain ⟨δ, h1, h2, h3⟩ := ih
      refine ⟨min δ (ε a), lt_min h1 (hε a), (min_le_left _ _).trans h2, ?_⟩
      intro k hk
      rcases Finset.mem_insert.1 hk with hka | hk
      · rw [hka]
        exact min_le_right _ _
      · exact (min_le_left _ _).trans (h3 k hk)
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (gDom B) hDo
    (fun x _ => mem_iUnion.2 ⟨x, hDα x⟩)
  obtain ⟨δ, hδ, hδT, hδS⟩ := hmin S
  have hcov : ∀ x : M, ∃ k, k ∈ S ∧ x ∈ gDom B k := fun x => by
    have h := hS (mem_univ x)
    simp only [mem_iUnion] at h
    obtain ⟨k, hk, hxk⟩ := h
    exact ⟨k, hk, hxk⟩
  choose k hkS hkD using hcov
  have hψeq : ∀ α ∈ S, ∀ x ∈ gDom B α, ∀ t ∈ Icc (0 : ℝ) δ, glA ζ (k x) t x = glA ζ α t x :=
    fun α hα x hx t ht => hagree (k x) α x (hkD x) hx δ (hδS _ (hkS x)) (hδS α hα) t ht
  have hsm' : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, 𝔼) ∞
      (fun q : ℝ × M => glA ζ (k q.2) q.1 q.2) (Icc 0 δ ×ˢ univ) := by
    rintro ⟨t, x⟩ hq
    have hδα : δ ≤ ε (k x) := hδS _ (hkS x)
    have c1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, ℝ × 𝔼) ∞
        (fun q : ℝ × M => ((q.1, chart 𝔼 (k x) q.2) : ℝ × 𝔼)) (Icc 0 δ ×ˢ gDom B (k x)) := by
      have ca : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => q.1)
          (Icc 0 δ ×ˢ gDom B (k x)) := contMDiffOn_fst
      have cb : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, 𝔼) ∞ (fun q : ℝ × M => chart 𝔼 (k x) q.2)
          (Icc 0 δ ×ˢ gDom B (k x)) :=
        ContMDiffOn.comp (g := chart 𝔼 (k x)) (f := fun q : ℝ × M => q.2)
          (t := (chart 𝔼 (k x)).source)
          (by rw [extChartAt_source]; exact contMDiffOn_extChartAt) contMDiffOn_snd
          (fun q hq => hq.2.1)
      exact ca.prodMk_space cb
    have c2 : ContMDiffOn 𝓘(ℝ, ℝ × 𝔼) 𝓘(ℝ, 𝔼) ∞ (ζ (k x)) (Icc 0 δ ×ˢ B (k x)) :=
      contMDiffOn_iff_contDiffOn.mpr
        ((hζ (k x)).mono (prod_mono (Icc_subset_Icc_right hδα) subset_rfl))
    have c3 := ContMDiffOn.comp (g := ζ (k x))
      (f := fun q : ℝ × M => ((q.1, chart 𝔼 (k x) q.2) : ℝ × 𝔼)) c2 c1 (fun q hq => ⟨hq.1, hq.2.2⟩)
    have c4 := ContMDiffOn.comp (g := (chart 𝔼 (k x)).symm)
      (f := fun q : ℝ × M => ζ (k x) (q.1, chart 𝔼 (k x) q.2))
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, 𝔼)) (k x)) c3
      (fun q hq => (hsol (k x) q.1 ⟨hq.1.1, hq.1.2.trans hδα⟩ _ hq.2.2).1)
    have c5 : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, 𝔼) ∞
        (fun q : ℝ × M => glA ζ (k q.2) q.1 q.2) (Icc 0 δ ×ˢ gDom B (k x)) (t, x) :=
      (c4 (t, x) ⟨hq.1, hkD x⟩).congr
        (fun q hq' => hψeq (k x) (hkS x) q.2 hq'.2 q.1 hq'.1)
        (hψeq (k x) (hkS x) x (hkD x) t hq.1)
    refine c5.mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨univ ×ˢ gDom B (k x),
      isOpen_univ.prod (hDo (k x)), ⟨mem_univ _, hkD x⟩, fun p hp => ⟨hp.2.1, hp.1.2⟩⟩)
  refine ⟨δ, hδ, hδT, fun t x => glA ζ (k x) t x, hsm', fun x => hloc0 (k x) x (hkD x), fun x => ?_⟩
  refine ⟨k x, B (k x), ξ (k x), hBo _, hBU _, (hkD x).1, (hkD x).2,
    (hξ _).mono (prod_mono (Icc_subset_Icc_right (hδS _ (hkS x))) subset_rfl),
    fun y hy => (h0 _ y hy).2, fun t ht y hy => ?_⟩
  have g := hsol (k x) t ⟨ht.1, ht.2.trans (hδS _ (hkS x))⟩ y hy
  have hyt : y ∈ (chart 𝔼 (k x)).target := hBU _ hy
  have hyD : (chart 𝔼 (k x)).symm y ∈ gDom B (k x) := by
    refine ⟨(chart 𝔼 (k x)).map_target hyt, ?_⟩
    show chart 𝔼 (k x) ((chart 𝔼 (k x)).symm y) ∈ B (k x)
    rw [(chart 𝔼 (k x)).right_inv hyt]
    exact hy
  have e : glA ζ (k ((chart 𝔼 (k x)).symm y)) t ((chart 𝔼 (k x)).symm y) =
      (chart 𝔼 (k x)).symm (ζ (k x) (t, y)) := by
    rw [hψeq (k x) (hkS x) _ hyD t ht]
    show (chart 𝔼 (k x)).symm (ζ (k x) (t, chart 𝔼 (k x) ((chart 𝔼 (k x)).symm y))) = _
    rw [(chart 𝔼 (k x)).right_inv hyt]
  refine ⟨?_, hAQ _ _ g.2.2.1, ?_⟩
  · show glA ζ (k ((chart 𝔼 (k x)).symm y)) t ((chart 𝔼 (k x)).symm y) ∈ (chart 𝔼 (k x)).source
    rw [e]
    exact (chart 𝔼 (k x)).map_target g.1
  · show Γ t (glA ζ (k ((chart 𝔼 (k x)).symm y)) t ((chart 𝔼 (k x)).symm y)) = _
    rw [e]
    exact g.2.2.2

/-- info: 'CWFlow.AK.exists_global_gaugeAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_global_gaugeAK

end CWFlow.AK
