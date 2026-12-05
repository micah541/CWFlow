import CWFlow.Extension.GraphRadius

/-!
# The graph radius theorem with an off-centre start and a properness hypothesis (tier 3, P14g, part 1)

The tier-1 files `Extension/GraphRadiusLift.lean` and `Extension/GraphRadius.lean` start the radial lift at a
point `p` with `F p = y₀` and exactly horizontal tangent plane, and use compactness of `M` only to see that
the set `K` of partial lifts is compact.  Here:

* the start is *off-centre*: `horC U y₀ (F p) = 0`, `‖verC J U y₀ (F p)‖ ≤ b₀`,
  `‖slopeZ J U (dFq ι F p)‖ ≤ a₀`, with `horCL ∘ dFq p` injective;
* compactness of `M` is replaced by the hypothesis that the set
  `{q | ‖horC U y₀ (F q)‖ ≤ 6 ∧ ‖verC J U y₀ (F q)‖ ≤ 1}` is compact.

Everything else is reused from tier 1 by import.  The conclusions are those of `graph_radius`, with
`‖gradE φ x‖ ≤ b₀ + 6 c₀` in place of `6 c₀`.

* `norm_lt_of_deriv_le_Ico_off`, `grf_mvt_off`: the one-dimensional lemmas with a nonzero value at `0`;
* `grf_apriori_off`, `exists_radial_section_off`: the a priori estimate and the radial section;
* `graph_radius_off`: the final statement.
-/

open Metric Set Filter
open CWFlow.Interp
open scoped ContDiff Manifold Topology RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace CWFlow.Extension

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (ι : EuclideanSpace ℝ (Fin n) ≃L[ℝ] E)
  {J : V →L[ℝ] V} {U : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] V} {y₀ : V} {F : M → V}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-! ### One-dimensional lemmas with a nonzero value at `0` -/

theorem norm_lt_of_deriv_le_Ico_off {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {b a c a₀ : ℝ} (ha : 0 ≤ a) (hc : 0 < c) {u : ℝ → W} (hcont : ContinuousOn u (Set.Ico 0 b))
    (hder : ∀ s ∈ Set.Ioo 0 b, ∃ u' : W, HasDerivAt u u' s ∧
      (‖u s‖ ≤ c → ‖u'‖ ≤ a * (1 + ‖u s‖ ^ 2) ^ ((3 : ℝ) / 2)))
    (h0 : ‖u 0‖ ≤ a₀) (hsmall : a₀ + b * (a * (1 + c ^ 2) ^ ((3 : ℝ) / 2)) < c) :
    ∀ s ∈ Set.Ico 0 b, ‖u s‖ < c := by
  intro s0 hs0
  by_contra hcon
  push Not at hcon
  choose! u' hu' using hder
  have hb0 : 0 < b := lt_of_le_of_lt hs0.1 hs0.2
  have hKnn : 0 ≤ b * (a * (1 + c ^ 2) ^ ((3 : ℝ) / 2)) := by positivity
  have ha0c : a₀ < c := by linarith
  set S : Set ℝ := Set.Icc 0 s0 ∩ (fun t => ‖u t‖) ⁻¹' Set.Ici c with hS
  have hsub : Set.Icc 0 s0 ⊆ Set.Ico 0 b := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hs0.2⟩
  have hSc : IsClosed S :=
    (hcont.mono hsub).norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hsS : s0 ∈ S := ⟨⟨hs0.1, le_rfl⟩, hcon⟩
  have hSb : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  have hts : sInf S ∈ S := hSc.csInf_mem ⟨s0, hsS⟩ hSb
  set ts := sInf S with hts_def
  have hts01 : ts ∈ Set.Icc 0 s0 := hts.1
  have hts_c : c ≤ ‖u ts‖ := hts.2
  have hlt : ∀ t ∈ Set.Ico 0 ts, ‖u t‖ < c := by
    intro t ht
    by_contra h
    push Not at h
    have : ts ≤ t := csInf_le hSb ⟨⟨ht.1, ht.2.le.trans hts01.2⟩, h⟩
    exact absurd ht.2 (not_lt.2 this)
  have hts_pos : 0 < ts := by
    rcases hts01.1.eq_or_lt with h | h
    · exfalso
      have : ‖u ts‖ ≤ a₀ := by rw [← h]; exact h0
      linarith
    · exact h
  have htsb : ts < b := lt_of_le_of_lt hts01.2 hs0.2
  set K : ℝ := a * (1 + c ^ 2) ^ ((3 : ℝ) / 2) with hK_def
  have hK : 0 ≤ K := by positivity
  have hmain : ∀ ε > 0, c ≤ a₀ + K * ts + ε := by
    intro ε hε
    obtain ⟨δ, hδ, hδε⟩ := Metric.continuousWithinAt_iff.1 (hcont 0 ⟨le_rfl, hb0⟩) ε hε
    set d := min (δ / 2) (ts / 2) with hd
    have hd0 : 0 < d := by positivity
    have hdts : d < ts := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hdδ : d < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hdb : d ∈ Set.Ico 0 b := ⟨hd0.le, by linarith⟩
    have h1 := hδε hdb (by simpa [Real.dist_eq, abs_of_pos hd0] using hdδ)
    have h1' : ‖u d‖ ≤ a₀ + ε := by
      have := norm_le_norm_add_norm_sub' (u d) (u 0)
      rw [dist_eq_norm] at h1
      linarith [norm_sub_rev (u d) (u 0)]
    have hI : Set.Icc d ts ⊆ Set.Ico 0 b := fun t ht => ⟨hd0.le.trans ht.1, by linarith [ht.2]⟩
    have hmv := norm_image_sub_le_of_norm_deriv_right_le_segment (f := u) (a := d) (b := ts)
      (f' := u') (C := K) (hcont.mono hI)
      (fun t ht => (hu' t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1.hasDerivWithinAt)
      (fun t ht => by
        have ht0 : t ∈ Set.Ico 0 ts := ⟨by linarith [ht.1], ht.2⟩
        have h2 := (hu' t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2 (hlt t ht0).le
        refine h2.trans ?_
        rw [hK_def]
        have : ‖u t‖ ≤ c := (hlt t ht0).le
        gcongr) ts ⟨hdts.le, le_rfl⟩
    have h3 : ‖u ts‖ ≤ ‖u d‖ + ‖u ts - u d‖ := by
      have := norm_add_le (u d) (u ts - u d)
      simpa using this
    have h4 : K * (ts - d) ≤ K * ts := by nlinarith
    linarith
  have hc' : c ≤ a₀ + K * ts := le_of_forall_pos_le_add fun ε hε => by
    have := hmain ε hε
    linarith
  have : K * ts ≤ K * b := by gcongr
  nlinarith

theorem grf_mvt_off {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {w : ℝ → W} {b C b₀ : ℝ}
    (hb : 0 < b) (hcont : ContinuousOn w (Ico 0 b))
    (hder : ∀ s ∈ Ioo 0 b, ∃ w' : W, HasDerivAt w w' s ∧ ‖w'‖ ≤ C) (h0 : ‖w 0‖ ≤ b₀) :
    ∀ s ∈ Ico 0 b, ‖w s‖ ≤ b₀ + C * s := by
  intro s hs
  rcases hs.1.eq_or_lt with h | hpos
  · rw [← h]; simpa using h0
  choose! w' hw' using hder
  have hlim : Tendsto (fun ε => ‖w ε‖ + C * s) (𝓝[>] 0) (𝓝 (‖w 0‖ + C * s)) := by
    have h1 : ContinuousWithinAt w (Ioi 0) 0 :=
      (hcont 0 ⟨le_rfl, hb⟩).mono_of_mem_nhdsWithin
        (mem_of_superset (Ioo_mem_nhdsGT hb) fun t ht => ⟨ht.1.le, ht.2⟩)
    have h2 : Tendsto (fun ε => ‖w ε‖) (𝓝[>] 0) (𝓝 ‖w 0‖) :=
      (continuous_norm.tendsto _).comp h1
    exact h2.add_const (C * s)
  have hmain : ‖w s‖ ≤ ‖w 0‖ + C * s := ge_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
    have hI : Icc ε s ⊆ Ico 0 b := fun t ht => ⟨hε.1.le.trans ht.1, lt_of_le_of_lt ht.2 hs.2⟩
    have hmv := norm_image_sub_le_of_norm_deriv_right_le_segment (f := w) (a := ε) (b := s)
      (f' := w') (C := C) (hcont.mono hI)
      (fun t ht => (hw' t ⟨hε.1.trans_le ht.1, lt_of_lt_of_le ht.2 hs.2.le⟩).1.hasDerivWithinAt)
      (fun t ht => (hw' t ⟨hε.1.trans_le ht.1, lt_of_lt_of_le ht.2 hs.2.le⟩).2) s
      ⟨hε.2.le, le_rfl⟩
    have h3 : ‖w s‖ ≤ ‖w ε‖ + ‖w s - w ε‖ := by
      have := norm_add_le (w ε) (w s - w ε)
      simpa using this
    have hC : 0 ≤ C := by
      have := (hw' (s / 2) ⟨by linarith, by linarith [hs.2]⟩).2
      exact (norm_nonneg _).trans this
    nlinarith [mul_nonneg hC hε.1.le])
  linarith

/-! ### The a priori estimate -/

theorem grf_apriori_off (hJi : ∀ u v : V, ⟪J u, J v⟫ = ⟪u, v⟫) (hJJ : ∀ v : V, J (J v) = -v)
    (hU : IsLagFrame J U) [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2 * n)
    (hF : IsLagImm ι J F) {c₀ c₁ a₀ b₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 ≤ c₁) (ha₀ : 0 ≤ a₀)
    (hsmall : a₀ + 6 * (c₁ * (1 + c₀ ^ 2) ^ ((3 : ℝ) / 2)) < c₀)
    (hA : ∀ z : M, ∀ y ∈ chartDomE ι z, aNormSq J (F ∘ chartInv ι z) y ≤ c₁ ^ 2)
    {p : M} (hu0 : ‖slopeZ J U (dFq ι F p)‖ ≤ a₀) (hw0 : ‖verC J U y₀ (F p)‖ ≤ b₀)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ < 6) {b : ℝ} (hb : b ∈ Ioc (0 : ℝ) 1) {γ : ℝ → M}
    (hc : ContinuousOn γ (Ico 0 b)) (h0 : γ 0 = p)
    (hl : ∀ s ∈ Ico 0 b, γ s ∈ goodSet ι J U y₀ F 6 ∧ horC U y₀ (F (γ s)) = s • v) :
    ∀ s ∈ Ico 0 b, ‖slopeZ J U (dFq ι F (γ s))‖ < c₀ ∧
      ‖verC J U y₀ (F (γ s))‖ ≤ b₀ + 6 * c₀ * s := by
  have hb0 : 0 < b := hb.1
  have key : ∀ s₁ ∈ Ico 0 b, ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ ∧
      ∀ᶠ s in 𝓝[Ico 0 b] s₁,
      slopeZ J U (dFq ι F (γ s)) = jet 2 φ (s • v) ∧ verC J U y₀ (F (γ s)) = gradE φ (s • v) ∧
      ‖jet 3 φ (s • v)‖ ^ 2 ≤ (1 + ‖jet 2 φ (s • v)‖ ^ 2) ^ 3 * c₁ ^ 2 :=
    fun s₁ hs₁ => grf_local ι hJi hJJ hU hdim hF hA (hc s₁ hs₁) (hl s₁ hs₁).1
      (fun s hs => (hl s hs).2)
  have key' : ∀ s₁ ∈ Ioo 0 b, ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ ∧
      ∀ᶠ s in 𝓝 s₁,
      slopeZ J U (dFq ι F (γ s)) = jet 2 φ (s • v) ∧ verC J U y₀ (F (γ s)) = gradE φ (s • v) ∧
      ‖jet 3 φ (s • v)‖ ^ 2 ≤ (1 + ‖jet 2 φ (s • v)‖ ^ 2) ^ 3 * c₁ ^ 2 := by
    intro s₁ hs₁
    obtain ⟨φ, hφ, ev⟩ := key s₁ ⟨hs₁.1.le, hs₁.2⟩
    exact ⟨φ, hφ, by rwa [nhdsWithin_eq_nhds.2 (Ico_mem_nhds hs₁.1 hs₁.2)] at ev⟩
  have hucont : ContinuousOn (fun s => slopeZ J U (dFq ι F (γ s))) (Ico 0 b) := by
    intro s₁ hs₁
    obtain ⟨φ, hφ, ev⟩ := key s₁ hs₁
    have hcont : ContinuousAt (fun s : ℝ => jet 2 φ (s • v)) s₁ :=
      ((contDiff_jet hφ 2).continuous.comp (continuous_id.smul continuous_const)).continuousAt
    exact hcont.continuousWithinAt.congr_of_eventuallyEq (ev.mono fun s h => h.1)
      (ev.self_of_nhdsWithin hs₁).1
  have hwcont : ContinuousOn (fun s => verC J U y₀ (F (γ s))) (Ico 0 b) := by
    intro s₁ hs₁
    obtain ⟨φ, hφ, ev⟩ := key s₁ hs₁
    have hcont : ContinuousAt (fun s : ℝ => gradE φ (s • v)) s₁ :=
      ((contDiff_gradE hφ).continuous.comp (continuous_id.smul continuous_const)).continuousAt
    exact hcont.continuousWithinAt.congr_of_eventuallyEq (ev.mono fun s h => h.2.1)
      (ev.self_of_nhdsWithin hs₁).2.1
  have hu0' : ‖slopeZ J U (dFq ι F (γ 0))‖ ≤ a₀ := by rw [h0]; exact hu0
  have hw0' : ‖verC J U y₀ (F (γ 0))‖ ≤ b₀ := by rw [h0]; exact hw0
  have hderu : ∀ s ∈ Ioo 0 b, ∃ u' : Z n 2,
      HasDerivAt (fun s => slopeZ J U (dFq ι F (γ s))) u' s ∧
      (‖slopeZ J U (dFq ι F (γ s))‖ ≤ c₀ →
        ‖u'‖ ≤ 6 * c₁ * (1 + ‖slopeZ J U (dFq ι F (γ s))‖ ^ 2) ^ ((3 : ℝ) / 2)) := by
    intro s hs
    obtain ⟨φ, hφ, ev⟩ := key' s hs
    refine ⟨fderiv ℝ (jet 2 φ) (s • v) v, ?_, ?_⟩
    · have h1 : HasFDerivAt (jet 2 φ) (fderiv ℝ (jet 2 φ) (s • v)) (s • v) :=
        ((contDiff_jet hφ 2).differentiable (by simp) _).hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => t • v) v s := by
        simpa using (hasDerivAt_id s).smul_const v
      have h3 := h1.comp_hasDerivAt s h2
      exact h3.congr_of_eventuallyEq (ev.mono fun t ht => ht.1)
    · intro _
      obtain ⟨e1, -, e3⟩ := ev.self_of_nhds
      rw [e1]
      have h3 := grf_real_le (norm_nonneg (jet 3 φ (s • v))) hc₁ e3
      calc ‖fderiv ℝ (jet 2 φ) (s • v) v‖ ≤ ‖jet 3 φ (s • v)‖ * ‖v‖ := grf_fderiv_jet2 hφ _ _
        _ ≤ ‖jet 3 φ (s • v)‖ * 6 := mul_le_mul_of_nonneg_left hv.le (norm_nonneg _)
        _ ≤ (c₁ * (1 + ‖jet 2 φ (s • v)‖ ^ 2) ^ ((3 : ℝ) / 2)) * 6 :=
          mul_le_mul_of_nonneg_right h3 (by norm_num)
        _ = 6 * c₁ * (1 + ‖jet 2 φ (s • v)‖ ^ 2) ^ ((3 : ℝ) / 2) := by ring
  have hsmall' : a₀ + b * (6 * c₁ * (1 + c₀ ^ 2) ^ ((3 : ℝ) / 2)) < c₀ := by
    have : b * (6 * c₁ * (1 + c₀ ^ 2) ^ ((3 : ℝ) / 2))
        ≤ 1 * (6 * c₁ * (1 + c₀ ^ 2) ^ ((3 : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_right hb.2 (by positivity)
    nlinarith
  have hlt := norm_lt_of_deriv_le_Ico_off (u := fun s => slopeZ J U (dFq ι F (γ s))) (a := 6 * c₁)
    (c := c₀) (b := b) (a₀ := a₀) (by positivity) hc₀ hucont hderu hu0' hsmall'
  have hderw : ∀ s ∈ Ioo 0 b, ∃ w' : EuclideanSpace ℝ (Fin n),
      HasDerivAt (fun s => verC J U y₀ (F (γ s))) w' s ∧ ‖w'‖ ≤ 6 * c₀ := by
    intro s hs
    obtain ⟨φ, hφ, ev⟩ := key' s hs
    refine ⟨fderiv ℝ (gradE φ) (s • v) v, ?_, ?_⟩
    · have h1 : HasFDerivAt (gradE φ) (fderiv ℝ (gradE φ) (s • v)) (s • v) :=
        ((contDiff_gradE hφ).differentiable (by simp) _).hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => t • v) v s := by
        simpa using (hasDerivAt_id s).smul_const v
      have h3 := h1.comp_hasDerivAt s h2
      exact h3.congr_of_eventuallyEq (ev.mono fun t ht => ht.2.1)
    · obtain ⟨e1, -, -⟩ := ev.self_of_nhds
      have h4 : ‖jet 2 φ (s • v)‖ < c₀ := by
        rw [← e1]; exact hlt s ⟨hs.1.le, hs.2⟩
      calc ‖fderiv ℝ (gradE φ) (s • v) v‖ ≤ ‖jet 2 φ (s • v)‖ * ‖v‖ := grf_fderiv_gradE hφ _ _
        _ ≤ c₀ * 6 := mul_le_mul h4.le hv.le (norm_nonneg _) hc₀.le
        _ = 6 * c₀ := by ring
  have hmvt := grf_mvt_off hb0 hwcont hderw hw0'
  intro s hs
  exact ⟨hlt s hs, hmvt s hs⟩

/-! ### The radial section -/

theorem exists_radial_section_off [T2Space M]
    (hJi : ∀ u v : V, ⟪J u, J v⟫ = ⟪u, v⟫) (hJJ : ∀ v : V, J (J v) = -v) (hU : IsLagFrame J U)
    [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2 * n) (hF : IsLagImm ι J F)
    {c₀ c₁ a₀ b₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 ≤ c₁) (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀)
    (hb₀c : b₀ + 6 * c₀ < 1)
    (hsmall : a₀ + 6 * (c₁ * (1 + c₀ ^ 2) ^ ((3 : ℝ) / 2)) < c₀)
    (hA : ∀ z : M, ∀ y ∈ chartDomE ι z, aNormSq J (F ∘ chartInv ι z) y ≤ c₁ ^ 2)
    (hprop : IsCompact {q : M | ‖horC U y₀ (F q)‖ ≤ 6 ∧ ‖verC J U y₀ (F q)‖ ≤ 1})
    {p : M} (hp0 : horC U y₀ (F p) = 0) (hpinj : Function.Injective (horCL U ∘L dFq ι F p))
    (hu0 : ‖slopeZ J U (dFq ι F p)‖ ≤ a₀) (hw0 : ‖verC J U y₀ (F p)‖ ≤ b₀) :
    ∃ σ : EuclideanSpace ℝ (Fin n) → M, ContinuousOn σ (ball 0 6) ∧ σ 0 = p ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6,
        σ x ∈ goodSet ι J U y₀ F 6 ∧ horC U y₀ (F (σ x)) = x ∧
        ‖verC J U y₀ (F (σ x))‖ ≤ b₀ + 6 * c₀ ∧ ‖slopeZ J U (dFq ι F (σ x))‖ < c₀) ∧
      σ '' ball 0 6 = connectedComponentIn (goodSet ι J U y₀ F 6) p := by
  classical
  have hFc := grl_continuous_F ι hF
  have hGo : IsOpen (goodSet ι J U y₀ F 6) := isOpen_goodSet ι hF 6
  have hf : IsLocalHomeomorphOn (fun q => horC U y₀ (F q)) (goodSet ι J U y₀ F 6) :=
    isLocalHomeomorphOn_horC_goodSet ι hJi hJJ hU hdim hF 6
  have hpG : p ∈ goodSet ι J U y₀ F 6 :=
    ⟨by rw [hp0, norm_zero]; norm_num, lt_of_le_of_lt hw0 (by linarith), hpinj⟩
  have hfp : horC U y₀ (F p) = 0 := hp0
  have hmaps : MapsTo (fun q => horC U y₀ (F q)) (goodSet ι J U y₀ F 6)
      (ball (0 : EuclideanSpace ℝ (Fin n)) 6) := fun q hq => mem_ball_zero_iff.2 hq.1
  have hlift : ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6, ∃ γ : ℝ → M,
      ContinuousOn γ (Icc 0 1) ∧ γ 0 = p ∧
      ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ goodSet ι J U y₀ F 6 ∧ horC U y₀ (F (γ s)) = s • v := by
    intro v hv
    have hv' : ‖v‖ < 6 := mem_ball_zero_iff.1 hv
    set K : Set M := {q | ‖horC U y₀ (F q)‖ ≤ ‖v‖ ∧ ‖verC J U y₀ (F q)‖ ≤ b₀ + 6 * c₀ ∧
      slopeLE J U c₀ (dFq ι F q)} with hK
    have hKc : IsClosed K :=
      (isClosed_le (continuous_norm.comp (grl_continuous_horC.comp hFc)) continuous_const).inter
        ((isClosed_le (continuous_norm.comp (grl_continuous_verC.comp hFc)) continuous_const).inter
          (isClosed_slopeLE_dFq ι hF c₀))
    have hKG : K ⊆ goodSet ι J U y₀ F 6 := by
      rintro q ⟨h1, h2, h3⟩
      exact ⟨lt_of_le_of_lt h1 hv', lt_of_le_of_lt h2 hb₀c,
        injective_horCL_of_slopeLE hJi hJJ hU hdim (grf_dFq_inj ι hF q) h3⟩
    have hKsub : K ⊆ {q : M | ‖horC U y₀ (F q)‖ ≤ 6 ∧ ‖verC J U y₀ (F q)‖ ≤ 1} := by
      rintro q ⟨h1, h2, -⟩
      exact ⟨h1.trans hv'.le, h2.trans hb₀c.le⟩
    refine exists_ray_lift hGo hf hpG hfp (hprop.of_isClosed_subset hKc hKsub) hKG ?_
    intro b hb γ hc h0 hl s hs
    obtain ⟨h1, h2⟩ := grf_apriori_off ι hJi hJJ hU hdim hF hc₀ hc₁ ha₀ hsmall hA hu0 hw0 hv' hb hc h0 hl
      s hs
    have hs1 : s ≤ 1 := hs.2.le.trans hb.2
    refine ⟨?_, ?_, slopeLE_of_norm_slopeZ_le hJi hJJ hU hdim (hl s hs).1.2.2 h1.le⟩
    · rw [(hl s hs).2, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg v) hs1
    · calc ‖verC J U y₀ (F (γ s))‖ ≤ b₀ + 6 * c₀ * s := h2
        _ ≤ b₀ + 6 * c₀ * 1 := by gcongr
        _ = b₀ + 6 * c₀ := by ring
  obtain ⟨σ, hσc, hσ0, hσs, hσim⟩ := radial_lift hGo hf hpG hfp hmaps hlift
  refine ⟨σ, hσc, hσ0, fun x hx => ?_, hσim⟩
  obtain ⟨hxG, hxf⟩ := hσs x hx
  have hxn : ‖x‖ < 6 := mem_ball_zero_iff.1 hx
  set t : ℝ := 1 + (6 - ‖x‖) / 12 with ht
  have ht1 : 1 < t := by rw [ht]; linarith
  have hvx : ‖t • x‖ < 6 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [ht]
    nlinarith [norm_nonneg x]
  have hsv : ∀ s ∈ Ico (0 : ℝ) 1, s • (t • x) ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6 := by
    intro s hs
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    calc s * ‖t • x‖ ≤ 1 * ‖t • x‖ := mul_le_mul_of_nonneg_right hs.2.le (norm_nonneg _)
      _ < 6 := by linarith
  have hγc : ContinuousOn (fun s : ℝ => σ (s • (t • x))) (Ico 0 1) :=
    hσc.comp (continuous_id.smul continuous_const).continuousOn hsv
  have h0 : (fun s : ℝ => σ (s • (t • x))) 0 = p := by simpa using hσ0
  have hl : ∀ s ∈ Ico (0 : ℝ) 1, (fun s : ℝ => σ (s • (t • x))) s ∈ goodSet ι J U y₀ F 6 ∧
      horC U y₀ (F ((fun s : ℝ => σ (s • (t • x))) s)) = s • (t • x) :=
    fun s hs => hσs _ (hsv s hs)
  have ht0 : 0 < t := by linarith
  have hs1 : 1 / t ∈ Ico (0 : ℝ) 1 := ⟨by positivity, by rw [div_lt_one ht0]; exact ht1⟩
  obtain ⟨h1, h2⟩ := grf_apriori_off ι hJi hJJ hU hdim hF hc₀ hc₁ ha₀ hsmall hA hu0 hw0 hvx
    (b := 1) ⟨one_pos, le_rfl⟩ hγc h0 hl (1 / t) hs1
  have hx' : (1 / t) • (t • x) = x := by
    rw [smul_smul, one_div, inv_mul_cancel₀ ht0.ne', one_smul]
  simp only [hx'] at h1 h2
  refine ⟨hxG, hxf, ?_, h1⟩
  calc ‖verC J U y₀ (F (σ x))‖ ≤ b₀ + 6 * c₀ * (1 / t) := h2
    _ ≤ b₀ + 6 * c₀ := by
      have : 1 / t ≤ 1 := (div_le_one ht0).2 ht1.le
      nlinarith

/-! ### The theorem -/

theorem graph_radius_off [T2Space M]
    (hJi : ∀ u v : V, ⟪J u, J v⟫ = ⟪u, v⟫) (hJJ : ∀ v : V, J (J v) = -v) (hU : IsLagFrame J U)
    [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2 * n) (hF : IsLagImm ι J F)
    {c₀ c₁ a₀ b₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 ≤ c₁) (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀)
    (hb₀c : b₀ + 6 * c₀ < 1)
    (hsmall : a₀ + 6 * (c₁ * (1 + c₀ ^ 2) ^ ((3 : ℝ) / 2)) < c₀)
    (hA : ∀ z : M, ∀ y ∈ chartDomE ι z, aNormSq J (F ∘ chartInv ι z) y ≤ c₁ ^ 2)
    (hprop : IsCompact {q : M | ‖horC U y₀ (F q)‖ ≤ 6 ∧ ‖verC J U y₀ (F q)‖ ≤ 1})
    {p : M} (hp0 : horC U y₀ (F p) = 0) (hpinj : Function.Injective (horCL U ∘L dFq ι F p))
    (hu0 : ‖slopeZ J U (dFq ι F p)‖ ≤ a₀) (hw0 : ‖verC J U y₀ (F p)‖ ≤ b₀) :
    ∃ (σ : EuclideanSpace ℝ (Fin n) → M) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
      IsParam ι (ball 0 6) σ ∧ σ 0 = p ∧ ContDiffOn ℝ ∞ φ (ball 0 6) ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6,
        F (σ x) = graphX J U y₀ φ x ∧ horC U y₀ (F (σ x)) = x ∧
        ‖jet 2 φ x‖ ≤ c₀ ∧ ‖gradE φ x‖ ≤ b₀ + 6 * c₀) ∧
      ∀ ρ, 0 < ρ → ρ ≤ 6 →
        σ '' ball 0 ρ = connectedComponentIn
          {q | ‖horC U y₀ (F q)‖ < ρ ∧ ‖verC J U y₀ (F q)‖ < 1} p := by
  classical
  obtain ⟨σ, hσc, hσ0, hσb, hσim⟩ :=
    exists_radial_section_off ι hJi hJJ hU hdim hF hc₀ hc₁ ha₀ hb₀ hb₀c hsmall hA hprop hp0 hpinj hu0 hw0
  have hσG : ∀ x ∈ ball (0 : 𝔼) 6, σ x ∈ goodSet ι J U y₀ F 6 := fun x hx => (hσb x hx).1
  have hσf : ∀ x ∈ ball (0 : 𝔼) 6, horC U y₀ (F (σ x)) = x := fun x hx => (hσb x hx).2.1
  have hP : IsParam ι (ball (0 : 𝔼) 6) σ :=
    gr_isParam ι hJi hJJ hU hdim hF hσc hσG hσf hσim
  obtain ⟨h1, h2, h3⟩ := hF.comp_param ι hP
  have hfd : ∀ y ∈ ball (0 : 𝔼) 6, horCL U ∘L fderiv ℝ (F ∘ σ) y = ContinuousLinearMap.id ℝ 𝔼 := by
    intro y hy
    have hXd : DifferentiableAt ℝ (F ∘ σ) y :=
      (h1.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
    have h4 : HasFDerivAt (fun w => horC U y₀ ((F ∘ σ) w)) (horCL U ∘L fderiv ℝ (F ∘ σ) y) y :=
      (hasFDerivAt_horC ((F ∘ σ) y)).comp y hXd.hasFDerivAt
    have h5 : HasFDerivAt (fun w => horC U y₀ ((F ∘ σ) w)) (ContinuousLinearMap.id ℝ 𝔼) y :=
      (hasFDerivAt_id y).congr_of_eventuallyEq (by
        filter_upwards [isOpen_ball.mem_nhds hy] with w hw
        exact hσf w hw)
    exact h4.unique h5
  have hpinj' : ∀ y ∈ ball (0 : 𝔼) 6, Function.Injective (horCL U ∘L fderiv ℝ (F ∘ σ) y) := by
    intro y hy a b hab
    have e := hfd y hy
    rw [e] at hab
    simpa using hab
  have hinjOn : Set.InjOn (fun y => horC U y₀ ((F ∘ σ) y)) (ball (0 : 𝔼) 6) := by
    intro a ha b hb h
    have h' : horC U y₀ (F (σ a)) = horC U y₀ (F (σ b)) := h
    rw [hσf a ha, hσf b hb] at h'
    exact h'
  have hball : ball (0 : 𝔼) 6 ⊆ (fun y => horC U y₀ ((F ∘ σ) y)) '' ball (0 : 𝔼) 6 :=
    fun x hx => ⟨x, hx, hσf x hx⟩
  obtain ⟨s, φ, hsC, hsmaps, -, hsr, hφC, -, hXs⟩ :=
    exists_graph_of_proj hJi hJJ hU hdim (X := F ∘ σ) (W := ball (0 : 𝔼) 6) isOpen_ball h1 h3
      hpinj' hinjOn (c := 0) (R := 6) hball
  have hsx : ∀ x ∈ ball (0 : 𝔼) 6, s x = x := by
    intro x hx
    have e : horC U y₀ ((F ∘ σ) x) = x := hσf x hx
    have := hsr x hx (by rw [e]; exact hx)
    rwa [e] at this
  have hFσ : ∀ x ∈ ball (0 : 𝔼) 6, F (σ x) = graphX J U y₀ φ x := by
    intro x hx
    have := hXs x hx
    rw [hsx x hx] at this
    exact this
  have hjet : ∀ x ∈ ball (0 : 𝔼) 6, jet 2 φ x = slopeZ J U (dFq ι F (σ x)) := by
    intro x hx
    obtain ⟨r, s', ψ, hr, hψ, hs', hmaps', hgr, hsl', hev⟩ :=
      gr_local ι hJi hJJ hU hdim hF hσc hσG hσf hx
    rw [hsl']
    have hgrad : fderiv ℝ φ =ᶠ[𝓝 x] fderiv ℝ ψ := by
      filter_upwards [hev] with x' hx'
      obtain ⟨k1, k2, k3, k4⟩ := hx'
      have e1 : graphX J U y₀ φ x' = graphX J U y₀ ψ x' := by
        rw [← hFσ x' k2, ← hgr x' k1, ← k4]
      have e2 : gradE φ x' = gradE ψ x' :=
        calc gradE φ x' = verC J U y₀ (graphX J U y₀ φ x') := (verC_graphX hJi hJJ hU φ x').symm
          _ = verC J U y₀ (graphX J U y₀ ψ x') := by rw [e1]
          _ = gradE ψ x' := verC_graphX hJi hJJ hU ψ x'
      exact gr_fderiv_eq_of_gradE e2
    exact gr_jet2_congr hgrad
  have hbig : ∀ ρ : ℝ, ρ ≤ 6 → ball (0 : 𝔼) ρ ⊆ ball 0 6 := fun ρ hρ => ball_subset_ball hρ
  refine ⟨σ, φ, hP, hσ0, hφC, ?_, ?_⟩
  · intro x hx
    obtain ⟨hG, hf, hv, hs⟩ := hσb x hx
    have hgr : gradE φ x = verC J U y₀ (F (σ x)) := by
      rw [hFσ x hx, verC_graphX hJi hJJ hU]
    refine ⟨hFσ x hx, hf, ?_, ?_⟩
    · rw [hjet x hx]; exact hs.le
    · rw [hgr]; exact hv
  · intro ρ hρ hρ6
    have hfc : Continuous (fun q => horC U y₀ (F q)) :=
      grl_continuous_horC.comp (grl_continuous_F ι hF)
    have key := gr_component (f := fun q => horC U y₀ (F q)) (M' := M) hfc hσc hσf hP.isOpen_image
      (S := {q | ‖horC U y₀ (F q)‖ < ρ ∧ ‖verC J U y₀ (F q)‖ < 1}) hρ hρ6
      (fun q hq => hq.1) (by
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨?_, lt_of_le_of_lt (hσb x (hbig ρ hρ6 hx)).2.2.1 hb₀c⟩
        rw [hσf x (hbig ρ hρ6 hx)]
        exact mem_ball_zero_iff.1 hx)
    rw [hσ0] at key
    exact key

/-- info: 'CWFlow.Extension.graph_radius_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms graph_radius_off

end CWFlow.Extension
