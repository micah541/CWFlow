import CWFlow.AK.WeinsteinAKData

/-!
# Uniform injectivity of a smooth family with uniformly invertible derivative at `0` (tier 3, P13c)

Generic: `P` and `V` are normed spaces, `W = 𝕎 = EuclideanSpace ℝ (Fin n ⊕ Fin n)`.  `H : P → 𝕎 → V` is jointly
smooth on an open set `U`; `K ⊆ P` is compact with `(π, 0) ∈ U` and `c ‖u‖ ≤ ‖D(H π)(0) u‖` for `π ∈ K`.  Then there is
`s > 0` with `{π} × ball 0 s ⊆ U` and `H π` injective on `ball 0 s`, for all `π ∈ K`.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

section UI

variable {n : ℕ} {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

variable {Wg : Type*} [NormedAddCommGroup Wg] [NormedSpace ℝ Wg]

theorem hasFDerivAt_slice {H : P → Wg → V} {U : Set (P × Wg)} (hU : IsOpen U)
    (hH : ContDiffOn ℝ ∞ (fun z : P × Wg => H z.1 z.2) U) {π : P} {w : Wg} (hz : (π, w) ∈ U) :
    HasFDerivAt (H π) ((fderiv ℝ (fun z : P × Wg => H z.1 z.2) (π, w)).comp (ContinuousLinearMap.inr ℝ P Wg)) w :=
  (iv_diff hU hH hz).hasFDerivAt.comp w (hasFDerivAt_prodMk_right π w)

theorem fderiv_slice_apply {H : P → Wg → V} {U : Set (P × Wg)} (hU : IsOpen U)
    (hH : ContDiffOn ℝ ∞ (fun z : P × Wg => H z.1 z.2) U) {π : P} {w : Wg} (hz : (π, w) ∈ U) (u : Wg) :
    fderiv ℝ (H π) w u = fderiv ℝ (fun z : P × Wg => H z.1 z.2) (π, w) (0, u) := by
  rw [(hasFDerivAt_slice hU hH hz).fderiv]
  rfl

theorem continuousOn_dir {H : P → Wg → V} {U : Set (P × Wg)} (hU : IsOpen U)
    (hH : ContDiffOn ℝ ∞ (fun z : P × Wg => H z.1 z.2) U) (u : Wg) :
    ContinuousOn (fun z : P × Wg => fderiv ℝ (fun z' : P × Wg => H z'.1 z'.2) z (0, u)) U :=
  ((hH.fderiv_of_isOpen hU (m := ∞) (by simp)).continuousOn).clm_apply continuousOn_const

theorem exists_unif_inj {K : Set P} (hK : IsCompact K) {U : Set (P × 𝕎)} (hU : IsOpen U) (H : P → 𝕎 → V)
    (hH : ContDiffOn ℝ ∞ (fun z : P × 𝕎 => H z.1 z.2) U) (hKU : ∀ π ∈ K, (π, (0 : 𝕎)) ∈ U) {c : ℝ}
    (hc : 0 < c) (hlow : ∀ π ∈ K, ∀ u : 𝕎, c * ‖u‖ ≤ ‖fderiv ℝ (H π) 0 u‖) :
    ∃ s > 0, ∀ π ∈ K, (∀ w ∈ Metric.ball (0 : 𝕎) s, (π, w) ∈ U) ∧ Set.InjOn (H π) (Metric.ball (0 : 𝕎) s) := by
  set Dk : (Fin n ⊕ Fin n) → P × 𝕎 → V := fun k z => fderiv ℝ (fun z' : P × 𝕎 => H z'.1 z'.2) z (0, ebW k)
    with hDk
  have hcont : ∀ k, ContinuousOn (Dk k) U := fun k => continuousOn_dir hU hH _
  set U₀ : Set (P × 𝕎) := U ∩ {z | (z.1, (0 : 𝕎)) ∈ U} with hU₀
  have hU₀o : IsOpen U₀ := hU.inter (hU.preimage (continuous_fst.prodMk continuous_const))
  set φ : P × 𝕎 → ℝ := fun z => ∑ k, ‖Dk k z - Dk k (z.1, 0)‖ with hφ
  have hφc : ContinuousOn φ U₀ := by
    refine continuousOn_finset_sum _ fun k _ => ?_
    exact (((hcont k).mono inter_subset_left).sub
      ((hcont k).comp (continuous_fst.prodMk continuous_const).continuousOn (fun z hz => hz.2))).norm
  have hVo : IsOpen (U₀ ∩ φ ⁻¹' Iio (c / 2)) := hφc.isOpen_inter_preimage hU₀o isOpen_Iio
  have hsub : K ×ˢ ({0} : Set 𝕎) ⊆ U₀ ∩ φ ⁻¹' Iio (c / 2) := by
    rintro ⟨π, w⟩ ⟨hπ, hw⟩
    rw [mem_singleton_iff] at hw
    subst hw
    refine ⟨⟨hKU π hπ, hKU π hπ⟩, ?_⟩
    simp only [mem_preimage, mem_Iio, hφ, sub_self, norm_zero, Finset.sum_const_zero]
    positivity
  obtain ⟨u, v, hu, hv, hKu, h0v, huv⟩ := generalized_tube_lemma hK isCompact_singleton hVo hsub
  obtain ⟨s, hs, hball⟩ := Metric.isOpen_iff.mp hv 0 (h0v (mem_singleton _))
  refine ⟨s, hs, fun π hπ => ?_⟩
  have hz : ∀ w ∈ Metric.ball (0 : 𝕎) s, (π, w) ∈ U₀ ∩ φ ⁻¹' Iio (c / 2) := fun w hw =>
    huv (mk_mem_prod (hKu hπ) (hball hw))
  refine ⟨fun w hw => (hz w hw).1.1, ?_⟩
  have hdiff : ∀ w ∈ Metric.ball (0 : 𝕎) s, DifferentiableAt ℝ (H π) w := fun w hw =>
    (hasFDerivAt_slice hU hH (hz w hw).1.1).differentiableAt
  have hbound : ∀ x ∈ Metric.ball (0 : 𝕎) s, ‖fderiv ℝ (H π) x - fderiv ℝ (H π) 0‖ ≤ c / 2 := by
    intro x hx
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    have h0 : (π, (0 : 𝕎)) ∈ U := hKU π hπ
    rw [ContinuousLinearMap.sub_apply, iv_lin_expand (fderiv ℝ (H π) x) u, iv_lin_expand (fderiv ℝ (H π) 0) u,
      ← Finset.sum_sub_distrib]
    have hφx : φ (π, x) < c / 2 := (hz x hx).2
    calc ‖∑ k, (u k • fderiv ℝ (H π) x (ebW k) - u k • fderiv ℝ (H π) 0 (ebW k))‖
        ≤ ∑ k, ‖u k • fderiv ℝ (H π) x (ebW k) - u k • fderiv ℝ (H π) 0 (ebW k)‖ := norm_sum_le _ _
      _ ≤ ∑ k, ‖u‖ * ‖Dk k (π, x) - Dk k (π, 0)‖ := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← smul_sub, norm_smul, fderiv_slice_apply hU hH (hz x hx).1.1, fderiv_slice_apply hU hH h0]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [Real.norm_eq_abs]
          have := PiLp.norm_apply_le u k
          rwa [Real.norm_eq_abs] at this
      _ = ‖u‖ * φ (π, x) := by rw [← Finset.mul_sum]
      _ ≤ c / 2 * ‖u‖ := by nlinarith [norm_nonneg u]
  intro w hw w' hw' hww
  have hconv : Convex ℝ (Metric.ball (0 : 𝕎) s) := convex_ball _ _
  have hmv := hconv.norm_image_sub_le_of_norm_fderiv_le' (f := H π) (φ := fderiv ℝ (H π) 0) (C := c / 2)
    hdiff hbound hw hw'
  rw [hww, sub_self, zero_sub, norm_neg] at hmv
  have h2 := hlow π hπ (w' - w)
  have : c * ‖w' - w‖ ≤ c / 2 * ‖w' - w‖ := h2.trans hmv
  have hn : ‖w' - w‖ = 0 := by nlinarith [norm_nonneg (w' - w)]
  have := sub_eq_zero.1 (norm_eq_zero.1 hn)
  exact this.symm

end UI

end CWFlow.AK
