import CWFlow.Tier3.GraphRadiusAKStart

/-!
# Transport from the open subtype to `M` (P14g2, part 6)

* `graphX_J0`: `graphX J0 U0 y₀ φ x = y₀ + graphH φ x`;
* `isParam_val`: a parametrization `σ : ℝⁿ → W` of an open subset of `W ⊆ M` is one of `M`;
* `image_connectedComponentIn_val`: `val '' connectedComponentIn S x = connectedComponentIn (val '' S) x`.
-/

open Set Function Metric TopologicalSpace
open scoped ContDiff Matrix Topology Manifold RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

open CWFlow.Extension

section Param

variable {n : ℕ}

theorem graphX_J0 (y₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : graphX J0 U0 y₀ φ x = y₀ + graphH φ x := by
  unfold graphX
  rw [add_assoc]
  congr 1
  ext (a | a) <;> simp [graphH, gradE]

theorem norm_sq_hor_ver (y₀ v : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ‖v - y₀‖ ^ 2 = ‖horC U0 y₀ v‖ ^ 2 + ‖verC J0 U0 y₀ v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_sum_type]
  simp [horC_U0, verC_J0]

section subtype

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]

theorem W_source (W : Opens M) (z : W) :
    (chart (EuclideanSpace ℝ (Fin n)) z).source =
      Subtype.val ⁻¹' (chart (EuclideanSpace ℝ (Fin n)) (z : M)).source := by
  ext y
  simp [chart, extChartAt, Opens.chartAt_eq]

theorem pm_local (W : Opens M) {B : Set (EuclideanSpace ℝ (Fin n))}
    {σ : EuclideanSpace ℝ (Fin n) → W} (hσ : IsParam (ide n) B σ) (z : M)
    {y₁ : EuclideanSpace ℝ (Fin n)}
    (hy₁ : y₁ ∈ B ∩ (fun x => (σ x : M)) ⁻¹' (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) z).source) :
    ContDiffAt ℝ ∞ (chartFwd (ide n) z ∘ fun x => (σ x : M)) y₁ ∧
      (jacM (chartFwd (ide n) z ∘ fun x => (σ x : M)) y₁).det ≠ 0 := by
  set z' : W := σ y₁ with hz'
  have hW := im_isOpen_W (ide n) hσ z'
  have hy1' : y₁ ∈ B ∩ σ ⁻¹' (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) z').source :=
    im_mem_W (E := EuclideanSpace ℝ (Fin n)) (σ := σ) hy₁.1
  have hcd1 : ContDiffAt ℝ ∞ (chartFwd (ide n) z' ∘ σ) y₁ :=
    (hσ.trans_smooth z').contDiffAt (hW.mem_nhds hy1')
  have hdet1 := hσ.trans_det z' y₁ hy1'
  have hzz : chartFwd (ide n) z' (σ y₁) = chartFwd (ide n) (z' : M) (z' : M) := W_fwd W z' z'
  have hsrc : (z' : M) ∈ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (z' : M)).source :=
    mem_extChartAt_source _
  have hmem : chartFwd (ide n) (z' : M) (z' : M) ∈ chartDomE (ide n) (z' : M) ∩
      chartInv (ide n) (z' : M) ⁻¹' (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) z).source := by
    refine ⟨im_chartFwd_mem (ide n) hsrc, ?_⟩
    show chartInv (ide n) (z' : M) (chartFwd (ide n) (z' : M) (z' : M)) ∈
      (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) z).source
    rw [im_chartInv_chartFwd (ide n) hsrc]; exact hy₁.2
  have hO : IsOpen (chartDomE (ide n) (z' : M) ∩
      chartInv (ide n) (z' : M) ⁻¹' (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) z).source) :=
    (im_continuousOn_chartInv (ide n) (z' : M)).isOpen_inter_preimage
      (im_isOpen_chartDomE _ _) (isOpen_extChartAt_source z)
  have hcd2 := (im_contDiffOn_trans (ide n) (z' : M) z).contDiffAt (hO.mem_nhds hmem)
  have hdet2 := (isParam_chart (ide n) (z' : M)).trans_det z _ hmem
  have hev : (chartFwd (ide n) z ∘ fun x => (σ x : M)) =ᶠ[𝓝 y₁]
      (chartFwd (ide n) z ∘ chartInv (ide n) (z' : M)) ∘ (chartFwd (ide n) z' ∘ σ) := by
    filter_upwards [hW.mem_nhds hy1'] with y hy
    have h1 : σ y ∈ (chart (EuclideanSpace ℝ (Fin n)) z').source := hy.2
    rw [W_source] at h1
    have hs : (σ y : M) ∈ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (z' : M)).source := h1
    have e : chartFwd (ide n) z' (σ y) = chartFwd (ide n) (z' : M) (σ y : M) := W_fwd W z' (σ y)
    show chartFwd (ide n) z (σ y : M) =
      chartFwd (ide n) z (chartInv (ide n) (z' : M) (chartFwd (ide n) z' (σ y)))
    rw [e, im_chartInv_chartFwd (ide n) hs]
  have hcd2' : ContDiffAt ℝ ∞ (chartFwd (ide n) z ∘ chartInv (ide n) (z' : M))
      ((chartFwd (ide n) z' ∘ σ) y₁) := by
    rw [show (chartFwd (ide n) z' ∘ σ) y₁ = chartFwd (ide n) (z' : M) (z' : M) from hzz]
    exact hcd2
  have hcomp : ContDiffAt ℝ ∞ ((chartFwd (ide n) z ∘ chartInv (ide n) (z' : M)) ∘
      (chartFwd (ide n) z' ∘ σ)) y₁ := hcd2'.comp y₁ hcd1
  refine ⟨hcomp.congr_of_eventuallyEq hev, ?_⟩
  have hg : DifferentiableAt ℝ (chartFwd (ide n) z ∘ chartInv (ide n) (z' : M))
      ((chartFwd (ide n) z' ∘ σ) y₁) := hcd2'.differentiableAt (by simp)
  have hf : DifferentiableAt ℝ (chartFwd (ide n) z' ∘ σ) y₁ := hcd1.differentiableAt (by simp)
  have hdet2' : (jacM (chartFwd (ide n) z ∘ chartInv (ide n) (z' : M))
      ((chartFwd (ide n) z' ∘ σ) y₁)).det ≠ 0 := by
    rw [show (chartFwd (ide n) z' ∘ σ) y₁ = chartFwd (ide n) (z' : M) (z' : M) from hzz]
    exact hdet2
  rw [← im_det_eq_jacM] at hdet1 hdet2'
  rw [← im_det_eq_jacM, hev.fderiv_eq, fderiv_comp y₁ hg hf]
  have hmul : ∀ f g : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      (g.comp f).det = g.det * f.det := by
    intro f g
    exact LinearMap.det_comp _ _
  rw [hmul]
  exact mul_ne_zero hdet2' hdet1

theorem isParam_val (W : Opens M) {B : Set (EuclideanSpace ℝ (Fin n))}
    {σ : EuclideanSpace ℝ (Fin n) → W} (hσ : IsParam (ide n) B σ) :
    IsParam (ide n) B (fun x => (σ x : M)) where
  isOpen := hσ.isOpen
  injOn a ha b hb h := hσ.injOn ha hb (Subtype.ext h)
  isOpen_image := by
    have : (fun x => (σ x : M)) '' B = Subtype.val '' (σ '' B) := (Set.image_image _ _ _).symm
    rw [this]
    exact W.isOpen.isOpenMap_subtype_val _ hσ.isOpen_image
  cont := continuous_subtype_val.comp_continuousOn hσ.cont
  inv := by
    obtain ⟨κ, hκ, hκσ⟩ := hσ.inv
    classical
    refine ⟨fun q => if h : q ∈ W then κ ⟨q, h⟩ else 0, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      have h1 : ContinuousAt (κ : W → EuclideanSpace ℝ (Fin n)) (σ y) :=
        hκ.continuousAt (hσ.isOpen_image.mem_nhds ⟨y, hy, rfl⟩)
      have h2 : ContinuousAt (fun q : M => if h : q ∈ W then κ ⟨q, h⟩ else 0) ((σ y : W) : M) := by
        rw [← W.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff (x := σ y)]
        refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
        simp [x.2]
      exact h2.continuousWithinAt
    · intro y hy
      simp [(σ y).2, hκσ y hy]
  trans_smooth z := by
    intro y₁ hy₁
    exact (pm_local W hσ z hy₁).1.contDiffWithinAt
  trans_det z := by
    intro y₁ hy₁
    exact (pm_local W hσ z hy₁).2

end subtype


theorem image_connectedComponentIn_val {X : Type*} [TopologicalSpace X] {W : Set X} (S : Set W) (x : W)
    (hx : x ∈ S) :
    Subtype.val '' connectedComponentIn S x = connectedComponentIn (Subtype.val '' S) (x : X) := by
  apply Set.Subset.antisymm
  · exact (isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn).subset_connectedComponentIn
      ⟨x, mem_connectedComponentIn hx, rfl⟩ (Set.image_mono (connectedComponentIn_subset _ _))
  · intro q hq
    set C := connectedComponentIn (Subtype.val '' S) (x : X) with hC
    have hCsub : C ⊆ Subtype.val '' S := connectedComponentIn_subset _ _
    have hCrange : C ⊆ Set.range (Subtype.val : W → X) := hCsub.trans (Set.image_subset_range _ _)
    have himg : Subtype.val '' (Subtype.val ⁻¹' C : Set W) = C := Set.image_preimage_eq_of_subset hCrange
    have hpre : IsPreconnected (Subtype.val ⁻¹' C : Set W) := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, himg]
      exact isPreconnected_connectedComponentIn
    have hxC : x ∈ (Subtype.val ⁻¹' C : Set W) := mem_connectedComponentIn ⟨x, hx, rfl⟩
    have hsub : (Subtype.val ⁻¹' C : Set W) ⊆ S := by
      intro w hw
      obtain ⟨s, hs, hsw⟩ := hCsub hw
      exact (Subtype.ext hsw) ▸ hs
    have := hpre.subset_connectedComponentIn hxC hsub
    rw [← himg] at hq
    exact Set.image_mono this hq

end Param

end CWFlow.AK
