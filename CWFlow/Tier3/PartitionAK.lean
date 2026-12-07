import CWFlow.Tier3.NetTransitionAK
import CWFlow.Tier3.CoverAK
import CWFlow.Extension.Partition

/-!
# A partition of unity `Σ ρ_j² = 1` subordinate to a cover by graph charts of an almost Kähler target (P14h2, part 3)

The tier-3 analogue of `Extension/Partition.lean` (`exists_partition_cutoff`).  For a graph chart `(k, y₀, σ, φ)`
the cut-off is `χ = η ∘ horC U0 y₀ ∘ Gmap` (`cvChi` with the flat lift `Gmap = Υ_k⁻¹ ∘ chart ∘ F`), supported in
`σ '' closedBall 0 (3/2)`.  Read in the graph coordinates of another graph chart `j`, `Gmap_l ∘ σ_j` is the net
transition `netT_{k_j k_l}` applied to `y₀_j + graphH φ_j`; its `C²` norm is bounded by `net_transition_bound`
and the jet-3 bound of `φ_j`.  `pc_abstract` (tier 1) then gives the cut-offs `IsCutoff … Λ`, with `Λ` depending
only on the net, `c₀`, `K₃` and the chart count bound `N₀`.
-/

open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Matrix Topology Manifold RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

open CWFlow.Extension

section Aux

variable {n : ℕ}

theorem pcA_norm_J0 (w : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : ‖J0 w‖ = ‖w‖ := by
  have : ‖J0 w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, J0_inner]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this

theorem pcA_graphH_eq (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    graphH φ x = U0 x + J0 (U0 (gradE φ x)) := by
  have := graphX_J0 (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) φ x
  unfold graphX at this
  simp only [zero_add] at this
  exact this.symm

theorem pcA_norm_graphH (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖graphH φ x‖ ≤ ‖x‖ + ‖gradE φ x‖ := by
  rw [pcA_graphH_eq]
  refine (norm_add_le _ _).trans ?_
  rw [pcA_norm_J0, LinearIsometry.norm_map, LinearIsometry.norm_map]

theorem pcA_Z_smooth (y₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ ∞ φ x) :
    ContDiffAt ℝ ∞ (fun y => y₀ + graphH φ y) x := by
  have : (fun y => y₀ + graphH φ y) = fun y => graphX J0 U0 y₀ φ y := funext fun y => (graphX_J0 y₀ φ y).symm
  rw [this]
  unfold graphX
  exact (contDiffAt_const.add U0.contDiff.contDiffAt).add
    (J0.contDiff.contDiffAt.comp x (U0.contDiff.contDiffAt.comp x (pc_gradE_smooth hφ)))

/-- `C²` bounds for the graph map `y ↦ y₀ + graphH φ y`. -/
theorem pcA_Z_bounds (y₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ ∞ φ x) {c₀ K : ℝ}
    (h2 : ‖CWFlow.Interp.jet 2 φ x‖ ≤ c₀) (h3 : ‖CWFlow.Interp.jet 3 φ x‖ ≤ K) :
    ContDiffAt ℝ 2 (fun y => y₀ + graphH φ y) x ∧ ‖fderiv ℝ (fun y => y₀ + graphH φ y) x‖ ≤ 1 + c₀ ∧
      ‖fderiv ℝ (fderiv ℝ (fun y => y₀ + graphH φ y)) x‖ ≤ K := by
  set Θ : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toLinearIsometry.toContinuousLinearMap
    with hΘ
  set A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) := U0.toContinuousLinearMap
    with hA
  set B : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
    J0.comp (U0.toContinuousLinearMap.comp Θ) with hB
  have hAn : ∀ v, ‖A v‖ ≤ ‖v‖ := fun v => by simp [hA]
  have hBn : ∀ z, ‖B z‖ ≤ ‖z‖ := fun z => by
    simp only [hB, ContinuousLinearMap.comp_apply]
    rw [pcA_norm_J0]
    simp [hΘ]
  have hg : (fun y => y₀ + graphH φ y) = fun y => y₀ + A y + B (fderiv ℝ φ y) := by
    funext y
    rw [← graphX_J0]
    unfold graphX
    rw [pc_gradE_eq]
    rfl
  have hf2 : ContDiffAt ℝ 2 (fderiv ℝ φ) x := pc_cd2 (hφ.fderiv_right (m := ∞) (by simp))
  rw [hg]
  exact pc_g_aff_bounds φ A B y₀ hf2 hAn hBn
    ((CWFlow.Interp.norm_iteratedFDeriv_le_norm_jet 2 φ x).trans h2) ((CWFlow.Interp.norm_iteratedFDeriv_le_norm_jet 3 φ x).trans h3)

/-- `C²` bounds for `y ↦ horC U0 yl (f y)` from those of `f`. -/
theorem pcA_horC_bounds (yl : EuclideanSpace ℝ (Fin n ⊕ Fin n)) {f : EuclideanSpace ℝ (Fin n ⊕ Fin n) →
    EuclideanSpace ℝ (Fin n ⊕ Fin n)} {z : EuclideanSpace ℝ (Fin n ⊕ Fin n)} (hf : ContDiffAt ℝ 2 f z)
    {C₁ C₂ : ℝ} (h1 : ‖fderiv ℝ f z‖ ≤ C₁) (h2 : ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C₂) :
    ContDiffAt ℝ 2 (fun y => horC U0 yl (f y)) z ∧ ‖fderiv ℝ (fun y => horC U0 yl (f y)) z‖ ≤ C₁ ∧
      ‖fderiv ℝ (fderiv ℝ (fun y => horC U0 yl (f y))) z‖ ≤ C₂ := by
  have hC1 : 0 ≤ C₁ := (norm_nonneg _).trans h1
  have hC2 : 0 ≤ C₂ := le_trans (ContinuousLinearMap.opNorm_nonneg _) h2
  have hg : (fun y => horC U0 yl (f y)) =
      fun y => (-(horCL U0 yl)) + (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) y +
        horCL U0 (f y) := by
    funext y
    show horCL U0 (f y - yl) = _
    simp only [map_sub, ContinuousLinearMap.zero_apply, add_zero]
    abel
  obtain ⟨hc, hd1, hd2⟩ := pc_g_affine f
    (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (horCL U0) (-(horCL U0 yl)) hf
  rw [hg]
  refine ⟨hc, ?_, ?_⟩
  · rw [hd1]
    refine ContinuousLinearMap.opNorm_le_bound _ hC1 fun v => ?_
    simp only [zero_add, ContinuousLinearMap.comp_apply]
    refine (pc_horCL_le U0 _).trans (((fderiv ℝ f z).le_opNorm v).trans ?_)
    gcongr
  · refine ContinuousLinearMap.opNorm_le_bound _ hC2 fun v => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    rw [hd2 v w]
    refine (pc_horCL_le U0 _).trans ?_
    have e := ContinuousLinearMap.le_opNorm₂ (fderiv ℝ (fderiv ℝ f) z) v w
    refine e.trans ?_
    have := norm_nonneg v
    have := norm_nonneg w
    calc _ ≤ C₂ * ‖v‖ * ‖w‖ := by gcongr
      _ = _ := by ring

end Aux

section Local

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
  {A : AKMfd ι N} {r : ℝ} {F : M → N}

/-- The lift `Gmap_l` of `F`, read along the chart `σ_j`, is the net transition of the graph. -/
theorem pcA_Gmap_eq (D : DarbouxNet n A r) (kj kl : Fin D.K) {c₀ δ : ℝ} {pj : M}
    {yj : EuclideanSpace ℝ (Fin n ⊕ Fin n)} {σj : EuclideanSpace ℝ (Fin n) → M}
    {φj : EuclideanSpace ℝ (Fin n) → ℝ} (hj : IsGraphChartAK D kj F c₀ δ pj yj σj φj)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6) :
    Gmap F (D.p kl) (D.Υ kl) (σj y) = netT D kj kl (yj + graphH φj y) := by
  obtain ⟨hsrc, hch, -⟩ := hj.graph y hy
  unfold Gmap netT
  rw [← hch, (chart (EuclideanSpace ℝ ι) (D.p kj)).left_inv hsrc]

/-- Smoothness of the cut-off `η ∘ horC ∘ G` of a graph chart (support radius `3/2`). -/
theorem cvP_contMDiff [T2Space M] {η : EuclideanSpace ℝ (Fin n) → ℝ} (hη : ContDiff ℝ ∞ η)
    (hη0 : ∀ x, 3 / 2 ≤ ‖x‖ → η x = 0) {y₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → M} {G : M → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hGat : ∀ q ∈ σ '' ball (0 : EuclideanSpace ℝ (Fin n)) 6,
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n ⊕ Fin n)) ∞ G q)
    (hσ : IsParam (ide n) (ball (0 : EuclideanSpace ℝ (Fin n)) 6) σ)
    (hhor : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6, horC U0 y₀ (G (σ x)) = x) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ (cvChi η U0 y₀ σ G) := by
  have hK : IsCompact (σ '' closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 2)) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (hσ.cont.mono (closedBall_subset_ball (by norm_num)))
  have hvan := pc_chi_vanish (η := η) hη0 (U := U0) (y₀ := y₀) (F := G) hhor
  intro p
  by_cases hp : p ∈ σ '' ball (0 : EuclideanSpace ℝ (Fin n)) 6
  · have hg : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ (fun p => η (horC U0 y₀ (G p))) p :=
      ((hη.comp (cv_contDiff_horC U0 y₀)).contMDiff.contMDiffAt).comp p (hGat p hp)
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [hσ.isOpen_image.mem_nhds hp] with q hq
    simp [cvChi, hq]
  · have : cvChi η U0 y₀ σ G =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (fun hm => hp
        (image_mono (closedBall_subset_ball (by norm_num : (3 / 2 : ℝ) < 6)) hm))]
        with q hq using hvan q (fun h => hq (image_mono ball_subset_closedBall h))
    exact (contMDiffAt_const).congr_of_eventuallyEq this

/-- If `σ_j x ∈ σ_l '' closedBall 0 (3/2)`, then near `x`, `χ_l ∘ σ_j = η ∘ horC ∘ netT ∘ (y₀_j + graphH φ_j)`. -/
theorem pcA_local_pos [T2Space M] {η : EuclideanSpace ℝ (Fin n) → ℝ}
    (D : DarbouxNet n A r) (kj kl : Fin D.K) {c₀ δ : ℝ} {pj pl : M}
    {yj yl : EuclideanSpace ℝ (Fin n ⊕ Fin n)} {σj σl : EuclideanSpace ℝ (Fin n) → M}
    {φj φl : EuclideanSpace ℝ (Fin n) → ℝ} (hj : IsGraphChartAK D kj F c₀ δ pj yj σj φj)
    (hl : IsGraphChartAK D kl F c₀ δ pl yl σl φl)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6)
    (h : σj x ∈ σl '' closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 2)) :
    (fun y => cvChi η U0 yl σl (Gmap F (D.p kl) (D.Υ kl)) (σj y)) =ᶠ[𝓝 x]
        (fun y => η (horC U0 yl (netT D kj kl (yj + graphH φj y)))) := by
  have hW : IsOpen (ball (0 : EuclideanSpace ℝ (Fin n)) 6 ∩ σj ⁻¹' (σl '' ball 0 6)) :=
    hj.param.cont.isOpen_inter_preimage hj.param.isOpen hl.param.isOpen_image
  have hxW : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6 ∩ σj ⁻¹' (σl '' ball 0 6) :=
    ⟨hx, image_mono (closedBall_subset_ball (by norm_num)) h⟩
  filter_upwards [hW.mem_nhds hxW] with y hy
  simp only [cvChi]
  rw [if_pos (show σj y ∈ σl '' ball (0 : EuclideanSpace ℝ (Fin n)) 6 from hy.2),
    pcA_Gmap_eq D kj kl hj hy.1]

/-- If `σ_j x ∉ σ_l '' closedBall 0 (3/2)`, then `χ_l ∘ σ_j` vanishes near `x`. -/
theorem pcA_local_neg [T2Space M] {η : EuclideanSpace ℝ (Fin n) → ℝ} (hηs : ∀ x, 3 / 2 ≤ ‖x‖ → η x = 0)
    (D : DarbouxNet n A r) (kj kl : Fin D.K) {c₀ δ : ℝ} {pj pl : M}
    {yj yl : EuclideanSpace ℝ (Fin n ⊕ Fin n)} {σj σl : EuclideanSpace ℝ (Fin n) → M}
    {φj φl : EuclideanSpace ℝ (Fin n) → ℝ} (hj : IsGraphChartAK D kj F c₀ δ pj yj σj φj)
    (hl : IsGraphChartAK D kl F c₀ δ pl yl σl φl)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6)
    (h : σj x ∉ σl '' closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 2)) :
    (fun y => cvChi η U0 yl σl (Gmap F (D.p kl) (D.Υ kl)) (σj y)) =ᶠ[𝓝 x] fun _ => 0 := by
  have hK : IsCompact (σl '' closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 2)) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (hl.param.cont.mono (closedBall_subset_ball (by norm_num)))
  have hhor : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6,
      horC U0 yl (Gmap F (D.p kl) (D.Υ kl) (σl z)) = z := fun z hz => (hl.graph z hz).2.2.2.2.1
  have hW : IsOpen (ball (0 : EuclideanSpace ℝ (Fin n)) 6 ∩
      σj ⁻¹' (σl '' closedBall 0 (3 / 2))ᶜ) :=
    hj.param.cont.isOpen_inter_preimage hj.param.isOpen hK.isClosed.isOpen_compl
  filter_upwards [hW.mem_nhds ⟨hx, h⟩] with y hy
  exact pc_chi_vanish hηs hhor (σj y)
    (fun hm => hy.2 (image_mono ball_subset_closedBall hm))

/-- The `C²`-bound of `χ_l ∘ σ_j` at a point of `ball 0 6`. -/
theorem pcA_f_bd [T2Space M] {η : EuclideanSpace ℝ (Fin n) → ℝ}
    (hη : ContDiff ℝ ∞ η) (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    (hηs : ∀ x, 3 / 2 ≤ ‖x‖ → η x = 0) {B₁ B₂ : ℝ} (hB1 : ∀ x, ‖fderiv ℝ η x‖ ≤ B₁)
    (hB2 : ∀ x, ‖fderiv ℝ (fderiv ℝ η) x‖ ≤ B₂) {c₀ δ K : ℝ} (hc₀ : 0 ≤ c₀) (hδ : 0 ≤ δ)
    (hb : δ + 6 * c₀ < 1) (D : DarbouxNet n A r) (kj kl : Fin D.K) {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hK : 0 ≤ K)
    (hC : ∀ z w : EuclideanSpace ℝ (Fin n ⊕ Fin n), ‖z‖ ≤ 8 → ‖w‖ ≤ 4 →
      (chart (EuclideanSpace ℝ ι) (D.p kj)).symm (D.Υ kj z) =
        (chart (EuclideanSpace ℝ ι) (D.p kl)).symm (D.Υ kl w) →
      netT D kj kl z = w ∧ ContDiffAt ℝ ∞ (netT D kj kl) z ∧
        ‖fderiv ℝ (netT D kj kl) z‖ ≤ C₁ ∧ ‖fderiv ℝ (fderiv ℝ (netT D kj kl)) z‖ ≤ C₂)
    {pj pl : M} {yj yl : EuclideanSpace ℝ (Fin n ⊕ Fin n)} {σj σl : EuclideanSpace ℝ (Fin n) → M}
    {φj φl : EuclideanSpace ℝ (Fin n) → ℝ} (hj : IsGraphChartAK D kj F c₀ δ pj yj σj φj)
    (hl : IsGraphChartAK D kl F c₀ δ pl yl σl φl)
    (h3 : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6, ‖CWFlow.Interp.jet 3 φj x‖ ≤ K)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6) :
    PcBd (fun y => cvChi η U0 yl σl (Gmap F (D.p kl) (D.Υ kl)) (σj y)) x 1 (B₁ * C₁ * (1 + c₀))
        ((B₂ * C₁ ^ 2 + B₁ * C₂) * (1 + c₀) ^ 2 + B₁ * C₁ * K) ∧
      ContDiffAt ℝ ∞ (fun y => cvChi η U0 yl σl (Gmap F (D.p kl) (D.Υ kl)) (σj y)) x := by
  have hφat : ContDiffAt ℝ ∞ φj x := hj.smooth.contDiffAt (isOpen_ball.mem_nhds hx)
  have hB1' : 0 ≤ B₁ := (norm_nonneg _).trans (hB1 0)
  have hB2' : 0 ≤ B₂ := le_trans (ContinuousLinearMap.opNorm_nonneg _) (hB2 0)
  have hc01 : 0 ≤ 1 + c₀ := by linarith
  by_cases hmem : σj x ∈ σl '' closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 2)
  · have h := pcA_local_pos (η := η) D kj kl hj hl hx hmem
    obtain ⟨xl, hxl, hσx⟩ := hmem
    have hxl' : ‖xl‖ ≤ 3 / 2 := mem_closedBall_zero_iff.1 hxl
    have hxl6 : xl ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6 := by
      rw [mem_ball_zero_iff]; linarith
    obtain ⟨hsrcj, hchj, -, -, -, -, hgj⟩ := hj.graph x hx
    obtain ⟨hsrcl, hchl, -, -, -, -, hgl⟩ := hl.graph xl hxl6
    have hδ1 : δ < 1 := by linarith
    have hz8 : ‖yj + graphH φj x‖ ≤ 8 := by
      refine (norm_add_le _ _).trans ?_
      have := hj.norm_lt
      have h6 : ‖x‖ < 6 := mem_ball_zero_iff.1 hx
      have := pcA_norm_graphH φj x
      linarith
    have hw4 : ‖yl + graphH φl xl‖ ≤ 4 := by
      refine (norm_add_le _ _).trans ?_
      have := hl.norm_lt
      have := pcA_norm_graphH φl xl
      linarith
    have heq : (chart (EuclideanSpace ℝ ι) (D.p kj)).symm (D.Υ kj (yj + graphH φj x)) =
        (chart (EuclideanSpace ℝ ι) (D.p kl)).symm (D.Υ kl (yl + graphH φl xl)) := by
      rw [← hchj, ← hchl, (chart (EuclideanSpace ℝ ι) (D.p kj)).left_inv hsrcj,
        (chart (EuclideanSpace ℝ ι) (D.p kl)).left_inv hsrcl, hσx]
    obtain ⟨-, hTc, hT1, hT2⟩ := hC _ _ hz8 hw4 heq
    obtain ⟨hZc, hZ1, hZ2⟩ := pcA_Z_bounds yj hφat (hj.graph x hx).2.2.2.2.2.1 (h3 x hx)
    obtain ⟨hgc, hg1, hg2⟩ := pcA_horC_bounds yl (pc_cd2 hTc) hT1 hT2
    have hbη : PcBd η (horC U0 yl (netT D kj kl (yj + graphH φj x))) 1 B₁ B₂ :=
      ⟨pc_cd2 hη.contDiffAt, by rw [abs_of_nonneg (hη0 _)]; exact hη1 _, hB1 _, hB2 _⟩
    have hA1 := PcBd.comp_vec (g := fun y => horC U0 yl (netT D kj kl y)) hbη hgc hg1 hg2
    have hA2 := PcBd.comp_vec (g := fun y => yj + graphH φj y) hA1 hZc hZ1 hZ2
    refine ⟨hA2.congr h.symm, ?_⟩
    have hZs := pcA_Z_smooth yj hφat
    have hc1 : ContDiffAt ℝ ∞ (fun y => netT D kj kl (yj + graphH φj y)) x :=
      ContDiffAt.comp (g := netT D kj kl) (f := fun y => yj + graphH φj y) x hTc hZs
    have hc2 : ContDiffAt ℝ ∞ (fun y => horC U0 yl (netT D kj kl (yj + graphH φj y))) x :=
      ContDiffAt.comp (g := horC U0 yl) (f := fun y => netT D kj kl (yj + graphH φj y)) x
        (cv_contDiff_horC U0 yl).contDiffAt hc1
    have hc3 : ContDiffAt ℝ ∞ (fun y => η (horC U0 yl (netT D kj kl (yj + graphH φj y)))) x :=
      ContDiffAt.comp (g := η) (f := fun y => horC U0 yl (netT D kj kl (yj + graphH φj y))) x
        hη.contDiffAt hc2
    exact hc3.congr_of_eventuallyEq h
  · have h := pcA_local_neg hηs D kj kl hj hl hx hmem
    refine ⟨(pc_bd_zero x).congr h.symm |>.mono (by norm_num) (by positivity) (by positivity), ?_⟩
    exact contDiffAt_const.congr_of_eventuallyEq h

end Local

section Main

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
  {A : AKMfd ι N} {r : ℝ}

open Classical in
/-- **The partition of unity `Σ ρ_j² = 1`** subordinate to a cover by graph charts (tier-3 `exists_partition_cutoff`):
`tsupport ρ_j ⊆ σ_j '' ball 0 2`, and each `ρ_j ∘ σ_j` is an `IsCutoff` with a constant `Λ` depending only on the
net, `δ`, `c₀`, `K₃` and the bound `N₀` on the number of charts (not on `F`). -/
theorem exists_partition_cutoffAK [T2Space M] [CompactSpace M] [T2Space N]
    {ε δ : ℝ} (D : DarbouxNet n A r) (hD : IsDarbouxNet D ε δ) (N₀ : ℕ) {c₀ K₃ : ℝ}
    (hc₀ : 0 ≤ c₀) (hδ : 0 ≤ δ) (hb : δ + 6 * c₀ < 1) :
    ∃ Λ : ℝ, ∀ {F : M → N}, IsLagImmAK (n := n) A F → ∀ (N' : ℕ), N' ≤ N₀ →
      ∀ (k : Fin N' → Fin D.K) (p : Fin N' → M) (y₀ : Fin N' → EuclideanSpace ℝ (Fin n ⊕ Fin n))
        (σ : Fin N' → EuclideanSpace ℝ (Fin n) → M) (φ : Fin N' → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ j, IsGraphChartAK D (k j) F c₀ δ (p j) (y₀ j) (σ j) (φ j)) →
      (∀ j, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6, ‖CWFlow.Interp.jet 3 (φ j) x‖ ≤ K₃) →
      (∀ q : M, ∃ j, q ∈ σ j '' ball 0 1) →
      ∃ ρ : Fin N' → M → ℝ, (∀ j, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ (ρ j)) ∧
        (∀ q, ∑ j, ρ j q ^ 2 = 1) ∧ (∀ j, tsupport (ρ j) ⊆ σ j '' ball 0 2) ∧
        ∀ j, IsCutoff (fun x => if x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6 then ρ j (σ j x) else 0)
          Λ := by
  obtain ⟨η, hη, hη0, hη1, hηone, hηs, B₁, B₂, hB1, hB2⟩ := pc_eta n
  choose C₁ C₂ hC using fun k k' : Fin D.K => net_transition_bound D hD k k'
  set CC₁ : ℝ := ∑ k, ∑ k', |C₁ k k'| with hCC₁
  set CC₂ : ℝ := ∑ k, ∑ k', |C₂ k k'| with hCC₂
  have hle : ∀ (C : Fin D.K → Fin D.K → ℝ) (k k' : Fin D.K), |C k k'| ≤ ∑ k, ∑ k', |C k k'| := by
    intro C k k'
    exact (Finset.single_le_sum (f := fun k' => |C k k'|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ k')).trans
      (Finset.single_le_sum (f := fun k => ∑ k', |C k k'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k))
  have hB1' : 0 ≤ B₁ := (norm_nonneg _).trans (hB1 0)
  have hB2' : 0 ≤ B₂ := le_trans (ContinuousLinearMap.opNorm_nonneg _) (hB2 0)
  have hK0 : 0 ≤ max K₃ 0 := le_max_right _ _
  have hCC1 : 0 ≤ CC₁ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hCC2 : 0 ≤ CC₂ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hc01 : 0 ≤ 1 + c₀ := by linarith
  refine ⟨pcLam N₀ B₁ B₂ (B₁ * CC₁ * (1 + c₀))
    ((B₂ * CC₁ ^ 2 + B₁ * CC₂) * (1 + c₀) ^ 2 + B₁ * CC₁ * max K₃ 0), ?_⟩
  intro F hF N' hN k p y₀ σ φ hch hjet hcov
  have h3 : ∀ j, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6, ‖CWFlow.Interp.jet 3 (φ j) x‖ ≤ max K₃ 0 :=
    fun j x hx => (hjet j x hx).trans (le_max_left _ _)
  have hhor : ∀ l, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6,
      horC U0 (y₀ l) (Gmap F (D.p (k l)) (D.Υ (k l)) (σ l x)) = x :=
    fun l x hx => (hch l).graph x hx |>.2.2.2.2.1
  set χ : Fin N' → M → ℝ := fun l => cvChi η U0 (y₀ l) (σ l) (Gmap F (D.p (k l)) (D.Υ (k l))) with hχ
  have hGat : ∀ l, ∀ q ∈ σ l '' ball (0 : EuclideanSpace ℝ (Fin n)) 6,
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n ⊕ Fin n)) ∞
        (Gmap F (D.p (k l)) (D.Υ (k l))) q := by
    rintro l _ ⟨x, hx, rfl⟩
    exact gmap_contMDiffAt D hD (k l) hF ((hch l).mem_Wset hx)
  have hχs : ∀ l, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ (χ l) := fun l =>
    cvP_contMDiff hη hηs (hGat l) (hch l).param (hhor l)
  have hχσ : ∀ l, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6, χ l (σ l x) = η x := by
    intro l x hx
    simp only [hχ, cvChi]
    rw [if_pos (mem_image_of_mem _ hx), hhor l x hx]
  have hS1 : ∀ q, 1 ≤ ∑ l, χ l q ^ 2 := by
    intro q
    obtain ⟨l, x, hx, rfl⟩ := hcov q
    have hx6 : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6 := ball_subset_ball (by norm_num) hx
    have h1 : χ l (σ l x) = 1 := by
      rw [hχσ l x hx6]
      exact hηone x (by simpa using hx.out.le)
    calc (1 : ℝ) = χ l (σ l x) ^ 2 := by rw [h1]; norm_num
      _ ≤ ∑ l', χ l' (σ l x) ^ 2 :=
        Finset.single_le_sum (f := fun l' => χ l' (σ l x) ^ 2) (fun i _ => sq_nonneg _)
          (Finset.mem_univ l)
  have hSsm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ (fun q => ∑ l, χ l q ^ 2) := by
    refine cv_contMDiff_sum Finset.univ (fun l q => χ l q ^ 2) fun l _ => ?_
    have : (fun q => χ l q ^ 2) = fun q => χ l q * χ l q := funext fun q => sq _
    rw [this]
    exact (hχs l).mul (hχs l)
  have hTsm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞
      (fun q => (∑ l, χ l q ^ 2) ^ (-(1 / 2 : ℝ))) := by
    intro q
    have hne : (∑ l, χ l q ^ 2) ≠ 0 := by have := hS1 q; linarith
    have hc : ContDiffAt ℝ ∞ (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) (∑ l, χ l q ^ 2) :=
      Real.contDiffAt_rpow_const_of_ne hne
    exact hc.contMDiffAt.comp q (hSsm q)
  have hT2 : ∀ q, ((∑ l, χ l q ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 = (∑ l, χ l q ^ 2)⁻¹ := by
    intro q
    have h0 : 0 ≤ ∑ l, χ l q ^ 2 := by have := hS1 q; linarith
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num [Real.rpow_neg_one]
  have key : ∀ j l : Fin N', ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6,
      PcBd (fun y => χ l (σ j y)) x 1 (B₁ * CC₁ * (1 + c₀))
        ((B₂ * CC₁ ^ 2 + B₁ * CC₂) * (1 + c₀) ^ 2 + B₁ * CC₁ * max K₃ 0) ∧
      ContDiffAt ℝ ∞ (fun y => χ l (σ j y)) x := by
    intro j l x hx
    have h := pcA_f_bd (F := F) hη hη0 hη1 hηs hB1 hB2 hc₀ hδ hb D (k j) (k l)
      (C₁ := |C₁ (k j) (k l)|) (C₂ := |C₂ (k j) (k l)|) (K := max K₃ 0)
      (abs_nonneg _) (abs_nonneg _) hK0
      (fun z w hz hw he => by
        obtain ⟨a, b, c, d⟩ := hC (k j) (k l) z w hz hw he
        exact ⟨a, b, c.trans (le_abs_self _), d.trans (le_abs_self _)⟩)
      (hch j) (hch l) (h3 j) hx
    refine ⟨h.1.mono le_rfl ?_ ?_, h.2⟩
    · have := hle C₁ (k j) (k l)
      gcongr
    · have h1 := hle C₁ (k j) (k l)
      have h2 := hle C₂ (k j) (k l)
      have h0 := abs_nonneg (C₁ (k j) (k l))
      gcongr
  refine ⟨fun l q => χ l q * (∑ l', χ l' q ^ 2) ^ (-(1 / 2 : ℝ)), fun l => (hχs l).mul hTsm,
    fun q => ?_, fun l => ?_, fun j => ?_⟩
  · have hne : (∑ l, χ l q ^ 2) ≠ 0 := by have := hS1 q; linarith
    calc ∑ l, (χ l q * (∑ l', χ l' q ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2
        = (∑ l, χ l q ^ 2) * ((∑ l', χ l' q ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => mul_pow _ _ _
      _ = 1 := by rw [hT2 q]; exact mul_inv_cancel₀ hne
  · refine (closure_mono (fun q hq => ?_)).trans
      ((pc_chi_tsupport (ide n) hηs (hch l).param (hhor l)).trans
        (image_mono (closedBall_subset_ball (by norm_num))))
    exact left_ne_zero_of_mul (Function.mem_support.1 hq)
  · exact pc_abstract hη hη0 hη1 hηs hB1 hB2 hN (fun l x => χ l (σ j x))
      (fun l x hx => (key j l x hx).2.contDiffWithinAt)
      (fun l x hx => (key j l x hx).1)
      j (hχσ j) (fun x _ => hS1 (σ j x))

end Main

/-- info: 'CWFlow.AK.exists_partition_cutoffAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_partition_cutoffAK

end CWFlow.AK
