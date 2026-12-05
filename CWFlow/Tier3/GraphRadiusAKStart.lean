import CWFlow.Tier3.GraphRadiusAKRegion

/-!
# Properness and start data for the AK graph radius theorem (P14g2, part 5)

* `region_prop`: the set `{q ∈ W : ‖horC (G q)‖ ≤ 6, ‖verC (G q)‖ ≤ 1}` is compact (`M` compact);
* `net_at`: the net property at `F p` gives a chart `k`, a point `z`, and the slope condition of
  `(DΥ_k z)⁻¹ D(chart ∘ F)` in the form needed by `slopeLE_J0`;
* `slope_at`: `horCL ∘ dFq G` is injective and `‖slopeZ‖ ≤ n δ` at `p`.
-/

open Set Function Metric TopologicalSpace
open scoped ContDiff Matrix Topology Manifold RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

open CWFlow.Extension

section Start

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

theorem norm_le_hor_ver (y₀ v : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ‖v - y₀‖ ≤ ‖horC U0 y₀ v‖ + ‖verC J0 U0 y₀ v‖ := by
  have h : ‖v - y₀‖ ^ 2 = ‖horC U0 y₀ v‖ ^ 2 + ‖verC J0 U0 y₀ v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_sum_type]
    simp [horC_U0, verC_J0]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    two_ne_zero).1 ?_
  nlinarith [norm_nonneg (horC U0 y₀ v), norm_nonneg (verC J0 U0 y₀ v)]

theorem continuous_horC (y₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : Continuous (horC U0 y₀) := by
  have : horC U0 y₀ = fun v => horCL U0 (v - y₀) := funext fun v => horC_eq v
  rw [this]; fun_prop

theorem continuous_verC (y₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : Continuous (verC J0 U0 y₀) := by
  have : verC J0 U0 y₀ = fun v => verCL J0 U0 (v - y₀) := funext fun v => verC_eq v
  rw [this]; fun_prop

section subtype

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  {F : M → N} {pk : N} {Υ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ ι}
  {A : AKMfd ι N}

/-- **Properness** of the graph region, from compactness of `M`. -/
theorem region_prop [CompactSpace M] [T2Space N] (hF : Continuous F) (hOK : ChartOK (n := n) pk Υ)
    {W : Opens M} (hW : (W : Set M) = Wset F pk Υ) {y₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hy₀ : ‖y₀‖ < 3) :
    IsCompact {q : W | ‖horC U0 y₀ (Gmap F pk Υ (q : M))‖ ≤ 6 ∧
      ‖verC J0 U0 y₀ (Gmap F pk Υ (q : M))‖ ≤ 1} := by
  set S : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
    {w | ‖horC U0 y₀ w‖ ≤ 6 ∧ ‖verC J0 U0 y₀ w‖ ≤ 1} with hS
  have hSc : IsClosed S :=
    (isClosed_le (continuous_horC y₀).norm continuous_const).inter
      (isClosed_le (continuous_verC y₀).norm continuous_const)
  have hSsub : S ⊆ ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10 := by
    intro w hw
    have h1 := norm_le_hor_ver y₀ w
    have h2 : ‖w‖ ≤ ‖w - y₀‖ + ‖y₀‖ := by
      calc ‖w‖ = ‖(w - y₀) + y₀‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    rw [mem_ball_zero_iff]
    linarith [hw.1, hw.2]
  have hSb : Bornology.IsBounded S :=
    (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n))) (r := 10)).subset
      (hSsub.trans ball_subset_closedBall)
  have hScomp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hSc hSb
  have hΥS : IsCompact (Υ '' S) :=
    hScomp.image_of_continuousOn (hOK.smooth.continuousOn.mono hSsub)
  have hΥt : Υ '' S ⊆ (chart (EuclideanSpace ℝ ι) pk).target := by
    rintro _ ⟨w, hw, rfl⟩
    exact hOK.maps_target w (hSsub hw)
  have hC : IsCompact ((chart (EuclideanSpace ℝ ι) pk).symm '' (Υ '' S)) :=
    hΥS.image_of_continuousOn ((continuousOn_extChartAt_symm pk).mono hΥt)
  have hMc : IsCompact (F ⁻¹' ((chart (EuclideanSpace ℝ ι) pk).symm '' (Υ '' S))) :=
    (hC.isClosed.preimage hF).isCompact
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  convert hMc using 1
  ext q
  constructor
  · rintro ⟨⟨q, hq⟩, ⟨h1, h2⟩, rfl⟩
    have hq' : q ∈ Wset F pk Υ := hW ▸ hq
    obtain ⟨hs, hi⟩ := hq'
    have hv : Gmap F pk Υ q ∈ S := ⟨h1, h2⟩
    have hΥv : Υ (Gmap F pk Υ q) = chart (EuclideanSpace ℝ ι) pk (F q) := (invFunOn_pos hi).2
    exact ⟨Υ (Gmap F pk Υ q), ⟨_, hv, rfl⟩, by rw [hΥv]; exact (chart (EuclideanSpace ℝ ι) pk).left_inv hs⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, hq⟩
    have hsrc : F q ∈ (chart (EuclideanSpace ℝ ι) pk).source := by
      rw [← hq]; exact (chart (EuclideanSpace ℝ ι) pk).map_target (hΥt ⟨w, hw, rfl⟩)
    have hch : chart (EuclideanSpace ℝ ι) pk (F q) = Υ w := by
      rw [← hq]; exact (chart (EuclideanSpace ℝ ι) pk).right_inv (hΥt ⟨w, hw, rfl⟩)
    have hqW : q ∈ Wset F pk Υ := ⟨hsrc, by rw [hch]; exact ⟨w, hSsub hw, rfl⟩⟩
    have hqW' : q ∈ W := by rw [← SetLike.mem_coe, hW]; exact hqW
    have hG : Gmap F pk Υ q = w := by
      unfold Gmap
      rw [hch]
      exact invFunOn_apply_image hOK.injOn (hSsub hw)
    exact ⟨⟨q, hqW'⟩, ⟨by rw [show ((⟨q, hqW'⟩ : W) : M) = q from rfl, hG]; exact hw.1,
      by rw [show ((⟨q, hqW'⟩ : W) : M) = q from rfl, hG]; exact hw.2⟩, rfl⟩

theorem bilW_vanish_of_basis {Mx : Matrix ι ι ℝ} (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ ι)
    (h : ∀ a b : Fin n, bilW Mx (L (ebn a)) (L (ebn b)) = 0) (u w : EuclideanSpace ℝ (Fin n)) :
    bilW Mx (L u) (L w) = 0 := by
  rw [ir_lin_expand L u, ir_lin_expand L w]
  simp only [← bfW_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  simp only [bfW_apply]
  simp [h]

/-- **The net property at `F p`.** -/
theorem net_at [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N] (hF : IsLagImmAK (n := n) A F) {r c δ : ℝ}
    {κ : Type*} {pp : κ → N} {Υs : κ → EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ ι}
    (hN : NetProps (n := n) A r c δ pp Υs) (p : M) :
    ∃ (k : κ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)), ‖z‖ < δ ∧
      F p ∈ (chart (EuclideanSpace ℝ ι) (pp k)).source ∧
      chart (EuclideanSpace ℝ ι) (pp k) (F p) = Υs k z ∧
      ∀ u : EuclideanSpace ℝ (Fin n ⊕ Fin n), u ≠ 0 → ∀ a : EuclideanSpace ℝ (Fin n),
        fderiv ℝ (Υs k) z u = fderiv ℝ (chartMap (n := n) F p (pp k))
          (chart (EuclideanSpace ℝ (Fin n)) p p) a → ‖(T0 u).2‖ < δ * ‖(T0 u).1‖ := by
  classical
  set q : N := F p with hq
  set x₀ : EuclideanSpace ℝ (Fin n) := chart (EuclideanSpace ℝ (Fin n)) p p with hx₀
  have hsymm : (chart (EuclideanSpace ℝ (Fin n)) p).symm x₀ = p :=
    (chart (EuclideanSpace ℝ (Fin n)) p).left_inv (mem_extChartAt_source p)
  have hx₀dom : x₀ ∈ chartDomF (n := n) (ι := ι) F p q := by
    refine ⟨mem_extChartAt_target p, ?_⟩
    show F ((chart (EuclideanSpace ℝ (Fin n)) p).symm x₀) ∈ (chart (EuclideanSpace ℝ ι) q).source
    rw [hsymm]; exact mem_extChartAt_source q
  have hLag := hF.lag p q
  have hXq : chartMap (n := n) F p q x₀ = chart (EuclideanSpace ℝ ι) q (F p) := by
    show chart (EuclideanSpace ℝ ι) q (F ((chart (EuclideanSpace ℝ (Fin n)) p).symm x₀)) = _
    rw [hsymm]
  have hinj := hLag.inj x₀ hx₀dom
  set DX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ ι := fderiv ℝ (chartMap (n := n) F p q) x₀
    with hDX
  set L : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.range (DX : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
    EuclideanSpace ℝ ι) with hL
  have hfin : Module.finrank ℝ L = n := by
    rw [hL, LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]
  have hlag : ∀ u ∈ L, ∀ w ∈ L, bilW ((A.d q).om (chart (EuclideanSpace ℝ ι) q (F p))) u w = 0 := by
    rintro _ ⟨u, rfl⟩ _ ⟨w, rfl⟩
    rw [← hXq]
    exact bilW_vanish_of_basis DX (fun a b => hLag.lag x₀ hx₀dom a b) u w
  obtain ⟨k, z, hz, hy, hch, hs⟩ := hN.net (F p) q (mem_extChartAt_source q) L hfin hlag
  refine ⟨k, z, hz, hy, hch, ?_⟩
  intro u hu a hua
  have hov : chart (EuclideanSpace ℝ ι) q (F p) ∈ overlap (EuclideanSpace ℝ ι) q (pp k) :=
    ⟨(chart (EuclideanSpace ℝ ι) q).map_source (mem_extChartAt_source q), by
      show (chart (EuclideanSpace ℝ ι) q).symm (chart (EuclideanSpace ℝ ι) q (F p)) ∈
        (chart (EuclideanSpace ℝ ι) (pp k)).source
      rw [(chart (EuclideanSpace ℝ ι) q).left_inv (mem_extChartAt_source q)]
      exact hy⟩
  have hTd : DifferentiableAt ℝ (transition (EuclideanSpace ℝ ι) q (pp k))
      (chartMap (n := n) F p q x₀) := by
    rw [hXq]
    exact ((contDiffOn_transition q (pp k)).contDiffAt
      ((isOpen_overlap q (pp k)).mem_nhds hov)).differentiableAt (by simp)
  have hXd : DifferentiableAt ℝ (chartMap (n := n) F p q) x₀ :=
    (hLag.smooth.contDiffAt (hLag.isOpen.mem_nhds hx₀dom)).differentiableAt (by simp)
  have hev : chartMap (n := n) F p (pp k) =ᶠ[𝓝 x₀]
      transition (EuclideanSpace ℝ ι) q (pp k) ∘ chartMap (n := n) F p q := by
    filter_upwards [hLag.isOpen.mem_nhds hx₀dom] with y' hy'
    show chart (EuclideanSpace ℝ ι) (pp k) (F ((chart (EuclideanSpace ℝ (Fin n)) p).symm y')) =
      chart (EuclideanSpace ℝ ι) (pp k) ((chart (EuclideanSpace ℝ ι) q).symm
        (chart (EuclideanSpace ℝ ι) q (F ((chart (EuclideanSpace ℝ (Fin n)) p).symm y'))))
    rw [(chart (EuclideanSpace ℝ ι) q).left_inv hy'.2]
  have hDt : fderiv ℝ (chartMap (n := n) F p (pp k)) x₀ a =
      fderiv ℝ (transition (EuclideanSpace ℝ ι) q (pp k)) (chart (EuclideanSpace ℝ ι) q (F p)) (DX a) := by
    rw [hev.fderiv_eq, fderiv_comp x₀ hTd hXd]
    simp only [ContinuousLinearMap.comp_apply, hXq]
    rfl
  exact hs u hu (DX a) ⟨a, rfl⟩ (hDt.symm.trans hua.symm)

theorem finrank_W : Module.finrank ℝ (EuclideanSpace ℝ (Fin n ⊕ Fin n)) = 2 * n := by
  simp [finrank_euclideanSpace, two_mul]

/-- **Start data at `p`.** -/
theorem slope_at (hF : IsLagImmAK (n := n) A F) (hOK : ChartOK (n := n) pk Υ) {W : Opens M}
    (hW : (W : Set M) = Wset F pk Υ) {p : M} (hp : p ∈ W) {z : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {δ : ℝ} (hδ : 0 ≤ δ) (hzc : chart (EuclideanSpace ℝ ι) pk (F p) = Υ z)
    (hz : z ∈ ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10)
    (hnet : ∀ u : EuclideanSpace ℝ (Fin n ⊕ Fin n), u ≠ 0 → ∀ a : EuclideanSpace ℝ (Fin n),
      fderiv ℝ Υ z u = fderiv ℝ (chartMap (n := n) F p pk) (chart (EuclideanSpace ℝ (Fin n)) p p) a →
        ‖(T0 u).2‖ < δ * ‖(T0 u).1‖) :
    Function.Injective (horCL U0 ∘L dFq (ide n) (fun q : W => Gmap F pk Υ (q : M)) ⟨p, hp⟩) ∧
      ‖slopeZ J0 U0 (dFq (ide n) (fun q : W => Gmap F pk Υ (q : M)) ⟨p, hp⟩)‖ ≤ n * δ := by
  set zp : W := ⟨p, hp⟩ with hzp
  set x₀ : EuclideanSpace ℝ (Fin n) := chart (EuclideanSpace ℝ (Fin n)) p p with hx₀
  have hx₀W : chartFwd (ide n) zp zp ∈ (chart (EuclideanSpace ℝ (Fin n)) zp).target :=
    mem_extChartAt_target zp
  have hfwd : chartFwd (ide n) zp zp = x₀ := W_fwd W zp zp
  have hmem := region_mem hOK hW zp hx₀W
  have hdom : x₀ ∈ chartDomF (n := n) (ι := ι) F p pk := by rw [← hfwd]; exact hmem.1
  have hXmem : chartMap (n := n) F p pk x₀ ∈ Υ '' ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10 := by
    rw [← hfwd]; exact hmem.2
  have hLag := hF.lag p pk
  have hXd : DifferentiableAt ℝ (chartMap (n := n) F p pk) x₀ :=
    (hLag.smooth.contDiffAt (hLag.isOpen.mem_nhds hdom)).differentiableAt (by simp)
  have hXx : chartMap (n := n) F p pk x₀ = Υ z := by
    show chart (EuclideanSpace ℝ ι) pk (F ((chart (EuclideanSpace ℝ (Fin n)) p).symm x₀)) = _
    rw [(chart (EuclideanSpace ℝ (Fin n)) p).left_inv (mem_extChartAt_source p)]
    exact hzc
  have hGz : invFunOn Υ (ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10) (Υ z) = z :=
    invFunOn_apply_image hOK.injOn hz
  have hdg : DifferentiableAt ℝ (invFunOn Υ (ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10))
      (chartMap (n := n) F p pk x₀) :=
    (hOK.smooth_inv.contDiffAt (hOK.open_image.mem_nhds hXmem)).differentiableAt (by simp)
  have hΥz : Υ z ∈ Υ '' ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10 := ⟨z, hz, rfl⟩
  have hleft : ∀ v : EuclideanSpace ℝ ι, fderiv ℝ Υ z
      (fderiv ℝ (invFunOn Υ (ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10)) (Υ z) v) = v := by
    intro v
    have := congrArg (fun f : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι => f v)
      (fderiv_comp_inverse isOpen_ball hOK.smooth hOK.bijective hOK.injOn hΥz)
    rw [hGz] at this
    simpa using this
  have hL : dFq (ide n) (fun q : W => Gmap F pk Υ (q : M)) zp =
      (fderiv ℝ (invFunOn Υ (ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10)) (Υ z)).comp
        (fderiv ℝ (chartMap (n := n) F p pk) x₀) := by
    unfold dFq
    rw [(region_evEq W zp hx₀W).fderiv_eq, hfwd]
    have := fderiv_comp x₀ hdg hXd
    rw [hXx] at this
    exact this
  have hinjG : Function.Injective
      (fderiv ℝ (invFunOn Υ (ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10)) (Υ z)) := fun a b h => by
    have := congrArg (fderiv ℝ Υ z) h
    rwa [hleft, hleft] at this
  have hLinj : Function.Injective (dFq (ide n) (fun q : W => Gmap F pk Υ (q : M)) zp) := by
    rw [hL]
    exact hinjG.comp (hLag.inj x₀ hdom)
  have hs : slopeLE J0 U0 δ (dFq (ide n) (fun q : W => Gmap F pk Υ (q : M)) zp) := by
    refine slopeLE_J0 fun a ha => hnet _ ha a ?_
    rw [hL]
    exact hleft _
  have hinjH := injective_horCL_of_slopeLE J0_inner J0_J0 isLagFrame_U0 finrank_W hLinj hs
  exact ⟨hinjH, norm_slopeZ_le hinjH hδ hs⟩

end subtype

end Start

end CWFlow.AK
