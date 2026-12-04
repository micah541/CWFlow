import CWFlow.Tier3.VolAKDens
import CWFlow.Extension.VolM

/-!
# The first variation of volume for a flow in an almost Kähler manifold (P14i, part 4: global)

For `Φ` with `IsFlowAKM A I Φ` on a compact `M` and an `IntAtlas`:

* `hasDerivAt_volAK`: `d/dt volAK atlas A (Φ t) 1 = -intAK atlas A potSqH (Φ t) 1`
  (`= -∫_M pot² dV`, the analogue of tier 1's `hasDerivAt_volM`);
* `volAK_antitoneOn`: `volAK` is non-increasing on a time interval.

In each chart `z` of `M`, `s ↦ densAtAK A volH (Φ s) (chart z)⁻¹ y` is jointly smooth on `I ×ˢ chartDomE z`
(`contDiffOn_GzH`): near a point it is the volume density of the chart expression of the flow in a fixed chart
`p` of `N`. The pointwise identity `hasDerivAt_volH_div` (VolEvolAK) then gives
`∂ₛ G = -pot² G + Σ_e ∂_e P_e`, with the chart-independent vector density `P_e` (`PzH`, read in the chart of
`N` at the image point via `pairD`, `pairD_proj`). Integrating against `θ_z` and by parts in the chart, the
divergence terms are `-intAKh pairD (θ_z)`; summing over the atlas they add up to `intAKh pairD 1 = 0`.
-/

open Set Filter MeasureTheory
open scoped ContDiff Matrix Topology Manifold

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace CWFlow.AK

open CWFlow.Extension

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
variable {A : AKMfd ι N} {I : Set ℝ} {Φ : ℝ → M → N}

/-! ### The flow read in a chart of `N` -/

theorem isOpen_flowDomI (hΦ : IsFlowAKM (n := n) A I Φ) (α : M) (p : N) :
    IsOpen (flowDomI (n := n) (ι := ι) I Φ α p) := by
  have h1 : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) => (q.1, chartInv (ide n) α q.2))
      (I ×ˢ chartDomE (ide n) α) :=
    continuous_fst.continuousOn.prodMk
      ((im_continuousOn_chartInv (ide n) α).comp continuous_snd.continuousOn (fun q hq => hq.2))
  have hcont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) => Φ q.1 (chartInv (ide n) α q.2))
      (I ×ˢ chartDomE (ide n) α) :=
    hΦ.continuousOn.comp h1 (fun q hq => ⟨hq.1, mem_univ _⟩)
  have h2 := hcont.isOpen_inter_preimage (hΦ.isOpen.prod (im_isOpen_chartDomE (ide n) α))
    (isOpen_extChartAt_source (I := 𝓘(ℝ, EuclideanSpace ℝ ι)) p)
  convert h2 using 1
  ext q
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, h3⟩

theorem isLagFlowH_flowRep (hΦ : IsFlowAKM (n := n) A I Φ) (α : M) (p : N) :
    IsLagFlowH (A.d p) (chart (EuclideanSpace ℝ ι) p).target (flowRepAK (n := n) (ι := ι) Φ α p)
      (flowDomI (n := n) (ι := ι) I Φ α p) where
  isOpen := isOpen_flowDomI hΦ α p
  smooth := hΦ.smooth α p
  mem q hq := (chart (EuclideanSpace ℝ ι) p).map_source hq.2.2
  inj t y hy := ((hΦ.imm t hy.1).lag α p).inj y hy.2
  lag t y hy a b := ((hΦ.imm t hy.1).lag α p).lag y hy.2 a b
  vel t y hy := hΦ.vel t hy.1 α p y hy.2

/-! ### The chart-independent volume density along the flow -/

/-- `G_z(s, y)`: the volume density of `Φ s` read in the chart `z` of `M` (and in the chart of `N` at the
image point). -/
noncomputable def GzH (A : AKMfd ι N) (Φ : ℝ → M → N) (z : M) (q : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  densAtAK A (fun d X => volH d X) (Φ q.1) (chartInv (ide n) z) q.2

/-- The vector density `P_e = pot · fluxH_e` of `Φ t`, read in the chart `z` of `M`. -/
noncomputable def PzH (A : AKMfd ι N) (Φ : ℝ → M → N) (t : ℝ) (z : M) (e : Fin n)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  densAtAKh A (fun d X h y => pairD d X h y) (Φ t) (chartInv (ide n) z) (fun y' => y' e) y

theorem GzH_eq_local (hA : IsAKMfd A) (hΦ : IsFlowAKM (n := n) A I Φ) {z : M} {q : ℝ × EuclideanSpace ℝ (Fin n)}
    (hq1 : q.1 ∈ I) (hq2 : q.2 ∈ chartDomE (ide n) z) {p : N}
    (hp : Φ q.1 (chartInv (ide n) z q.2) ∈ (chart (EuclideanSpace ℝ ι) p).source) :
    GzH A Φ z q = volH (A.d p) (fun y' => flowRepAK (n := n) (ι := ι) Φ z p (q.1, y')) q.2 :=
  densAtAK_eq_chart isNatDensAK_volH hA (hΦ.imm q.1 hq1) (isParam_chart (ide n) z) hq2 hp

theorem contDiffOn_GzH (hA : IsAKMfd A) (hΦ : IsFlowAKM (n := n) A I Φ) (z : M) :
    ContDiffOn ℝ ∞ (GzH A Φ z) (I ×ˢ chartDomE (ide n) z) := by
  intro q0 hq0
  set p : N := Φ q0.1 (chartInv (ide n) z q0.2) with hp
  have hq0D : q0 ∈ flowDomI (n := n) (ι := ι) I Φ z p := ⟨hq0.1, hq0.2, mem_extChartAt_source p⟩
  have hD := isOpen_flowDomI (ι := ι) hΦ z p
  have hv := vc_contDiffOn_volH_joint (hA.isAK p) (isLagFlowH_flowRep hΦ z p)
  have hat := hv.contDiffAt (hD.mem_nhds hq0D)
  refine (hat.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hD.mem_nhds hq0D] with q hq
  exact GzH_eq_local hA hΦ hq.1 hq.2.1 hq.2.2

/-- The pointwise time derivative of `G_z`, in chart-independent form. -/
theorem hasDerivAt_GzH (hA : IsAKMfd A) (hΦ : IsFlowAKM (n := n) A I Φ) {z : M} {t : ℝ} (ht : t ∈ I)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ chartDomE (ide n) z) :
    HasDerivAt (fun s => GzH A Φ z (s, y))
      (-densAtAK A (fun d X => potSqH d X) (Φ t) (chartInv (ide n) z) y +
        ∑ e, fderiv ℝ (PzH A Φ t z e) y (ebn e)) t := by
  set p : N := Φ t (chartInv (ide n) z y) with hp
  have hq : (t, y) ∈ flowDomI (n := n) (ι := ι) I Φ z p := ⟨ht, hy, mem_extChartAt_source p⟩
  have hD := isOpen_flowDomI (ι := ι) hΦ z p
  have h1 := hasDerivAt_volH_div (hA.isAK p) (isLagFlowH_flowRep hΦ z p) hq
  have hnhd : {s | (s, y) ∈ flowDomI (n := n) (ι := ι) I Φ z p} ∈ 𝓝 t :=
    (hD.preimage (continuous_id.prodMk continuous_const)).mem_nhds hq
  refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hnhd] with s hs
    exact GzH_eq_local hA hΦ hs.1 hs.2.1 hs.2.2
  have hpot : densAtAK A (fun d X => potSqH d X) (Φ t) (chartInv (ide n) z) y =
      potH (A.d p) (fun y' => flowRepAK (n := n) (ι := ι) Φ z p (t, y')) y ^ 2 *
        volH (A.d p) (fun y' => flowRepAK (n := n) (ι := ι) Φ z p (t, y')) y :=
    densAtAK_eq_chart isNatDensAK_potSqH hA (hΦ.imm t ht) (isParam_chart (ide n) z) hy
      (mem_extChartAt_source p)
  have hF := hΦ.imm t ht
  have hσ := isParam_chart (ide n) z (n := n)
  have hev : ∀ e, PzH A Φ t z e =ᶠ[𝓝 y] fun y' =>
      potH (A.d p) (fun y'' => flowRepAK (n := n) (ι := ι) Φ z p (t, y'')) y' *
        fluxH (A.d p) (fun y'' => flowRepAK (n := n) (ι := ι) Φ z p (t, y'')) e y' := by
    intro e
    have hV := isOpen_pieceSet (ι := ι) hF.continuous hσ p
    filter_upwards [hV.mem_nhds (show y ∈ pieceSet (ι := ι) (chartDomE (ide n) z) (chartInv (ide n) z) (Φ t) p from
      ⟨hy, mem_extChartAt_source p⟩)] with y' hy'
    have := densAtAKh_eq_chart isNatDensAKh_pairD hA hF hσ (fun y'' => y'' e) hy'.1 hy'.2
    rw [PzH, this]
    exact pairD_proj _ _ _ _
  rw [hpot]
  have : ∀ e, fderiv ℝ (PzH A Φ t z e) y = fderiv ℝ (fun y' =>
      potH (A.d p) (fun y'' => flowRepAK (n := n) (ι := ι) Φ z p (t, y'')) y' *
        fluxH (A.d p) (fun y'' => flowRepAK (n := n) (ι := ι) Φ z p (t, y'')) e y') y :=
    fun e => (hev e).fderiv_eq
  simp only [this]
  ring

theorem contDiffOn_PzH (hA : IsAKMfd A) (hΦ : IsFlowAKM (n := n) A I Φ) {t : ℝ} (ht : t ∈ I) (z : M)
    (e : Fin n) : ContDiffOn ℝ ∞ (PzH A Φ t z e) (chartDomE (ide n) z) := by
  intro y hy
  set p : N := Φ t (chartInv (ide n) z y) with hp
  have hF := hΦ.imm t ht
  have hσ := isParam_chart (ide n) z (n := n)
  have hV := isOpen_pieceSet (ι := ι) hF.continuous hσ p
  have hyV : y ∈ pieceSet (ι := ι) (chartDomE (ide n) z) (chartInv (ide n) z) (Φ t) p :=
    ⟨hy, mem_extChartAt_source p⟩
  have hL := ia_isLagH_param hF hσ p
  have hXO : ∀ x ∈ pieceSet (ι := ι) (chartDomE (ide n) z) (chartInv (ide n) z) (Φ t) p,
      (chart (EuclideanSpace ℝ ι) p ∘ Φ t ∘ chartInv (ide n) z) x ∈
        (chart (EuclideanSpace ℝ ι) p).target := fun x hx => (chart (EuclideanSpace ℝ ι) p).map_source hx.2
  have hsm : ContDiffOn ℝ ∞ (fun y' => potH (A.d p) (chart (EuclideanSpace ℝ ι) p ∘ Φ t ∘ chartInv (ide n) z) y' *
      fluxH (A.d p) (chart (EuclideanSpace ℝ ι) p ∘ Φ t ∘ chartInv (ide n) z) e y')
      (pieceSet (ι := ι) (chartDomE (ide n) z) (chartInv (ide n) z) (Φ t) p) :=
    (ve_contDiffOn_potH (hA.isAK p) hL hXO).mul (ve_contDiffOn_fluxH (hA.isAK p) hL hXO e)
  have hev : PzH A Φ t z e =ᶠ[𝓝 y] fun y' => potH (A.d p) (chart (EuclideanSpace ℝ ι) p ∘ Φ t ∘ chartInv (ide n) z) y' *
      fluxH (A.d p) (chart (EuclideanSpace ℝ ι) p ∘ Φ t ∘ chartInv (ide n) z) e y' := by
    filter_upwards [hV.mem_nhds hyV] with y' hy'
    have := densAtAKh_eq_chart isNatDensAKh_pairD hA hF hσ (fun y'' => y'' e) hy'.1 hy'.2
    rw [PzH, this]
    exact pairD_proj _ _ _ _
  exact ((hsm.contDiffAt (hV.mem_nhds hyV)).congr_of_eventuallyEq hev).contDiffWithinAt

variable [T2Space M] [CompactSpace M]

theorem vm_hasDerivAt_chartAK (atlas : IntAtlas (E := EuclideanSpace ℝ (Fin n)) M)
    (hA : IsAKMfd A) (hΦ : IsFlowAKM (n := n) A I Φ) {t : ℝ} (ht : t ∈ I) {z : M} (hz : z ∈ atlas.pts) :
    HasDerivAt (fun s => ∫ y in chartDomE (ide n) z, atlas.θ z (chartInv (ide n) z y) *
        (1 * densAtAK A (fun d X => volH d X) (Φ s) (chartInv (ide n) z) y))
      (-(∫ y in chartDomE (ide n) z, atlas.θ z (chartInv (ide n) z y) *
          (1 * densAtAK A (fun d X => potSqH d X) (Φ t) (chartInv (ide n) z) y))
        - intAKh atlas A (fun d X h y => pairD d X h y) (Φ t) (atlas.θ z)) t := by
  have hB := im_isOpen_chartDomE (ide n) z
  have hF := hΦ.imm t ht
  have hσ := isParam_chart (ide n) z (n := n)
  set w := vm_w (ide n) atlas z with hw
  have hwc : ContDiff ℝ ∞ w := vm_w_contDiff (ide n) atlas hz
  have hwK : HasCompactSupport w := vm_w_compact (ide n) atlas hz
  have hwB : tsupport w ⊆ chartDomE (ide n) z :=
    (vm_w_tsupport (ide n) atlas hz).trans (vm_K_sub (ide n) atlas hz)
  have hO : IsOpen (I ×ˢ chartDomE (ide n) z) := hΦ.isOpen.prod hB
  have hFs := contDiffOn_GzH hA hΦ z
  have h1 := hasDerivAt_integral_mul_slice hO hFs hwc.continuous hwK (t := t)
    (fun x hx => ⟨ht, hwB hx⟩)
  have hfun : (fun s => ∫ y in chartDomE (ide n) z, atlas.θ z (chartInv (ide n) z y) *
      (1 * densAtAK A (fun d X => volH d X) (Φ s) (chartInv (ide n) z) y)) =
      fun s => ∫ y, w y * GzH A Φ z (s, y) := by
    funext s
    exact vm_setIntegral_eq (atlas.θ z) (chartInv (ide n) z) hB.measurableSet
      (fun y => densAtAK A (fun d X => volH d X) (Φ s) (chartInv (ide n) z) y)
  rw [hfun]
  set V1 : EuclideanSpace ℝ (Fin n) → ℝ :=
    densAtAK A (fun d X => potSqH d X) (Φ t) (chartInv (ide n) z) with hV1
  have hV1c : ContinuousOn V1 (chartDomE (ide n) z) :=
    continuousOn_densAtAK isNatDensAK_potSqH hA hF hσ
  have hPs : ∀ e, ContDiffOn ℝ ∞ (PzH A Φ t z e) (chartDomE (ide n) z) := contDiffOn_PzH hA hΦ ht z
  have hPd : ∀ e, ContinuousOn (fun y => fderiv ℝ (PzH A Φ t z e) y (ebn e)) (chartDomE (ide n) z) :=
    fun e => ((hPs e).fderiv_of_isOpen hB (m := ∞) (by simp)).continuousOn.clm_apply continuousOn_const
  have hP1 : ∀ y ∈ chartDomE (ide n) z, fderiv ℝ (GzH A Φ z) (t, y) (1, 0) =
      -V1 y + ∑ e, fderiv ℝ (PzH A Φ t z e) y (ebn e) := by
    intro y hy
    have hq : (t, y) ∈ I ×ˢ chartDomE (ide n) z := ⟨ht, hy⟩
    have hd2 : HasDerivAt (fun s => GzH A Φ z (s, y)) (fderiv ℝ (GzH A Φ z) (t, y) (1, 0)) t :=
      vv_hasDerivAt_slice_t (G := EuclideanSpace ℝ (Fin n))
        ((hFs.contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp))
    exact hd2.unique (hasDerivAt_GzH hA hΦ ht hy)
  have hw0 : ∀ y, y ∉ tsupport w → w y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  have hwz : ∀ y, y ∉ tsupport w → fderiv ℝ w y = 0 := by
    intro y hy
    refine vc_fderiv_eq_zero ?_
    filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds hy] with z hz
    exact hw0 z hz
  have hibp : ∀ e, ∫ y, w y * fderiv ℝ (PzH A Φ t z e) y (ebn e) =
      -∫ y, fderiv ℝ w y (ebn e) * PzH A Φ t z e y := by
    intro e
    have hi1 : Integrable (fun y => fderiv ℝ w y (ebn e) * PzH A Φ t z e y) :=
      vc_integrable hwK hwB
        ((((hwc.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn).mul
          (hPs e).continuousOn) (fun y hy => by rw [hwz y hy]; simp)
    have hi2 : Integrable (fun y => w y * fderiv ℝ (PzH A Φ t z e) y (ebn e)) :=
      vc_integrable hwK hwB (hwc.continuous.continuousOn.mul (hPd e))
        (fun y hy => by rw [hw0 y hy]; simp)
    have hi3 : Integrable (fun y => w y * PzH A Φ t z e y) :=
      vc_integrable hwK hwB (hwc.continuous.continuousOn.mul (hPs e).continuousOn)
        (fun y hy => by rw [hw0 y hy]; simp)
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := w) (g := PzH A Φ t z e) (v := ebn e) hi1 hi2 hi3
      (fun x _ => hwc.differentiable (by simp) x)
      (fun x hx => ((hPs e).contDiffAt (hB.mem_nhds (hwB hx))).differentiableAt (by simp))
  have hA1 : Integrable (fun y => w y * V1 y) :=
    vc_integrable hwK hwB (hwc.continuous.continuousOn.mul hV1c) (fun y hy => by rw [hw0 y hy]; simp)
  have hDi : ∀ e, Integrable (fun y => w y * fderiv ℝ (PzH A Φ t z e) y (ebn e)) := fun e =>
    vc_integrable hwK hwB (hwc.continuous.continuousOn.mul (hPd e)) (fun y hy => by rw [hw0 y hy]; simp)
  have hBi : ∀ e, Integrable (fun y => fderiv ℝ w y (ebn e) * PzH A Φ t z e y) := fun e =>
    vc_integrable hwK hwB
      ((((hwc.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn).mul
        (hPs e).continuousOn) (fun y hy => by rw [hwz y hy]; simp)
  have hval : ∫ y, w y * fderiv ℝ (GzH A Φ z) (t, y) (1, 0) =
      -(∫ y, w y * V1 y) - ∫ y, ∑ e, fderiv ℝ w y (ebn e) * PzH A Φ t z e y := by
    have e1 : ∀ y, w y * fderiv ℝ (GzH A Φ z) (t, y) (1, 0) =
        -(w y * V1 y) + ∑ e, w y * fderiv ℝ (PzH A Φ t z e) y (ebn e) := by
      intro y
      by_cases hy : y ∈ tsupport w
      · rw [hP1 y (hwB hy), mul_add, Finset.mul_sum]
        ring
      · rw [hw0 y hy]
        simp
    simp only [e1]
    have hAn : Integrable (fun y => -(w y * V1 y)) := hA1.neg
    rw [integral_add hAn (integrable_finsetSum _ fun e _ => hDi e), integral_neg,
      integral_finsetSum _ fun e _ => hDi e, integral_finsetSum _ fun e _ => hBi e,
      Finset.sum_congr rfl fun e _ => hibp e, Finset.sum_neg_distrib]
    ring
  have hsupp : tsupport (atlas.θ z) ⊆ chartInv (ide n) z '' chartDomE (ide n) z := fun p hp =>
    ⟨chartFwd (ide n) z p, im_chartFwd_mem (ide n) (atlas.supp z hz hp),
      im_chartInv_chartFwd (ide n) (atlas.supp z hz hp)⟩
  have hPair : ∫ y, ∑ e, fderiv ℝ w y (ebn e) * PzH A Φ t z e y =
      intAKh atlas A (fun d X h y => pairD d X h y) (Φ t) (atlas.θ z) := by
    rw [intAKh_eq_param atlas isNatDensAKh_pairD hA hF (atlas.smooth z hz) hσ hsupp]
    have hvan : ∀ y, y ∉ chartDomE (ide n) z → ∑ e, fderiv ℝ w y (ebn e) * PzH A Φ t z e y = 0 := by
      intro y hy
      have : y ∉ tsupport w := fun h => hy (hwB h)
      simp [hwz y this]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero hvan).symm.trans ?_
    refine setIntegral_congr_fun hB.measurableSet fun y hy => ?_
    have hevw : w =ᶠ[𝓝 y] (atlas.θ z ∘ chartInv (ide n) z) := by
      filter_upwards [hB.mem_nhds hy] with y' hy'
      exact Set.indicator_of_mem hy' _
    show _ = pairD (A.d (Φ t (chartInv (ide n) z y)))
      (chart (EuclideanSpace ℝ ι) (Φ t (chartInv (ide n) z y)) ∘ Φ t ∘ chartInv (ide n) z)
      (atlas.θ z ∘ chartInv (ide n) z) y
    unfold pairD
    rw [hevw.fderiv_eq]
    refine Finset.sum_congr rfl fun e _ => ?_
    have : PzH A Φ t z e y = potH (A.d (Φ t (chartInv (ide n) z y)))
        (chart (EuclideanSpace ℝ ι) (Φ t (chartInv (ide n) z y)) ∘ Φ t ∘ chartInv (ide n) z) y *
        fluxH (A.d (Φ t (chartInv (ide n) z y)))
        (chart (EuclideanSpace ℝ ι) (Φ t (chartInv (ide n) z y)) ∘ Φ t ∘ chartInv (ide n) z) e y :=
      pairD_proj _ _ _ _
    rw [this]
    ring
  have hVa : ∫ y in chartDomE (ide n) z, atlas.θ z (chartInv (ide n) z y) * (1 * V1 y) =
      ∫ y, w y * V1 y :=
    vm_setIntegral_eq (atlas.θ z) (chartInv (ide n) z) hB.measurableSet V1
  rw [hVa, ← hPair]
  exact h1.congr_deriv hval

/-! ### Linearity of `intAKh pairD` in the cut-off -/

theorem intAKh_pair_sum (atlas : IntAtlas (E := EuclideanSpace ℝ (Fin n)) M) (hA : IsAKMfd A)
    {F : M → N} (hF : IsLagImmAK (n := n) A F) {α : Type*} (s : Finset α) (h : α → M → ℝ)
    (hh : ∀ a ∈ s, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ (h a)) :
    intAKh atlas A (fun d X h y => pairD d X h y) F (fun p => ∑ a ∈ s, h a p) =
      ∑ a ∈ s, intAKh atlas A (fun d X h y => pairD d X h y) F (h a) := by
  unfold intAKh
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hB := im_isOpen_chartDomE (ide n) z
  have hσ := isParam_chart (ide n) z (n := n)
  have hKc : IsCompact ((chartFwd (ide n) z) '' tsupport (atlas.θ z)) :=
    ((isClosed_tsupport _).isCompact).image_of_continuousOn
      ((im_continuousOn_chartFwd (ide n) z).mono (atlas.supp z hz))
  have hKB : (chartFwd (ide n) z) '' tsupport (atlas.θ z) ⊆ chartDomE (ide n) z := by
    rintro _ ⟨p, hp, rfl⟩; exact im_chartFwd_mem (ide n) (atlas.supp z hz hp)
  have hint : ∀ a ∈ s, Integrable (fun y => atlas.θ z (chartInv (ide n) z y) *
      densAtAKh A (fun d X h y => pairD d X h y) F (chartInv (ide n) z) (h a ∘ chartInv (ide n) z) y)
      (volume.restrict (chartDomE (ide n) z)) := by
    intro a ha
    have hdc := continuousOn_densAtAKh isNatDensAKh_pairD hA hF hσ
      (im_contDiffOn_chart (ide n) (hh a ha) z)
    refine im_integrableOn_of_vanish hB ?_ hKc hKB ?_
    · exact ((atlas.smooth z hz).continuous.comp_continuousOn (im_continuousOn_chartInv (ide n) z)).mul hdc
    · intro y hy hyK
      have : atlas.θ z (chartInv (ide n) z y) = 0 := by
        by_contra hne
        exact hyK ⟨chartInv (ide n) z y, subset_tsupport _ (Function.mem_support.2 hne),
          im_chartFwd_chartInv (ide n) hy⟩
      rw [this, zero_mul]
  rw [← integral_finsetSum _ hint]
  refine setIntegral_congr_fun hB.measurableSet fun y hy => ?_
  have hdiff : ∀ a ∈ s, DifferentiableAt ℝ (h a ∘ chartInv (ide n) z) y := fun a ha =>
    ((im_contDiffOn_chart (ide n) (hh a ha) z).contDiffAt (hB.mem_nhds hy)).differentiableAt (by simp)
  have := pairD_sum s (A.d (F (chartInv (ide n) z y)))
    (chart (EuclideanSpace ℝ ι) (F (chartInv (ide n) z y)) ∘ F ∘ chartInv (ide n) z)
    (fun a => h a ∘ chartInv (ide n) z) hdiff
  show atlas.θ z (chartInv (ide n) z y) * pairD (A.d (F (chartInv (ide n) z y)))
    (chart (EuclideanSpace ℝ ι) (F (chartInv (ide n) z y)) ∘ F ∘ chartInv (ide n) z)
    (fun y' => ∑ a ∈ s, (h a ∘ chartInv (ide n) z) y') y = _
  rw [this, Finset.mul_sum]
  rfl

theorem intAKh_pair_const (atlas : IntAtlas (E := EuclideanSpace ℝ (Fin n)) M) (F : M → N) (c : ℝ) :
    intAKh atlas A (fun d X h y => pairD d X h y) F (fun _ => c) = 0 := by
  unfold intAKh
  refine Finset.sum_eq_zero fun z _ => ?_
  have : ∀ y, densAtAKh A (fun d X h y => pairD d X h y) F (chartInv (ide n) z)
      ((fun _ : M => c) ∘ chartInv (ide n) z) y = 0 := fun y => pairD_const _ _ c y
  simp [this]

/-! ### The derivative of the volume -/

/-- **The first variation of volume**: `d/dt vol(Φ t) = -∫_M pot² dV`. -/
theorem hasDerivAt_volAK (atlas : IntAtlas (E := EuclideanSpace ℝ (Fin n)) M) (hA : IsAKMfd A)
    (hΦ : IsFlowAKM (n := n) A I Φ) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s => volAK atlas A (Φ s) (fun _ => 1))
      (-intAK atlas A (fun d X => potSqH d X) (Φ t) (fun _ => 1)) t := by
  have hsum := HasDerivAt.fun_sum (u := atlas.pts)
    (A := fun z s => ∫ y in chartDomE (ide n) z, atlas.θ z (chartInv (ide n) z y) *
        (1 * densAtAK A (fun d X => volH d X) (Φ s) (chartInv (ide n) z) y))
    (A' := fun z => -(∫ y in chartDomE (ide n) z, atlas.θ z (chartInv (ide n) z y) *
          (1 * densAtAK A (fun d X => potSqH d X) (Φ t) (chartInv (ide n) z) y))
        - intAKh atlas A (fun d X h y => pairD d X h y) (Φ t) (atlas.θ z))
    (fun z hz => vm_hasDerivAt_chartAK atlas hA hΦ ht hz)
  have hdiv : ∑ z ∈ atlas.pts, intAKh atlas A (fun d X h y => pairD d X h y) (Φ t) (atlas.θ z) = 0 := by
    rw [← intAKh_pair_sum atlas hA (hΦ.imm t ht) atlas.pts atlas.θ atlas.smooth]
    have : (fun p => ∑ z ∈ atlas.pts, atlas.θ z p) = fun _ => (1 : ℝ) := funext atlas.sum_eq_one
    rw [this]
    exact intAKh_pair_const atlas (Φ t) 1
  have hE : ∑ z ∈ atlas.pts, (-(∫ y in chartDomE (ide n) z, atlas.θ z (chartInv (ide n) z y) *
          (1 * densAtAK A (fun d X => potSqH d X) (Φ t) (chartInv (ide n) z) y))
        - intAKh atlas A (fun d X h y => pairD d X h y) (Φ t) (atlas.θ z)) =
      -intAK atlas A (fun d X => potSqH d X) (Φ t) (fun _ => 1) := by
    rw [Finset.sum_sub_distrib, hdiv, sub_zero, Finset.sum_neg_distrib]
    rfl
  rw [hE] at hsum
  exact hsum

/-! ### Monotonicity -/

theorem volAK_antitoneOn (atlas : IntAtlas (E := EuclideanSpace ℝ (Fin n)) M) (hA : IsAKMfd A)
    {a b : ℝ} (hΦ : IsFlowAKM (n := n) A (Ioo a b) Φ) :
    AntitoneOn (fun s => volAK atlas A (Φ s) (fun _ => 1)) (Ioo a b) := by
  have hder : ∀ t ∈ Ioo a b, HasDerivAt (fun s => volAK atlas A (Φ s) (fun _ => 1))
      (-intAK atlas A (fun d X => potSqH d X) (Φ t) (fun _ => 1)) t :=
    fun t ht => hasDerivAt_volAK atlas hA hΦ ht
  have hnn : ∀ t ∈ Ioo a b, 0 ≤ intAK atlas A (fun d X => potSqH d X) (Φ t) (fun _ => (1 : ℝ)) := fun t ht =>
    intAK_nonneg atlas hA (hΦ.imm t ht) (fun _ => zero_le_one)
      (fun d O X Ω x hd hX hXO hx => mul_nonneg (sq_nonneg _) volH_nonneg)
  refine antitoneOn_of_deriv_nonpos (convex_Ioo a b)
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioo]
    exact fun t ht => (hder t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]
    intro t ht
    rw [(hder t ht).deriv]
    exact neg_nonpos.2 (hnn t ht)

/-! ### Axiom checks -/

/-- info: 'CWFlow.AK.contDiffOn_GzH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contDiffOn_GzH

/-- info: 'CWFlow.AK.hasDerivAt_volAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasDerivAt_volAK

/-- info: 'CWFlow.AK.volAK_antitoneOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms volAK_antitoneOn

end CWFlow.AK
