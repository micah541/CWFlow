import CWFlow.Tier3.VolEvolAK
import CWFlow.Extension.VolChart

/-!
# The time derivative of a cut-off volume integral, in one chart of an almost Kähler target (P14i, part 2)

The variable-metric version of tier 1's `CWFlow/Extension/VolChart.lean`. For a jointly smooth family
`Y_t : ℝⁿ → ℝ^ι` of Lagrangian immersions (on `I ×ˢ B`) moving by `velH d (Y t)` and a smooth compactly
supported cut-off `w` with `tsupport w ⊆ B`,

`d/dt ∫ w √det g_t = -∫ w pot² √det g - ∫ Σ_d pot · fluxH_d · ∂_d w`

(`hasDerivAt_integral_volH`), where `fluxH_d = √det g · g^{dc} μ_c`. The proof differentiates under the
integral sign (`hasDerivAt_integral_mul_slice`), uses the divergence form `hasDerivAt_volH_div` of the
pointwise identity and integrates by parts once in each coordinate direction.
-/

open MeasureTheory
open scoped ContDiff Matrix Topology

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

open CWFlow.Extension

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
variable {d : AKData ι} {Oa : Set (EuclideanSpace ℝ ι)}
  {Y : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι} {O : Set (ℝ × EuclideanSpace ℝ (Fin n))}

/-! ### Smoothness -/

/-- Joint smoothness of `(s, y) ↦ volH d (Y s) y`. -/
theorem vc_contDiffOn_volH_joint (hd : IsAK d Oa) (hF : IsLagFlowH d Oa Y O) :
    ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin n) => volH d (fun y' => Y (q.1, y')) q.2) O := by
  have hDY : ContDiffOn ℝ ∞ (fderiv ℝ Y) O := hF.smooth.fderiv_of_isOpen hF.isOpen (by simp)
  have hdX : ∀ (q : ℝ × EuclideanSpace ℝ (Fin n)) (a : Fin n) (i : ι), q ∈ O →
      dXi (fun y' => Y (q.1, y')) q.2 a i = fderiv ℝ Y q (0, ebn a) i := by
    intro q a i hq
    have h := ve_dXs_eq (Y := Y) (s := q.1) (y := q.2)
      ((hF.smooth.contDiffAt (hF.isOpen.mem_nhds hq)).differentiableAt (by simp)) (ebn a)
    unfold dXi
    rw [h]
  have hg : ∀ a b, ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
      gH d (fun y' => Y (q.1, y')) q.2 a b) O := by
    intro a b
    have hdx : ∀ a i, ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
        fderiv ℝ Y q (0, ebn a) i) O := fun a i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
        (hDY.clm_apply (contDiffOn_const (c := ((0 : ℝ), (ebn a : EuclideanSpace ℝ (Fin n))))))
    have hsm : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin n) => ∑ i, ∑ j,
        d.h (Y q) i j * fderiv ℝ Y q (0, ebn a) i * fderiv ℝ Y q (0, ebn b) j) O :=
      ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
        (((hd.smooth_h i j).comp hF.smooth (fun q hq => hF.mem q hq)).mul (hdx a i)).mul (hdx b j)
    refine hsm.congr (fun q hq => ?_)
    show ∑ i, ∑ j, d.h (Y (q.1, q.2)) i j * dXi (fun y' => Y (q.1, y')) q.2 a i *
      dXi (fun y' => Y (q.1, y')) q.2 b j = _
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hdX q a i hq, hdX q b j hq]
  have hdet := ims_contDiffOn_det hg
  refine hdet.sqrt fun q hq => ?_
  have hLq := hF.isLagH q.1
  exact (iv_gH_posdef hd hLq (fun x hx => hF.mem _ hx) (x := q.2) hq).det_pos.ne'

/-- `potH` is smooth. -/
theorem ve_cd_potH {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hd : IsAK d Oa) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ Oa) (hx : x ∈ Ω) :
    ContDiffAt ℝ ∞ (potH d X) x := by
  have hD : ∀ a, ContDiffAt ℝ ∞ (fun x' => fderiv ℝ (fluxH d X a) x' (ebn a)) x := fun a =>
    ((iv_cd_flux hd hX hXO hx a).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hv : ContDiffAt ℝ ∞ (fun x' => (volH d X x')⁻¹) x :=
    (iv_cd_vol hd hX hXO hx).inv (by
      unfold volH
      exact (Real.sqrt_pos.2 (iv_gH_posdef hd hX hXO hx).det_pos).ne')
  exact hv.mul (ContDiffAt.sum fun a _ => hD a)

theorem ve_contDiffOn_potH {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hd : IsAK d Oa) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ Oa) :
    ContDiffOn ℝ ∞ (potH d X) Ω := fun _ hx => (ve_cd_potH hd hX hXO hx).contDiffWithinAt

theorem ve_contDiffOn_fluxH {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hd : IsAK d Oa) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ Oa) (a : Fin n) :
    ContDiffOn ℝ ∞ (fluxH d X a) Ω := fun _ hx => (iv_cd_flux hd hX hXO hx a).contDiffWithinAt

/-! ### The main theorem -/

theorem hasDerivAt_integral_volH (hd : IsAK d Oa)
    {I : Set ℝ} {B : Set (EuclideanSpace ℝ (Fin n))} (hI : IsOpen I) (hB : IsOpen B)
    (hF : IsLagFlowH d Oa Y (I ×ˢ B))
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hwB : tsupport w ⊆ B) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s => ∫ y, w y * volH d (fun y' => Y (s, y')) y)
      (-(∫ y, w y * (potH d (fun y' => Y (t, y')) y ^ 2 * volH d (fun y' => Y (t, y')) y))
        - ∫ y, ∑ e, potH d (fun y' => Y (t, y')) y * fluxH d (fun y' => Y (t, y')) e y *
            fderiv ℝ w y (ebn e)) t := by
  have hO : IsOpen (I ×ˢ B) := hF.isOpen
  have hLt : IsLagH d (fun y' => Y (t, y')) B :=
    { isOpen := hB
      smooth := hF.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y hy => ⟨ht, hy⟩)
      inj := fun y hy => hF.inj t y ⟨ht, hy⟩
      lag := fun y hy a b => hF.lag t y ⟨ht, hy⟩ a b }
  have hXO : ∀ x ∈ B, (fun y' => Y (t, y')) x ∈ Oa := fun x hx => hF.mem _ ⟨ht, hx⟩
  have hFs := vc_contDiffOn_volH_joint hd hF
  have h1 := hasDerivAt_integral_mul_slice hO hFs hw.continuous hwc (t := t)
    (fun x hx => ⟨ht, hwB hx⟩)
  -- smoothness on `B`
  have hp : ContDiffOn ℝ ∞ (potH d (fun y' => Y (t, y'))) B := ve_contDiffOn_potH hd hLt hXO
  have hfl : ∀ e, ContDiffOn ℝ ∞ (fluxH d (fun y' => Y (t, y')) e) B := ve_contDiffOn_fluxH hd hLt hXO
  have hvol : ContDiffOn ℝ ∞ (volH d (fun y' => Y (t, y'))) B := contDiffOn_volH hd hLt hXO
  have hG : ∀ e, ContDiffOn ℝ ∞ (fun y => potH d (fun y' => Y (t, y')) y *
      fluxH d (fun y' => Y (t, y')) e y) B := fun e => hp.mul (hfl e)
  have hGd : ∀ e, ContinuousOn (fun y => fderiv ℝ (fun y => potH d (fun y' => Y (t, y')) y *
      fluxH d (fun y' => Y (t, y')) e y) y (ebn e)) B := fun e =>
    ((hG e).fderiv_of_isOpen hB (m := ∞) (by simp)).continuousOn.clm_apply continuousOn_const
  -- pointwise time derivative
  have hP1 : ∀ y ∈ B,
      fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) => volH d (fun y' => Y (q.1, y')) q.2) (t, y)
        (1, 0) =
      -(potH d (fun y' => Y (t, y')) y) ^ 2 * volH d (fun y' => Y (t, y')) y +
        ∑ e, fderiv ℝ (fun y' => potH d (fun y' => Y (t, y')) y' *
          fluxH d (fun y' => Y (t, y')) e y') y (ebn e) := by
    intro y hy
    have hq : (t, y) ∈ I ×ˢ B := ⟨ht, hy⟩
    have hd1 := hasDerivAt_volH_div hd hF hq
    have hd2 : HasDerivAt (fun s => volH d (fun y' => Y (s, y')) y)
        (fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) => volH d (fun y' => Y (q.1, y')) q.2)
          (t, y) (1, 0)) t :=
      vv_hasDerivAt_slice_t (G := EuclideanSpace ℝ (Fin n))
        ((hFs.contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp))
    rw [hd2.unique hd1]
  have hw0 : ∀ y, y ∉ tsupport w → w y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  have hwz : ∀ y, y ∉ tsupport w → fderiv ℝ w y = 0 := by
    intro y hy
    refine vc_fderiv_eq_zero ?_
    filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds hy] with z hz
    exact hw0 z hz
  -- integration by parts in each direction
  have hibp : ∀ e, ∫ y, w y * fderiv ℝ (fun y => potH d (fun y' => Y (t, y')) y *
        fluxH d (fun y' => Y (t, y')) e y) y (ebn e) =
      -∫ y, fderiv ℝ w y (ebn e) * (potH d (fun y' => Y (t, y')) y *
        fluxH d (fun y' => Y (t, y')) e y) := by
    intro e
    have hi1 : Integrable (fun y => fderiv ℝ w y (ebn e) * (potH d (fun y' => Y (t, y')) y *
        fluxH d (fun y' => Y (t, y')) e y)) :=
      vc_integrable hwc hwB
        ((((hw.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn).mul
          (hG e).continuousOn) (fun y hy => by rw [hwz y hy]; simp)
    have hi2 : Integrable (fun y => w y * fderiv ℝ (fun y => potH d (fun y' => Y (t, y')) y *
        fluxH d (fun y' => Y (t, y')) e y) y (ebn e)) :=
      vc_integrable hwc hwB (hw.continuous.continuousOn.mul (hGd e))
        (fun y hy => by rw [hw0 y hy]; simp)
    have hi3 : Integrable (fun y => w y * (potH d (fun y' => Y (t, y')) y *
        fluxH d (fun y' => Y (t, y')) e y)) :=
      vc_integrable hwc hwB (hw.continuous.continuousOn.mul (hG e).continuousOn)
        (fun y hy => by rw [hw0 y hy]; simp)
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := w) (g := fun y => potH d (fun y' => Y (t, y')) y * fluxH d (fun y' => Y (t, y')) e y)
      (v := ebn e) hi1 hi2 hi3
      (fun x _ => hw.differentiable (by simp) x)
      (fun x hx => ((hG e).contDiffAt (hB.mem_nhds (hwB hx))).differentiableAt (by simp))
  have hA : Integrable (fun y => w y * (potH d (fun y' => Y (t, y')) y ^ 2 *
      volH d (fun y' => Y (t, y')) y)) :=
    vc_integrable hwc hwB (hw.continuous.continuousOn.mul ((hp.continuousOn.pow 2).mul hvol.continuousOn))
      (fun y hy => by rw [hw0 y hy]; simp)
  have hDi : ∀ e, Integrable (fun y => w y * fderiv ℝ (fun y => potH d (fun y' => Y (t, y')) y *
        fluxH d (fun y' => Y (t, y')) e y) y (ebn e)) := fun e =>
    vc_integrable hwc hwB (hw.continuous.continuousOn.mul (hGd e))
      (fun y hy => by rw [hw0 y hy]; simp)
  have hBi : ∀ e, Integrable (fun y => fderiv ℝ w y (ebn e) * (potH d (fun y' => Y (t, y')) y *
        fluxH d (fun y' => Y (t, y')) e y)) := fun e =>
    vc_integrable hwc hwB
      ((((hw.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn).mul
        (hG e).continuousOn) (fun y hy => by rw [hwz y hy]; simp)
  have hval : ∫ y, w y * fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
        volH d (fun y' => Y (q.1, y')) q.2) (t, y) (1, 0) =
      -(∫ y, w y * (potH d (fun y' => Y (t, y')) y ^ 2 * volH d (fun y' => Y (t, y')) y))
        - ∫ y, ∑ e, potH d (fun y' => Y (t, y')) y * fluxH d (fun y' => Y (t, y')) e y *
            fderiv ℝ w y (ebn e) := by
    have e1 : ∀ y, w y * fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
          volH d (fun y' => Y (q.1, y')) q.2) (t, y) (1, 0) =
        -(w y * (potH d (fun y' => Y (t, y')) y ^ 2 * volH d (fun y' => Y (t, y')) y)) +
          ∑ e, w y * fderiv ℝ (fun y => potH d (fun y' => Y (t, y')) y *
            fluxH d (fun y' => Y (t, y')) e y) y (ebn e) := by
      intro y
      by_cases hy : y ∈ tsupport w
      · rw [hP1 y (hwB hy), mul_add, Finset.mul_sum]
        ring
      · rw [hw0 y hy]
        simp
    have e2 : ∀ y, ∑ e, potH d (fun y' => Y (t, y')) y * fluxH d (fun y' => Y (t, y')) e y *
        fderiv ℝ w y (ebn e) =
        ∑ e, fderiv ℝ w y (ebn e) * (potH d (fun y' => Y (t, y')) y *
          fluxH d (fun y' => Y (t, y')) e y) := fun y =>
      Finset.sum_congr rfl fun e _ => by ring
    simp only [e1, e2]
    have hAn : Integrable (fun y => -(w y * (potH d (fun y' => Y (t, y')) y ^ 2 *
        volH d (fun y' => Y (t, y')) y))) := hA.neg
    rw [integral_add hAn (integrable_finsetSum _ fun e _ => hDi e), integral_neg,
      integral_finset_sum _ fun e _ => hDi e, integral_finset_sum _ fun e _ => hBi e,
      Finset.sum_congr rfl fun e _ => hibp e, Finset.sum_neg_distrib]
    ring
  exact h1.congr_deriv hval

/-- info: 'CWFlow.AK.hasDerivAt_integral_volH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasDerivAt_integral_volH

end CWFlow.AK
