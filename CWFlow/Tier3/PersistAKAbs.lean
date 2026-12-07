import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Gronwall estimates for a smooth family on an open set of `ℝ × ℝⁿ` (P14l-a, abstract part)

Variant of `Extension/Persist.lean` (`ps_flow_estimates`) in which the family `Y` is only defined and smooth on
an arbitrary open set `S ⊆ ℝ × ℝⁿ` (in tier 3 the part `GoodSet` where the flow lies in a net chart); the
estimates are pointwise in `y`: they only need `[t₀, t] × {y} ⊆ S`.
-/

open Metric Set
open scoped ContDiff Topology

namespace CWFlow.AK

section Abstract

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

theorem psA_hasFDerivAt_slice {Y : ℝ × 𝔼 → V} {S : Set (ℝ × 𝔼)} (hS : IsOpen S)
    (hY : ContDiffOn ℝ ∞ Y S) {s : ℝ} {y : 𝔼} (h : (s, y) ∈ S) :
    HasFDerivAt (fun y' => Y (s, y')) ((fderiv ℝ Y (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ 𝔼)) y := by
  have hat : ContDiffAt ℝ ∞ Y (s, y) := hY.contDiffAt (hS.mem_nhds h)
  exact (hat.differentiableAt (by simp)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right s y)

theorem psA_hasDerivAt_dY {Y : ℝ × 𝔼 → V} {W : ℝ → 𝔼 → V} {S : Set (ℝ × 𝔼)} (hS : IsOpen S)
    (hY : ContDiffOn ℝ ∞ Y S)
    (hW1 : ∀ p ∈ S, HasDerivAt (fun s => Y (s, p.2)) (W p.1 p.2) p.1)
    {t : ℝ} {y : 𝔼} (hty : (t, y) ∈ S) (v : 𝔼) :
    HasDerivAt (fun s => fderiv ℝ (fun y' => Y (s, y')) y v) (fderiv ℝ (W t) y v) t := by
  have hY2 : ∀ p ∈ S, ContDiffAt ℝ ∞ Y p := fun p hp => hY.contDiffAt (hS.mem_nhds hp)
  have hg : ∀ p ∈ S, ContDiffAt ℝ ∞ (fderiv ℝ Y) p := fun p hp =>
    (hY2 p hp).fderiv_right (m := ∞) (by simp)
  have hgd : HasFDerivAt (fderiv ℝ Y) (fderiv ℝ (fderiv ℝ Y) (t, y)) (t, y) :=
    ((hg (t, y) hty).differentiableAt (by simp)).hasFDerivAt
  have hsym := (hY2 (t, y) hty).isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.2 le_top)
  have hline : HasDerivAt (fun s : ℝ => ((s, y) : ℝ × 𝔼)) (((1 : ℝ), (0 : 𝔼)) : ℝ × 𝔼) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
  have h1 : HasDerivAt (fun s => fderiv ℝ Y (s, y))
      (fderiv ℝ (fderiv ℝ Y) (t, y) ((1 : ℝ), (0 : 𝔼))) t :=
    hgd.comp_hasDerivAt t hline
  have h2 : HasDerivAt (fun s => fderiv ℝ Y (s, y) ((0 : ℝ), v))
      (fderiv ℝ (fderiv ℝ Y) (t, y) ((1 : ℝ), (0 : 𝔼)) ((0 : ℝ), v)) t :=
    (ContinuousLinearMap.apply ℝ V ((0 : ℝ), v)).hasFDerivAt.comp_hasDerivAt t h1
  have hSt : ∀ᶠ s in nhds t, (s, y) ∈ S :=
    (hS.preimage (continuous_id.prodMk continuous_const)).mem_nhds hty
  have h3 : HasDerivAt (fun s => fderiv ℝ (fun y' => Y (s, y')) y v)
      (fderiv ℝ (fderiv ℝ Y) (t, y) ((1 : ℝ), (0 : 𝔼)) ((0 : ℝ), v)) t := by
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hSt] with s hs
    rw [(psA_hasFDerivAt_slice hS hY hs).fderiv]
    simp
  have hSy : ∀ᶠ y' in nhds y, (t, y') ∈ S :=
    (hS.preimage (continuous_const.prodMk continuous_id)).mem_nhds hty
  have hev : W t =ᶠ[nhds y] fun y' => fderiv ℝ Y (t, y') ((1 : ℝ), (0 : 𝔼)) := by
    filter_upwards [hSy] with y' hy'
    have hl' : HasDerivAt (fun s : ℝ => ((s, y') : ℝ × 𝔼)) (((1 : ℝ), (0 : 𝔼)) : ℝ × 𝔼) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t y')
    have hd2 : HasDerivAt (fun s => Y (s, y')) (fderiv ℝ Y (t, y') ((1 : ℝ), (0 : 𝔼))) t :=
      ((hY2 (t, y') hy').differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hl'
    exact (hW1 (t, y') hy').unique hd2
  have hk : HasFDerivAt (fun y' => fderiv ℝ Y (t, y'))
      ((fderiv ℝ (fderiv ℝ Y) (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ 𝔼)) y :=
    hgd.comp y (hasFDerivAt_prodMk_right t y)
  have hk2 := (ContinuousLinearMap.apply ℝ V ((1 : ℝ), (0 : 𝔼))).hasFDerivAt.comp y hk
  have hfd : fderiv ℝ (W t) y v =
      fderiv ℝ (fderiv ℝ Y) (t, y) ((0 : ℝ), v) ((1 : ℝ), (0 : 𝔼)) := by
    rw [hev.fderiv_eq]
    rw [show (fun y' => fderiv ℝ Y (t, y') ((1 : ℝ), (0 : 𝔼))) =
      (ContinuousLinearMap.apply ℝ V ((1 : ℝ), (0 : 𝔼))) ∘ (fun y' => fderiv ℝ Y (t, y')) from rfl]
    rw [hk2.fderiv]
    simp
  rw [hfd, ← hsym ((1 : ℝ), (0 : 𝔼)) ((0 : ℝ), v)]
  exact h3

theorem psA_flow_estimates {Y : ℝ × 𝔼 → V} {W : ℝ → 𝔼 → V} {S : Set (ℝ × 𝔼)} {C : ℝ} (hC : 0 < C)
    (hS : IsOpen S) (hY : ContDiffOn ℝ ∞ Y S)
    (hW1 : ∀ p ∈ S, HasDerivAt (fun s => Y (s, p.2)) (W p.1 p.2) p.1)
    {t₀ t : ℝ} (hts : t₀ ≤ t) {y : 𝔼} (hmem : ∀ s ∈ Icc t₀ t, (s, y) ∈ S)
    (hW2 : ∀ s ∈ Icc t₀ t, ‖W s y‖ ≤ C)
    (hW3 : ∀ s ∈ Icc t₀ t, ∀ v,
      ‖fderiv ℝ (W s) y v‖ ≤ C * ‖fderiv ℝ (fun y' => Y (s, y')) y v‖) :
    ‖Y (t, y) - Y (t₀, y)‖ ≤ C * (t - t₀) ∧
      ∀ v, ‖fderiv ℝ (fun y' => Y (t, y')) y v - fderiv ℝ (fun y' => Y (t₀, y')) y v‖ ≤
        (Real.exp (C * (t - t₀)) - 1) * ‖fderiv ℝ (fun y' => Y (t₀, y')) y v‖ := by
  constructor
  · exact norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => Y (s, y))
      (f' := fun s => W s y)
      (fun s hs => (hW1 (s, y) (hmem s hs)).hasDerivWithinAt)
      (fun s hs => hW2 s ⟨hs.1, hs.2.le⟩) t ⟨hts, le_rfl⟩
  · intro v
    set D : ℝ → V := fun s => fderiv ℝ (fun y' => Y (s, y')) y v with hD
    have hd : ∀ s ∈ Icc t₀ t, HasDerivAt D (fderiv ℝ (W s) y v) s := fun s hs =>
      psA_hasDerivAt_dY hS hY hW1 (hmem s hs) v
    have key := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun s => D s - D t₀)
      (f' := fun s => fderiv ℝ (W s) y v) (δ := 0) (K := C) (ε := C * ‖D t₀‖) (a := t₀) (b := t)
      (fun s hs => ((hd s hs).sub_const _).continuousAt.continuousWithinAt)
      (fun s hs => ((hd s (Ico_subset_Icc_self hs)).sub_const _).hasDerivWithinAt)
      (by simp)
      (fun s hs => by
        have h1 := hW3 s (Ico_subset_Icc_self hs) v
        have h2 := norm_le_norm_add_norm_sub' (D s) (D t₀)
        have h3 := mul_le_mul_of_nonneg_left h2 hC.le
        show ‖fderiv ℝ (W s) y v‖ ≤ C * ‖D s - D t₀‖ + C * ‖D t₀‖
        change ‖fderiv ℝ (W s) y v‖ ≤ C * ‖D s‖ at h1
        nlinarith)
    have := key t ⟨hts, le_rfl⟩
    rw [gronwallBound_of_K_ne_0 hC.ne'] at this
    refine this.trans (le_of_eq ?_)
    field_simp
    ring

end Abstract

end CWFlow.AK
