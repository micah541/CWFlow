import CWFlow.Moser.Theorem

/-!
# The derivative of Moser's time-one map at a zero of the primitive

Tier 3 (blueprint P13b).  If `β z = 0`, `Dβ(z) = 0`, and the constant curve at `z` is a Moser curve (the good set
contains `[0, 1] × {z}`), then `X_t(z) = 0` and `DX_t(z) = 0` for all `t`, so the variational equation gives
`D(moserEnd)(z) = id` (`fderiv_moserEnd_of_zero`).
-/

open ContinuousAlternatingMap Filter Set Function

open scoped Topology ContDiff

noncomputable section

namespace CWFlow

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {lam β : W → W →L[ℝ] ℝ} {O : Set W}

/-- The Moser field is stationary at a zero `z` of `β` with `Dβ(z) = 0`, to first order. -/
theorem hasFDerivAt_moserField_of_zero {t : ℝ} {z : W} (hlam : ContDiffAt ℝ ∞ lam z)
    (hβ : ContDiffAt ℝ ∞ β z) (hz : β z = 0) (hDβ : fderiv ℝ β z = 0)
    (hinv : ∃ e : W ≃L[ℝ] (W [⋀^Fin 1]→L[ℝ] ℝ), (e : _ →L[ℝ] _) = iotaT lam β t z) :
    HasFDerivAt (moserField lam β t) (0 : W →L[ℝ] W) z := by
  obtain ⟨e, he⟩ := hinv
  have hI : ContDiffAt ℝ ∞ (fun q : W => ContinuousLinearMap.inverse (iotaT lam β t q)) z := by
    have h0 := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) e
    rw [he] at h0
    exact (h0.comp (t, z) (contDiffAt_iotaT hlam hβ)).comp z
      (contDiffAt_const.prodMk contDiffAt_id)
  have hIz : HasFDerivAt (fun q : W => ContinuousLinearMap.inverse (iotaT lam β t q))
      (fderiv ℝ (fun q : W => ContinuousLinearMap.inverse (iotaT lam β t q)) z) z :=
    (hI.differentiableAt (by simp)).hasFDerivAt
  have hb : HasFDerivAt (toAlt1 β) (0 : W →L[ℝ] (W [⋀^Fin 1]→L[ℝ] ℝ)) z := by
    have h := (differentiableAt_toAlt1 (hβ.differentiableAt (by simp))).hasFDerivAt
    have e0 : fderiv ℝ (toAlt1 β) z = 0 := by
      refine ContinuousLinearMap.ext fun a => ?_
      ext v
      have hv : v = ![v 0] := by funext i; fin_cases i; rfl
      rw [hv, fderiv_toAlt1_apply (hβ.differentiableAt (by simp)), hDβ]
      simp
    rwa [e0] at h
  have hb0 : toAlt1 β z = 0 := by
    ext v
    simp [hz]
  have h := (hIz.clm_apply hb).neg
  rw [hb0] at h
  refine h.congr_fderiv ?_
  ext w
  simp

/-- **`D(moserEnd)(z) = id`** at a zero `z` of `β` with `Dβ(z) = 0`, along which the constant curve is good. -/
theorem fderiv_moserEnd_of_zero (hO : IsOpen O) (hlam : ContDiffOn ℝ ∞ lam O) (hβ : ContDiffOn ℝ ∞ β O)
    {z : W} (hz : β z = 0) (hDβ : fderiv ℝ β z = 0)
    (hgood : ∀ t ∈ Icc (0 : ℝ) 1, (t, z) ∈ moserGood lam β O) :
    fderiv ℝ (moserEnd lam β O) z = ContinuousLinearMap.id ℝ W := by
  have hzD := mem_moserDom_of_zero hO hlam hβ hz hgood
  have hzO : z ∈ O := moserDom_subset hzD
  obtain ⟨f, hf, hc, L, hLG, hfX, hqL, heq⟩ := moserEnd_eventuallyEq hO hlam hβ hzD
  have hconst : IsMoserCurve lam β O z (fun _ => z) :=
    ⟨rfl, hgood, fun t _ => by
      rw [moserField_of_zero hz]
      exact hasDerivWithinAt_const t _ z⟩
  have hcur : IsMoserCurve lam β O z (fun s => psi hf hc s z) :=
    isMoserCurve_psi hf hc hLG hfX fun s hs => interior_subset (hqL s hs)
  have hfix : ∀ s ∈ Icc (0 : ℝ) 1, psi hf hc s z = z := fun s hs =>
    moserCurve_unique hO hlam hβ hcur hconst hs
  have hlamz : ContDiffAt ℝ ∞ lam z := hlam.contDiffAt (hO.mem_nhds hzO)
  have hβz : ContDiffAt ℝ ∞ β z := hβ.contDiffAt (hO.mem_nhds hzO)
  have hf0 : ∀ s ∈ Icc (0 : ℝ) 1, fderiv ℝ (f s) z = 0 := by
    intro s hs
    have hsL : (s, z) ∈ interior L := by
      have := hqL s hs
      rwa [hfix s hs] at this
    have hev : f s =ᶠ[𝓝 z] moserField lam β s := by
      have hslice : ∀ᶠ q in 𝓝 z, (s, q) ∈ interior L :=
        (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
          (isOpen_interior.mem_nhds hsL)
      filter_upwards [hslice] with q hq
      exact hfX s q (interior_subset hq)
    rw [hev.fderiv_eq]
    exact (hasFDerivAt_moserField_of_zero hlamz hβz hz hDβ (hLG (interior_subset hsL)).2).fderiv
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r => fderiv ℝ (psi hf hc r) z) 0 s := by
    intro s hs
    have h := hasDerivAt_fderiv_psi hf hc z s
    rw [hfix s hs, hf0 s hs, ContinuousLinearMap.zero_comp] at h
    exact h
  have hconstE := constant_of_has_deriv_right_zero (f := fun r => fderiv ℝ (psi hf hc r) z)
    (a := 0) (b := 1) (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
  rw [heq.fderiv_eq]
  have h1 : fderiv ℝ (psi hf hc 1) z = fderiv ℝ (psi hf hc 0) z := hconstE
  rw [h1, fderiv_psi_zero]

end CWFlow
