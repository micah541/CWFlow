import CWFlow.Moser.Field
import CWFlow.Moser.Flow
import DifferentialGeometry.Analysis.Calculus.Cutoff.Basic

/-!
# Moser's relative theorem in a chart

Let `λ, β` be 1-forms on a finite-dimensional normed space `W`, both smooth on an open `O`, and let `K ⊆ O` be
compact with `β = 0`, `dβ = 0` and `ι_· dλ` injective on `K`. Then there are an open `U ⊇ K` and a smooth
`ψ : W → W` fixing every zero of `β`, with `ψ(U) ⊆ O` and `ψ*(dλ + dβ) = dλ` on `U` (`exists_moser_map`).

Proof: `Ω_t = dλ + t·dβ` and `X_t = −(ι_· Ω_t)⁻¹ β` (`Moser/Field.lean`). On a product neighbourhood
`u × N ⊇ [0, 1] × K` (tube lemma) `ι_· Ω_t` is invertible and `X` is smooth. Cut `X` off to a compactly supported
`f = χ X` with `χ = 1` on `[0, 1] × L`, for a compact `L` with `K ⊆ int L ⊆ N`. Take `ψ = ψ₁`, the time-one map of
`f` (`Moser/Flow.lean`). Points of `K` are fixed, so points near `K` stay in `int L` for `s ∈ [0, 1]`
(`exists_nhds_psi_mem`). There `f = X`, so the Moser condition holds (`moser_condition_exact`), and `moser_flow`
gives `ψ₁*Ω₁ = Ω₀ = dλ`.

Nothing here refers to the target manifold, so the result serves `ℂⁿ` and the almost Kähler case alike.
-/

open ContinuousAlternatingMap Filter Set Function

open scoped Topology ContDiff

noncomputable section

namespace CWFlow

open DifferentialGeometry.Analysis

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The Lie derivative depends only on the germ of the form. -/
theorem lieAlt_congr {Ω₁ Ω₂ : W → W [⋀^Fin 2]→L[ℝ] ℝ} {X : W → W} {p : W} (h : Ω₁ =ᶠ[𝓝 p] Ω₂)
    (a b : W) : lieAlt Ω₁ X p a b = lieAlt Ω₂ X p a b := by
  rw [lieAlt, lieAlt, h.fderiv_eq, h.eq_of_nhds]

/-- The Moser field vanishes wherever `β` does. -/
theorem moserField_of_zero {lam β : W → W →L[ℝ] ℝ} {z : W} (hz : β z = 0) (t : ℝ) :
    moserField lam β t z = 0 := by
  have h : toAlt1 β z = 0 := by
    ext v
    simp [hz]
  rw [moserField, h, _root_.map_zero, neg_zero]

variable [FiniteDimensional ℝ W]

/-- **Moser's relative theorem in a chart.** -/
theorem exists_moser_map {lam β : W → W →L[ℝ] ℝ} {O : Set W} (hO : IsOpen O)
    (hlam : ContDiffOn ℝ ∞ lam O) (hβ : ContDiffOn ℝ ∞ β O) {K : Set W} (hK : IsCompact K)
    (hKO : K ⊆ O) (hβK : ∀ k ∈ K, β k = 0) (hdβK : ∀ k ∈ K, extDeriv (toAlt1 β) k = 0)
    (hnd : ∀ k ∈ K, Function.Injective (extDeriv (toAlt1 lam) k).curryLeft) :
    ∃ U : Set W, ∃ ψ : W → W, IsOpen U ∧ K ⊆ U ∧ U ⊆ O ∧ ContDiff ℝ ∞ ψ ∧
      (∀ z, β z = 0 → ψ z = z) ∧ MapsTo ψ U O ∧
      ∀ q ∈ U, ∀ a b, omegaT lam β 1 (ψ q) ![fderiv ℝ ψ q a, fderiv ℝ ψ q b] =
        extDeriv (toAlt1 lam) q ![a, b] := by
  have hlamA : ∀ q ∈ O, ContDiffAt ℝ ∞ lam q := fun q hq => hlam.contDiffAt (hO.mem_nhds hq)
  have hβA : ∀ q ∈ O, ContDiffAt ℝ ∞ β q := fun q hq => hβ.contDiffAt (hO.mem_nhds hq)
  -- the good set: the data are smooth and `ι_· Ω_t` is invertible
  set G : Set (ℝ × W) := {p | p.2 ∈ O ∧
    ∃ e : W ≃L[ℝ] (W [⋀^Fin 1]→L[ℝ] ℝ), (e : _ →L[ℝ] _) = iotaT lam β p.1 p.2} with hGdef
  have hG : IsOpen G := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨t, q⟩ ⟨hq, hinv⟩
    filter_upwards [eventually_iotaT_invertible (hlamA q hq) (hβA q hq) hinv,
      continuous_snd.continuousAt.preimage_mem_nhds (hO.mem_nhds hq)] with p h1 h2
    exact ⟨h2, h1⟩
  have hXG : ContDiffOn ℝ ∞ (fun p : ℝ × W => moserField lam β p.1 p.2) G := by
    rintro ⟨t, q⟩ ⟨hq, hinv⟩
    exact (contDiffAt_moserField (hlamA q hq) (hβA q hq) hinv).contDiffWithinAt
  have hKG : Icc (0 : ℝ) 1 ×ˢ K ⊆ G := by
    rintro ⟨t, k⟩ ⟨-, hk⟩
    exact ⟨hKO hk, iotaT_invertible t (hdβK k hk) (hnd k hk)⟩
  obtain ⟨u, N, -, hN, hIu, hKN, huN⟩ := generalized_tube_lemma isCompact_Icc hK hG hKG
  obtain ⟨L, hL, hKL, hLN⟩ := exists_compact_between hK hN hKN
  have hCG : Icc (0 : ℝ) 1 ×ˢ L ⊆ G := (prod_mono hIu hLN).trans huN
  have hLG : ∀ y ∈ L, ∀ s ∈ Icc (0 : ℝ) 1, (s, y) ∈ G := fun y hy s hs => hCG (mk_mem_prod hs hy)
  -- the cut-off field
  obtain ⟨M, hM, hCM, hMG⟩ := exists_compact_between (isCompact_Icc.prod hL) hG hCG
  obtain ⟨χ, hχ, hχ1, hχM, -⟩ := exists_bump_one_on (isCompact_Icc.prod hL) isOpen_interior hCM
  have hχc : HasCompactSupport χ :=
    hM.of_isClosed_subset (isClosed_tsupport χ) (hχM.trans interior_subset)
  set f : ℝ → W → W := fun t q => χ (t, q) • moserField lam β t q with hfdef
  have hf : ContDiff ℝ ∞ (uncurry f) :=
    contDiff_cutoff_smul hG hχ (hχM.trans (interior_subset.trans hMG)) hXG
  have hc : HasCompactSupport (uncurry f) :=
    hχc.smul_right (f' := fun p : ℝ × W => moserField lam β p.1 p.2)
  have hfix : ∀ z, β z = 0 → ∀ s, f s z = 0 := fun z hz s => by
    simp only [hfdef]
    rw [moserField_of_zero hz, smul_zero]
  have hfX : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ interior L, f s =ᶠ[𝓝 y] moserField lam β s :=
    fun s hs y hy => by
      filter_upwards [isOpen_interior.mem_nhds hy] with y' hy'
      simp only [hfdef]
      rw [hχ1 (mk_mem_prod hs (interior_subset hy')), Pi.one_apply, one_smul]
  have hfs : ∀ s, ContDiff ℝ ∞ (f s) := fun s => hf.comp (contDiff_const.prodMk contDiff_id)
  -- points near `K` stay in `int L`
  obtain ⟨U, hU, hKU, hUL⟩ :=
    exists_nhds_psi_mem hf hc hK (fun k hk => hfix k (hβK k hk)) isOpen_interior hKL
  have hLO : ∀ y ∈ L, y ∈ O := fun y hy => (hLG y hy 0 ⟨le_rfl, zero_le_one⟩).1
  refine ⟨U, psi hf hc 1, hU, hKU, fun x hx => ?_, ?_, fun z hz => psi_fixed hf hc (hfix z hz) zero_le_one,
    fun x hx => hLO _ (interior_subset (hUL x hx 1 ⟨zero_le_one, le_rfl⟩)), ?_⟩
  · have h := hUL x hx 0 ⟨le_rfl, zero_le_one⟩
    rw [psi_zero] at h
    exact hLO x (interior_subset h)
  · exact (contDiff_psi hf hc).comp (contDiff_const.prodMk contDiff_id)
  intro x hx v w
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, psi hf hc s x ∈ interior L := hUL x hx
  have hcurve : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r => omegaT lam β r (psi hf hc r x))
      (extDeriv (toAlt1 β) (psi hf hc s x) +
        fderiv ℝ (omegaT lam β s) (psi hf hc s x) (f s (psi hf hc s x))) s := fun s hs => by
    set y := psi hf hc s x with hy
    have hyO : y ∈ O := hLO y (interior_subset (hmem s hs))
    have hA := ((contDiffAt_extDeriv_toAlt1 (hlamA y hyO)).differentiableAt (by simp)).hasFDerivAt
    have hB := ((contDiffAt_extDeriv_toAlt1 (hβA y hyO)).differentiableAt (by simp)).hasFDerivAt
    have hψ := hasDerivAt_psi hf hc x s
    have h1 := hA.comp_hasDerivAt s hψ
    have h2 := (hasDerivAt_id' s).smul (hB.comp_hasDerivAt s hψ)
    have hΩ : HasFDerivAt (omegaT lam β s) _ y := hA.add (hB.const_smul s)
    refine (h1.add h2).congr_deriv ?_
    rw [hΩ.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
      Function.comp_apply, one_smul]
    abel
  have hmoser : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a b, extDeriv (toAlt1 β) (psi hf hc s x) ![a, b] +
      lieAlt (omegaT lam β s) (f s) (psi hf hc s x) a b = 0 := fun s hs a b => by
    set y := psi hf hc s x with hy
    have hyL : y ∈ interior L := hmem s hs
    have hyO : y ∈ O := hLO y (interior_subset hyL)
    have hdiff : ∀ q ∈ O, DifferentiableAt ℝ lam q ∧ DifferentiableAt ℝ β q := fun q hq =>
      ⟨(hlamA q hq).differentiableAt (by simp), (hβA q hq).differentiableAt (by simp)⟩
    have heqΩ : omegaT lam β s =ᶠ[𝓝 y] extDeriv (toAlt1 (fun q => lam q + s • β q)) := by
      filter_upwards [hO.mem_nhds hyO] with q hq
      exact omegaT_eq (hdiff q hq).1 (hdiff q hq).2 s
    rw [lieAlt_congr heqΩ]
    refine moser_condition_exact ?_ (differentiableAt_toAlt1 (hdiff y hyO).2)
      ((hfs s).differentiable (by simp) y) ?_ a b
    · exact contDiffAt_toAlt1 (((hlamA y hyO).add ((hβA y hyO).const_smul s)).of_le
        (WithTop.coe_le_coe.2 le_top))
    · filter_upwards [hfX s hs y hyL, isOpen_interior.mem_nhds hyL] with q hq1 hq2
      intro b
      have hqO : q ∈ O := hLO q (interior_subset hq2)
      rw [hq1, ← omegaT_eq (hdiff q hqO).1 (hdiff q hqO).2 s,
        moserField_spec (hLG q (interior_subset hq2) s hs).2 b]
      simp
  have h := moser_flow hf hc (Ω := omegaT lam β) (Ωdot := fun _ => extDeriv (toAlt1 β)) x hcurve
    hmoser v w
  rw [h, omegaT, zero_smul, add_zero]

end CWFlow
