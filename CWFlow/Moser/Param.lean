import CWFlow.Moser.Theorem

/-!
# Moser's theorem with smooth dependence on parameters

Let `P` be a finite-dimensional parameter space, `U ⊆ P × W` open, and `lam β : P → W → W →L[ℝ] ℝ` jointly
smooth on `U`. Write `O π = {z | (π, z) ∈ U}` (`Prod.mk π ⁻¹' U`). Then the set of `(π, z)` with
`z ∈ moserDom (lam π) (β π) (O π)` is open (`isOpen_moserDomParam`), and
`(π, z) ↦ moserEnd (lam π) (β π) (O π) z` is smooth there (`contDiffOn_moserEndParam`).

The proof uses the augmented time-dependent field `(t, (π, z)) ↦ (0, moserField (lam π) (β π) t z)` on `P × W`
(`moserFieldP`), cut off near the compact graph of a Moser curve exactly as in `exists_cutoff`. Its flow stays in
the fibre `π`, so its `W`-component is the Moser curve of the fibre (`isMoserCurve_psiP`).
-/

open ContinuousAlternatingMap Filter Set Function

open scoped Topology ContDiff

noncomputable section

namespace CWFlow

open DifferentialGeometry.Analysis

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The `W`-partial exterior derivative of a jointly smooth family of 1-forms is jointly smooth. -/
theorem contDiffOn_partial_extDeriv {U : Set (P × W)} (hU : IsOpen U) {a : P → W → W →L[ℝ] ℝ}
    (ha : ContDiffOn ℝ ∞ (fun x : P × W => a x.1 x.2) U) :
    ContDiffOn ℝ ∞ (fun x : P × W => extDeriv (toAlt1 (a x.1)) x.2) U := by
  set L := (ofSubsingletonLIE (𝕜 := ℝ) (E := W) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv
  have h1 : ContDiffOn ℝ ∞ (fun x : P × W => toAlt1 (a x.1) x.2) U :=
    L.contDiff.comp_contDiffOn ha
  have h2 : ContDiffOn ℝ ∞ (fun x : P × W =>
      (fderiv ℝ (fun y : P × W => toAlt1 (a y.1) y.2) x).comp (ContinuousLinearMap.inr ℝ P W)) U :=
    (h1.fderiv_of_isOpen hU le_rfl).clm_comp contDiffOn_const
  have h3 := (alternatizeUncurryFinCLM ℝ W ℝ).contDiff.comp_contDiffOn h2
  refine h3.congr fun x hx => ?_
  have hd : DifferentiableAt ℝ (fun y : P × W => toAlt1 (a y.1) y.2) x :=
    (h1.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hs : HasFDerivAt (toAlt1 (a x.1))
      ((fderiv ℝ (fun y : P × W => toAlt1 (a y.1) y.2) x).comp (ContinuousLinearMap.inr ℝ P W)) x.2 :=
    HasFDerivAt.comp x.2 (g := fun y : P × W => toAlt1 (a y.1) y.2) (f := fun w : W => (x.1, w))
      hd.hasFDerivAt (hasFDerivAt_prodMk_right x.1 x.2)
  show alternatizeUncurryFin (fderiv ℝ (toAlt1 (a x.1)) x.2) = _
  rw [hs.fderiv]
  rfl

section Param

variable (lam β : P → W → W →L[ℝ] ℝ) (U : Set (P × W))

/-- The good set of the augmented problem: `(t, (π, z))` with `(π, z) ∈ U` and `ι_· Ω_t` invertible. -/
def moserGoodP : Set (ℝ × (P × W)) :=
  {r | r.2 ∈ U ∧ ∃ e : W ≃L[ℝ] (W [⋀^Fin 1]→L[ℝ] ℝ),
    (e : _ →L[ℝ] _) = iotaT (lam r.2.1) (β r.2.1) r.1 r.2.2}

/-- The augmented time-dependent field `(t, (π, z)) ↦ (0, X_t^π(z))`. -/
def moserFieldP (r : ℝ × (P × W)) : P × W := (0, moserField (lam r.2.1) (β r.2.1) r.1 r.2.2)

variable {lam β U}

theorem mem_moserGood_of_P {s : ℝ} {π : P} {z : W} (h : (s, (π, z)) ∈ moserGoodP lam β U) :
    (s, z) ∈ moserGood (lam π) (β π) (Prod.mk π ⁻¹' U) := h

theorem isOpen_fibre (hU : IsOpen U) (π : P) : IsOpen (Prod.mk π ⁻¹' U) :=
  hU.preimage (continuous_const.prodMk continuous_id)

theorem contDiffOn_fibre (π : P) {a : P → W → W →L[ℝ] ℝ}
    (h : ContDiffOn ℝ ∞ (fun q : P × W => a q.1 q.2) U) : ContDiffOn ℝ ∞ (a π) (Prod.mk π ⁻¹' U) :=
  h.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hz => hz)

section Smooth

variable (hU : IsOpen U) (hlam : ContDiffOn ℝ ∞ (fun q : P × W => lam q.1 q.2) U)
  (hβ : ContDiffOn ℝ ∞ (fun q : P × W => β q.1 q.2) U)
include hU hlam hβ

theorem contDiffOn_iotaP :
    ContDiffOn ℝ ∞ (fun r : ℝ × (P × W) => iotaT (lam r.2.1) (β r.2.1) r.1 r.2.2)
      {r | r.2 ∈ U} := by
  have h1 : ContDiffOn ℝ ∞ (fun r : ℝ × (P × W) => extDeriv (toAlt1 (lam r.2.1)) r.2.2)
      {r | r.2 ∈ U} :=
    (contDiffOn_partial_extDeriv hU hlam).comp contDiffOn_snd (fun r hr => hr)
  have h2 : ContDiffOn ℝ ∞ (fun r : ℝ × (P × W) => extDeriv (toAlt1 (β r.2.1)) r.2.2)
      {r | r.2 ∈ U} :=
    (contDiffOn_partial_extDeriv hU hβ).comp contDiffOn_snd (fun r hr => hr)
  have h3 := h1.add (contDiffOn_fst.smul h2)
  have hc := LinearIsometry.contDiff (𝕜 := ℝ) (E := W [⋀^Fin (1 + 1)]→L[ℝ] ℝ)
    (F := W →L[ℝ] W [⋀^Fin 1]→L[ℝ] ℝ) (n := ∞) (curryLeftLI (𝕜 := ℝ) (E := W) (F := ℝ) (n := 1))
  exact hc.comp_contDiffOn h3

theorem isOpen_moserGoodP : IsOpen (moserGoodP lam β U) := by
  have hopen : IsOpen (Set.range ((↑) : (W ≃L[ℝ] (W [⋀^Fin 1]→L[ℝ] ℝ)) →
      (W →L[ℝ] (W [⋀^Fin 1]→L[ℝ] ℝ)))) := ContinuousLinearEquiv.isOpen
  have h := (contDiffOn_iotaP hU hlam hβ).continuousOn.isOpen_inter_preimage
    (hU.preimage continuous_snd) hopen
  have e : moserGoodP lam β U = {r : ℝ × (P × W) | r.2 ∈ U} ∩
      (fun r : ℝ × (P × W) => iotaT (lam r.2.1) (β r.2.1) r.1 r.2.2) ⁻¹'
        Set.range ((↑) : (W ≃L[ℝ] (W [⋀^Fin 1]→L[ℝ] ℝ)) → _) := by
    ext r
    constructor <;> rintro ⟨h1, e, he⟩ <;> exact ⟨h1, e, he⟩
  rw [e]
  exact h

theorem contDiffOn_moserFieldP : ContDiffOn ℝ ∞ (moserFieldP lam β) (moserGoodP lam β U) := by
  rintro r₀ ⟨hr, e, he⟩
  have hs : IsOpen {r : ℝ × (P × W) | r.2 ∈ U} := hU.preimage continuous_snd
  have hiota := (contDiffOn_iotaP hU hlam hβ).contDiffAt (hs.mem_nhds hr)
  have hI : ContDiffAt ℝ ∞ (fun r : ℝ × (P × W) =>
      ContinuousLinearMap.inverse (iotaT (lam r.2.1) (β r.2.1) r.1 r.2.2)) r₀ := by
    have h0 := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) e
    rw [he] at h0
    exact h0.comp r₀ hiota
  have hb : ContDiffAt ℝ ∞ (fun r : ℝ × (P × W) => toAlt1 (β r.2.1) r.2.2) r₀ := by
    have h := (hβ.contDiffAt (hU.mem_nhds hr)).comp r₀ (contDiffAt_snd (𝕜 := ℝ) (p := r₀))
    exact ((ofSubsingletonLIE (𝕜 := ℝ) (E := W) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.contDiff.contDiffAt).comp
      r₀ h
  exact (contDiffAt_const.prodMk (hI.clm_apply hb).neg).contDiffWithinAt

/-- A cut-off of the augmented field, equal to it on a compact neighbourhood `L` of a compact part of the good
set; its first (parameter) component vanishes identically. -/
theorem exists_cutoffP {C : Set (ℝ × (P × W))} (hC : IsCompact C) (hCG : C ⊆ moserGoodP lam β U) :
    ∃ (f : ℝ → P × W → P × W) (hf : ContDiff ℝ ∞ (uncurry f)) (hc : HasCompactSupport (uncurry f))
      (L : Set (ℝ × (P × W))), C ⊆ interior L ∧ L ⊆ moserGoodP lam β U ∧
      (∀ t p, (t, p) ∈ L → f t p = moserFieldP lam β (t, p)) ∧ ∀ t p, (f t p).1 = 0 := by
  have hG := isOpen_moserGoodP hU hlam hβ
  obtain ⟨L, hL, hCL, hLG⟩ := exists_compact_between hC hG hCG
  obtain ⟨M, hM, hLM, hMG⟩ := exists_compact_between hL hG hLG
  obtain ⟨χ, hχ, hχ1, hχM, -⟩ := exists_bump_one_on hL isOpen_interior hLM
  have hχc : HasCompactSupport χ :=
    hM.of_isClosed_subset (isClosed_tsupport χ) (hχM.trans interior_subset)
  refine ⟨fun t p => χ (t, p) • moserFieldP lam β (t, p),
    contDiff_cutoff_smul hG hχ (hχM.trans (interior_subset.trans hMG))
      (contDiffOn_moserFieldP hU hlam hβ),
    hχc.smul_right (f' := moserFieldP lam β), L, hCL, hLG, fun t y hy => ?_, fun t p => ?_⟩
  · have h1 : χ (t, y) = 1 := hχ1 hy
    simp only [h1, one_smul]
  · simp [moserFieldP]

/-- Near a starting point of a Moser curve in a fibre, the nearby Moser curves in all fibres are trajectories of
one cut-off flow on `P × W`. -/
theorem exists_local_flowP {q₀ : P × W}
    (h₀ : q₀.2 ∈ moserDom (lam q₀.1) (β q₀.1) (Prod.mk q₀.1 ⁻¹' U)) :
    ∃ (f : ℝ → P × W → P × W) (hf : ContDiff ℝ ∞ (uncurry f)) (hc : HasCompactSupport (uncurry f))
      (L : Set (ℝ × (P × W))) (V : Set (P × W)), L ⊆ moserGoodP lam β U ∧
      (∀ t p, (t, p) ∈ L → f t p = moserFieldP lam β (t, p)) ∧ (∀ t p, (f t p).1 = 0) ∧
      IsOpen V ∧ q₀ ∈ V ∧ ∀ q ∈ V, ∀ s ∈ Icc (0 : ℝ) 1, (s, psi hf hc s q) ∈ interior L := by
  obtain ⟨γ, hγ⟩ := h₀
  have hgraph : IsCompact ((fun t => (t, (q₀.1, γ t))) '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn
      (continuousOn_id.prodMk (continuousOn_const.prodMk hγ.continuousOn))
  have hsub : ((fun t => (t, (q₀.1, γ t))) '' Icc (0 : ℝ) 1) ⊆ moserGoodP lam β U := by
    rintro _ ⟨t, ht, rfl⟩
    exact hγ.good t ht
  obtain ⟨f, hf, hc, L, hCL, hLG, hfX, hf1⟩ := exists_cutoffP hU hlam hβ hgraph hsub
  have hγL : ∀ t ∈ Icc (0 : ℝ) 1, (t, (q₀.1, γ t)) ∈ interior L := fun t ht => hCL ⟨t, ht, rfl⟩
  have heq : EqOn (fun s => psi hf hc s q₀) (fun s => (q₀.1, γ s)) (Icc 0 1) := by
    refine eqOn_of_cutoff hf hc
      (fun t _ => (hasDerivAt_psi hf hc q₀ t).continuousAt.continuousWithinAt)
      (fun t _ => (hasDerivAt_psi hf hc q₀ t).hasDerivWithinAt)
      (continuousOn_const.prodMk hγ.continuousOn) (fun t ht => ?_)
      (by show psi hf hc 0 q₀ = (q₀.1, γ 0); rw [psi_zero, hγ.start])
    rw [hfX t _ (interior_subset (hγL t (Ico_subset_Icc_self ht)))]
    exact (hasDerivWithinAt_const t _ q₀.1).prodMk
      ((hγ.deriv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsWithin_Ici_of_mem ht))
  have hcont : Continuous (fun p : ℝ × (P × W) => (p.1, psi hf hc p.1 p.2)) :=
    continuous_fst.prodMk (contDiff_psi hf hc).continuous
  have hn : IsOpen {p : ℝ × (P × W) | (p.1, psi hf hc p.1 p.2) ∈ interior L} :=
    isOpen_interior.preimage hcont
  have hp : Icc (0 : ℝ) 1 ×ˢ {q₀} ⊆ {p : ℝ × (P × W) | (p.1, psi hf hc p.1 p.2) ∈ interior L} := by
    rintro ⟨s, q⟩ ⟨hs, hq⟩
    rw [mem_singleton_iff] at hq
    subst hq
    simp only [mem_setOf_eq]
    rw [show psi hf hc s q = (q.1, γ s) from heq hs]
    exact hγL s hs
  obtain ⟨u, V, -, hV, hsu, hqV, huV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hn hp
  exact ⟨f, hf, hc, L, V, hLG, hfX, hf1, hV, hqV rfl, fun q hq s hs =>
    huV (mk_mem_prod (hsu hs) hq)⟩

omit hU hlam hβ in
/-- A trajectory of the cut-off augmented flow staying where the cut-off is `1` has `W`-component a Moser curve
in the fibre of its starting point. -/
theorem isMoserCurve_psiP {f : ℝ → P × W → P × W} (hf : ContDiff ℝ ∞ (uncurry f))
    (hc : HasCompactSupport (uncurry f)) {L : Set (ℝ × (P × W))} (hLG : L ⊆ moserGoodP lam β U)
    (hfX : ∀ t p, (t, p) ∈ L → f t p = moserFieldP lam β (t, p)) (hf1 : ∀ t p, (f t p).1 = 0)
    {q : P × W} (hq : ∀ s ∈ Icc (0 : ℝ) 1, (s, psi hf hc s q) ∈ L) :
    IsMoserCurve (lam q.1) (β q.1) (Prod.mk q.1 ⁻¹' U) q.2 (fun s => (psi hf hc s q).2) := by
  have hd : ∀ s, HasDerivAt (fun r => (psi hf hc r q).1) 0 s := fun s => by
    have h := (ContinuousLinearMap.fst ℝ P W).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_psi hf hc q s)
    exact h.congr_deriv (hf1 s _)
  have hfib : ∀ s, (psi hf hc s q).1 = q.1 := fun s => by
    have h := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
      (fun r => (hd r).deriv) s 0
    simp only [psi_zero] at h
    exact h
  refine ⟨by show (psi hf hc 0 q).2 = q.2; rw [psi_zero], fun s hs => ?_, fun s hs => ?_⟩
  · have hp : psi hf hc s q = (q.1, (psi hf hc s q).2) := Prod.ext (hfib s) rfl
    have h := hLG (hq s hs)
    rw [hp] at h
    exact mem_moserGood_of_P h
  · have e1 : f s (psi hf hc s q) = (0, moserField (lam q.1) (β q.1) s (psi hf hc s q).2) := by
      rw [hfX s _ (hq s hs)]
      show (0, moserField (lam (psi hf hc s q).1) (β (psi hf hc s q).1) s (psi hf hc s q).2) = _
      rw [hfib s]
    have hd2 := ((ContinuousLinearMap.snd ℝ P W).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_psi hf hc q s)).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
    exact hd2.congr_deriv (by simp [e1])

/-- The set of `(π, z)` with `z` the start of a Moser curve of the fibre `π` is open. -/
theorem isOpen_moserDomParam :
    IsOpen {q : P × W | q.2 ∈ moserDom (lam q.1) (β q.1) (Prod.mk q.1 ⁻¹' U)} := by
  rw [isOpen_iff_mem_nhds]
  intro q₀ h₀
  obtain ⟨f, hf, hc, L, V, hLG, hfX, hf1, hV, hq₀, hVL⟩ := exists_local_flowP hU hlam hβ h₀
  filter_upwards [hV.mem_nhds hq₀] with q hq
  exact ⟨_, isMoserCurve_psiP hf hc hLG hfX hf1 fun s hs => interior_subset (hVL q hq s hs)⟩

/-- **Moser's time-one map depends smoothly on parameters.** -/
theorem contDiffOn_moserEndParam :
    ContDiffOn ℝ ∞ (fun q : P × W => moserEnd (lam q.1) (β q.1) (Prod.mk q.1 ⁻¹' U) q.2)
      {q : P × W | q.2 ∈ moserDom (lam q.1) (β q.1) (Prod.mk q.1 ⁻¹' U)} := by
  intro q₀ h₀
  obtain ⟨f, hf, hc, L, V, hLG, hfX, hf1, hV, hq₀, hVL⟩ := exists_local_flowP hU hlam hβ h₀
  have hψ : ContDiff ℝ ∞ (fun q : P × W => (psi hf hc 1 q).2) :=
    contDiff_snd.comp ((contDiff_psi hf hc).comp (contDiff_const.prodMk contDiff_id))
  have heq : (fun q : P × W => moserEnd (lam q.1) (β q.1) (Prod.mk q.1 ⁻¹' U) q.2) =ᶠ[𝓝 q₀]
      fun q => (psi hf hc 1 q).2 := by
    filter_upwards [hV.mem_nhds hq₀] with q hq
    exact moserEnd_eq (isOpen_fibre hU q.1) (contDiffOn_fibre q.1 hlam) (contDiffOn_fibre q.1 hβ)
      (isMoserCurve_psiP hf hc hLG hfX hf1 fun s hs => interior_subset (hVL q hq s hs))
  exact (hψ.contDiffAt.congr_of_eventuallyEq heq).contDiffWithinAt

/-- The fibrewise derivative of the time-one map is the derivative of the slice, so symplecticity in each fibre
is `moserEnd_symplectic` applied to the slice. -/
theorem moserEndParam_fderiv_slice {q : P × W}
    (hq : q.2 ∈ moserDom (lam q.1) (β q.1) (Prod.mk q.1 ⁻¹' U)) :
    fderiv ℝ (moserEnd (lam q.1) (β q.1) (Prod.mk q.1 ⁻¹' U)) q.2 =
      (fderiv ℝ (fun p : P × W => moserEnd (lam p.1) (β p.1) (Prod.mk p.1 ⁻¹' U) p.2) q).comp
        (ContinuousLinearMap.inr ℝ P W) := by
  have hd : DifferentiableAt ℝ
      (fun p : P × W => moserEnd (lam p.1) (β p.1) (Prod.mk p.1 ⁻¹' U) p.2) q :=
    ((contDiffOn_moserEndParam hU hlam hβ).contDiffAt
      ((isOpen_moserDomParam hU hlam hβ).mem_nhds hq)).differentiableAt (by simp)
  have hs : HasFDerivAt (moserEnd (lam q.1) (β q.1) (Prod.mk q.1 ⁻¹' U))
      ((fderiv ℝ (fun p : P × W => moserEnd (lam p.1) (β p.1) (Prod.mk p.1 ⁻¹' U) p.2) q).comp
        (ContinuousLinearMap.inr ℝ P W)) q.2 :=
    HasFDerivAt.comp q.2
      (g := fun p : P × W => moserEnd (lam p.1) (β p.1) (Prod.mk p.1 ⁻¹' U) p.2)
      (f := fun w : W => (q.1, w)) hd.hasFDerivAt (hasFDerivAt_prodMk_right q.1 q.2)
  exact hs.fderiv

end Smooth

end Param

/-- info: 'CWFlow.contDiffOn_moserEndParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contDiffOn_moserEndParam

end CWFlow
