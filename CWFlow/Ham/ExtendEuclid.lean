import Mathlib

/-!
# Local extension along an immersion with time parameter (tier 4(a), P15a)

Euclidean core: if `(t, y) ↦ Xe t y` is smooth near `(t₀, y₀)` with `y ↦ Xe t₀ y` an immersion at `y₀`, every
smooth `ue` is, near `(t₀, y₀)`, the pull-back along `(t, y) ↦ (t, Xe t y)` of a smooth function `h` defined on an
open set `W ⊆ ℝ × V` (inverse function theorem applied to `(t, y, w) ↦ (t, Xe t y + w)`, `w` in a complement of the
range of `D(Xe t₀)(y₀)`).
-/

open Set Filter Function
open scoped ContDiff Topology

namespace CWFlow.Ham

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]

theorem local_extend_euclid {Xe : ℝ → E → V} {ue : ℝ → E → ℝ} {Vn : Set E} (hVn : IsOpen Vn)
    {t₀ : ℝ} {y₀ : E} (hy₀ : y₀ ∈ Vn)
    (hX : ContDiffOn ℝ ∞ (uncurry Xe) (univ ×ˢ Vn)) (hu : ContDiffOn ℝ ∞ (uncurry ue) (univ ×ˢ Vn))
    (hinj : Injective (fderiv ℝ (Xe t₀) y₀)) :
    ∃ W : Set (ℝ × V), IsOpen W ∧ (t₀, Xe t₀ y₀) ∈ W ∧ ∃ h : ℝ × V → ℝ, ContDiffOn ℝ ∞ h W ∧
      ∀ᶠ q in 𝓝 (t₀, y₀), (q.1, Xe q.1 q.2) ∈ W ∧ h (q.1, Xe q.1 q.2) = ue q.1 q.2 := by
  classical
  set L := fderiv ℝ (Xe t₀) y₀ with hL
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range (L : E →ₗ[ℝ] V))
  have : CompleteSpace C := FiniteDimensional.complete ℝ C
  let H : ℝ × E × C → ℝ × V := fun x => (x.1, Xe x.1 x.2.1 + (x.2.2 : V))
  let Ω : Set (ℝ × E × C) := {x | x.2.1 ∈ Vn}
  have hΩ : IsOpen Ω := hVn.preimage (continuous_fst.comp continuous_snd)
  let π : ℝ × E × C → ℝ × E := fun x => (x.1, x.2.1)
  have hπ : ContDiff ℝ ∞ π := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hπΩ : MapsTo π Ω (univ ×ˢ Vn) := fun x hx => ⟨mem_univ _, hx⟩
  have hXπ : ContDiffOn ℝ ∞ (uncurry Xe ∘ π) Ω := hX.comp hπ.contDiffOn hπΩ
  have hHΩ : ContDiffOn ℝ ∞ H Ω := by
    refine contDiff_fst.contDiffOn.prodMk (hXπ.add ?_)
    exact (C.subtypeL.contDiff.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  set a : ℝ × E × C := (t₀, y₀, 0) with ha_def
  have haΩ : a ∈ Ω := hy₀
  have hHa : ContDiffAt ℝ ∞ H a := hHΩ.contDiffAt (hΩ.mem_nhds haΩ)
  have hnh : univ ×ˢ Vn ∈ 𝓝 (t₀, y₀) := prod_mem_nhds univ_mem (hVn.mem_nhds hy₀)
  set D := fderiv ℝ (uncurry Xe) (t₀, y₀) with hD_def
  have hD : HasFDerivAt (uncurry Xe) D (t₀, y₀) :=
    ((hX.contDiffAt hnh).differentiableAt (by simp)).hasFDerivAt
  have hDL : ∀ v, D (0, v) = L v := by
    have h1 : HasFDerivAt (fun y => uncurry Xe (t₀, y)) (D.comp (ContinuousLinearMap.inr ℝ ℝ E)) y₀ :=
      hD.comp y₀ (hasFDerivAt_prodMk_right t₀ y₀)
    intro v
    have := congrArg (fun A => A v) h1.fderiv
    simpa using this.symm
  let f' : (ℝ × E × C) →L[ℝ] ℝ × V :=
    (ContinuousLinearMap.fst ℝ ℝ (E × C)).prod
      (D.comp ((ContinuousLinearMap.fst ℝ ℝ (E × C)).prod
          ((ContinuousLinearMap.fst ℝ E C).comp (ContinuousLinearMap.snd ℝ ℝ (E × C)))) +
        C.subtypeL.comp ((ContinuousLinearMap.snd ℝ E C).comp (ContinuousLinearMap.snd ℝ ℝ (E × C))))
  have hf'app : ∀ x : ℝ × E × C, f' x = (x.1, D (x.1, x.2.1) + (x.2.2 : V)) := fun x => rfl
  have hH : HasFDerivAt H f' a := by
    have hπd : HasFDerivAt π ((ContinuousLinearMap.fst ℝ ℝ (E × C)).prod
          ((ContinuousLinearMap.fst ℝ E C).comp (ContinuousLinearMap.snd ℝ ℝ (E × C)))) a :=
      (ContinuousLinearMap.fst ℝ ℝ (E × C)).hasFDerivAt.prodMk
        ((ContinuousLinearMap.fst ℝ E C).comp (ContinuousLinearMap.snd ℝ ℝ (E × C))).hasFDerivAt
    have h2 : HasFDerivAt (fun x : ℝ × E × C => uncurry Xe (π x)) _ a :=
      HasFDerivAt.comp (g := uncurry Xe) a hD hπd
    have h3 : HasFDerivAt (fun x : ℝ × E × C => (x.2.2 : V))
        (C.subtypeL.comp ((ContinuousLinearMap.snd ℝ E C).comp (ContinuousLinearMap.snd ℝ ℝ (E × C)))) a :=
      (C.subtypeL.comp ((ContinuousLinearMap.snd ℝ E C).comp
        (ContinuousLinearMap.snd ℝ ℝ (E × C)))).hasFDerivAt
    exact (ContinuousLinearMap.fst ℝ ℝ (E × C)).hasFDerivAt.prodMk (h2.add h3)
  have hker : f'.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨s, v, w⟩ hz
    have hz' : f' (s, v, w) = 0 := hz
    rw [hf'app, Prod.mk_eq_zero] at hz'
    obtain ⟨hs, hsum⟩ := hz'
    simp only at hs hsum
    subst hs
    rw [hDL] at hsum
    have hLv : L v = 0 := by
      have h1 : L v ∈ LinearMap.range (L : E →ₗ[ℝ] V) := ⟨v, rfl⟩
      have h2 : L v ∈ C := by
        have : L v = -(w : V) := eq_neg_of_add_eq_zero_left hsum
        rw [this]; exact C.neg_mem w.2
      exact (Submodule.disjoint_def.1 hC.disjoint) _ h1 h2
    have hv : v = 0 := hinj (hLv.trans (map_zero L).symm)
    have hw : (w : V) = 0 := by rw [hLv, zero_add] at hsum; exact hsum
    exact Prod.ext rfl (Prod.ext hv (Subtype.ext hw))
  have hrange : f'.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨s, z⟩
    have hz : z - D (s, 0) ∈ LinearMap.range (L : E →ₗ[ℝ] V) ⊔ C := by
      rw [hC.sup_eq_top]; trivial
    obtain ⟨y, ⟨v, rfl⟩, c, hc, hsum⟩ := Submodule.mem_sup.1 hz
    refine ⟨(s, v, ⟨c, hc⟩), ?_⟩
    show f' (s, v, ⟨c, hc⟩) = (s, z)
    rw [hf'app]
    refine Prod.ext rfl ?_
    have hsplit : ((s, v) : ℝ × E) = (s, 0) + (0, v) := by simp
    show D (s, v) + c = z
    rw [hsplit, map_add, hDL, add_assoc]
    have hsum' : L v + c = z - D (s, 0) := hsum
    rw [hsum']; abel
  let e : (ℝ × E × C) ≃L[ℝ] ℝ × V := ContinuousLinearEquiv.ofBijective f' hker hrange
  have he : (e : (ℝ × E × C) →L[ℝ] ℝ × V) = f' := rfl
  have hHa' : HasFDerivAt H (e : (ℝ × E × C) →L[ℝ] ℝ × V) a := by rw [he]; exact hH
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let φ := hHa.toOpenPartialHomeomorph H hHa' hn
  have hφ : (φ : ℝ × E × C → ℝ × V) = H := hHa.toOpenPartialHomeomorph_coe hHa' hn
  have hcfd : ContinuousOn (fderiv ℝ H) Ω := hHΩ.continuousOn_fderiv_of_isOpen hΩ (by simp)
  have hSinv : IsOpen (Ω ∩ fderiv ℝ H ⁻¹' range ((↑) : ((ℝ × E × C) ≃L[ℝ] ℝ × V) →
      ((ℝ × E × C) →L[ℝ] ℝ × V))) := hcfd.isOpen_inter_preimage hΩ ContinuousLinearEquiv.isOpen
  have haS : a ∈ Ω ∩ fderiv ℝ H ⁻¹' range ((↑) : ((ℝ × E × C) ≃L[ℝ] ℝ × V) →
      ((ℝ × E × C) →L[ℝ] ℝ × V)) := ⟨haΩ, ⟨e, hHa'.fderiv.symm⟩⟩
  have haΩs : a ∈ φ.source ∩ (Ω ∩ fderiv ℝ H ⁻¹' range ((↑) : ((ℝ × E × C) ≃L[ℝ] ℝ × V) →
      ((ℝ × E × C) →L[ℝ] ℝ × V))) := ⟨hHa.mem_toOpenPartialHomeomorph_source hHa' hn, haS⟩
  have hWopen : IsOpen (φ '' (φ.source ∩ (Ω ∩ fderiv ℝ H ⁻¹' range ((↑) :
      ((ℝ × E × C) ≃L[ℝ] ℝ × V) → ((ℝ × E × C) →L[ℝ] ℝ × V))))) :=
    φ.isOpen_image_of_subset_source (φ.open_source.inter hSinv) inter_subset_left
  have hmemW : (t₀, Xe t₀ y₀) ∈ φ '' (φ.source ∩ (Ω ∩ fderiv ℝ H ⁻¹' range ((↑) :
      ((ℝ × E × C) ≃L[ℝ] ℝ × V) → ((ℝ × E × C) →L[ℝ] ℝ × V)))) :=
    ⟨a, haΩs, by rw [hφ]; simp [H, a]⟩
  refine ⟨_, hWopen, hmemW, fun z => uncurry ue (π (φ.symm z)), ?_, ?_⟩
  · rintro _ ⟨b, hb, rfl⟩
    refine ContDiffAt.contDiffWithinAt ?_
    obtain ⟨eb, heb⟩ := hb.2.2
    have hsymm : φ.symm (φ b) = b := φ.left_inv hb.1
    have hdiff : HasFDerivAt H (eb : (ℝ × E × C) →L[ℝ] ℝ × V) b := by
      have := ((hHΩ.contDiffAt (hΩ.mem_nhds hb.2.1)).differentiableAt (by simp)).hasFDerivAt
      rwa [← heb] at this
    have hsy : ContDiffAt ℝ ∞ φ.symm (φ b) := by
      refine φ.contDiffAt_symm (f₀' := eb) (φ.map_source hb.1) ?_ ?_
      · rw [hsymm, hφ]; exact hdiff
      · rw [hsymm, hφ]; exact hHΩ.contDiffAt (hΩ.mem_nhds hb.2.1)
    have hue : ContDiffAt ℝ ∞ (uncurry ue ∘ π) (φ.symm (φ b)) := by
      rw [hsymm]
      exact (hu.contDiffAt (prod_mem_nhds univ_mem (hVn.mem_nhds hb.2.1))).comp b hπ.contDiffAt
    exact hue.comp (φ b) hsy
  · have hS0 := (φ.open_source.inter hSinv).mem_nhds haΩs
    have hcc : Continuous (fun q : ℝ × E => ((q.1, q.2, 0) : ℝ × E × C)) :=
      continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
    filter_upwards [hcc.continuousAt.preimage_mem_nhds hS0] with q hq
    have hφq : φ (q.1, q.2, 0) = (q.1, Xe q.1 q.2) := by rw [hφ]; simp [H]
    have hsq : φ.symm (φ (q.1, q.2, 0)) = (q.1, q.2, 0) := φ.left_inv hq.1
    refine ⟨⟨_, hq, hφq⟩, ?_⟩
    rw [← hφq]
    show uncurry ue (π (φ.symm (φ _))) = _
    rw [hsq]; rfl

end CWFlow.Ham
