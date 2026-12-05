import CWFlow.Tier3.GraphRadiusHCore

/-!
# Flat versus almost Kähler second fundamental form, at every point (P14g, part 5)

`aNormSq_flat_le`: for Darboux data `d` on `O` with `|h − 1| ≤ ε`, `‖D h‖ ≤ ε` at `X x` and `(n + n) ε ≤ 1/4`,
a Lagrangian immersion `X` of `Ω` (`IsLagH d X Ω`) has, at every `x ∈ Ω`,

  `aNormSq J0 X x ≤ (2 √(aNormSqH d X x) + K ε)²`,   `K = 3 (n+n)⁴ n²`.

Both sides are reparametrization invariant (`aNormSq_comp`, `aNormSqH_comp`), so the comparison reduces to a
parametrization with orthonormal tangent frame at `x` (`core_cmp`).
-/

open scoped ContDiff Matrix RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

open CWFlow.Extension

variable {n : ℕ} {d : AKData (Fin n ⊕ Fin n)} {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}
  {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)} {x : EuclideanSpace ℝ (Fin n)}
  {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- Precomposing an injective linear map with a suitable invertible map makes its columns orthonormal. -/
theorem exists_onFrame {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hL : Function.Injective L) :
    ∃ A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n), Function.Injective A ∧
      ∀ a b : EuclideanSpace ℝ (Fin n), ⟪L (A a), L (A b)⟫ = ⟪a, b⟫ := by
  classical
  set Lₗ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) := L.toLinearMap with hLₗ
  set P : Submodule ℝ (EuclideanSpace ℝ (Fin n ⊕ Fin n)) := LinearMap.range Lₗ with hP
  have hfin : Module.finrank ℝ P = n := by
    rw [hP, LinearMap.finrank_range_of_inj hL, finrank_euclideanSpace_fin]
  let b : OrthonormalBasis (Fin n) ℝ P := (stdOrthonormalBasis ℝ P).reindex (finCongr hfin)
  let e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] P := b.repr.symm
  let Le : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] P := LinearEquiv.ofInjective Lₗ hL
  let A₀ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Le.symm.toLinearMap ∘ₗ e.toLinearEquiv.toLinearMap
  have hLA : ∀ a, L (LinearMap.toContinuousLinearMap A₀ a) = (e a : EuclideanSpace ℝ (Fin n ⊕ Fin n)) := by
    intro a
    have h1 : ((Le (Le.symm (e a)) : P) : EuclideanSpace ℝ (Fin n ⊕ Fin n)) = (e a : _) := by
      rw [Le.apply_symm_apply]
    have h2 : ((Le (Le.symm (e a)) : P) : EuclideanSpace ℝ (Fin n ⊕ Fin n)) = L (Le.symm (e a)) :=
      rfl
    show L (Le.symm (e a)) = _
    rw [← h2]; exact h1
  refine ⟨LinearMap.toContinuousLinearMap A₀, ?_, ?_⟩
  · intro a a' h
    have h1 : (e a : EuclideanSpace ℝ (Fin n ⊕ Fin n)) = e a' := by
      rw [← hLA, ← hLA, h]
    exact e.injective (Subtype.ext h1)
  · intro a a'
    rw [hLA, hLA]
    exact e.inner_map_map a a'

theorem flat_lag (hd : IsDarboux d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω)
    (u w : EuclideanSpace ℝ (Fin n)) : ⟪J0 (fderiv ℝ X x u), fderiv ℝ X x w⟫ = 0 := by
  have hb : ∀ a b : Fin n, ⟪J0 (fderiv ℝ X x (eb a)), fderiv ℝ X x (eb b)⟫ = 0 := by
    intro a b
    rw [inner_J0]
    have := hX.lag x hx a b
    rw [hd.om_can _ (hXO x hx)] at this
    exact this
  rw [ir_lin_expand (fderiv ℝ X x) u, ir_lin_expand (fderiv ℝ X x) w]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hb]
  simp

theorem aNormSq_flat_le (hd : IsDarboux d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O)
    (hx : x ∈ Ω) {ε : ℝ} (hε : 0 ≤ ε)
    (hsm : (Fintype.card (Fin n ⊕ Fin n) : ℝ) * ε ≤ 1 / 4)
    (hh : ∀ i j, |d.h (X x) i j - (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) i j| ≤ ε)
    (hdh : ∀ i j, ‖fderiv ℝ (fun y => d.h y i j) (X x)‖ ≤ ε) :
    aNormSq J0 X x ≤
      (2 * Real.sqrt (aNormSqH d X x) +
        (n : ℝ) ^ 2 * (3 * (Fintype.card (Fin n ⊕ Fin n) : ℝ) ^ 4 * ε)) ^ 2 := by
  obtain ⟨A, hAinj, hAorth⟩ := exists_onFrame (hX.inj x hx)
  set τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z => x + A z with hτ
  have hτ0 : τ 0 = x := by simp [hτ]
  have hτd : ∀ z, fderiv ℝ τ z = A := by
    intro z
    rw [hτ]
    simp only [fderiv_const_add]
    exact A.fderiv
  have hτc : ContDiff ℝ ∞ τ := contDiff_const.add A.contDiff
  set N : Set (EuclideanSpace ℝ (Fin n)) := τ ⁻¹' Ω with hN
  have hNo : IsOpen N := hX.isOpen.preimage hτc.continuous
  have hmaps : ∀ z ∈ N, τ z ∈ Ω := fun z hz => hz
  have h0N : (0 : EuclideanSpace ℝ (Fin n)) ∈ N := by
    show τ 0 ∈ Ω
    rw [hτ0]; exact hx
  have hdet : ∀ z ∈ N, (jacM τ z).det ≠ 0 := fun z _ => sl_det_ne (by rw [hτd]; exact hAinj)
  have hXd : DifferentiableAt ℝ X (τ 0) := by
    rw [hτ0]
    exact (hX.smooth.contDiffAt (hX.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hτdiff : DifferentiableAt ℝ τ 0 := hτc.differentiable (by simp) 0
  have hfd : fderiv ℝ (X ∘ τ) 0 = (fderiv ℝ X x).comp A := by
    rw [fderiv_comp 0 hXd hτdiff, hτ0, hτd]
  have horth : OrthCols (X ∘ τ) 0 := by
    intro a b
    have h1 := hAorth (eb a) (eb b)
    have h2 : ∀ (a : Fin n) (b : Fin n ⊕ Fin n), dXi (X ∘ τ) 0 a b = (fderiv ℝ X x (A (eb a))) b := by
      intro a b
      simp only [dXi, hfd]
      rfl
    simp only [h2]
    have h3 : ⟪eb a, eb b⟫ = if a = b then (1 : ℝ) else 0 := by
      simp [eb, EuclideanSpace.inner_single_left, EuclideanSpace.single_apply, eq_comm]
    rw [h3] at h1
    rw [← h1]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hflat : ∀ y ∈ Ω, ∀ u w, ⟪J0 (fderiv ℝ X y u), fderiv ℝ X y w⟫ = 0 :=
    fun y hy u w => flat_lag hd hX hXO hy u w
  have e1 : aNormSq J0 (X ∘ τ) 0 = aNormSq J0 X x := by
    have := aNormSq_comp (J := J0) hX.isOpen hX.smooth hX.inj hflat hNo hτc.contDiffOn hmaps hdet h0N
    rw [this, hτ0]
  have e2 : aNormSqH d (X ∘ τ) 0 = aNormSqH d X x := by
    have := aNormSqH_comp hd.toIsAK hX hXO hNo hτc.contDiffOn hmaps hdet h0N
    rw [this, hτ0]
  have hxO' : (X ∘ τ) 0 ∈ O := by
    simp only [Function.comp_apply, hτ0]; exact hXO x hx
  have hXτ : (X ∘ τ) 0 = X x := by simp only [Function.comp_apply, hτ0]
  have := core_cmp (X := X ∘ τ) (x := 0) hd hxO' horth hε hsm (by rw [hXτ]; exact hh)
    (by rw [hXτ]; exact hdh)
  rw [e1, e2] at this
  exact this

/-- info: 'CWFlow.AK.aNormSq_flat_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms aNormSq_flat_le

end CWFlow.AK
