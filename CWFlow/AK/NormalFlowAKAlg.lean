import CWFlow.AK.Decomp
import CWFlow.AK.CotDarboux

/-!
# Coordinate lemmas for Claim 3.3 in an almost Kähler target (tier 2, blueprint Lemma `claim33`)

Pointwise facts about the tangential coefficient `tanCoef d X x u = g⁻¹ DXᵀ h u` (`AK/Decomp.lean`) used to build
the reparametrization field of a normal family (`AK/NormalFlowAKField.lean`).

* `tanCoef_congr`, `velH_congr`: both depend only on the germ of `X`.
* `tanCoef_add`, `tanCoef_fderiv` (`tanCoef (DX c) = c`), `tanCoef_velH_add` (`tanCoef (velH + DX c) = c`).
* `tanCoef_target`: under a change of target `T` pulling `d'` back to `d`,
  `tanCoef d' (T ∘ X) x (DT u) = tanCoef d X x u`.
* `tanCoef_comp`: under a change of domain `τ` with invertible Jacobian,
  `Dτ (tanCoef d (X ∘ τ) z u) = tanCoef d X (τ z) u` (the coefficient transforms as a tangent vector).
* `tanForm`, `contDiffAt_tanForm`, `tanCoef_eq_tanForm`: the explicit formula `(Dᵀ H D)⁻¹ Dᵀ H u`, smooth where
  `Dᵀ H D` is invertible.
* Calculus on `([0, T] × univ) ∩ W`, `W` open: `uniqueDiffOn_IW`, `hasDerivWithinAt_IW`, `hasFDerivAt_slice_IW`.
-/

open Set Filter
open scoped ContDiff Matrix Topology

set_option linter.unusedSectionVars false

namespace CWFlow.AK

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

section coef

variable {d : AKData ι} {X X' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ (Fin n)}

theorem tanCoef_congr (h : X =ᶠ[𝓝 x] X') : tanCoef d X x = tanCoef d X' x := by
  funext u
  simp only [tanCoef, gH_congr h, h.eq_of_nhds, dXi_congr h]

theorem velH_congr (h : X =ᶠ[𝓝 x] X') : velH d X x = velH d X' x := by
  have hp : potH d X =ᶠ[𝓝 x] potH d X' := h.eventuallyEq_nhds.mono fun _ hy => potH_congr hy
  unfold velH
  simp only [gH_congr h, h.eq_of_nhds, dXi_congr h, hp.fderiv_eq]

theorem tanCoef_add (u v : EuclideanSpace ℝ ι) :
    tanCoef d X x (u + v) = tanCoef d X x u + tanCoef d X x v := by
  rw [tanCoef_eq, tanCoef_eq, tanCoef_eq, WithLp.ofLp_add, Matrix.mulVec_add, Matrix.mulVec_add,
    WithLp.toLp_add]

/-- `tanCoef (DX c) = c` when the induced metric is invertible. -/
theorem tanCoef_fderiv (hg : IsUnit (gH d X x).det) (c : EuclideanSpace ℝ (Fin n)) :
    tanCoef d X x (fderiv ℝ X x c) = c := by
  rw [tanCoef_eq, dc_fderiv_eq, WithLp.ofLp_toLp, Matrix.mulVec_mulVec (WithLp.ofLp c), ← dc_gH,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hg, Matrix.one_mulVec, WithLp.toLp_ofLp]

/-- The tangential coefficient of `velH + DX c` is `c`. -/
theorem tanCoef_velH_add {O : Set (EuclideanSpace ℝ ι)} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hd : IsAK d O) (hX : IsLagH d X U) (hXO : ∀ x ∈ U, X x ∈ O) (hx : x ∈ U) (c : EuclideanSpace ℝ (Fin n)) :
    tanCoef d X x (velH d X x + fderiv ℝ X x c) = c := by
  rw [tanCoef_add, tanCoef_velH hd hX hXO hx, tanCoef_fderiv (iv_gH_unit hd hX hXO hx), zero_add]

end coef

/-! ### Change of target -/

section target

variable {ι' : Type*} [Fintype ι'] [DecidableEq ι']
variable {d : AKData ι} {d' : AKData ι'} {O : Set (EuclideanSpace ℝ ι)}
  {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι'}
  {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {x : EuclideanSpace ℝ (Fin n)}

/-- **The tangential coefficient is invariant under a change of target**:
`tanCoef d' (T ∘ X) x (DT u) = tanCoef d X x u` when `d` is the pullback of `d'` by `T`. -/
theorem tanCoef_target (hO : IsOpen O) (hT : ContDiffOn ℝ ∞ T O) (hpb : IsPullback d d' T O)
    (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ ∞ X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω)
    (u : EuclideanSpace ℝ ι) :
    tanCoef d' (T ∘ X) x (fderiv ℝ T (X x) u) = tanCoef d X x u := by
  unfold tanCoef
  rw [gH_target hO hT hpb hΩ hX hXO hx]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 2
  simp only [Function.comp_apply, dXi_target hO hT hΩ hX hXO hx, iv_jac_apply]
  have h := iv_quad (jacW T (X x)) (d'.h (T (X x))) (dXi X x b) (fun i => u i)
  simp only at h
  rw [h, ← (hpb _ (hXO x hx)).1]

end target

/-! ### Change of domain -/

section domain

variable {d : AKData ι} {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι}
  {τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin n)}

theorem dMat_comp (hX : DifferentiableAt ℝ X (τ z)) (hτ : DifferentiableAt ℝ τ z) :
    dMat (X ∘ τ) z = dMat X (τ z) * jacW τ z := by
  ext i a
  have h1 : dMat (X ∘ τ) z i a = fderiv ℝ X (τ z) (fderiv ℝ τ z (ebn a)) i := by
    simp only [dMat, Matrix.of_apply, dXi, fderiv_comp z hX hτ, ContinuousLinearMap.comp_apply]
  rw [h1, dc_fderiv_eq]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rfl

/-- **The tangential coefficient transforms as a tangent vector** under a change of domain `τ`:
`Dτ (tanCoef d (X ∘ τ) z u) = tanCoef d X (τ z) u`. -/
theorem tanCoef_comp (hX : DifferentiableAt ℝ X (τ z)) (hτ : DifferentiableAt ℝ τ z)
    (hA : IsUnit (jacW τ z).det) (u : EuclideanSpace ℝ ι) :
    fderiv ℝ τ z (tanCoef d (X ∘ τ) z u) = tanCoef d X (τ z) u := by
  have hAt : IsUnit (jacW τ z)ᵀ.det := by rwa [Matrix.det_transpose]
  have hJ : dMat τ z = jacW τ z := rfl
  rw [tanCoef_eq, tanCoef_eq, dc_fderiv_eq τ, dc_gH, dc_gH, dMat_comp hX hτ, hJ, WithLp.ofLp_toLp,
    Function.comp_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 2
  set A := jacW τ z
  set D := dMat X (τ z)
  set H := d.h (X (τ z))
  rw [Matrix.transpose_mul,
    show Aᵀ * Dᵀ * H * (D * A) = Aᵀ * (Dᵀ * H * D) * A by simp only [Matrix.mul_assoc],
    Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hA,
    Matrix.nonsing_inv_mul_cancel_left _ _ hAt]

end domain

/-! ### The explicit formula and its smoothness -/

section formula

/-- The Gram matrix `Dᵀ H D`. -/
noncomputable def tanG (H : ι → ι → ℝ) (D : ι → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.of D)ᵀ * Matrix.of H * Matrix.of D

/-- The explicit formula `(Dᵀ H D)⁻¹ Dᵀ H u` for the tangential coefficient. -/
noncomputable def tanForm (H : ι → ι → ℝ) (D : ι → Fin n → ℝ) (u : ι → ℝ) : Fin n → ℝ :=
  (tanG H D)⁻¹ *ᵥ (((Matrix.of D)ᵀ * Matrix.of H) *ᵥ u)

theorem tanCoef_eq_tanForm (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ ι) :
    tanCoef d X x u =
      WithLp.toLp 2 (tanForm (fun i j => d.h (X x) i j) (fun i a => dXi X x a i) (WithLp.ofLp u)) := by
  rw [tanCoef_eq, dc_gH]
  rfl

theorem gH_eq_tanG (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin n)) :
    gH d X x = tanG (fun i j => d.h (X x) i j) (fun i a => dXi X x a i) := by
  rw [dc_gH]
  rfl

theorem contDiffAt_tanForm {z₀ : (ι → ι → ℝ) × (ι → Fin n → ℝ) × (ι → ℝ)}
    (h₀ : IsUnit (tanG z₀.1 z₀.2.1).det) :
    ContDiffAt ℝ ∞ (fun z : (ι → ι → ℝ) × (ι → Fin n → ℝ) × (ι → ℝ) => tanForm z.1 z.2.1 z.2.2) z₀ := by
  have hH : ∀ i j, ContDiffAt ℝ ∞ (fun z : (ι → ι → ℝ) × (ι → Fin n → ℝ) × (ι → ℝ) => z.1 i j) z₀ :=
    fun i j => by fun_prop
  have hD : ∀ i a, ContDiffAt ℝ ∞ (fun z : (ι → ι → ℝ) × (ι → Fin n → ℝ) × (ι → ℝ) => z.2.1 i a) z₀ :=
    fun i a => by fun_prop
  have hu : ∀ i, ContDiffAt ℝ ∞ (fun z : (ι → ι → ℝ) × (ι → Fin n → ℝ) × (ι → ℝ) => z.2.2 i) z₀ :=
    fun i => by fun_prop
  have hDH : ∀ b j, ContDiffAt ℝ ∞
      (fun z : (ι → ι → ℝ) × (ι → Fin n → ℝ) × (ι → ℝ) => ((Matrix.of z.2.1)ᵀ * Matrix.of z.1) b j) z₀ := by
    intro b j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    exact ContDiffAt.sum fun i _ => (hD i b).mul (hH i j)
  have hG : ∀ k l, ContDiffAt ℝ ∞
      (fun z : (ι → ι → ℝ) × (ι → Fin n → ℝ) × (ι → ℝ) => tanG z.1 z.2.1 k l) z₀ := by
    intro k l
    unfold tanG
    simp only [Matrix.mul_apply (M := (Matrix.of _)ᵀ * Matrix.of _), Matrix.of_apply]
    exact ContDiffAt.sum fun j _ => (hDH k j).mul (hD j l)
  rw [contDiffAt_pi]
  intro c
  simp only [tanForm, Matrix.mulVec, dotProduct]
  exact ContDiffAt.sum fun b _ =>
    (iv_cd_inv (f := fun z : (ι → ι → ℝ) × (ι → Fin n → ℝ) × (ι → ℝ) => tanG z.1 z.2.1) hG h₀ c b).mul
      (ContDiffAt.sum fun j _ => (hDH b j).mul (hu j))

end formula

/-! ### Calculus on `([0, T] × univ) ∩ W` -/

section slab

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {w : ℝ × E → F} {T : ℝ} {W S : Set (ℝ × E)}

theorem uniqueDiffOn_IW (hT : 0 < T) (hW : IsOpen W) (hS : S = (Icc 0 T ×ˢ univ) ∩ W) :
    UniqueDiffOn ℝ S := by
  rw [hS]
  exact ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ).inter hW

theorem hasDerivWithinAt_IW (hW : IsOpen W) (hS : S = (Icc 0 T ×ˢ univ) ∩ W)
    (hw : ContDiffOn ℝ ∞ w S) {t : ℝ} {y : E} (hq : (t, y) ∈ S) :
    HasDerivWithinAt (fun s => w (s, y)) (fderivWithin ℝ w S (t, y) (1, 0)) (Icc 0 T) t := by
  have hwd : HasFDerivWithinAt w (fderivWithin ℝ w S (t, y)) S (t, y) :=
    (hw.differentiableOn (by simp) _ hq).hasFDerivWithinAt
  have hV : IsOpen {s : ℝ | (s, y) ∈ W} := hW.preimage (continuous_id.prodMk continuous_const)
  have hq' := hq
  rw [hS] at hq'
  have h := hwd.comp_hasDerivWithinAt (f := fun s => (s, y)) t
    ((hasDerivWithinAt_id t (Icc 0 T ∩ {s : ℝ | (s, y) ∈ W})).prodMk
      (hasDerivAt_const t y).hasDerivWithinAt)
    (fun s hs => by rw [hS]; exact ⟨⟨hs.1, mem_univ _⟩, hs.2⟩)
  exact h.mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hq'.2)))

theorem derivWithin_eq_IW (hT : 0 < T) (hW : IsOpen W) (hS : S = (Icc 0 T ×ˢ univ) ∩ W)
    (hw : ContDiffOn ℝ ∞ w S) {t : ℝ} {y : E} (hq : (t, y) ∈ S) :
    derivWithin (fun s => w (s, y)) (Icc 0 T) t = fderivWithin ℝ w S (t, y) (1, 0) := by
  have hq' := hq
  rw [hS] at hq'
  exact (hasDerivWithinAt_IW hW hS hw hq).derivWithin (uniqueDiffOn_Icc hT t hq'.1.1)

theorem hasFDerivAt_slice_IW (hW : IsOpen W) (hS : S = (Icc 0 T ×ˢ univ) ∩ W)
    (hw : ContDiffOn ℝ ∞ w S) {t : ℝ} {y : E} (hq : (t, y) ∈ S) :
    HasFDerivAt (fun z => w (t, z)) ((fderivWithin ℝ w S (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y := by
  have hwd : HasFDerivWithinAt w (fderivWithin ℝ w S (t, y)) S (t, y) :=
    (hw.differentiableOn (by simp) _ hq).hasFDerivWithinAt
  have hV : IsOpen {z : E | (t, z) ∈ W} := hW.preimage (continuous_const.prodMk continuous_id)
  have hq' := hq
  rw [hS] at hq'
  exact (hwd.comp y (hasFDerivAt_prodMk_right t y).hasFDerivWithinAt
    (fun z hz => by rw [hS]; exact ⟨⟨hq'.1.1, mem_univ _⟩, hz⟩)).hasFDerivAt (hV.mem_nhds hq'.2)

end slab

/-- info: 'CWFlow.AK.tanCoef_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tanCoef_target

/-- info: 'CWFlow.AK.tanCoef_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tanCoef_comp

/-- info: 'CWFlow.AK.contDiffAt_tanForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contDiffAt_tanForm

end CWFlow.AK
