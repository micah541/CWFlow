import CWFlow.AK.WeinsteinAKData

/-!
# Scaled almost Kähler data, the reflection `T₀ : 𝕎 → 𝔼 × 𝔼*` and pulled-back entries (tier 3, P13c)

* `scaleAK c d = (c h, J, c ω)`: almost Kähler for `c > 0` (`isAK_scaleAK`).
* `Rm` the reflection `(x, η) ↦ (x, −η)` of `𝕎` and `T₀ = fromW ∘ Rm : 𝕎 →L 𝔼 × 𝔼*`.  The family of Darboux charts
  of P13b is symplectic onto `omegaCanVal = −omCanW ∘ fromW`; precomposing with `T₀` gives the blueprint's
  `omCanW` (`omegaCanVal_T0`).  `T₀` is the identity on the first block, maps `inl`-vectors to `(x, 0)`.
* entries of `pullData d T` as `bilW` of the columns of `DT`.
-/

open scoped ContDiff Matrix
open Set

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

section Scale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- `(c h, J, c ω)`. -/
def scaleAK (c : ℝ) (d : AKData ι) : AKData ι where
  h y := c • d.h y
  J := d.J
  om y := c • d.om y

theorem isAK_scaleAK {c : ℝ} (hc : 0 < c) {d : AKData ι} {O : Set (EuclideanSpace ℝ ι)} (hd : IsAK d O) :
    IsAK (scaleAK c d) O where
  isOpen := hd.isOpen
  smooth_h i j := by
    show ContDiffOn ℝ ∞ (fun y => c * d.h y i j) O
    exact contDiffOn_const.mul (hd.smooth_h i j)
  smooth_J := hd.smooth_J
  smooth_om i j := by
    show ContDiffOn ℝ ∞ (fun y => c * d.om y i j) O
    exact contDiffOn_const.mul (hd.smooth_om i j)
  h_symm y hy := by
    show (c • d.h y)ᵀ = c • d.h y
    rw [Matrix.transpose_smul, hd.h_symm y hy]
  h_pos y hy := (hd.h_pos y hy).smul hc
  J_sq := hd.J_sq
  h_J y hy := by
    show (d.J y)ᵀ * (c • d.h y) * d.J y = c • d.h y
    rw [Matrix.mul_smul, Matrix.smul_mul, hd.h_J y hy]
  om_eq y hy := by
    show c • d.om y = (d.J y)ᵀ * (c • d.h y)
    rw [Matrix.mul_smul, hd.om_eq y hy]
  closed y hy i j k := by
    have key : ∀ a b : ι, pd (fun y' => (scaleAK c d).om y' a b) y =
        c • pd (fun y' => d.om y' a b) y := by
      intro a b
      funext m
      have hdf : DifferentiableAt ℝ (fun y' => d.om y' a b) y := iv_diff hd.isOpen (hd.smooth_om a b) hy
      show fderiv ℝ (fun y' => c * d.om y' a b) y (ebW m) = c * fderiv ℝ (fun y' => d.om y' a b) y (ebW m)
      rw [fderiv_const_mul hdf]
      rfl
    simp only [key]
    have := hd.closed y hy i j k
    simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination c * this

/-! ### Entries of pulled-back data -/

theorem pullData_h_apply (d : AKData ι) {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (T : EuclideanSpace ℝ ι' → EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ ι') (i k : ι') :
    (pullData d T).h y i k = bilW (d.h (T y)) (fderiv ℝ T y (ebW i)) (fderiv ℝ T y (ebW k)) := by
  rw [← bilW_basis ((pullData d T).h y) i k]
  exact bilW_conj (d.h (T y)) (jacW T y) _ _ _ _ (jacW_mulVec y _) (jacW_mulVec y _)

theorem pullData_om_apply (d : AKData ι) {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (T : EuclideanSpace ℝ ι' → EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ ι') (i k : ι') :
    (pullData d T).om y i k = bilW (d.om (T y)) (fderiv ℝ T y (ebW i)) (fderiv ℝ T y (ebW k)) := by
  rw [← bilW_basis ((pullData d T).om y) i k]
  exact bilW_conj (d.om (T y)) (jacW T y) _ _ _ _ (jacW_mulVec y _) (jacW_mulVec y _)

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

/-- The reflection `(x, η) ↦ (x, −η)` of `𝕎`. -/
def Rm : 𝕎 →L[ℝ] 𝕎 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => WithLp.toLp 2 (fun k => Sum.elim (fun a => w (Sum.inl a)) (fun a => - w (Sum.inr a)) k)
      map_add' := fun w w' => by
        ext (a | a) <;> simp <;> ring
      map_smul' := fun c w => by
        ext (a | a) <;> simp }

@[simp] theorem Rm_inl (w : 𝕎) (a : Fin n) : Rm w (Sum.inl a) = w (Sum.inl a) := rfl
@[simp] theorem Rm_inr (w : 𝕎) (a : Fin n) : Rm w (Sum.inr a) = - w (Sum.inr a) := rfl

theorem Rm_Rm (w : 𝕎) : Rm (Rm w) = w := by
  ext (a | a) <;> simp

/-- `T₀ = fromW ∘ Rm`. -/
def T0 : 𝕎 →L[ℝ] (𝔼 × (𝔼 →L[ℝ] ℝ)) := (fromWL' : 𝕎 →L[ℝ] (𝔼 × (𝔼 →L[ℝ] ℝ))).comp Rm

theorem T0_apply (w : 𝕎) : T0 w = fromW (Rm w) := rfl

theorem T0_injective : Function.Injective (T0 (n := n)) := by
  intro u v h
  rw [T0_apply, T0_apply] at h
  have := congrArg toW h
  rw [toW_fromW, toW_fromW] at this
  have h2 := congrArg Rm this
  rwa [Rm_Rm, Rm_Rm] at h2

/-- `T₀` turns tier 1's `omegaCanVal` into the blueprint's `omCanW`. -/
theorem omegaCanVal_T0 (u v : 𝕎) : omegaCanVal (T0 u) (T0 v) = omCanW u v := by
  rw [T0_apply, T0_apply, omegaCanVal, fromW_snd_fst, fromW_snd_fst, omCanW, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by simp; ring

theorem T0_fst (w : 𝕎) (a : Fin n) : (T0 w).1 a = w (Sum.inl a) := by
  simp [T0_apply, fromW]

/-- On the first block `T₀` is `x ↦ (x, 0)`. -/
theorem T0_of_inr_zero (w : 𝕎) (hw : ∀ a, w (Sum.inr a) = 0) : (T0 w).2 = 0 := by
  rw [T0_apply, fromW]
  simp [hw]

theorem exists_T0_eq (x : 𝔼) : ∃ w : 𝕎, (∀ a, w (Sum.inr a) = 0) ∧ T0 w = (x, 0) := by
  refine ⟨WithLp.toLp 2 (Sum.elim (fun a => x a) (fun _ => 0)), fun a => rfl, ?_⟩
  refine Prod.ext ?_ ?_
  · ext a; rw [T0_fst]; rfl
  · exact T0_of_inr_zero _ fun a => rfl

end Scale

end CWFlow.AK
