import CWFlow.Angle.Lagr

/-!
# The Lagrangian angle in `ℂⁿ`: vector form `H = J∇θ`

From `⟪H, ∂_c X⟫ = 0` and `⟪H, J ∂_c X⟫ = ∂_c θ` (`inner_meanCurv_J_dX`) we get the vector identity
`H = J ∇θ`, `∇θ = Σ g^{ab} ∂_bθ ∂_aX`. Rather than a dimension count we use that the complex matrix
`D = (∂_a X_i)` is invertible: a vector `w` with `⟪w, ∂_cX⟫ = ⟪w, J∂_cX⟫ = 0` for all `c` satisfies
`Dᴴ w = 0` (`sum_conj_mul_eq`), hence `w = 0`.
-/

open scoped ContDiff Matrix Topology RealInnerProductSpace InnerProductSpace ComplexConjugate

open CWFlow CWFlow.Extension

namespace CWFlow.Angle

variable {n : ℕ} {X : EuclideanSpace ℝ (Fin n) → Vn n} {x : EuclideanSpace ℝ (Fin n)}
  {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- A vector orthogonal to all `∂_c X` and `J ∂_c X` vanishes (Lagrangian immersion). -/
theorem eq_zero_of_orth (hinj : Function.Injective (fderiv ℝ X x))
    (hlag : ∀ u w, ⟪Jn n (fderiv ℝ X x u), fderiv ℝ X x w⟫ = 0) (w : Vn n)
    (h1 : ∀ c, ⟪w, dX X x c⟫ = 0) (h2 : ∀ c, ⟪w, Jn n (dX X x c)⟫ = 0) : w = 0 := by
  have hu : IsUnit (Dmat X x)ᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact (Dmat_isUnit hinj hlag).star
  have hz : (Dmat X x)ᴴ.mulVec (fun i => w i) = 0 := by
    funext c
    have h := sum_conj_mul_eq (dX X x c) w
    rw [real_inner_comm, h1 c, real_inner_comm, h2 c] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Dmat, Matrix.of_apply,
      Complex.star_def, Pi.zero_apply]
    rw [h]; simp
  have := Matrix.eq_zero_of_mulVec_eq_zero hu.ne_zero hz
  ext i
  exact congrFun this i

/-- **(b1), vector form.** `H = J ∇θ`, where `∇θ = Σ g^{ab} ∂_bθ ∂_aX`. -/
theorem meanCurv_eq_J_grad {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsOpen Ω)
    (hX : ContDiffOn ℝ ∞ X Ω) (hinj : ∀ x ∈ Ω, Function.Injective (fderiv ℝ X x))
    (hlag : ∀ x ∈ Ω, ∀ u w, ⟪Jn n (fderiv ℝ X x u), fderiv ℝ X x w⟫ = 0)
    (hθ : IsAngle X θ Ω) (hx : x ∈ Ω) (hθd : DifferentiableAt ℝ θ x) :
    meanCurv X x = Jn n (∑ a, ∑ b, ((gX X x)⁻¹ a b * fderiv ℝ θ x (eb b)) • dX X x a) := by
  set T : Vn n := ∑ a, ∑ b, ((gX X x)⁻¹ a b * fderiv ℝ θ x (eb b)) • dX X x a with hT
  have hi := hinj x hx
  have hl := hlag x hx
  have h1 : ∀ c, ⟪meanCurv X x - Jn n T, dX X x c⟫ = 0 := fun c => by
    rw [inner_sub_left, inner_meanCurv_dX hi c, hT, map_sum, sum_inner, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [map_sum, sum_inner]
    refine Finset.sum_eq_zero fun b _ => ?_
    have : ⟪Jn n (dX X x a), dX X x c⟫ = 0 := hl (eb a) (eb c)
    rw [map_smul, real_inner_smul_left, this, mul_zero]
  have h2 : ∀ c, ⟪meanCurv X x - Jn n T, Jn n (dX X x c)⟫ = 0 := fun c => by
    rw [inner_sub_left, inner_meanCurv_J_dX hΩ hX hinj hlag hθ hx hθd c, Jn_isom]
    have hT' : ⟪T, dX X x c⟫ = fderiv ℝ θ x (eb c) := by
      have e1 : ⟪T, dX X x c⟫ =
          ∑ a, ∑ b, ((gX X x)⁻¹ a b * fderiv ℝ θ x (eb b)) * gX X x a c := by
        rw [hT, sum_inner]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [sum_inner]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [real_inner_smul_left]; rfl
      rw [e1, Finset.sum_comm]
      have e2 : ∀ b, ∑ a, ((gX X x)⁻¹ a b * fderiv ℝ θ x (eb b)) * gX X x a c =
          (gX X x * (gX X x)⁻¹) c b * fderiv ℝ θ x (eb b) := fun b => by
        rw [Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        have : gX X x a c = gX X x c a := real_inner_comm _ _
        rw [this]; ring
      simp_rw [e2, gX_mul_inv hi]
      simp [Matrix.one_apply]
    rw [hT']; ring
  have := eq_zero_of_orth hi hl _ h1 h2
  exact sub_eq_zero.1 this

/-- info: 'CWFlow.Angle.meanCurv_eq_J_grad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms meanCurv_eq_J_grad

end CWFlow.Angle
