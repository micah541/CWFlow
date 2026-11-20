import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Calculus of the determinant and of the inverse of a matrix function

Jacobi's formula `d det M (H) = det M · tr (M⁻¹ H)` and the derivative `d (M⁻¹) = - M⁻¹ (dM) M⁻¹`, in the
form needed for the invariance of the divergence under reparametrization (`CWFlow/AK/InvarianceDomain.lean`).
Matrix-valued functions are handled through their entry functions `w ↦ M w k l`.
-/

open scoped Matrix

namespace CWFlow.AK

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The determinant as a function on `ι → ι → ℝ`. -/
noncomputable def detf (M : ι → ι → ℝ) : ℝ := Matrix.det (Matrix.of M)

theorem detf_diff : Differentiable ℝ (detf (ι := ι)) := by
  intro M0
  have hc : ∀ k l, Differentiable ℝ (fun M : ι → ι → ℝ => M k l) := fun k l => by fun_prop
  unfold detf
  simp only [Matrix.det_apply]
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  refine DifferentiableAt.const_mul ?_ _
  exact (HasFDerivAt.finsetProd (fun i _ => (hc (σ i) i M0).hasFDerivAt)).differentiableAt

theorem detf_deriv1 (B : Matrix ι ι ℝ) :
    HasDerivAt (fun r : ℝ => Matrix.det (1 + r • B)) (Matrix.trace B) 0 := by
  have h : ∀ r : ℝ, Matrix.det (1 + r • B) = 1 + Matrix.trace B * r +
      (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • B.map Polynomial.C)).divX.divX.eval r * r ^ 2 :=
    fun r => Matrix.det_one_add_smul r B
  have hp := Polynomial.hasDerivAt
    ((Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • B.map Polynomial.C)).divX.divX) 0
  have := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
    ((hasDerivAt_id (0 : ℝ)).const_mul (Matrix.trace B))).add (hp.mul (hasDerivAt_pow 2 (0 : ℝ)))
  have h2 := this.congr_deriv (g' := Matrix.trace B) (by simp)
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
  simp [h r]

theorem fderiv_detf (M0 : ι → ι → ℝ) (hU : IsUnit (Matrix.of M0).det) (H : ι → ι → ℝ) :
    fderiv ℝ detf M0 H =
      (Matrix.of M0).det * Matrix.trace ((Matrix.of M0)⁻¹ * Matrix.of H) := by
  have h1 : HasDerivAt (fun r : ℝ => detf (M0 + r • H)) (fderiv ℝ detf M0 H) 0 := by
    have hl : HasDerivAt (fun r : ℝ => M0 + r • H) H 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const H).const_add M0
    have := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (detf_diff (M0 + (0 : ℝ) • H)).hasFDerivAt hl
    simp only [zero_smul, add_zero] at this
    exact this
  have h2 : HasDerivAt (fun r : ℝ => detf (M0 + r • H))
      ((Matrix.of M0).det * Matrix.trace ((Matrix.of M0)⁻¹ * Matrix.of H)) 0 := by
    have key : ∀ r : ℝ, detf (M0 + r • H) =
        (Matrix.of M0).det * Matrix.det (1 + r • ((Matrix.of M0)⁻¹ * Matrix.of H)) := by
      intro r
      rw [← Matrix.det_mul]
      unfold detf
      congr 1
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hU, Matrix.one_mul]
      ext i j
      simp
    simp only [key]
    exact (detf_deriv1 _).const_mul _
  exact h1.unique h2

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Matrix ι ι ℝ}
  {f' : ι → ι → E →L[ℝ] ℝ} {x : E}

theorem iv_pi_hasFDerivAt (hf : ∀ k l, HasFDerivAt (fun w => f w k l) (f' k l) x) :
    HasFDerivAt (fun w => (fun k l => f w k l : ι → ι → ℝ))
      (ContinuousLinearMap.pi fun k => ContinuousLinearMap.pi fun l => f' k l) x :=
  hasFDerivAt_pi.2 fun k => hasFDerivAt_pi.2 fun l => hf k l

theorem iv_hasFDerivAt_det (hf : ∀ k l, HasFDerivAt (fun w => f w k l) (f' k l) x) :
    HasFDerivAt (fun w => (f w).det)
      ((fderiv ℝ detf (fun k l => f x k l)).comp
        (ContinuousLinearMap.pi fun k => ContinuousLinearMap.pi fun l => f' k l)) x :=
  (detf_diff (fun k l => f x k l)).hasFDerivAt.comp x (iv_pi_hasFDerivAt hf)

/-- Jacobi's formula. -/
theorem iv_det_fderiv (hf : ∀ k l, HasFDerivAt (fun w => f w k l) (f' k l) x)
    (hU : IsUnit (f x).det) (v : E) :
    fderiv ℝ (fun w => (f w).det) x v = (f x).det * ∑ i, ∑ j, (f x)⁻¹ i j * f' j i v := by
  rw [(iv_hasFDerivAt_det hf).fderiv]
  show fderiv ℝ detf (fun k l => f x k l) (fun k l => f' k l v) = _
  rw [fderiv_detf _ hU]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rfl

theorem iv_adj_diff (hf : ∀ k l, HasFDerivAt (fun w => f w k l) (f' k l) x) (i j : ι) :
    DifferentiableAt ℝ (fun w => (f w).adjugate i j) x := by
  have hg : ∀ k l, HasFDerivAt (fun w => ((f w).updateRow j (Pi.single i 1)) k l)
      (if k = j then 0 else f' k l) x := by
    intro k l
    by_cases hk : k = j
    · simp only [Matrix.updateRow_apply, hk, if_true]; exact hasFDerivAt_const _ _
    · simp only [Matrix.updateRow_apply, hk, if_false]; exact hf k l
  simp only [Matrix.adjugate_apply]
  exact (iv_hasFDerivAt_det hg).differentiableAt

theorem iv_inv_diff (hf : ∀ k l, HasFDerivAt (fun w => f w k l) (f' k l) x)
    (hU : IsUnit (f x).det) (i j : ι) : DifferentiableAt ℝ (fun w => (f w)⁻¹ i j) x := by
  have hd : DifferentiableAt ℝ (fun w => (f w).det) x := (iv_hasFDerivAt_det hf).differentiableAt
  have h0 : (f x).det ≠ 0 := hU.ne_zero
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact (hd.inv h0).mul (iv_adj_diff hf i j)

/-- The derivative of the inverse: `d (M⁻¹) = - M⁻¹ (dM) M⁻¹`. -/
theorem iv_inv_fderiv (hf : ∀ k l, HasFDerivAt (fun w => f w k l) (f' k l) x)
    (hU : IsUnit (f x).det) (v : E) (i j : ι) :
    fderiv ℝ (fun w => (f w)⁻¹ i j) x v =
      -∑ k, ∑ l, (f x)⁻¹ i k * f' k l v * (f x)⁻¹ l j := by
  have hd : DifferentiableAt ℝ (fun w => (f w).det) x := (iv_hasFDerivAt_det hf).differentiableAt
  have h0 : (f x).det ≠ 0 := hU.ne_zero
  have hev : ∀ᶠ w in nhds x, (f w).det ≠ 0 := hd.continuousAt.eventually_ne h0
  have hI : ∀ k j, HasFDerivAt (fun w => (f w)⁻¹ k j) (fderiv ℝ (fun w => (f w)⁻¹ k j) x) x :=
    fun k j => (iv_inv_diff hf hU k j).hasFDerivAt
  -- differentiate `f * f⁻¹ = 1`
  have eq1 : ∀ i j, ∑ k, ((f x i k) * fderiv ℝ (fun w => (f w)⁻¹ k j) x v +
      (f x)⁻¹ k j * f' i k v) = 0 := by
    intro i j
    have hs : HasFDerivAt (fun w => ∑ k, f w i k * (f w)⁻¹ k j)
        (∑ k, ((f x i k) • fderiv ℝ (fun w => (f w)⁻¹ k j) x +
          (f x)⁻¹ k j • f' i k)) x :=
      HasFDerivAt.fun_sum fun k _ => (hf i k).mul (hI k j)
    have hc : HasFDerivAt (fun w => ∑ k, f w i k * (f w)⁻¹ k j) (0 : E →L[ℝ] ℝ) x := by
      have h0' : HasFDerivAt (fun _ : E => if i = j then (1 : ℝ) else 0) (0 : E →L[ℝ] ℝ) x :=
        hasFDerivAt_const _ _
      refine h0'.congr_of_eventuallyEq ?_
      filter_upwards [hev] with w hw
      have := congrFun (congrFun (Matrix.mul_nonsing_inv (f w) (isUnit_iff_ne_zero.2 hw)) i) j
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    have := congrArg (fun L => L v) (hs.unique hc)
    simpa [ContinuousLinearMap.sum_apply] using this
  have hHH : (f x)⁻¹ * f x = 1 := Matrix.nonsing_inv_mul _ hU
  have key : ∀ l j, fderiv ℝ (fun w => (f w)⁻¹ l j) x v =
      ∑ i, (f x)⁻¹ l i * (-(∑ k, (f x)⁻¹ k j * f' i k v)) := by
    intro l j
    have hd : ∀ k, fderiv ℝ (fun w => (f w)⁻¹ k j) x v = ∑ m, (if l = m then 1 else 0) *
        fderiv ℝ (fun w => (f w)⁻¹ m j) x v ∨ True := fun _ => Or.inr trivial
    have e2 : ∀ i, ∑ k, f x i k * fderiv ℝ (fun w => (f w)⁻¹ k j) x v =
        -(∑ k, (f x)⁻¹ k j * f' i k v) := by
      intro i
      have := eq1 i j
      rw [Finset.sum_add_distrib] at this
      linarith
    calc fderiv ℝ (fun w => (f w)⁻¹ l j) x v
        = ∑ k, (if l = k then 1 else 0) * fderiv ℝ (fun w => (f w)⁻¹ k j) x v := by
          simp
      _ = ∑ k, (∑ i, (f x)⁻¹ l i * f x i k) * fderiv ℝ (fun w => (f w)⁻¹ k j) x v := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have := congrFun (congrFun hHH l) k
          simp only [Matrix.mul_apply, Matrix.one_apply] at this
          rw [this]
      _ = ∑ i, (f x)⁻¹ l i * ∑ k, f x i k * fderiv ℝ (fun w => (f w)⁻¹ k j) x v := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          ring
      _ = _ := by simp only [e2]
  rw [key i j]
  simp only [mul_neg, Finset.sum_neg_distrib, neg_inj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

end

theorem contDiff_detf {m : WithTop ℕ∞} : ContDiff ℝ m (detf (ι := ι)) := by
  have hc : ∀ k l, ContDiff ℝ m (fun M : ι → ι → ℝ => M k l) := fun k l => by fun_prop
  unfold detf
  simp only [Matrix.det_apply]
  refine ContDiff.sum fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact contDiff_const.mul (contDiff_prod fun i _ => hc (σ i) i)

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Matrix ι ι ℝ} {x : E}
  {m : WithTop ℕ∞}

theorem iv_cd_det (hf : ∀ k l, ContDiffAt ℝ m (fun w => f w k l) x) :
    ContDiffAt ℝ m (fun w => (f w).det) x :=
  (contDiff_detf (m := m)).contDiffAt.comp x (contDiffAt_pi.2 fun k => contDiffAt_pi.2 fun l => hf k l)

theorem iv_cd_adj (hf : ∀ k l, ContDiffAt ℝ m (fun w => f w k l) x) (i j : ι) :
    ContDiffAt ℝ m (fun w => (f w).adjugate i j) x := by
  have hg : ∀ k l, ContDiffAt ℝ m (fun w => ((f w).updateRow j (Pi.single i 1)) k l) x := by
    intro k l
    by_cases hk : k = j
    · simp only [Matrix.updateRow_apply, hk, if_true]; exact contDiffAt_const
    · simp only [Matrix.updateRow_apply, hk, if_false]; exact hf k l
  simp only [Matrix.adjugate_apply]
  exact iv_cd_det hg

theorem iv_cd_inv (hf : ∀ k l, ContDiffAt ℝ m (fun w => f w k l) x) (hU : IsUnit (f x).det)
    (i j : ι) : ContDiffAt ℝ m (fun w => (f w)⁻¹ i j) x := by
  have h0 : (f x).det ≠ 0 := hU.ne_zero
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact ((iv_cd_det hf).inv h0).mul (iv_cd_adj hf i j)

end

end CWFlow.AK
