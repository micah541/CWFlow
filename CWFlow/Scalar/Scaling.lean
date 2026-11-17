import CWFlow.Scalar.Pointwise

/-!
# Scaling law for the flow quantities

For a dilation `X ↦ r • X`: `g ↦ r² g`, `g⁻¹ ↦ r⁻² g⁻¹`, `perp` is unchanged, `H ↦ r⁻¹ H`,
`div(JH) ↦ r⁻² div(JH)`, `J∇div(JH) ↦ r⁻³ J∇div(JH)`; a shrinker with constant `c` becomes one with
constant `c / r⁴`.
-/

open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace CWFlow

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem fderiv_smul_fun' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (r : ℝ)
    (X : E → F) (y : E) :
    fderiv ℝ (fun z => r • X z) y = r • fderiv ℝ X y := by
  rw [show (fun z => r • X z) = r • X from rfl, fderiv_const_smul_field, Pi.smul_apply]

theorem gOf_smul (r : ℝ) (L : E →L[ℝ] V) : gOf (r • L) = r ^ 2 • gOf L := by
  ext a b
  simp only [gOf_apply, ContinuousLinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right,
    smul_eq_mul]
  ring

theorem inverse_smul_aux {M M₂ : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup M₂] [NormedSpace ℝ M₂] {c : ℝ} (hc : c ≠ 0) (f : M →L[ℝ] M₂) :
    ContinuousLinearMap.inverse (c • f) = c⁻¹ • ContinuousLinearMap.inverse f := by
  by_cases h : f.IsInvertible
  · obtain ⟨e, rfl⟩ := h
    rw [ContinuousLinearMap.inverse_equiv]
    apply ContinuousLinearMap.inverse_eq
    · ext x
      simp [hc]
    · ext x
      simp [hc]
  · have h' : ¬ (c • f).IsInvertible := by
      intro h2
      apply h
      refine ContinuousLinearMap.IsInvertible.of_inverse
        (g := c • ContinuousLinearMap.inverse (c • f)) ?_ ?_
      · ext x
        have := ContinuousLinearMap.IsInvertible.self_comp_inverse h2
        have := congrArg (fun T => T x) this
        simpa [hc] using this
      · ext x
        have := ContinuousLinearMap.IsInvertible.inverse_comp_self h2
        have := congrArg (fun T => T x) this
        simpa [hc] using this
    rw [ContinuousLinearMap.inverse_of_not_isInvertible h',
      ContinuousLinearMap.inverse_of_not_isInvertible h, smul_zero]

theorem ginvOf_smul {r : ℝ} (hr : r ≠ 0) (L : E →L[ℝ] V) :
    ginvOf (r • L) = (r ^ 2)⁻¹ • ginvOf L := by
  rw [ginvOf, gOf_smul, inverse_smul_aux (pow_ne_zero 2 hr)]
  rfl

theorem perpOf_smul_right (L : E →L[ℝ] V) (a : ℝ) (v : V) :
    perpOf L (a • v) = a • perpOf L v := by
  simp only [perpOf, map_smul, ContinuousLinearMap.smul_comp, smul_sub]

theorem perpOf_smul_left {r : ℝ} (hr : r ≠ 0) (L : E →L[ℝ] V) (v : V) :
    perpOf (r • L) v = perpOf L v := by
  have h : r * (r ^ 2)⁻¹ * r = 1 := by field_simp
  simp only [perpOf, ginvOf_smul hr, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_apply,
    map_smul, smul_smul, h, one_smul]

theorem meanCurv_smul {r : ℝ} (hr : r ≠ 0) (X : E → V) (y : E) :
    meanCurv (fun z => r • X z) y = r⁻¹ • meanCurv X y := by
  have h1 : fderiv ℝ (fun z => r • X z) = fun z => r • fderiv ℝ X z := by
    funext z; exact fderiv_smul_fun' r X z
  have h2 : fderiv ℝ (fderiv ℝ (fun z => r • X z)) y = r • fderiv ℝ (fderiv ℝ X) y := by
    rw [h1]; exact fderiv_smul_fun' r (fderiv ℝ X) y
  have h : (r ^ 2)⁻¹ * r = r⁻¹ := by field_simp
  simp only [meanCurv, HOf, trOf, h2, fderiv_smul_fun', ginvOf_smul hr, perpOf_smul_left hr,
    ContinuousLinearMap.smul_apply, map_smul, perpOf_smul_right, Finset.smul_sum, smul_smul, h]

theorem flowPot_smul {r : ℝ} (hr : r ≠ 0) (J : V →L[ℝ] V) (X : E → V) (y : E) :
    flowPot J (fun z => r • X z) y = (r ^ 2)⁻¹ * flowPot J X y := by
  have hJH : (fun z => J (meanCurv (fun z => r • X z) z)) = fun z => r⁻¹ • J (meanCurv X z) := by
    funext z
    rw [meanCurv_smul hr, map_smul]
  simp only [flowPot, trOf, hJH, fderiv_smul_fun', ginvOf_smul hr, ContinuousLinearMap.smul_apply,
    map_smul, real_inner_smul_left, real_inner_smul_right, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

theorem flowVel_smul {r : ℝ} (hr : r ≠ 0) (J : V →L[ℝ] V) (X : E → V) (y : E) :
    flowVel J (fun z => r • X z) y = (r ^ 3)⁻¹ • flowVel J X y := by
  have h1 : flowPot J (fun z => r • X z) = (r ^ 2)⁻¹ • flowPot J X := by
    funext z
    rw [flowPot_smul hr]
    rfl
  rw [flowVel, flowVel, h1, fderiv_const_smul_field, fderiv_smul_fun' r X y, ginvOf_smul hr]
  have hc : (r ^ 3)⁻¹ = r * ((r ^ 2)⁻¹ * (r ^ 2)⁻¹) := by field_simp
  rw [hc]
  simp only [Pi.smul_apply, ContinuousLinearMap.smul_apply, map_smul, smul_smul, mul_assoc]
  congr 1
  ring

theorem flowVel_smul_of_shrinker {r c : ℝ} (hr : r ≠ 0) {J : V →L[ℝ] V} {X : E → V} {y : E}
    (h : flowVel J X y = -c • perpOf (fderiv ℝ X y) (X y)) :
    flowVel J (fun z => r • X z) y =
      -(c / r ^ 4) • perpOf (fderiv ℝ (fun z => r • X z) y) (r • X y) := by
  rw [flowVel_smul hr, h, fderiv_smul_fun', perpOf_smul_left hr, perpOf_smul_right, smul_smul,
    smul_smul]
  congr 1
  field_simp

end CWFlow
