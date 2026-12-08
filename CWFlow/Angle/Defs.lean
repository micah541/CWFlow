import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# The Lagrangian angle in `ℂⁿ`: definitions and algebra (Tier 4(b), part 1)

**Design note.** Conventions, with the sign checks done by hand (and reproduced in the Lean proofs).

* The ambient space is `Vn n = EuclideanSpace ℂ (Fin n)` with the real inner product
  `⟪u, w⟫_ℝ = Re ⟪u, w⟫_ℂ` (Mathlib's `InnerProductSpace ℝ` instance for complex inner product spaces),
  and `Jn n v = I • v`. Then `Σᵢ conj(uᵢ) wᵢ = ⟪u, w⟫_ℝ + I ⟪J u, w⟫_ℝ` (`sum_conj_mul_eq`).
* For a map `X : ℝⁿ → ℂⁿ` the complex matrix `Dₓ = (∂ₐ Xᵢ)ᵢₐ` has `detD X x = det Dₓ`; for a Lagrangian
  immersion `Dᴴ D = g` (real, positive definite), so `|det D|² = det g`.
* **Angle.** `θ` is an angle of `X` on `Ω` if `det D = exp(i θ) · √det g` on `Ω` (`IsAngle`), i.e.
  `dz₁∧…∧dzₙ |_{dX(Tℝⁿ)} = e^{iθ} dV_g`.
* **Jacobi.** `∂ det D = det D · tr(D⁻¹ ∂D)` and `D⁻¹ = g⁻¹ Dᴴ`, hence
  `∂θ = Im tr(D⁻¹ ∂D) = Σ g^{ab} ⟪J ∂_b X, ∂(∂_a X)⟫`.
* **(b1)** With `C_{abc} = ⟪∂ₐ∂_b X, J ∂_c X⟫` (totally symmetric) this is `∂_c θ = Σ g^{ab} C_{abc} = −μ_c`,
  where `μ_c = ⟪J H, ∂_c X⟫` is the mean curvature form of `ImmPot`. So `⟪J H, ∂_c X⟫ = −∂_c θ`, i.e.
  `J H = −∇θ`, i.e. `H = J ∇θ` (`J² = −1`). This is the standard `H = J∇θ`.
* **(b2)** If `∂ₜ X = V = J ∇f` (`∇f = g^{ab} ∂_b f ∂_a X` read through `dX`), then
  `∂ₜ θ = Im tr(D⁻¹ ∂ₜ D) = Σ g^{ab} ⟪J ∂_b X, ∂_a V⟫ = Δ_g f` (the real part of the same trace is the
  volume variation and plays no role). For the flow `f = potX = div(JH) = div(−∇θ) = −Δ_g θ`, so
  `∂ₜ θ = −Δ_g² θ`.

This file: the complex structure, the determinant, `IsAngle`, and the Jacobi formula.
-/

open scoped ComplexConjugate InnerProductSpace RealInnerProductSpace ContDiff

namespace CWFlow.Angle

/-- The ambient space `ℂⁿ`. -/
abbrev Vn (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- The complex structure `J = i·` as a real linear map. -/
noncomputable def Jn (n : ℕ) : Vn n →L[ℝ] Vn n :=
  (Complex.I • (ContinuousLinearMap.id ℂ (Vn n))).restrictScalars ℝ

@[simp] theorem Jn_apply {n : ℕ} (v : Vn n) : Jn n v = Complex.I • v := rfl

theorem complex_inner_Vn {n : ℕ} (u w : Vn n) : ⟪u, w⟫_ℂ = ∑ i, conj (u i) * w i := by
  simp [PiLp.inner_apply, mul_comm]

theorem real_inner_Vn {n : ℕ} (u w : Vn n) : ⟪u, w⟫_ℝ = (⟪u, w⟫_ℂ).re :=
  by simp [PiLp.inner_apply, complex_inner_Vn, Complex.re_sum, Complex.inner, mul_comm]

/-- `Σᵢ conj(uᵢ) wᵢ = ⟪u, w⟫_ℝ + I ⟪J u, w⟫_ℝ`. -/
theorem sum_conj_mul_eq {n : ℕ} (u w : Vn n) :
    ∑ i, conj (u i) * w i =
      ((⟪u, w⟫_ℝ : ℝ) : ℂ) + Complex.I * ((⟪Jn n u, w⟫_ℝ : ℝ) : ℂ) := by
  rw [← complex_inner_Vn, real_inner_Vn, real_inner_Vn, Jn_apply, inner_smul_left]
  have : (⟪u, w⟫_ℂ) = ((⟪u, w⟫_ℂ).re : ℂ) + Complex.I * (⟪u, w⟫_ℂ).im := by
    apply Complex.ext <;> simp
  conv_lhs => rw [this]
  congr 2
  simp [Complex.conj_I]

/-! ### Derivative of a determinant -/

open Matrix Polynomial in
theorem hasDerivAt_det_one_add {n : ℕ} (N : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun r : ℝ => (1 + (r : ℂ) • N).det) N.trace 0 := by
  set P : Polynomial ℂ :=
    (Matrix.det (1 + (Polynomial.X : Polynomial ℂ) • N.map Polynomial.C)).divX.divX with hP
  have h1 : HasDerivAt (fun z : ℂ => 1 + N.trace * z + P.eval z * z ^ 2) N.trace
      (((0 : ℝ) : ℂ)) := by
    have a := ((hasDerivAt_id (0 : ℂ)).const_mul N.trace).const_add 1
    have b := (Polynomial.hasDerivAt P 0).mul (hasDerivAt_pow 2 (0 : ℂ))
    exact (a.add b).congr_deriv (by simp)
  refine (h1.comp_ofReal).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
  exact Matrix.det_one_add_smul (r : ℂ) N

theorem contDiff_det_complex {n : ℕ} :
    ContDiff ℝ ∞ (fun M : Fin n → Fin n → ℂ => (Matrix.of M).det) := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
  exact contDiff_prod fun i _ =>
    (contDiff_apply ℝ ℂ i).comp (contDiff_apply ℝ (Fin n → ℂ) (σ i))

/-- Jacobi's formula along a real path of complex matrices. -/
theorem hasDerivAt_det_path {n : ℕ} {A A' : ℝ → Matrix (Fin n) (Fin n) ℂ} {s : ℝ}
    (hA : ∀ i j, HasDerivAt (fun r => A r i j) (A' s i j) s) (hu : IsUnit (A s).det) :
    HasDerivAt (fun r => (A r).det) ((A s).det * ((A s)⁻¹ * A' s).trace) s := by
  set g : (Fin n → Fin n → ℂ) → ℂ := fun M => (Matrix.of M).det with hgdef
  have hg : ContDiff ℝ ∞ g := contDiff_det_complex
  set M0 : Fin n → Fin n → ℂ := fun i j => A s i j with hM0
  set B : Fin n → Fin n → ℂ := fun i j => A' s i j with hB
  have hMt : HasDerivAt (fun r => (fun i j => A r i j : Fin n → Fin n → ℂ)) B s :=
    hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => hA i j
  have hg' : HasFDerivAt g (fderiv ℝ g M0) M0 :=
    ((hg.differentiable (by simp)) M0).hasFDerivAt
  have h1 : HasDerivAt (fun r => g (fun i j => A r i j)) (fderiv ℝ g M0 B) s :=
    hg'.comp_hasDerivAt s hMt
  have hline : HasDerivAt (fun r : ℝ => M0 + r • B) B 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const B).const_add M0
  have hdir : HasDerivAt (fun r : ℝ => g (M0 + r • B)) (fderiv ℝ g M0 B) 0 := by
    have hg0 : HasFDerivAt g (fderiv ℝ g M0) (M0 + (0 : ℝ) • B) := by simpa using hg'
    exact hg0.comp_hasDerivAt 0 hline
  have hfac : ∀ r : ℝ, g (M0 + r • B) =
      (A s).det * (1 + (r : ℂ) • ((A s)⁻¹ * A' s)).det := by
    intro r
    have : Matrix.of (M0 + r • B) = A s * (1 + (r : ℂ) • ((A s)⁻¹ * A' s)) := by
      rw [mul_add, mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu]
      ext i j
      simp [M0, B, Complex.real_smul]
    simp only [hgdef]
    rw [this, Matrix.det_mul]
  have hdir2 : HasDerivAt (fun r : ℝ => g (M0 + r • B))
      ((A s).det * ((A s)⁻¹ * A' s).trace) 0 := by
    have := (hasDerivAt_det_one_add ((A s)⁻¹ * A' s)).const_mul (A s).det
    exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall hfac)
  have hval : fderiv ℝ g M0 B = (A s).det * ((A s)⁻¹ * A' s).trace := hdir.unique hdir2
  rw [hval] at h1
  exact h1

/-- The angle equation: if `det A = exp(iθ) v` near `s` with `v > 0`, then `θ' = Im tr(A⁻¹ A')`. -/
theorem angle_deriv_core {n : ℕ} {A A' : ℝ → Matrix (Fin n) (Fin n) ℂ} {θ v : ℝ → ℝ}
    {θ' v' s : ℝ}
    (hA : ∀ i j, HasDerivAt (fun r => A r i j) (A' s i j) s) (hu : IsUnit (A s).det)
    (hdet : (fun r => (A r).det) =ᶠ[nhds s]
      fun r => Complex.exp ((θ r : ℂ) * Complex.I) * (v r : ℂ))
    (hθ : HasDerivAt θ θ' s) (hv : HasDerivAt v v' s) (hv0 : v s ≠ 0) :
    θ' = (((A s)⁻¹ * A' s).trace).im := by
  have h1 := hasDerivAt_det_path hA hu
  have h2 : HasDerivAt (fun r => Complex.exp ((θ r : ℂ) * Complex.I) * (v r : ℂ))
      (Complex.exp ((θ s : ℂ) * Complex.I) * ((θ' : ℂ) * Complex.I) * (v s : ℂ) +
        Complex.exp ((θ s : ℂ) * Complex.I) * (v' : ℂ)) s :=
    (((hθ.ofReal_comp).mul_const Complex.I).cexp).mul hv.ofReal_comp
  have h3 := h1.unique (h2.congr_of_eventuallyEq hdet)
  have hs : (A s).det = Complex.exp ((θ s : ℂ) * Complex.I) * (v s : ℂ) := hdet.self_of_nhds
  have hE : Complex.exp ((θ s : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hV : (v s : ℂ) ≠ 0 := by exact_mod_cast hv0
  have h4 : ((A s)⁻¹ * A' s).trace = (θ' : ℂ) * Complex.I + (v' : ℂ) / (v s : ℂ) := by
    have : (Complex.exp ((θ s : ℂ) * Complex.I) * (v s : ℂ)) * ((A s)⁻¹ * A' s).trace =
        (Complex.exp ((θ s : ℂ) * Complex.I) * (v s : ℂ)) *
          ((θ' : ℂ) * Complex.I + (v' : ℂ) / (v s : ℂ)) := by
      rw [← hs, h3, hs]
      field_simp
    exact mul_left_cancel₀ (mul_ne_zero hE hV) this
  rw [h4]
  simp [Complex.div_ofReal_im]

/-- info: 'CWFlow.Angle.angle_deriv_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms angle_deriv_core

end CWFlow.Angle
