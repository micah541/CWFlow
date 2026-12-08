import CWFlow.Extension.VolEvol
import CWFlow.Extension.ImmPot
import CWFlow.Angle.Defs

/-!
# The Lagrangian angle in `ℂⁿ`, part (b1): `dθ = −μ`, i.e. `H = J∇θ`

See the design note in `CWFlow.Angle.Defs`. For a Lagrangian immersion `X : Ω → ℂⁿ` the complex matrix
`D = Dmat X x = (∂ₐ Xᵢ)` satisfies `Dᴴ D = g`, so `D⁻¹ = g⁻¹ Dᴴ` and
`Im tr(D⁻¹ W) = Σ g^{ab} ⟪J ∂_b X, W_a⟫` (`im_trace`). If `det D = e^{iθ} √det g` on `Ω`, Jacobi's
formula (`angle_deriv_core`) along the coordinate lines gives `∂_c θ = Σ g^{ab} C_{c a b} = −μ_c`
(`angle_fderiv_eq`), where `μ_c = ⟪J H, ∂_c X⟫` is `muX`.
-/

open scoped ContDiff Matrix Topology RealInnerProductSpace InnerProductSpace ComplexConjugate

open CWFlow CWFlow.Extension

namespace CWFlow.Angle

variable {n : ℕ} {X : EuclideanSpace ℝ (Fin n) → Vn n} {x : EuclideanSpace ℝ (Fin n)}
  {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- The complex Jacobian matrix `(∂ₐ Xᵢ)ᵢₐ` of `X : ℝⁿ → ℂⁿ`. -/
noncomputable def Dmat (X : EuclideanSpace ℝ (Fin n) → Vn n) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i a => dX X x a i

/-- `det_ℂ (∂₁X, …, ∂ₙX)`. -/
noncomputable def detD (X : EuclideanSpace ℝ (Fin n) → Vn n) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (Dmat X x).det

/-- `θ` is a Lagrangian angle of `X` on `Ω`: `det_ℂ(∂X) = e^{iθ} √det g` there, i.e.
`dz₁∧…∧dzₙ |_{dX(Tℝⁿ)} = e^{iθ} dV_g`. -/
def IsAngle (X : EuclideanSpace ℝ (Fin n) → Vn n) (θ : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ Ω, detD X x = Complex.exp ((θ x : ℂ) * Complex.I) * (volX X x : ℂ)

/-- The real matrix as a complex matrix. -/
noncomputable abbrev cm (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Complex.ofRealHom.mapMatrix A

theorem Jn_isom (u v : Vn n) : ⟪Jn n u, Jn n v⟫ = ⟪u, v⟫ := by
  rw [real_inner_Vn, real_inner_Vn]
  simp [inner_smul_left, inner_smul_right, Complex.conj_I, ← mul_assoc]

theorem Jn_JJ (v : Vn n) : Jn n (Jn n v) = -v := by
  simp [smul_smul]

theorem Dmat_conjTranspose_mul
    (hlag : ∀ u w, ⟪Jn n (fderiv ℝ X x u), fderiv ℝ X x w⟫ = 0) :
    (Dmat X x)ᴴ * Dmat X x = cm (gX X x) := by
  ext a b
  have h := sum_conj_mul_eq (dX X x a) (dX X x b)
  have hl : ⟪Jn n (dX X x a), dX X x b⟫ = 0 := hlag (eb a) (eb b)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Dmat, Matrix.of_apply, Complex.star_def]
  rw [h, hl]
  simp [gX]

theorem cm_inv_mul_conj (hinj : Function.Injective (fderiv ℝ X x))
    (hlag : ∀ u w, ⟪Jn n (fderiv ℝ X x u), fderiv ℝ X x w⟫ = 0) :
    (cm (gX X x)⁻¹ * (Dmat X x)ᴴ) * Dmat X x = 1 := by
  rw [Matrix.mul_assoc, Dmat_conjTranspose_mul hlag, ← map_mul, gX_inv_mul hinj, map_one]

theorem Dmat_inv (hinj : Function.Injective (fderiv ℝ X x))
    (hlag : ∀ u w, ⟪Jn n (fderiv ℝ X x u), fderiv ℝ X x w⟫ = 0) :
    (Dmat X x)⁻¹ = cm (gX X x)⁻¹ * (Dmat X x)ᴴ :=
  Matrix.inv_eq_left_inv (cm_inv_mul_conj hinj hlag)

theorem Dmat_isUnit (hinj : Function.Injective (fderiv ℝ X x))
    (hlag : ∀ u w, ⟪Jn n (fderiv ℝ X x u), fderiv ℝ X x w⟫ = 0) :
    IsUnit (Dmat X x).det :=
  Matrix.isUnit_det_of_left_inverse (cm_inv_mul_conj hinj hlag)

/-- `Im tr(D⁻¹ W) = Σ g^{ab} ⟪J ∂_b X, W_a⟫`, where `W_{ia} = (w a)_i`. -/
theorem im_trace (hinj : Function.Injective (fderiv ℝ X x))
    (hlag : ∀ u w, ⟪Jn n (fderiv ℝ X x u), fderiv ℝ X x w⟫ = 0) (w : Fin n → Vn n) :
    (((Dmat X x)⁻¹ * Matrix.of fun i a => w a i).trace).im =
      ∑ a, ∑ b, (gX X x)⁻¹ a b * ⟪Jn n (dX X x b), w a⟫ := by
  rw [Dmat_inv hinj hlag]
  have h1 : ((cm (gX X x)⁻¹ * (Dmat X x)ᴴ) * Matrix.of fun i a => w a i).trace =
      ∑ a, ∑ b, (((gX X x)⁻¹ a b : ℝ) : ℂ) * ∑ i, conj (dX X x b i) * w a i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Dmat, Matrix.of_apply, Complex.star_def, RingHom.mapMatrix_apply, Matrix.map_apply,
      Complex.ofRealHom_eq_coe]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h1, Complex.im_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_conj_mul_eq]
  simp

theorem hasDerivAt_Dmat_line (hX : ContDiffAt ℝ ∞ X x) (c : Fin n) (i a : Fin n) :
    HasDerivAt (fun r : ℝ => Dmat X (x + r • eb c) i a) (ddX X x c a i) 0 := by
  have hl : HasDerivAt (fun r : ℝ => x + r • eb c) (eb c) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eb c)).const_add x
  have hf : HasFDerivAt (fun y => dX X y a)
      ((ContinuousLinearMap.apply ℝ (Vn n) (eb a)).comp (fderiv ℝ (fderiv ℝ X) x))
      (x + (0 : ℝ) • eb c) := by
    simpa using ip_hasFDerivAt_dX hX a
  have hp := (((EuclideanSpace.proj i : Vn n →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt.comp _ hf)
    |>.comp_hasDerivAt 0 hl
  exact hp

/-- Total symmetry of `C`: `C_{cab} = C_{abc}`. -/
theorem cX_cyc (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ ∞ X Ω)
    (hlag : ∀ x ∈ Ω, ∀ u w, ⟪Jn n (fderiv ℝ X x u), fderiv ℝ X x w⟫ = 0) (hx : x ∈ Ω)
    (a b c : Fin n) :
    cX (Jn n) X x ![c, a, b] = cX (Jn n) X x ![a, b, c] := by
  have hXa := ip_contDiffAt hΩ hX hx
  have h1 : cX (Jn n) X x ![c, a, b] = cX (Jn n) X x ![a, c, b] := by
    show ⟪ddX X x c a, Jn n (dX X x b)⟫ = ⟪ddX X x a c, Jn n (dX X x b)⟫
    rw [vv_ddX_symm hXa c a]
  rw [h1, cX_swap23 (fun u v => Jn_isom u v) (fun v => Jn_JJ v) hΩ hX hlag hx a c b]

/-- **(b1)** The differential of the angle is minus the mean curvature form: `∂_c θ = −⟪J H, ∂_c X⟫`,
i.e. `J H = −∇θ`, i.e. `H = J ∇θ`. -/
theorem angle_fderiv_eq {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsOpen Ω)
    (hX : ContDiffOn ℝ ∞ X Ω) (hinj : ∀ x ∈ Ω, Function.Injective (fderiv ℝ X x))
    (hlag : ∀ x ∈ Ω, ∀ u w, ⟪Jn n (fderiv ℝ X x u), fderiv ℝ X x w⟫ = 0)
    (hθ : IsAngle X θ Ω) (hx : x ∈ Ω) (hθd : DifferentiableAt ℝ θ x) (c : Fin n) :
    fderiv ℝ θ x (eb c) = -muX (Jn n) X x c := by
  have hXa := ip_contDiffAt hΩ hX hx
  have hl : HasDerivAt (fun r : ℝ => x + r • eb c) (eb c) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eb c)).const_add x
  have hl0 : (fun r : ℝ => x + r • eb c) 0 = x := by simp
  have hθl : HasDerivAt (fun r : ℝ => θ (x + r • eb c)) (fderiv ℝ θ x (eb c)) 0 := by
    have : HasFDerivAt θ (fderiv ℝ θ x) ((fun r : ℝ => x + r • eb c) 0) := by
      rw [hl0]; exact hθd.hasFDerivAt
    exact this.comp_hasDerivAt 0 hl
  have hvolD : DifferentiableAt ℝ (volX X) x :=
    ((contDiffOn_volX hΩ hX hinj).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hvl : HasDerivAt (fun r : ℝ => volX X (x + r • eb c)) (fderiv ℝ (volX X) x (eb c)) 0 := by
    have : HasFDerivAt (volX X) (fderiv ℝ (volX X) x) ((fun r : ℝ => x + r • eb c) 0) := by
      rw [hl0]; exact hvolD.hasFDerivAt
    exact this.comp_hasDerivAt 0 hl
  have hev : ∀ᶠ r in nhds (0 : ℝ), x + r • eb c ∈ Ω := by
    have hc : ContinuousAt (fun r : ℝ => x + r • eb c) 0 := hl.continuousAt
    exact hc.eventually_mem (by simpa using hΩ.mem_nhds hx)
  have hdet : (fun r : ℝ => (Dmat X (x + r • eb c)).det) =ᶠ[nhds 0]
      fun r => Complex.exp ((θ (x + r • eb c) : ℂ) * Complex.I) * (volX X (x + r • eb c) : ℂ) := by
    filter_upwards [hev] with r hr using hθ _ hr
  have hu : IsUnit (Dmat X (x + (0 : ℝ) • eb c)).det := by
    simpa using Dmat_isUnit (hinj x hx) (hlag x hx)
  have hv0 : volX X (x + (0 : ℝ) • eb c) ≠ 0 := by
    simpa using (volX_pos (hinj x hx)).ne'
  have key := angle_deriv_core (A := fun r : ℝ => Dmat X (x + r • eb c))
    (A' := fun _ => Matrix.of fun i a => (ddX X x c a) i) (s := 0)
    (fun i a => hasDerivAt_Dmat_line hXa c i a) hu hdet hθl hvl hv0
  simp only [zero_smul, add_zero] at key
  rw [key, im_trace (hinj x hx) (hlag x hx) (fun a => ddX X x c a)]
  rw [muX_eq (fun u v => Jn_isom u v) (fun v => Jn_JJ v) hΩ hX hinj hlag hx c, neg_neg]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  rw [← cX_cyc hΩ hX hlag hx a b c]
  exact real_inner_comm _ _

/-- `⟪H, J ∂_c X⟫ = ∂_c θ`: the normal vector `H` pairs with `J ∂_c X` as `J∇θ` does. -/
theorem inner_meanCurv_J_dX {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsOpen Ω)
    (hX : ContDiffOn ℝ ∞ X Ω) (hinj : ∀ x ∈ Ω, Function.Injective (fderiv ℝ X x))
    (hlag : ∀ x ∈ Ω, ∀ u w, ⟪Jn n (fderiv ℝ X x u), fderiv ℝ X x w⟫ = 0)
    (hθ : IsAngle X θ Ω) (hx : x ∈ Ω) (hθd : DifferentiableAt ℝ θ x) (c : Fin n) :
    ⟪meanCurv X x, Jn n (dX X x c)⟫ = fderiv ℝ θ x (eb c) := by
  rw [angle_fderiv_eq hΩ hX hinj hlag hθ hx hθd c, muX, ip_inner_J_left (fun u v => Jn_isom u v)
    (fun v => Jn_JJ v), neg_neg]

/-- info: 'CWFlow.Angle.angle_fderiv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms angle_fderiv_eq

end CWFlow.Angle
