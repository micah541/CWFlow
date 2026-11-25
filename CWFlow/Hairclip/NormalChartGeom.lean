import CWFlow.Hairclip.NormalChartStatement

/-!
# WP-15: geometry of the normal-graph map `Ψ` over `S₁`

For the profile `S` (unit speed, `ν = iT`, `k = curv`): the Frenet equations `T′ = kν`, `ν′ = −kT` (own copies; the
same facts are in WP-16's `GraphOpFrenet.lean`, not imported to keep the files independent); `Ψ` is `C^∞` with
`∂ₓΨ(x, n) = (1 − k(x)n) T(x)`, `∂ₙΨ(x, n) = ν(x)`; the graph `y ↦ Ψ(y, u(y))` has derivative `al_g T + u′ν`, norm
`J = √(al_g² + u′²)` and unit normal `N_g` with `⟨ν, N_g⟩ = al_g/J`, `⟨g′, N_g⟩ = 0`.
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip

namespace NormalChart

open CWFlow.Curve GraphOp

namespace Geom

variable (S : Shrinker)

theorem hasDerivAt_Γ (x : ℝ) : HasDerivAt S.Γ (S.T x) x := (S.differentiable_Γ x).hasDerivAt

theorem differentiable_T : Differentiable ℝ S.T := S.contDiff_T.differentiable (by simp)

theorem contDiff_nu : ContDiff ℝ ∞ S.nu := contDiff_const.mul S.contDiff_T

theorem inner_T_derivT (x : ℝ) : ⟪S.T x, deriv S.T x⟫ = 0 := by
  have h1 := HasDerivAt.inner ℝ ((differentiable_T S x).hasDerivAt) ((differentiable_T S x).hasDerivAt)
  have hc : (fun t => ⟪S.T t, S.T t⟫) = fun _ => (1 : ℝ) := by
    funext t; rw [real_inner_self_eq_norm_sq, S.norm_T]; norm_num
  rw [hc] at h1
  have h0 := h1.unique (hasDerivAt_const x (1 : ℝ))
  have hc' := real_inner_comm (deriv S.T x) (S.T x)
  linarith

/-- Decomposition in the orthonormal frame `(T, iT)`. -/
theorem frame_decomp {T z : ℂ} (hT : ‖T‖ = 1) :
    z = ((⟪z, T⟫ : ℝ) : ℂ) * T + ((⟪z, Complex.I * T⟫ : ℝ) : ℂ) * (Complex.I * T) := by
  have h : T.re * T.re + T.im * T.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hT, one_pow]
  apply Complex.ext <;>
  simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  · linear_combination (-(z.re)) * h
  · linear_combination (-(z.im)) * h

theorem k_eq (x : ℝ) : S.k x = ⟪deriv S.T x, S.nu x⟫ := by
  simp only [Shrinker.k, curv, Shrinker.nu]
  rw [S.unit x]
  simp [Shrinker.T]
  rfl

theorem deriv_T (x : ℝ) : deriv S.T x = (S.k x : ℂ) * S.nu x := by
  rw [frame_decomp (z := deriv S.T x) (S.norm_T x), real_inner_comm, inner_T_derivT, k_eq]
  simp [Shrinker.nu]

theorem hasDerivAt_T (x : ℝ) : HasDerivAt S.T ((S.k x : ℂ) * S.nu x) x := by
  rw [← deriv_T]; exact (differentiable_T S x).hasDerivAt

theorem hasDerivAt_nu (x : ℝ) : HasDerivAt S.nu (-(S.k x : ℂ) * S.T x) x := by
  have := (hasDerivAt_T S x).const_mul Complex.I
  refine this.congr_deriv ?_
  simp only [Shrinker.nu]; ring_nf; rw [Complex.I_sq]; ring

/-! ### The map `Ψ` -/

/-- `Ψ` as a function of the pair `(x, n)`. -/
def PsiP (p : ℝ × ℝ) : ℂ := S.Psi p.1 p.2

theorem contDiff_PsiP : ContDiff ℝ ∞ (PsiP S) := by
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => S.Γ p.1) := S.smooth.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ((p.2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => S.nu p.1) := (contDiff_nu S).comp contDiff_fst
  exact h1.add (h2.mul h3)

theorem hasDerivAt_Psi_x (x n : ℝ) :
    HasDerivAt (fun y => S.Psi y n) ((alG (S.k x) n : ℂ) * S.T x) x := by
  have h := (hasDerivAt_Γ S x).add ((hasDerivAt_nu S x).const_mul (n : ℂ))
  refine h.congr_deriv ?_
  simp only [alG]; push_cast; ring

theorem hasDerivAt_Psi_n (x n : ℝ) : HasDerivAt (fun m => S.Psi x m) (S.nu x) n := by
  have h : HasDerivAt (fun m : ℝ => ((m : ℝ) : ℂ)) 1 n := (hasDerivAt_id n).ofReal_comp
  have := (h.mul_const (S.nu x)).const_add (S.Γ x)
  simpa [Shrinker.Psi] using this

/-- The derivative of `Ψ` at `(x, n)`: `(a, b) ↦ a (1 − kn) T + b ν`. -/
def dPsi (x n : ℝ) : ℝ × ℝ →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((alG (S.k x) n : ℂ) * S.T x) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (S.nu x)

theorem hasFDerivAt_PsiP (x n : ℝ) : HasFDerivAt (PsiP S) (dPsi S x n) (x, n) := by
  have hd : DifferentiableAt ℝ (PsiP S) (x, n) := (contDiff_PsiP S).differentiable (by simp) _
  have e : fderiv ℝ (PsiP S) (x, n) = dPsi S x n := by
    apply ContinuousLinearMap.ext
    rintro ⟨a, b⟩
    have hab : ((a, b) : ℝ × ℝ) = a • ((1, 0) : ℝ × ℝ) + b • ((0, 1) : ℝ × ℝ) := by simp
    rw [hab, map_add, map_smul, map_smul, ← pt_eq_fderiv hd, ← pθ_eq_fderiv hd]
    have h1 : pt (PsiP S) (x, n) = (alG (S.k x) n : ℂ) * S.T x := (hasDerivAt_Psi_x S x n).deriv
    have h2 : pθ (PsiP S) (x, n) = S.nu x := (hasDerivAt_Psi_n S x n).deriv
    rw [h1, h2]
    simp [dPsi]
  rw [← e]; exact hd.hasFDerivAt

/-- The inverse of `dPsi`: `z ↦ (⟨z, T⟩/(1 − kn), ⟨z, ν⟩)`. -/
def dPsiInv (x n : ℝ) : ℂ →L[ℝ] ℝ × ℝ :=
  ((alG (S.k x) n)⁻¹ • (innerSL ℝ (S.T x))).prod (innerSL ℝ (S.nu x))

theorem inner_T_nu (x : ℝ) : ⟪S.T x, S.nu x⟫ = 0 := by
  simp only [Shrinker.nu, Complex.inner, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.conj_re, Complex.conj_im]
  ring

theorem inner_nu_T (x : ℝ) : ⟪S.nu x, S.T x⟫ = 0 := by rw [real_inner_comm]; exact inner_T_nu S x

theorem inner_T_T (x : ℝ) : ⟪S.T x, S.T x⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, S.norm_T]; norm_num

theorem inner_nu_nu (x : ℝ) : ⟪S.nu x, S.nu x⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, S.norm_nu]; norm_num

/-- `dPsi` is invertible where `1 − k(x) n ≠ 0` (`U1_regularity_v44.tex:123`). -/
def dPsiEquiv (x n : ℝ) (h : alG (S.k x) n ≠ 0) : (ℝ × ℝ) ≃L[ℝ] ℂ :=
  ContinuousLinearEquiv.equivOfInverse (dPsi S x n) (dPsiInv S x n)
    (by
      rintro ⟨a, b⟩
      simp only [dPsi, dPsiInv, add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply,
        smul_apply, innerSL_apply_apply]
      have e1 : ⟪S.T x, a • ((alG (S.k x) n : ℂ) * S.T x) + b • S.nu x⟫ = a * alG (S.k x) n := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          show ((alG (S.k x) n : ℂ) * S.T x) = (alG (S.k x) n) • S.T x by simp [Complex.real_smul],
          real_inner_smul_right, inner_T_T, inner_T_nu]; ring
      have e2 : ⟪S.nu x, a • ((alG (S.k x) n : ℂ) * S.T x) + b • S.nu x⟫ = b := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          show ((alG (S.k x) n : ℂ) * S.T x) = (alG (S.k x) n) • S.T x by simp [Complex.real_smul],
          real_inner_smul_right, inner_nu_T, inner_nu_nu]; ring
      rw [e1, e2, smul_eq_mul]
      ext
      · simp only; field_simp
      · simp)
    (by
      intro z
      simp only [dPsi, dPsiInv, add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply,
        smul_apply, innerSL_apply_apply, smul_eq_mul]
      conv_rhs => rw [frame_decomp (z := z) (S.norm_T x)]
      rw [real_inner_comm z (S.T x), real_inner_comm z (S.nu x), Complex.real_smul, Complex.real_smul]
      simp only [Shrinker.nu]
      have h' : (alG (S.k x) n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
      push_cast
      field_simp)

theorem dPsiEquiv_coe (x n : ℝ) (h : alG (S.k x) n ≠ 0) :
    ((dPsiEquiv S x n h : (ℝ × ℝ) ≃L[ℝ] ℂ) : ℝ × ℝ →L[ℝ] ℂ) = dPsi S x n := rfl

/-! ### The graph `y ↦ Ψ(y, u(y))` -/

theorem hasDerivAt_graph {u : ℝ → ℝ} {x u1 : ℝ} (hu : HasDerivAt u u1 x) :
    HasDerivAt (graphCurve S u) ((alG (S.k x) (u x) : ℂ) * S.T x + (u1 : ℂ) * S.nu x) x := by
  have h := (hasDerivAt_Γ S x).add (hu.ofReal_comp.mul (hasDerivAt_nu S x))
  refine h.congr_deriv ?_
  simp only [alG]; push_cast; ring

/-- `‖al T + u′ ν‖ = J = √(al² + u′²)`. -/
theorem norm_graphDeriv (x u0 u1 : ℝ) :
    ‖(alG (S.k x) u0 : ℂ) * S.T x + (u1 : ℂ) * S.nu x‖ = Jg (S.k x) u0 u1 := by
  have e : (alG (S.k x) u0 : ℂ) * S.T x + (u1 : ℂ) * S.nu x =
      ((alG (S.k x) u0 : ℂ) + (u1 : ℂ) * Complex.I) * S.T x := by
    simp only [Shrinker.nu]; ring
  rw [e, norm_mul, S.norm_T, mul_one, Jg, Complex.norm_def, Complex.normSq_apply]
  congr 1
  simp; ring

/-- With `G = al T + u′ ν`: `⟨ν, i G/‖G‖⟩ = al/‖G‖`. -/
theorem inner_nu_normal (x al u1 : ℝ) :
    ⟪S.nu x, Complex.I * (((al : ℂ) * S.T x + (u1 : ℂ) * S.nu x) /
      (‖(al : ℂ) * S.T x + (u1 : ℂ) * S.nu x‖ : ℂ))⟫ = al / ‖(al : ℂ) * S.T x + (u1 : ℂ) * S.nu x‖ := by
  set r := ‖(al : ℂ) * S.T x + (u1 : ℂ) * S.nu x‖
  have hT : (S.T x).re * (S.T x).re + (S.T x).im * (S.T x).im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, S.norm_T, one_pow]
  have e : Complex.I * (((al : ℂ) * S.T x + (u1 : ℂ) * S.nu x) / (r : ℂ)) =
      ((r⁻¹ : ℝ) : ℂ) * (Complex.I * ((al : ℂ) * S.T x + (u1 : ℂ) * S.nu x)) := by
    push_cast; ring
  rw [e]
  simp only [Shrinker.nu, Complex.inner, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  rw [div_eq_mul_inv]
  linear_combination (al * r⁻¹) * hT

/-- `⟨G, i G/‖G‖⟩ = 0`. -/
theorem inner_self_normal (G : ℂ) : ⟪G, Complex.I * (G / (‖G‖ : ℂ))⟫ = 0 := by
  have e : Complex.I * (G / (‖G‖ : ℂ)) = ((‖G‖⁻¹ : ℝ) : ℂ) * (Complex.I * G) := by push_cast; ring
  rw [e]
  simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

end Geom

end NormalChart

end CWFlow.Hairclip
