import CWFlow.Hairclip.GraphOpKssStages

/-!
# WP-16: Frenet equations of `S₁` and the derivative facts used for the normal graph

For the profile `S` (unit speed, `k = curv`, `ν = iT`): `T′ = kν`, `ν′ = −kT`, `k′ = m`, `m′ = p/4` (the profile
equation), `p′ = −kq`, `q′ = 1 + kp` (`step3_proof_v32.tex:44–46`; `graph_eq.py`, `rules`). For `u` `C⁴` on an open
set: the jets `u, u′, u″, u‴` have derivatives `u′, …, u⁗`; `al_g′ = −mu − ku′`; `(J⁻¹)′ = −J⁻³(al_g al_g′ + u′u″)`.
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip

namespace GraphOp

open CWFlow.Curve

namespace Fr

variable (S : Shrinker)

theorem hasDerivAt_Γ (x : ℝ) : HasDerivAt S.Γ (S.T x) x := (S.differentiable_Γ x).hasDerivAt

theorem differentiable_T : Differentiable ℝ S.T := S.contDiff_T.differentiable (by simp)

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

theorem contDiff_k : ContDiff ℝ ∞ S.k := by
  have h : S.k = fun x => ⟪deriv S.T x, S.nu x⟫ := funext (k_eq S)
  rw [h]
  have h1 : ContDiff ℝ ∞ (deriv S.T) := (contDiff_infty_iff_deriv.mp S.contDiff_T).2
  have h2 : ContDiff ℝ ∞ S.nu := contDiff_const.mul S.contDiff_T
  exact h1.inner ℝ h2

theorem hasDerivAt_k (x : ℝ) : HasDerivAt S.k (S.m x) x :=
  ((contDiff_k S).differentiable (by simp) x).hasDerivAt

theorem hasDerivAt_m (x : ℝ) : HasDerivAt S.m (S.p x / 4) x := by
  have hm : ContDiff ℝ ∞ S.m := (contDiff_infty_iff_deriv.mp (contDiff_k S)).2
  have h := (hm.differentiable (by simp) x).hasDerivAt
  have e : deriv S.m x = S.p x / 4 := by
    show deriv (deriv (curv S.Γ)) x = _
    rw [S.profile x]
    simp only [Shrinker.p, Shrinker.nu, Shrinker.T]
    ring
  rwa [e] at h

theorem inner_T_nu (x : ℝ) : ⟪S.T x, S.nu x⟫ = 0 := by
  simp only [Shrinker.nu, Complex.inner, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.conj_re, Complex.conj_im]
  ring

theorem hasDerivAt_p (x : ℝ) : HasDerivAt S.p (-(S.k x * S.q x)) x := by
  have h := HasDerivAt.inner ℝ (hasDerivAt_Γ S x) (hasDerivAt_nu S x)
  refine h.congr_deriv ?_
  have e1 : ⟪S.Γ x, -(S.k x : ℂ) * S.T x⟫ = -(S.k x) * S.q x := by
    rw [show -(S.k x : ℂ) * S.T x = (-(S.k x)) • S.T x by simp [Complex.real_smul], real_inner_smul_right]; rfl
  rw [e1, inner_T_nu]; ring

theorem hasDerivAt_q (x : ℝ) : HasDerivAt S.q (1 + S.k x * S.p x) x := by
  have h := HasDerivAt.inner ℝ (hasDerivAt_Γ S x) (hasDerivAt_T S x)
  refine h.congr_deriv ?_
  have e1 : ⟪S.Γ x, (S.k x : ℂ) * S.nu x⟫ = S.k x * S.p x := by
    rw [show (S.k x : ℂ) * S.nu x = (S.k x) • S.nu x by simp [Complex.real_smul], real_inner_smul_right]; rfl
  rw [e1, real_inner_self_eq_norm_sq, S.norm_T]; ring

end Fr

/-! ### Jets of a `C⁴` function on an open set -/

theorem hasDerivAt_iteratedDeriv {u : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O) (hu : ContDiffOn ℝ 4 u O) {y : ℝ}
    (hy : y ∈ O) {j : ℕ} (hj : j < 4) : HasDerivAt (iteratedDeriv j u) (iteratedDeriv (j + 1) u y) y := by
  have hd : DifferentiableOn ℝ (iteratedDerivWithin j u O) O :=
    hu.differentiableOn_iteratedDerivWithin (by exact_mod_cast hj) hO.uniqueDiffOn
  have heq : iteratedDerivWithin j u O =ᶠ[𝓝 y] iteratedDeriv j u :=
    Filter.eventuallyEq_of_mem (hO.mem_nhds hy) (iteratedDerivWithin_of_isOpen hO)
  have hda : DifferentiableAt ℝ (iteratedDeriv j u) y :=
    ((hd y hy).differentiableAt (hO.mem_nhds hy)).congr_of_eventuallyEq heq.symm
  rw [iteratedDeriv_succ]
  exact hda.hasDerivAt

theorem hasDerivAt_u0 {u : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O) (hu : ContDiffOn ℝ 4 u O) {y : ℝ} (hy : y ∈ O) :
    HasDerivAt u (deriv u y) y := by
  have := hasDerivAt_iteratedDeriv hO hu hy (j := 0) (by norm_num)
  simpa [iteratedDeriv_one] using this

theorem hasDerivAt_u1 {u : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O) (hu : ContDiffOn ℝ 4 u O) {y : ℝ} (hy : y ∈ O) :
    HasDerivAt (deriv u) (iteratedDeriv 2 u y) y := by
  have := hasDerivAt_iteratedDeriv hO hu hy (j := 1) (by norm_num)
  simpa [iteratedDeriv_one] using this

theorem hasDerivAt_gA (S : Shrinker) {u : ℝ → ℝ} {y : ℝ} (hu : HasDerivAt u (deriv u y) y) :
    HasDerivAt (gA S u) (-(S.m y * u y) - S.k y * deriv u y) y := by
  have h := ((Fr.hasDerivAt_k S y).mul hu).const_sub 1
  refine h.congr_deriv ?_
  ring

theorem gA_sq_add_pos (S : Shrinker) (u : ℝ → ℝ) {y : ℝ} (h : gA S u y ≠ 0) :
    0 < gA S u y ^ 2 + deriv u y ^ 2 := by
  have := pow_pos (abs_pos.2 h) 2
  rw [sq_abs] at this
  positivity

theorem gJi_eq (S : Shrinker) (u : ℝ → ℝ) (y : ℝ) :
    gJi S u y = (Real.sqrt (gA S u y ^ 2 + deriv u y ^ 2))⁻¹ := rfl

theorem hasDerivAt_gJi (S : Shrinker) {u : ℝ → ℝ} {y : ℝ} (hu : HasDerivAt u (deriv u y) y)
    (hu1 : HasDerivAt (deriv u) (iteratedDeriv 2 u y) y) (h : gA S u y ≠ 0) :
    HasDerivAt (gJi S u) (-(gJi S u y ^ 3) *
      (gA S u y * (-(S.m y * u y) - S.k y * deriv u y) + deriv u y * iteratedDeriv 2 u y)) y := by
  have hpos := gA_sq_add_pos S u h
  have hf := ((hasDerivAt_gA S hu).pow 2).add (hu1.pow 2)
  have hs := hf.sqrt hpos.ne'
  have hsq : Real.sqrt (gA S u y ^ 2 + deriv u y ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hi := hs.inv hsq
  have hfun : gJi S u = fun y => (Real.sqrt (gA S u y ^ 2 + deriv u y ^ 2))⁻¹ := funext (gJi_eq S u)
  rw [hfun]
  refine hi.congr_deriv ?_
  simp only [Pi.add_apply, Pi.pow_apply]
  beta_reduce
  rw [show (2 : ℕ) - 1 = 1 from rfl]
  push_cast
  have hsq2 : Real.sqrt (gA S u y ^ 2 + deriv u y ^ 2) ^ 2 = gA S u y ^ 2 + deriv u y ^ 2 :=
    Real.sq_sqrt hpos.le
  have h3 : ((Real.sqrt (gA S u y ^ 2 + deriv u y ^ 2))⁻¹) ^ 3 =
      (Real.sqrt (gA S u y ^ 2 + deriv u y ^ 2))⁻¹ * (Real.sqrt (gA S u y ^ 2 + deriv u y ^ 2) ^ 2)⁻¹ := by
    ring
  rw [h3, hsq2]
  field_simp
  try ring

end GraphOp

end CWFlow.Hairclip
