import CWFlow.Hairclip.EIS.KUDerive
import CWFlow.Hairclip.GraphOpFrenet
import CWFlow.Hairclip.GraphOpAssemble
import CWFlow.Hairclip.K6.HairWeight

/-!
# WP-21b, part 1: pointwise calculus for the modulation terms `T₈–T₁₂` (and `T₇`)

`writeup/lean_plan/PLAN_CORE_v2.md` WP-21b; text `ei_lemma_v4c_v44.tex:63–71` (`ei` below), the `v`-equation and the
objects `Q_u = q/(1 − ku)`, `C_u = cos θ/(1 − ku)`, `δQ`, `δC`, `E_A`, `E_B`.

* the frame: `(cos θ)′ = −k sin θ`, `(sin θ)′ = k cos θ`, `ψ₂ = −sin θ`, `|cos θ|, |sin θ| ≤ 1`;
* the cutoff `ζ ∈ C³` (`zj j = ζ^{(j)}`), `ζ′ = 0` on `[16.25, 57]`;
* closed forms of the zone-table derivatives `DdQ`, `DdC`, `DEA`, `DEB` of `EIS/Defs.lean` (`c2_t3d.py:62–66`),
  valid where `1 − kU₀ ≠ 0` and `1 − ku₀ ≠ 0` (the first use of `1 − ku` in the `E_I` proof: the non-vanishing is
  supplied by `EIS.kuBox_of`, `EIS.kuZero_of`);
* the derivatives of `x ↦ A₁(u)(x)`, `x ↦ B₁(u)(x)` (`GraphOp.A1`, `B1`) for a twice differentiable `u`.

All denominators carry an explicit `≠ 0` hypothesis (`R_WP15_16` F2).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EIMod

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS

/-! ### The frame -/

theorem hasDerivAt_cosTh (S : Shrinker) (x : ℝ) : HasDerivAt (cosTh S) (-(S.k x * sinTh S x)) x := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (Fr.hasDerivAt_T S x)
  have e : (⇑Complex.reCLM ∘ S.T) = cosTh S := rfl
  rw [e] at h
  refine h.congr_deriv ?_
  simp [Shrinker.nu, sinTh, Complex.mul_re, Complex.mul_im]

theorem hasDerivAt_sinTh (S : Shrinker) (x : ℝ) : HasDerivAt (sinTh S) (S.k x * cosTh S x) x := by
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (Fr.hasDerivAt_T S x)
  have e : (⇑Complex.imCLM ∘ S.T) = sinTh S := rfl
  rw [e] at h
  refine h.congr_deriv ?_
  simp [Shrinker.nu, cosTh, Complex.mul_re, Complex.mul_im]

theorem psi2_eq (S : Shrinker) : psi2 S = fun x => -sinTh S x := by
  funext x; exact inner_one_nu S x

theorem hasDerivAt_psi2 (S : Shrinker) (x : ℝ) : HasDerivAt (psi2 S) (-(S.k x * cosTh S x)) x := by
  rw [psi2_eq]; exact (hasDerivAt_sinTh S x).neg

theorem cos_sq_add_sin_sq (S : Shrinker) (x : ℝ) : cosTh S x ^ 2 + sinTh S x ^ 2 = 1 := by
  have h := S.norm_T x
  have h2 : ‖S.T x‖ ^ 2 = 1 := by rw [h]; norm_num
  rw [Complex.sq_norm, Complex.normSq_apply] at h2
  simp only [cosTh, sinTh]; nlinarith [h2]

theorem abs_cosTh_le (S : Shrinker) (x : ℝ) : |cosTh S x| ≤ 1 := by
  have := cos_sq_add_sin_sq S x
  rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (sinTh S x)]

theorem abs_sinTh_le (S : Shrinker) (x : ℝ) : |sinTh S x| ≤ 1 := by
  have := cos_sq_add_sin_sq S x
  rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (cosTh S x)]

theorem continuous_cosTh (S : Shrinker) : Continuous (cosTh S) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_cosTh S x).continuousAt

theorem continuous_sinTh (S : Shrinker) : Continuous (sinTh S) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_sinTh S x).continuousAt

theorem continuous_k (S : Shrinker) : Continuous S.k := (Fr.contDiff_k S).continuous

theorem continuous_m (S : Shrinker) : Continuous S.m :=
  continuous_iff_continuousAt.2 fun x => (Fr.hasDerivAt_m S x).continuousAt

theorem continuous_p (S : Shrinker) : Continuous S.p :=
  continuous_iff_continuousAt.2 fun x => (Fr.hasDerivAt_p S x).continuousAt

theorem continuous_q (S : Shrinker) : Continuous S.q :=
  continuous_iff_continuousAt.2 fun x => (Fr.hasDerivAt_q S x).continuousAt

/-! ### The cutoff `ζ ∈ C³` -/

theorem contDiff_zeta : ContDiff ℝ 3 zeta := by
  unfold zeta
  exact (contDiff_smooth7.comp ((contDiff_id.sub contDiff_const).div_const 6)).mul
    (contDiff_smooth7.comp ((contDiff_const.sub contDiff_id).div_const 3))

theorem hasDerivAt_zeta (x : ℝ) : HasDerivAt zeta (zj 1 x) x := by
  have hd : Differentiable ℝ zeta := contDiff_zeta.differentiable (by norm_num)
  simpa [zj, iteratedDeriv_one] using (hd x).hasDerivAt

theorem continuous_zj1 : Continuous (zj 1) := by
  have : zj 1 = iteratedDeriv 1 zeta := rfl
  rw [this]; exact contDiff_zeta.continuous_iteratedDeriv 1 (by norm_num)

/-- `ζ′ = 0` on `[16.25, 57]`, where `ζ = 1`. -/
theorem zj1_Z1 {x : ℝ} (hx : x ∈ Icc (16.25 : ℝ) 57) : zj 1 x = 0 := by
  have hu : UniqueDiffWithinAt ℝ (Icc (16.25 : ℝ) 57) x := uniqueDiffOn_Icc (by norm_num) x hx
  have h1 : HasDerivWithinAt zeta (zj 1 x) (Icc (16.25 : ℝ) 57) x := (hasDerivAt_zeta x).hasDerivWithinAt
  have h2 : HasDerivWithinAt zeta 0 (Icc (16.25 : ℝ) 57) x := by
    have h0 : HasDerivWithinAt (fun _ : ℝ => (1 : ℝ)) 0 (Icc (16.25 : ℝ) 57) x := hasDerivWithinAt_const _ _ _
    exact h0.congr (fun y hy => zeta_Z1 hy) (zeta_Z1 hx)
  exact hu.eq_deriv _ h1 h2

theorem abs_zeta_le (x : ℝ) : |zeta x| ≤ 1 := by
  rw [abs_of_nonneg (zeta_nonneg x)]; exact zeta_le_one x

/-! ### Jets of the state on `O = (−1, 61)` -/

/-- The open set of `EIReg`. -/
def Ow : Set ℝ := Ioo (-1 : ℝ) 61

theorem isOpen_Ow : IsOpen Ow := isOpen_Ioo

theorem Icc_sub_Ow : Icc xIR0 xOR1 ⊆ Ow := fun x hx =>
  ⟨by norm_num [xIR0] at hx ⊢; linarith [hx.1], by norm_num [xOR1] at hx ⊢; linarith [hx.2]⟩

section jets

variable {D : SlowData} {B : Finset ℝ} {w : ℝ → ℝ}

theorem w_hasDerivAt (hr : EIReg D B w) {x : ℝ} (hx : x ∈ Ow) : HasDerivAt w (deriv w x) x :=
  hasDerivAt_u0 isOpen_Ow hr.w4 hx

theorem w1_hasDerivAt (hr : EIReg D B w) {x : ℝ} (hx : x ∈ Ow) :
    HasDerivAt (deriv w) (iteratedDeriv 2 w x) x :=
  hasDerivAt_u1 isOpen_Ow hr.w4 hx

theorem w2_hasDerivAt (hr : EIReg D B w) {x : ℝ} (hx : x ∈ Ow) :
    HasDerivAt (iteratedDeriv 2 w) (iteratedDeriv 3 w x) x :=
  hasDerivAt_iteratedDeriv isOpen_Ow hr.w4 hx (j := 2) (by norm_num)

theorem w_contOn (hr : EIReg D B w) : ContinuousOn w Ow := fun x hx =>
  (w_hasDerivAt hr hx).continuousAt.continuousWithinAt

theorem w1_contOn (hr : EIReg D B w) : ContinuousOn (deriv w) Ow := fun x hx =>
  (w1_hasDerivAt hr hx).continuousAt.continuousWithinAt

theorem w2_contOn (hr : EIReg D B w) : ContinuousOn (iteratedDeriv 2 w) Ow := fun x hx =>
  (w2_hasDerivAt hr hx).continuousAt.continuousWithinAt

/-- `v′ = ζ′g + ζg′` (`v = ζw′`). -/
theorem v_hasDerivAt (hr : EIReg D B w) {x : ℝ} (hx : x ∈ Ow) :
    HasDerivAt (vOf w) (zj 1 x * deriv w x + zeta x * iteratedDeriv 2 w x) x :=
  (hasDerivAt_zeta x).mul (w1_hasDerivAt hr hx)

theorem deriv_v (hr : EIReg D B w) {x : ℝ} (hx : x ∈ Ow) :
    deriv (vOf w) x = zj 1 x * deriv w x + zeta x * iteratedDeriv 2 w x :=
  (v_hasDerivAt hr hx).deriv

theorem v_contOn (hr : EIReg D B w) : ContinuousOn (vOf w) Ow := fun x hx =>
  (v_hasDerivAt hr hx).continuousAt.continuousWithinAt

theorem v1_contOn (hr : EIReg D B w) : ContinuousOn (deriv (vOf w)) Ow := by
  have h : ContinuousOn (fun x => zj 1 x * deriv w x + zeta x * iteratedDeriv 2 w x) Ow :=
    (continuous_zj1.continuousOn.mul (w1_contOn hr)).add
      (contDiff_zeta.continuous.continuousOn.mul (w2_contOn hr))
  exact h.congr fun x hx => deriv_v hr hx

end jets

/-! ### The slow part `u₀` -/

theorem u0_hasDerivAt (D : SlowData) (α x : ℝ) : HasDerivAt (u0 D α) (deriv (u0 D α) x) x :=
  hasDerivAt_u0 isOpen_univ (u0_contDiff D α).contDiffOn (mem_univ x)

theorem u01_hasDerivAt (D : SlowData) (α x : ℝ) :
    HasDerivAt (deriv (u0 D α)) (iteratedDeriv 2 (u0 D α) x) x :=
  hasDerivAt_u1 isOpen_univ (u0_contDiff D α).contDiffOn (mem_univ x)

theorem continuous_u0j (D : SlowData) (α : ℝ) (j : ℕ) (hj : j ≤ 4) : Continuous (iteratedDeriv j (u0 D α)) :=
  (u0_contDiff D α).continuous_iteratedDeriv j (by exact_mod_cast hj)

theorem continuous_u01 (D : SlowData) (α : ℝ) : Continuous (deriv (u0 D α)) := by
  have := continuous_u0j D α 1 (by norm_num); rwa [iteratedDeriv_one] at this

/-! ### `A₁(u)′`, `B₁(u)′` along `x` -/

/-- `(A₁(u))′ = −u′ + (u″q + u′(1 + kp))/al + u′q(mu + ku′)/al²`, `al = 1 − ku`. -/
def A1d (k m p q U U1 U2 : ℝ) : ℝ :=
  -U1 + (U2 * q + U1 * (1 + k * p)) / (1 - k * U) + U1 * q * (m * U + k * U1) / (1 - k * U) ^ 2

/-- `(B₁(u))′ = (u″c − u′ks)/al + u′c(mu + ku′)/al²`. -/
def B1d (k m c s U U1 U2 : ℝ) : ℝ :=
  (U2 * c - U1 * (k * s)) / (1 - k * U) + U1 * c * (m * U + k * U1) / (1 - k * U) ^ 2

theorem hasDerivAt_A1comp (S : Shrinker) {U : ℝ → ℝ} {x U2 : ℝ} (hU : HasDerivAt U (deriv U x) x)
    (hU1 : HasDerivAt (deriv U) U2 x) (hal : 1 - S.k x * U x ≠ 0) :
    HasDerivAt (fun y => A1 (S.k y) (S.q y) (U y) (deriv U y))
      (A1d (S.k x) (S.m x) (S.p x) (S.q x) (U x) (deriv U x) U2) x := by
  have hal' : HasDerivAt (fun y => 1 - S.k y * U y) (-(S.m x * U x + S.k x * deriv U x)) x := by
    have := ((Fr.hasDerivAt_k S x).mul hU).const_sub 1
    exact this.congr_deriv (by ring)
  have h := hU.neg.add ((hU1.mul (Fr.hasDerivAt_q S x)).div hal' hal)
  unfold A1 alG
  refine h.congr_deriv ?_
  unfold A1d
  simp only [Pi.mul_apply]
  field_simp
  ring

theorem hasDerivAt_B1comp (S : Shrinker) {U : ℝ → ℝ} {x U2 : ℝ} (hU : HasDerivAt U (deriv U x) x)
    (hU1 : HasDerivAt (deriv U) U2 x) (hal : 1 - S.k x * U x ≠ 0) :
    HasDerivAt (fun y => B1 (S.k y) (cosTh S y) (U y) (deriv U y))
      (B1d (S.k x) (S.m x) (cosTh S x) (sinTh S x) (U x) (deriv U x) U2) x := by
  have hal' : HasDerivAt (fun y => 1 - S.k y * U y) (-(S.m x * U x + S.k x * deriv U x)) x := by
    have := ((Fr.hasDerivAt_k S x).mul hU).const_sub 1
    exact this.congr_deriv (by ring)
  have h := (hU1.mul (hasDerivAt_cosTh S x)).div hal' hal
  unfold B1 alG
  refine h.congr_deriv ?_
  unfold B1d
  simp only [Pi.mul_apply]
  field_simp
  ring

end CWFlow.Hairclip.EIMod
