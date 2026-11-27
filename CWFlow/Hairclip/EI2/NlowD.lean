import CWFlow.Hairclip.EI2.Coef9

/-!
# WP-21c: `N_low′` along the state, the 12-monomial form (`ei:133`; `s1_identities.json`), and `D(d₀₀₀)`

`N_low′ = d₀₁₀g‴ + (Dd₀₁₀ + d₁₀₀)g″ + Dd₁₀₀g′ + 2d₂₀₀g′g″ + Dd₂₀₀g′² + d₁₁₀(g″² + g′g‴) + Dd₁₁₀g′g″ + 3d₃₀₀g′²g″
+ Dd₃₀₀g′³ + D(d₀₀₀)` with `Dd = d^a + d^b g′` (`hasDerivAt_atB`), and `D(d₀₀₀) = E_{1c}g′ + E_{0c}`, `E_{1c} = A₁`
(`EIS.A1C` at the state), `E_{0c} = H(U) − H(u₀) − c₀′w + ((5km + q/4)′ − c₀)w′`, `H = Dtot F` (`B0C`, `B1C` of
`c2_t3d.py:52–60`): `|E_{0c}| ≤ B₀|w| + B₁|w′|` by the mean value theorem along the box segments, as `EI.abs_d000_le`
does for `d₀₀₀` (`abs_E0c_le`). The second step needs `F ∈ C²` near the box (`contDiffAt_U9_Flow`), so that the
slices of `H` are differentiable.
-/

open Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EI2

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS

/-! ### Regularity of the coefficients -/

section reg
variable {v : Fin 9 → ℝ}

theorem pos_Q (h : 1 - v 0 * v 4 ≠ 0) : 0 < (1 - v 0 * v 4) ^ 2 + v 5 ^ 2 := by
  have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; positivity

theorem contDiffAt_U9_Flow (h : 1 - v 0 * v 4 ≠ 0) : ContDiffAt ℝ 2 (U9 FlowC) v := by
  have hp := pos_Q h
  have a2 := hp.ne'
  have s2 := (Real.sqrt_pos.2 hp).ne'
  have f2 : 4 * (1 - v 0 * v 4) ≠ 0 := mul_ne_zero (by norm_num) h
  unfold U9 FlowC Fgr Fcurv Fcore Fquar c000 c100 c010 c001 c110 c200 c300 Jinv Jg alG
  fun_prop (disch := assumption)

theorem diff_U9_d010 (h : 1 - v 0 * v 4 ≠ 0) : DifferentiableAt ℝ (U9 d010C) v := by
  have hp := pos_Q h
  have a2 := hp.ne'
  have s2 := (Real.sqrt_pos.2 hp).ne'
  have f2 : 4 * (1 - v 0 * v 4) ≠ 0 := mul_ne_zero (by norm_num) h
  have hc : ContDiffAt ℝ 1 (U9 d010C) v := by
    unfold U9 d010C d010 Cof c010 c110 Jinv Jg alG
    fun_prop (disch := assumption)
  exact hc.differentiableAt (by norm_num)

theorem diff_U9_d100 (h : 1 - v 0 * v 4 ≠ 0) : DifferentiableAt ℝ (U9 d100C) v := by
  have hp := pos_Q h
  have a2 := hp.ne'
  have s2 := (Real.sqrt_pos.2 hp).ne'
  have f2 : 4 * (1 - v 0 * v 4) ≠ 0 := mul_ne_zero (by norm_num) h
  have hc : ContDiffAt ℝ 1 (U9 d100C) v := by
    unfold U9 d100C d100 Cof c100 c200 c110 c300 Jinv Jg alG
    fun_prop (disch := assumption)
  exact hc.differentiableAt (by norm_num)

theorem diff_U9_d200 (h : 1 - v 0 * v 4 ≠ 0) : DifferentiableAt ℝ (U9 d200C) v := by
  have hp := pos_Q h
  have a2 := hp.ne'
  have s2 := (Real.sqrt_pos.2 hp).ne'
  have f2 : 4 * (1 - v 0 * v 4) ≠ 0 := mul_ne_zero (by norm_num) h
  have hc : ContDiffAt ℝ 1 (U9 d200C) v := by
    unfold U9 d200C d200 Cof c200 c300 Jinv Jg alG
    fun_prop (disch := assumption)
  exact hc.differentiableAt (by norm_num)

theorem diff_U9_d110 (h : 1 - v 0 * v 4 ≠ 0) : DifferentiableAt ℝ (U9 d110C) v := by
  have hp := pos_Q h
  have a2 := hp.ne'
  have s2 := (Real.sqrt_pos.2 hp).ne'
  have f2 : 4 * (1 - v 0 * v 4) ≠ 0 := mul_ne_zero (by norm_num) h
  have hc : ContDiffAt ℝ 1 (U9 d110C) v := by
    unfold U9 d110C d110 Cof c110 Jinv Jg alG
    fun_prop (disch := assumption)
  exact hc.differentiableAt (by norm_num)

theorem diff_U9_d300 (h : 1 - v 0 * v 4 ≠ 0) : DifferentiableAt ℝ (U9 d300C) v := by
  have hp := pos_Q h
  have a2 := hp.ne'
  have s2 := (Real.sqrt_pos.2 hp).ne'
  have f2 : 4 * (1 - v 0 * v 4) ≠ 0 := mul_ne_zero (by norm_num) h
  have hc : ContDiffAt ℝ 1 (U9 d300C) v := by
    unfold U9 d300C d300 Cof c300 Jinv Jg alG
    fun_prop (disch := assumption)
  exact hc.differentiableAt (by norm_num)

end reg

/-! ### The slices of `H = Dtot F` -/

theorem diffAt_v9_U0 (k m p q U1 a2 a3 a4 t : ℝ) :
    DifferentiableAt ℝ (fun s => v9 k m p q s U1 a2 a3 a4) t := by
  refine differentiableAt_pi.2 fun i => ?_
  fin_cases i <;> simp [v9] <;> fun_prop

theorem diffAt_v9_U1 (k m p q U0 a2 a3 a4 t : ℝ) :
    DifferentiableAt ℝ (fun s => v9 k m p q U0 s a2 a3 a4) t := by
  refine differentiableAt_pi.2 fun i => ?_
  fin_cases i <;> simp [v9] <;> fun_prop

theorem diffAt_r9_U1 (k m p q a2 a3 a4 a5 t : ℝ) (i : Fin 9) :
    DifferentiableAt ℝ (fun s => r9 k m p q s a2 a3 a4 a5 i) t := by
  fin_cases i <;> simp [r9] <;> fun_prop

/-- A `C²` coefficient: the partials are differentiable along a one-slot line. -/
theorem diffAt_pd_line {F : Coef9} {φ : ℝ → Fin 9 → ℝ} {t0 : ℝ} (hC : ContDiffAt ℝ 2 (U9 F) (φ t0))
    (hφ : DifferentiableAt ℝ φ t0) (i : Fin 9) : DifferentiableAt ℝ (fun t => pd F (φ t) i) t0 := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ (U9 F)) (φ t0) := hC.fderiv_right (by norm_num)
  have h2 : DifferentiableAt ℝ (fderiv ℝ (U9 F)) (φ t0) := h1.differentiableAt (by norm_num)
  unfold pd
  exact (h2.comp t0 hφ).clm_apply (differentiableAt_const _)

theorem eventually_diff {F : Coef9} {φ : ℝ → Fin 9 → ℝ} {t0 : ℝ} (hC : ContDiffAt ℝ 2 (U9 F) (φ t0))
    (hφ : ContinuousAt φ t0) : ∀ᶠ t in 𝓝 t0, DifferentiableAt ℝ (U9 F) (φ t) := by
  have h := (hC.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  exact hφ.eventually h

theorem diffAt_H_U0 {k m p q U0 U1 a2 a3 a4 a5 : ℝ}
    (hC : ContDiffAt ℝ 2 (U9 FlowC) (v9 k m p q U0 U1 a2 a3 a4)) :
    DifferentiableAt ℝ (fun t => Dtot FlowC k m p q t U1 a2 a3 a4 a5) U0 := by
  have hφ := diffAt_v9_U0 k m p q U1 a2 a3 a4 U0
  have hev := eventually_diff (φ := fun s => v9 k m p q s U1 a2 a3 a4) hC hφ.continuousAt
  have hS : DifferentiableAt ℝ (fun t => ∑ i, pd FlowC (v9 k m p q t U1 a2 a3 a4) i
      * r9 k m p q U1 a2 a3 a4 a5 i) U0 := by
    refine DifferentiableAt.fun_sum fun i _ => ?_
    exact (diffAt_pd_line (φ := fun s => v9 k m p q s U1 a2 a3 a4) hC hφ i).mul (differentiableAt_const _)
  refine hS.congr_of_eventuallyEq ?_
  filter_upwards [hev] with t ht
  exact Dtot_eq_pd FlowC ht

theorem diffAt_H_U1 {k m p q U0 U1 a2 a3 a4 a5 : ℝ}
    (hC : ContDiffAt ℝ 2 (U9 FlowC) (v9 k m p q U0 U1 a2 a3 a4)) :
    DifferentiableAt ℝ (fun t => Dtot FlowC k m p q U0 t a2 a3 a4 a5) U1 := by
  have hφ := diffAt_v9_U1 k m p q U0 a2 a3 a4 U1
  have hev := eventually_diff (φ := fun s => v9 k m p q U0 s a2 a3 a4) hC hφ.continuousAt
  have hS : DifferentiableAt ℝ (fun t => ∑ i, pd FlowC (v9 k m p q U0 t a2 a3 a4) i
      * r9 k m p q t a2 a3 a4 a5 i) U1 := by
    refine DifferentiableAt.fun_sum fun i _ => ?_
    exact (diffAt_pd_line (φ := fun s => v9 k m p q U0 s a2 a3 a4) hC hφ i).mul (diffAt_r9_U1 _ _ _ _ _ _ _ _ _ i)
  refine hS.congr_of_eventuallyEq ?_
  filter_upwards [hev] with t ht
  exact Dtot_eq_pd FlowC ht

/-! ### `|E_{0c}| ≤ B₀|w| + B₁|w′|` -/

/-- `E_{0c}` at a jet (`c2_t3d.py:52–60`: `H(U) − H(u₀) − c₀′w + (l₁′ − c₀)w′`). -/
def E0c (k m p q u0 a1 a2 a3 a4 a5 w0 w1 : ℝ) : ℝ :=
  Dtot FlowC k m p q (u0 + w0) (a1 + w1) a2 a3 a4 a5 - Dtot FlowC k m p q u0 a1 a2 a3 a4 a5
    - c0p k m p q * w0 + (l1p k m p - c0 k m p) * w1

theorem abs_E0c_le {k m p q u0 a1 a2 a3 a4 a5 w0 w1 B0b B1b : ℝ}
    (hk : ∀ s : ℝ, |s| ≤ |w0| → 1 - k * (u0 + s) ≠ 0)
    (hB0 : ∀ s : ℝ, |s| ≤ |w0| → |B0C k m p q (u0 + s) (a1 + w1) a2 a3 a4 a5| ≤ B0b)
    (hB1 : ∀ s : ℝ, |s| ≤ |w1| → |B1C k m p q u0 (a1 + s) a2 a3 a4 a5| ≤ B1b) :
    |E0c k m p q u0 a1 a2 a3 a4 a5 w0 w1| ≤ B0b * |w0| + B1b * |w1| := by
  have hC : ∀ U0 U1, 1 - k * U0 ≠ 0 → ContDiffAt ℝ 2 (U9 FlowC) (v9 k m p q U0 U1 a2 a3 a4) := by
    intro U0 U1 h
    exact contDiffAt_U9_Flow (by simpa [v9] using h)
  -- step in `U₀`
  set f1 : ℝ → ℝ := fun t => Dtot FlowC k m p q t (a1 + w1) a2 a3 a4 a5 - c0p k m p q * t with hf1
  have hk' : ∀ t ∈ uIcc u0 (u0 + w0), 1 - k * t ≠ 0 := by
    intro t ht
    have hs : |t - u0| ≤ |w0| := by
      have := abs_sub_left_of_mem_uIcc ht; rwa [add_sub_cancel_left] at this
    have := hk (t - u0) hs; rwa [add_sub_cancel] at this
  have d1 : ∀ t ∈ uIcc u0 (u0 + w0),
      HasDerivAt f1 (deriv (fun t => Dtot FlowC k m p q t (a1 + w1) a2 a3 a4 a5) t - c0p k m p q) t := by
    intro t ht
    have h := (diffAt_H_U0 (a5 := a5) (hC t (a1 + w1) (hk' t ht))).hasDerivAt
    have h2 := (hasDerivAt_id' t).const_mul (c0p k m p q)
    have h3 := h.sub h2; rw [mul_one] at h3; exact h3
  have b1 : ‖f1 (u0 + w0) - f1 u0‖ ≤ B0b * ‖(u0 + w0) - u0‖ := by
    refine Convex.norm_image_sub_le_of_norm_deriv_le (fun t ht => (d1 t ht).differentiableAt) ?_
      (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
    intro t ht
    rw [(d1 t ht).deriv, Real.norm_eq_abs]
    have hs : |t - u0| ≤ |w0| := by
      have := abs_sub_left_of_mem_uIcc ht; rwa [add_sub_cancel_left] at this
    have := hB0 (t - u0) hs
    rwa [add_sub_cancel] at this
  -- step in `U₁`
  set f2 : ℝ → ℝ := fun t => Dtot FlowC k m p q u0 t a2 a3 a4 a5 + (l1p k m p - c0 k m p) * t with hf2
  have hk0 : 1 - k * u0 ≠ 0 := by have := hk 0 (by simp); rwa [add_zero] at this
  have d2 : ∀ t, HasDerivAt f2 (deriv (fun t => Dtot FlowC k m p q u0 t a2 a3 a4 a5) t
      + (l1p k m p - c0 k m p)) t := by
    intro t
    have h := (diffAt_H_U1 (a5 := a5) (hC u0 t hk0)).hasDerivAt
    have h2 := (hasDerivAt_id' t).const_mul (l1p k m p - c0 k m p)
    have h3 := h.add h2; rw [mul_one] at h3; exact h3
  have b2 : ‖f2 (a1 + w1) - f2 a1‖ ≤ B1b * ‖(a1 + w1) - a1‖ := by
    refine Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ => (d2 t).differentiableAt) ?_
      (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
    intro t ht
    rw [(d2 t).deriv, Real.norm_eq_abs]
    have hs : |t - a1| ≤ |w1| := by
      have := abs_sub_left_of_mem_uIcc ht; rwa [add_sub_cancel_left] at this
    have := hB1 (t - a1) hs
    rw [add_sub_cancel] at this
    unfold B1C at this
    convert this using 2; ring
  have e : E0c k m p q u0 a1 a2 a3 a4 a5 w0 w1 = (f1 (u0 + w0) - f1 u0) + (f2 (a1 + w1) - f2 a1) := by
    simp only [hf1, hf2, E0c]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at b1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at b2
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add b1 b2)

/-! ### `N_low′` -/

section state

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {α : ℝ} {w : ℝ → ℝ}

/-- The 12-monomial form of `N_low′` at `x` (`ei:133`), with `w_j = w^{(j)}(x)`. -/
def NlowD (S : Shrinker) (D : SlowData) (α : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  (atBa S D d010C α x (w x) (deriv w x) + atBb S D d010C α x (w x) (deriv w x) * iteratedDeriv 2 w x)
      * iteratedDeriv 3 w x + atB S D d010C α x (w x) (deriv w x) * iteratedDeriv 4 w x
    + ((atBa S D d100C α x (w x) (deriv w x) + atBb S D d100C α x (w x) (deriv w x) * iteratedDeriv 2 w x)
      * iteratedDeriv 2 w x + atB S D d100C α x (w x) (deriv w x) * iteratedDeriv 3 w x)
    + ((atBa S D d200C α x (w x) (deriv w x) + atBb S D d200C α x (w x) (deriv w x) * iteratedDeriv 2 w x)
      * iteratedDeriv 2 w x ^ 2 + atB S D d200C α x (w x) (deriv w x) * (2 * iteratedDeriv 2 w x * iteratedDeriv 3 w x))
    + ((atBa S D d110C α x (w x) (deriv w x) + atBb S D d110C α x (w x) (deriv w x) * iteratedDeriv 2 w x)
      * (iteratedDeriv 2 w x * iteratedDeriv 3 w x) + atB S D d110C α x (w x) (deriv w x)
        * (iteratedDeriv 3 w x * iteratedDeriv 3 w x + iteratedDeriv 2 w x * iteratedDeriv 4 w x))
    + ((atBa S D d300C α x (w x) (deriv w x) + atBb S D d300C α x (w x) (deriv w x) * iteratedDeriv 2 w x)
      * iteratedDeriv 2 w x ^ 3 + atB S D d300C α x (w x) (deriv w x) * (3 * iteratedDeriv 2 w x ^ 2 * iteratedDeriv 3 w x))
    + (atB S D A1C α x (w x) (deriv w x) * iteratedDeriv 2 w x
      + E0c (S.k x) (S.m x) (S.p x) (S.q x) (u0d D α x 0) (u0d D α x 1) (u0d D α x 2) (u0d D α x 3)
        (u0d D α x 4) (u0d D α x 5) (w x) (deriv w x))

theorem NlowAt_eq_atB (x : ℝ) :
    NlowAt S D α w x
      = atB S D d010C α x (w x) (deriv w x) * iteratedDeriv 3 w x
        + atB S D d100C α x (w x) (deriv w x) * iteratedDeriv 2 w x
        + atB S D d200C α x (w x) (deriv w x) * iteratedDeriv 2 w x ^ 2
        + atB S D d110C α x (w x) (deriv w x) * iteratedDeriv 2 w x * iteratedDeriv 3 w x
        + atB S D d300C α x (w x) (deriv w x) * iteratedDeriv 2 w x ^ 3
        + (U9 FlowC (fun i => gU S D α w i x) - U9 FlowC (fun i => g0 S D α i x)
            - c0 (S.k x) (S.m x) (S.p x) * w x + l1 (S.k x) (S.m x) (S.q x) * deriv w x) := by
  rw [EI.NlowAt_eq_u0d, gU_pt, g0_pt]
  rfl

theorem hasDerivAt_l1x (S : Shrinker) (x : ℝ) :
    HasDerivAt (fun y => l1 (S.k y) (S.m y) (S.q y)) (l1p (S.k x) (S.m x) (S.p x)) x := by
  have hk := GraphOp.Fr.hasDerivAt_k S x
  have hm := GraphOp.Fr.hasDerivAt_m S x
  have hq := GraphOp.Fr.hasDerivAt_q S x
  have h := ((hk.const_mul 5).mul hm).add (hq.div_const 4)
  unfold l1 l1p
  exact h.congr_deriv (by ring)

/-- **`N_low′` in 12-monomial form** at every `x ∈ (10.25, 60) \ B` (where `1 − ku ≠ 0`, `1 − ku₀ ≠ 0`). -/
theorem hasDerivAt_NlowD (hr : EIReg D B w) {x : ℝ} (hx : x ∈ Ioo xIR0 xOR1) (hB : x ∉ B)
    (hal : 1 - S.k x * (u0d D α x 0 + w x) ≠ 0) (hal0 : 1 - S.k x * u0d D α x 0 ≠ 0) :
    HasDerivAt (NlowAt S D α w) (NlowD S D α w x) x := by
  have hxI := Ioo_subset_Icc_self hx
  have hO := EIJoin.mem_O61 hxI
  have hv : 1 - (fun i => gU S D α w i x) 0 * (fun i => gU S D α w i x) 4 ≠ 0 := by
    rw [gU_pt]; simpa [v9] using hal
  have hv0 : 1 - (fun i => g0 S D α i x) 0 * (fun i => g0 S D α i x) 4 ≠ 0 := by
    rw [g0_pt]; simpa [v9] using hal0
  have h010 := hasDerivAt_atB hr d010C hx hB (diff_U9_d010 hv)
  have h100 := hasDerivAt_atB hr d100C hx hB (diff_U9_d100 hv)
  have h200 := hasDerivAt_atB hr d200C hx hB (diff_U9_d200 hv)
  have h110 := hasDerivAt_atB hr d110C hx hB (diff_U9_d110 hv)
  have h300 := hasDerivAt_atB hr d300C hx hB (diff_U9_d300 hv)
  have hFU := hasDerivAt_comp9 FlowC ((contDiffAt_U9_Flow hv).differentiableAt (by norm_num))
    (γ' := ![S.m x, S.p x / 4, -(S.k x * S.q x), 1 + S.k x * S.p x, u0d D α x 1 + deriv w x,
      u0d D α x 2 + iteratedDeriv 2 w x, u0d D α x 3, u0d D α x 4, u0d D α x 5]) (by
      intro i; fin_cases i
      · exact GraphOp.Fr.hasDerivAt_k S x
      · exact GraphOp.Fr.hasDerivAt_m S x
      · exact GraphOp.Fr.hasDerivAt_p S x
      · exact GraphOp.Fr.hasDerivAt_q S x
      · exact (hasDerivAt_u0d hr hxI hB 0 (by norm_num)).add (EI.hasDerivAt_w hr hO)
      · exact (hasDerivAt_u0d hr hxI hB 1 (by norm_num)).add (EI.hasDerivAt_w1 hr hO)
      · exact hasDerivAt_u0d hr hxI hB 2 (by norm_num)
      · exact hasDerivAt_u0d hr hxI hB 3 (by norm_num)
      · exact hasDerivAt_u0d hr hxI hB 4 (by norm_num))
  have hF0 := hasDerivAt_at0 hr FlowC hx hB ((contDiffAt_U9_Flow hv0).differentiableAt (by norm_num))
  have hw0 := EI.hasDerivAt_w hr hO
  have hw1 := EI.hasDerivAt_w1 hr hO
  have hw2 := EI.hasDerivAt_wj hr hO (j := 2) (by norm_num)
  have hw3 := EI.hasDerivAt_wj hr hO (j := 3) (by norm_num)
  have hc0 := EI.hasDerivAt_c0x S x
  have hl1 := hasDerivAt_l1x S x
  have hall := ((((((h010.mul hw3).add (h100.mul hw2)).add (h200.mul (hw2.pow 2))).add
    ((h110.mul hw2).mul hw3)).add (h300.mul (hw2.pow 3))).add
    (((hFU.sub hF0).sub (hc0.mul hw0)).add (hl1.mul hw1)))
  have e : NlowAt S D α w = fun y =>
      atB S D d010C α y (w y) (deriv w y) * iteratedDeriv 3 w y
        + atB S D d100C α y (w y) (deriv w y) * iteratedDeriv 2 w y
        + atB S D d200C α y (w y) (deriv w y) * iteratedDeriv 2 w y ^ 2
        + atB S D d110C α y (w y) (deriv w y) * iteratedDeriv 2 w y * iteratedDeriv 3 w y
        + atB S D d300C α y (w y) (deriv w y) * iteratedDeriv 2 w y ^ 3
        + (U9 FlowC (fun i => gU S D α w i y) - U9 FlowC (fun i => g0 S D α i y)
            - c0 (S.k y) (S.m y) (S.p y) * w y + l1 (S.k y) (S.m y) (S.q y) * deriv w y) :=
    funext fun y => NlowAt_eq_atB y
  rw [e]
  refine hall.congr_deriv ?_
  -- the value
  have hFUv : DifferentiableAt ℝ (U9 FlowC) (v9 (S.k x) (S.m x) (S.p x) (S.q x) (u0d D α x 0 + w x)
      (u0d D α x 1 + deriv w x) (u0d D α x 2) (u0d D α x 3) (u0d D α x 4)) := by
    rw [← gU_pt]; exact (contDiffAt_U9_Flow hv).differentiableAt (by norm_num)
  have eD := Dtot_eq_pd FlowC (a5 := u0d D α x 5) hFUv
  have eB := dU1_eq_pd FlowC hFUv
  have eA1 : atB S D A1C α x (w x) (deriv w x)
      = pd FlowC (v9 (S.k x) (S.m x) (S.p x) (S.q x) (u0d D α x 0 + w x) (u0d D α x 1 + deriv w x)
          (u0d D α x 2) (u0d D α x 3) (u0d D α x 4)) 5 + l1 (S.k x) (S.m x) (S.q x) := by
    rw [← eB]; rfl
  have eDa : atBa S D FlowC α x (w x) (deriv w x)
      = Dtot FlowC (S.k x) (S.m x) (S.p x) (S.q x) (u0d D α x 0 + w x) (u0d D α x 1 + deriv w x)
          (u0d D α x 2) (u0d D α x 3) (u0d D α x 4) (u0d D α x 5) := rfl
  unfold NlowD E0c
  rw [eA1, eD, gU_pt]
  simp only [sum9, r9, Matrix.cons_val, Pi.pow_apply, Pi.mul_apply, Nat.reduceAdd]
  ring

end state

/-- info: 'CWFlow.Hairclip.EI2.abs_E0c_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abs_E0c_le
/-- info: 'CWFlow.Hairclip.EI2.hasDerivAt_NlowD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasDerivAt_NlowD

end CWFlow.Hairclip.EI2
