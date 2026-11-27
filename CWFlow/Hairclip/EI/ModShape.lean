import CWFlow.Hairclip.EI.ModCont
import CWFlow.Hairclip.K6.ShapeLink
import CWFlow.Hairclip.K5JoinCalc

/-!
# WP-21b, part 6: the shape norms `A`, `W₁` on the inner ramp

On IR `= [10.25, 16.25]` the cutoff `χ = χ₃₂` is `1` near every point (`σ_tip ≤ −2.249`), so `w̃ = w`, `w̃′ = w′`
there, and `∫_IR ρ w² ≤ A²`, `∫_IR ρ w′² ≤ W₁²` (`A² = ‖w̃‖²_ρ`, `W₁² = ‖w̃′‖²_ρ` on `[0, 32 − σ_tip]`,
`DefsEnergy.shapeRhoSq`). Used by `T₉` (`AB·T_{C0}q_u·W₁²`) and the IR part of `T₁₂` (`r_{Wρ}E_{A1}^{IR}A`).
The integrability on `[0, 32 − σ_tip]` comes from `w ∈ C⁴` on `(−1, 61)` and `σ_tip ≥ −2.25` (so `32 − σ_tip ≤ 34.25`).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EIMod

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS

theorem continuous_rho : Continuous rho := by
  have : Continuous phi := by
    unfold phi
    exact ((continuous_const.add (continuous_pow 2)).rpow_const fun _ => Or.inr (by norm_num)).div_const 4
  unfold rho; fun_prop

theorem contDiff_chi (S : Shrinker) : ContDiff ℝ 3 S.chi := by
  have e : S.chi = fun x => smooth7 ((32 - (x + S.sigmaTip)) / 3) := rfl
  rw [e]
  exact contDiff_smooth7.comp ((contDiff_const.sub (contDiff_id.add contDiff_const)).div_const 3)

section shape

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {w : ℝ → ℝ}

theorem wTilde_hasDerivAt (hr : EIReg D B w) {x : ℝ} (hx : x ∈ Ow) :
    HasDerivAt (wTilde S w) (deriv S.chi x * w x + S.chi x * deriv w x) x := by
  have hc : HasDerivAt S.chi (deriv S.chi x) x :=
    ((contDiff_chi S).differentiable (by norm_num) x).hasDerivAt
  exact hc.mul (w_hasDerivAt hr hx)

theorem Icc_chi_sub_Ow (hσ : -2.25 ≤ S.sigmaTip) : Icc 0 S.xChi1 ⊆ Ow := fun x hx =>
  ⟨by linarith [hx.1], by unfold Shrinker.xChi1 at hx; linarith [hx.2]⟩

theorem wTilde_contOn (hr : EIReg D B w) (hσ : -2.25 ≤ S.sigmaTip) :
    ContinuousOn (wTilde S w) (Icc 0 S.xChi1) := fun x hx =>
  (wTilde_hasDerivAt hr (Icc_chi_sub_Ow hσ hx)).continuousAt.continuousWithinAt

theorem wTilde1_contOn (hr : EIReg D B w) (hσ : -2.25 ≤ S.sigmaTip) :
    ContinuousOn (iteratedDeriv 1 (wTilde S w)) (Icc 0 S.xChi1) := by
  have hc : Continuous (deriv S.chi) := (contDiff_chi S).continuous_deriv (by norm_num)
  have h : ContinuousOn (fun x => deriv S.chi x * w x + S.chi x * deriv w x) (Icc 0 S.xChi1) :=
    ((hc.continuousOn.mul ((w_contOn hr).mono (Icc_chi_sub_Ow hσ)))).add
      ((contDiff_chi S).continuous.continuousOn.mul ((w1_contOn hr).mono (Icc_chi_sub_Ow hσ)))
  refine h.congr fun x hx => ?_
  rw [iteratedDeriv_one]; exact (wTilde_hasDerivAt hr (Icc_chi_sub_Ow hσ hx)).deriv

/-- `χ = 1` near every point of IR. -/
theorem wTilde_eventually (hσ : S.sigmaTip ≤ -2.249) {x : ℝ} (hx : x ∈ Icc xIR0 xIR1) :
    wTilde S w =ᶠ[nhds x] w := by
  have hlt : x < S.xChi0 := by
    unfold Shrinker.xChi0; norm_num [xIR1] at hx; linarith [hx.2]
  filter_upwards [Iio_mem_nhds hlt] with y hy
  simp [wTilde, S.chi_of_le (le_of_lt hy)]

theorem wTilde_IR (hσ : S.sigmaTip ≤ -2.249) {x : ℝ} (hx : x ∈ Icc xIR0 xIR1) :
    iteratedDeriv 0 (wTilde S w) x = w x := by
  rw [iteratedDeriv_zero]; exact (wTilde_eventually hσ hx).eq_of_nhds

theorem wTilde1_IR (hσ : S.sigmaTip ≤ -2.249) {x : ℝ} (hx : x ∈ Icc xIR0 xIR1) :
    iteratedDeriv 1 (wTilde S w) x = deriv w x := by
  rw [iteratedDeriv_one]; exact (wTilde_eventually hσ hx).deriv_eq

/-- `∫_IR ρ w² ≤ A²`. -/
theorem rhoIR_w_le (hr : EIReg D B w) (hσ0 : -2.25 ≤ S.sigmaTip) (hσ1 : S.sigmaTip ≤ -2.249) :
    ∫ x in xIR0..xIR1, rho x * w x ^ 2 ≤ shapeRhoSq S w 0 := by
  have hc := wTilde_contOn (S := S) hr hσ0
  have hc' : ContinuousOn (iteratedDeriv 0 (wTilde S w)) (Icc 0 S.xChi1) := by rwa [iteratedDeriv_zero]
  exact rho_IR_le_half_line S (by linarith) (fun x hx => wTilde_IR hσ1 hx)
    (ContinuousOn.intervalIntegrable_of_Icc (by unfold Shrinker.xChi1; linarith)
      (by have := continuous_rho; fun_prop))

/-- `∫_IR ρ w′² ≤ W₁²`. -/
theorem rhoIR_g_le (hr : EIReg D B w) (hσ0 : -2.25 ≤ S.sigmaTip) (hσ1 : S.sigmaTip ≤ -2.249) :
    ∫ x in xIR0..xIR1, rho x * deriv w x ^ 2 ≤ shapeRhoSq S w 1 := by
  have hc := wTilde1_contOn (S := S) hr hσ0
  exact rho_IR_le_half_line S (by linarith) (fun x hx => wTilde1_IR hσ1 hx)
    (ContinuousOn.intervalIntegrable_of_Icc (by unfold Shrinker.xChi1; linarith)
      (by have := continuous_rho; fun_prop))

theorem shapeRhoSq_nonneg' (hσ1 : S.sigmaTip ≤ -2.249) (j : ℕ) : 0 ≤ shapeRhoSq S w j :=
  intervalIntegral.integral_nonneg (by unfold Shrinker.xChi1; linarith)
    fun x _ => mul_nonneg (rho_pos x).le (sq_nonneg _)

theorem A_sq (hσ1 : S.sigmaTip ≤ -2.249) : (normsOf S w).A ^ 2 = shapeRhoSq S w 0 :=
  Real.sq_sqrt (shapeRhoSq_nonneg' hσ1 0)

theorem W1_sq (hσ1 : S.sigmaTip ≤ -2.249) : (normsOf S w).W1 ^ 2 = shapeRhoSq S w 1 :=
  Real.sq_sqrt (shapeRhoSq_nonneg' hσ1 1)

/-- `‖w‖_{ρ,IR} ≤ A`. -/
theorem wl2_rhoIR_w_le (hr : EIReg D B w) (hσ0 : -2.25 ≤ S.sigmaTip) (hσ1 : S.sigmaTip ≤ -2.249) :
    wl2 rho xIR0 xIR1 w ≤ (normsOf S w).A := by
  unfold wl2
  have := rhoIR_w_le hr hσ0 hσ1
  calc √(∫ x in xIR0..xIR1, rho x * w x ^ 2) ≤ √(shapeRhoSq S w 0) := Real.sqrt_le_sqrt this
    _ = (normsOf S w).A := rfl

end shape

/-! ### `V₀`, `V₁` as `wl2` -/

theorem V0_eq (S : Shrinker) (w : ℝ → ℝ) : (normsOf S w).V0 = wl2 wW xIR0 xOR1 (vOf w) := by
  simp [normsOf, VSq, wl2]

theorem V1_eq (S : Shrinker) (w : ℝ → ℝ) : (normsOf S w).V1 = wl2 wW xIR0 xOR1 (deriv (vOf w)) := by
  simp [normsOf, VSq, wl2]

end CWFlow.Hairclip.EIMod
