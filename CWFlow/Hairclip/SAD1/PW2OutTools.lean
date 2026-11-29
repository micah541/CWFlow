import CWFlow.Hairclip.SAD1.PW2OutFTC

/-!
# D1_L2 fork D3: generic tools for the outer annulus at level 2 (T5, T6, monomial bound, the envelope/θ* functions)

Records `writeup/lean_wp/D1_L2/LOG_D3.md`. New file. Chain `outer_L2.py` docstring (T5, T6) and `R_OUT2` (T5 as one sup):

* `flux_int`: `∫ g = ∫ A + F(q) − F(p)` when `g = A + F′` on `(p, q)`.
* `t6_int` (T6, `θ` vanishing at both ends): `∫θ|z₂|³ ≤ Z₁(E₁∫z₂² + 2∫θ|z₂||z₃|)` from `z₂|z₂|` (C¹, derivative `2|z₂|z₃`).
* `t5_int` (T5): `∫θ z₃² = ∫(½θ″z₂² − θz₂z₄)` for `θ, θ′` vanishing at both ends.
* `mono_bd`: `c·(k·(p·(A·W))) ≤ ca·(k·|p|·Wa·Ab)` from `|c| ≤ ca`, `k ≥ 0`, `|A| ≤ Ab`, `|W| = Wa`.
* `eo`, `th`, `th1` (`e = εω t(1−t)⁴`, `θ* = εω t²(1−t)³`, `t = tout s`) and their derivatives (`auxE1`, `auxTh2` of `NumD1L2`).
-/

open Set Real MeasureTheory intervalIntegral

set_option linter.dupNamespace false

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW2.D3

open Cut (tout)
open PW0 (K0)

/-- `x|x|` is differentiable with derivative `2|x|`. -/
theorem hasDerivAt_mul_abs (x : ℝ) : HasDerivAt (fun y : ℝ => y * |y|) (2 * |x|) x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have e : (fun y : ℝ => y * |y|) =ᶠ[nhds x] fun y => -(y * y) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [abs_of_neg hy]; ring
    have := (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).neg).congr_of_eventuallyEq e
    exact this.congr_deriv (by rw [abs_of_neg hx]; ring)
  · subst hx
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, abs_zero, mul_zero, sub_zero, zero_mul, smul_eq_mul]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_abs]
    exact mul_le_mul_of_nonneg_right hh.le (abs_nonneg _)
  · have e : (fun y : ℝ => y * |y|) =ᶠ[nhds x] fun y => y * y := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [abs_of_pos hy]
    have := ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).congr_of_eventuallyEq e
    exact this.congr_deriv (by rw [abs_of_pos hx]; ring)

/-- **Flux integral.** -/
theorem flux_int {g A F Fd : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q) (hA : ContinuousOn A (Icc p q))
    (hFd : ContinuousOn Fd (Icc p q)) (hF : ContinuousOn F (Icc p q)) (hd : ∀ x ∈ Ioo p q, HasDerivAt F (Fd x) x)
    (he : ∀ x ∈ Ioo p q, g x = A x + Fd x) :
    (∫ x in p..q, g x) = (∫ x in p..q, A x) + (F q - F p) := by
  have eq : EqOn g (fun x => A x + Fd x) (Ioo p q) := fun x hx => he x hx
  rw [intervalIntegral.integral_congr_Ioo_of_le hpq eq,
    intervalIntegral.integral_add (hA.intervalIntegrable_of_Icc hpq) (hFd.intervalIntegrable_of_Icc hpq),
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq hF hd (hFd.intervalIntegrable_of_Icc hpq)]

/-- **T6**: `∫θ|z₂|³ ≤ Z₁(E₁∫z₂² + 2∫θ|z₂||z₃|)` (`θ ≥ 0`, `θ(p) = θ(q) = 0`, `|θ′| ≤ E₁`, `|z₁| ≤ Z₁`). -/
theorem t6_int {θ θd z1 z2 z3 : ℝ → ℝ} {p q Z1 E1 : ℝ} (hpq : p ≤ q) (cθ : ContinuousOn θ (Icc p q))
    (cθd : ContinuousOn θd (Icc p q)) (c1 : ContinuousOn z1 (Icc p q)) (c2 : ContinuousOn z2 (Icc p q))
    (c3 : ContinuousOn z3 (Icc p q)) (dθ : ∀ x ∈ Ioo p q, HasDerivAt θ (θd x) x)
    (d1 : ∀ x ∈ Ioo p q, HasDerivAt z1 (z2 x) x) (d2 : ∀ x ∈ Ioo p q, HasDerivAt z2 (z3 x) x)
    (hp : θ p = 0) (hq : θ q = 0) (hθ0 : ∀ x ∈ Ioo p q, 0 ≤ θ x) (hZ : ∀ x ∈ Ioo p q, |z1 x| ≤ Z1)
    (hE : ∀ x ∈ Ioo p q, |θd x| ≤ E1) (hZ1 : 0 ≤ Z1) :
    (∫ x in p..q, θ x * |z2 x| ^ 3) ≤ Z1 * (E1 * (∫ x in p..q, z2 x ^ 2) + 2 * ∫ x in p..q, θ x * (|z2 x| * |z3 x|)) := by
  have cA : ContinuousOn (fun x => -(θd x * z1 x * (z2 x * |z2 x|)) - θ x * z1 x * (2 * |z2 x| * z3 x)) (Icc p q) :=
    ((cθd.mul c1).mul (c2.mul c2.abs)).neg.sub ((cθ.mul c1).mul ((continuousOn_const.mul c2.abs).mul c3))
  have cF : ContinuousOn (fun x => θ x * z1 x * (z2 x * |z2 x|)) (Icc p q) := (cθ.mul c1).mul (c2.mul c2.abs)
  have cFd : ContinuousOn (fun x => θd x * z1 x * (z2 x * |z2 x|) + θ x * z2 x * (z2 x * |z2 x|)
      + θ x * z1 x * (2 * |z2 x| * z3 x)) (Icc p q) :=
    (((cθd.mul c1).mul (c2.mul c2.abs)).add ((cθ.mul c2).mul (c2.mul c2.abs))).add
      ((cθ.mul c1).mul ((continuousOn_const.mul c2.abs).mul c3))
  have hd : ∀ x ∈ Ioo p q, HasDerivAt (fun x => θ x * z1 x * (z2 x * |z2 x|))
      (θd x * z1 x * (z2 x * |z2 x|) + θ x * z2 x * (z2 x * |z2 x|) + θ x * z1 x * (2 * |z2 x| * z3 x)) x := by
    intro x hx
    have hm : HasDerivAt (fun y => z2 y * |z2 y|) (2 * |z2 x| * z3 x) x :=
      (hasDerivAt_mul_abs (z2 x)).comp x (d2 x hx)
    exact (((dθ x hx).mul (d1 x hx)).mul hm).congr_deriv (by simp only [Pi.mul_apply]; ring)
  have key := flux_int (g := fun x => θ x * |z2 x| ^ 3) hpq cA cFd cF hd (fun x _ => by
    beta_reduce
    rw [show |z2 x| ^ 3 = z2 x ^ 2 * |z2 x| by rw [← sq_abs]; ring]
    ring)
  rw [hp, hq] at key
  simp only [zero_mul, sub_zero, add_zero] at key
  rw [key]
  have i1 : IntervalIntegrable (fun x => Z1 * E1 * z2 x ^ 2) volume p q :=
    (continuousOn_const.mul (c2.pow 2)).intervalIntegrable_of_Icc hpq
  have i2 : IntervalIntegrable (fun x => 2 * Z1 * (θ x * (|z2 x| * |z3 x|))) volume p q :=
    (continuousOn_const.mul (cθ.mul (c2.abs.mul c3.abs))).intervalIntegrable_of_Icc hpq
  have mono := intervalIntegral.integral_mono_on_of_le_Ioo hpq (cA.intervalIntegrable_of_Icc hpq) (i1.add i2)
    (fun x hx => by
      have hE0 : 0 ≤ E1 := (abs_nonneg _).trans (hE x hx)
      have a1 : -(θd x * z1 x * (z2 x * |z2 x|)) ≤ Z1 * E1 * z2 x ^ 2 := by
        have h1 : |θd x * z1 x * (z2 x * |z2 x|)| = |θd x| * |z1 x| * z2 x ^ 2 := by
          rw [abs_mul, abs_mul, abs_mul, abs_abs, ← sq, sq_abs]
        have h2 : |θd x| * |z1 x| ≤ E1 * Z1 := mul_le_mul (hE x hx) (hZ x hx) (abs_nonneg _) hE0
        have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (z2 x))
        have h4 := neg_abs_le (θd x * z1 x * (z2 x * |z2 x|))
        nlinarith [h1, h3, h4]
      have a2 : -(θ x * z1 x * (2 * |z2 x| * z3 x)) ≤ 2 * Z1 * (θ x * (|z2 x| * |z3 x|)) := by
        have h0 := hθ0 x hx
        have h1 : |θ x * z1 x * (2 * |z2 x| * z3 x)| = 2 * (θ x * (|z2 x| * |z3 x|)) * |z1 x| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_abs, abs_of_nonneg h0, abs_two]; ring
        have h2 := mul_le_mul_of_nonneg_left (hZ x hx)
          (show 0 ≤ 2 * (θ x * (|z2 x| * |z3 x|)) by positivity)
        have h4 := neg_abs_le (θ x * z1 x * (2 * |z2 x| * z3 x))
        nlinarith [h1, h2, h4]
      try beta_reduce
      linarith)
  refine mono.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- **T5** identity: `∫θ z₃² = ∫(½θ″z₂² − θz₂z₄)` for `θ, θ′` vanishing at both ends. -/
theorem t5_int {θ θ1 θ2 z2 z3 z4 : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q) (cθ : ContinuousOn θ (Icc p q))
    (cθ1 : ContinuousOn θ1 (Icc p q)) (cθ2 : ContinuousOn θ2 (Icc p q)) (c2 : ContinuousOn z2 (Icc p q))
    (c3 : ContinuousOn z3 (Icc p q)) (c4 : ContinuousOn z4 (Icc p q))
    (dθ : ∀ x ∈ Ioo p q, HasDerivAt θ (θ1 x) x) (dθ1 : ∀ x ∈ Ioo p q, HasDerivAt θ1 (θ2 x) x)
    (d2 : ∀ x ∈ Ioo p q, HasDerivAt z2 (z3 x) x) (d3 : ∀ x ∈ Ioo p q, HasDerivAt z3 (z4 x) x)
    (hp : θ p = 0) (hq : θ q = 0) (hp1 : θ1 p = 0) (hq1 : θ1 q = 0) :
    (∫ x in p..q, θ x * z3 x ^ 2) = ∫ x in p..q, (1 / 2 * θ2 x * z2 x ^ 2 - θ x * (z2 x * z4 x)) := by
  have cA : ContinuousOn (fun x => 1 / 2 * θ2 x * z2 x ^ 2 - θ x * (z2 x * z4 x)) (Icc p q) :=
    ((continuousOn_const.mul cθ2).mul (c2.pow 2)).sub (cθ.mul (c2.mul c4))
  have cF : ContinuousOn (fun x => θ x * (z2 x * z3 x) - 1 / 2 * θ1 x * z2 x ^ 2) (Icc p q) :=
    (cθ.mul (c2.mul c3)).sub ((continuousOn_const.mul cθ1).mul (c2.pow 2))
  have cFd : ContinuousOn (fun x => θ x * z3 x ^ 2 + θ x * (z2 x * z4 x) - 1 / 2 * θ2 x * z2 x ^ 2) (Icc p q) :=
    ((cθ.mul (c3.pow 2)).add (cθ.mul (c2.mul c4))).sub ((continuousOn_const.mul cθ2).mul (c2.pow 2))
  have hd : ∀ x ∈ Ioo p q, HasDerivAt (fun x => θ x * (z2 x * z3 x) - 1 / 2 * θ1 x * z2 x ^ 2)
      (θ x * z3 x ^ 2 + θ x * (z2 x * z4 x) - 1 / 2 * θ2 x * z2 x ^ 2) x := by
    intro x hx
    exact (((dθ x hx).mul ((d2 x hx).mul (d3 x hx))).sub
      (((dθ1 x hx).const_mul (1 / 2)).mul ((d2 x hx).pow 2))).congr_deriv (by norm_num; ring)
  have := flux_int (g := fun x => θ x * z3 x ^ 2) hpq cA cFd cF hd (fun x _ => by ring)
  rw [this, hp, hq, hp1, hq1]; ring

/-- **Monomial bound.** -/
theorem mono_bd {c ca k p A Ab W Wa : ℝ} (hc : |c| ≤ ca) (hk : 0 ≤ k) (hA : |A| ≤ Ab) (hW : |W| = Wa) :
    c * (k * (p * (A * W))) ≤ ca * (k * |p| * Wa * Ab) := by
  have hWa : 0 ≤ Wa := hW ▸ abs_nonneg W
  have hca : 0 ≤ ca := (abs_nonneg c).trans hc
  have hAb : 0 ≤ Ab := (abs_nonneg A).trans hA
  calc c * (k * (p * (A * W))) ≤ |c * (k * (p * (A * W)))| := le_abs_self _
    _ = |c| * (k * |p| * Wa * |A|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hk, hW]; ring
    _ ≤ ca * (k * |p| * Wa * Ab) :=
        mul_le_mul hc (mul_le_mul_of_nonneg_left hA (by positivity)) (by positivity) hca

/-! ### The envelope `e` and `θ*` along `s` (`t = tout s`) -/

/-- `e(s) = εω·t(1 − t)⁴`. -/
def eo (s : ℝ) : ℝ := K0 s * (tout s * (1 - tout s) ^ 4)
/-- `θ*(s) = εω·t²(1 − t)³`. -/
def th (s : ℝ) : ℝ := K0 s * (tout s ^ 2 * (1 - tout s) ^ 3)
/-- `θ*′(s) = εω·(−5t²(1−t)³ + (2t(1−t)³ − 3t²(1−t)²)/ln 2)`. -/
def th1 (s : ℝ) : ℝ :=
  K0 s * (-5 * (tout s ^ 2 * (1 - tout s) ^ 3)
    + (2 * tout s * (1 - tout s) ^ 3 - 3 * tout s ^ 2 * (1 - tout s) ^ 2) / Real.log 2)

theorem hasDerivAt_eo (s : ℝ) : HasDerivAt eo (K0 s * NumD1L2.auxE1 (tout s)) s := by
  have hL := log2_pos.ne'
  have ht := Cut.hasDerivAt_tout s
  have := (PW0.hasDerivAt_K0 s).mul (ht.mul ((ht.const_sub 1).pow 4))
  refine this.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply]
  unfold NumD1L2.auxE1
  field_simp
  ring

theorem hasDerivAt_th (s : ℝ) : HasDerivAt th (th1 s) s := by
  have hL := log2_pos.ne'
  have ht := Cut.hasDerivAt_tout s
  have := (PW0.hasDerivAt_K0 s).mul ((ht.pow 2).mul ((ht.const_sub 1).pow 3))
  refine this.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply]
  unfold th1
  field_simp
  ring

theorem hasDerivAt_th1 (s : ℝ) : HasDerivAt th1 (K0 s * NumD1L2.auxTh2 (tout s)) s := by
  have hL := log2_pos.ne'
  have ht := Cut.hasDerivAt_tout s
  have h1 := ((ht.pow 2).mul ((ht.const_sub 1).pow 3)).const_mul (-5 : ℝ)
  have h2 := (((ht.const_mul 2).mul ((ht.const_sub 1).pow 3)).sub
    (((ht.pow 2).const_mul 3).mul ((ht.const_sub 1).pow 2))).div_const (Real.log 2)
  have := (PW0.hasDerivAt_K0 s).mul (h1.add h2)
  refine this.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.sub_apply]
  beta_reduce
  unfold NumD1L2.auxTh2
  field_simp
  ring

theorem continuous_eo : Continuous eo := by
  unfold eo; exact PW0.continuous_K0.mul (by unfold tout; fun_prop)
theorem continuous_th : Continuous th := by
  unfold th; exact PW0.continuous_K0.mul (by unfold tout; fun_prop)
theorem continuous_th1 : Continuous th1 := by
  unfold th1; exact PW0.continuous_K0.mul (by unfold tout; fun_prop)
theorem continuous_th2 : Continuous fun s => K0 s * NumD1L2.auxTh2 (tout s) := by
  exact PW0.continuous_K0.mul (by unfold NumD1L2.auxTh2 tout; fun_prop)
theorem continuous_eo1 : Continuous fun s => K0 s * NumD1L2.auxE1 (tout s) := by
  exact PW0.continuous_K0.mul (by unfold NumD1L2.auxE1 tout; fun_prop)

theorem eo_ends : eo (Real.log 350) = 0 ∧ eo (Real.log 700) = 0 := by
  unfold eo; rw [tout_lo, tout_hi]; constructor <;> ring
theorem th_ends : th (Real.log 350) = 0 ∧ th (Real.log 700) = 0 ∧ th1 (Real.log 350) = 0 ∧ th1 (Real.log 700) = 0 := by
  unfold th th1; rw [tout_lo, tout_hi]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- Test of `linear_combination` with inequalities (used by the generated pointwise file). -/
example {a b u Z : ℝ} (h1 : a ≤ b) (h2 : b * u ≤ b * Z) : a * u ≤ b * Z + (a * u - b * u) := by
  linear_combination h2

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.D3.t6_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms t6_int
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.D3.t5_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms t5_int
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.D3.mono_bd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mono_bd

end CWFlow.Hairclip.Step3.SA.D1.PW2.D3
