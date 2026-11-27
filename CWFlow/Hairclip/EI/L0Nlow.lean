import CWFlow.Hairclip.EI.L0T4
import CWFlow.Hairclip.EI.L0D000
import CWFlow.Hairclip.Toolkit.CutoffIBP

/-!
# WP-21a: common facts for `T₅` at level 0 (`ei:133–134`, items (v), (vi))

* `NlowAt` in the box variables of the stage-C2 tables (`u₀^{(j)} = u0d j`, `NlowAt_eq_u0d`);
* the pointwise bound `|N_low| ≤ D₀₁₀|w‴| + D₁₀₀|w″| + D₂₀₀s|w″| + D₁₁₀s|w‴| + D₃₀₀s²|w″| + A₀|w| + A₁|w′|` from
  coefficient bounds at the box point, `|w″| ≤ s`, and the mean value step for `d₀₀₀` (`abs_Nlow_le`; `ei:44`,
  "highest derivative in `L²(W)`, the others in sup");
* `(Wζv)′ = W(ζv′ + (ζ′ − ψ′ζ)v)` along the state (`deriv_Wzv`, `ei:77`), and the zone norm
  `‖ζv′ + (ζ′ − ψ′ζ)v‖_{W,zone} ≤ V₁ + κ_zone V₀` (`wl2_cutoffDer_zone_le`) with `κ_zone` the `KAP_*` field;
* `|w(s)| ≤ |w|` box membership helpers for the IR box and the far box.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EI

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS
  CWFlow.Hairclip.Toolkit

/-- `NlowAt` with the jets of `u₀` written as the box variables `u0d j` (`c2_t3d.py:92–95`). -/
theorem NlowAt_eq_u0d (S : Shrinker) (D : SlowData) (α : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    NlowAt S D α w x = Nlow (S.k x) (S.m x) (S.p x) (S.q x) (u0d D α x 0) (u0d D α x 1) (u0d D α x 2)
      (u0d D α x 3) (u0d D α x 4) (w x) (deriv w x) (iteratedDeriv 2 w x) (iteratedDeriv 3 w x) := by
  simp only [NlowAt, u0d, iteratedDeriv_zero, iteratedDeriv_one]

theorem abs_add6 (a b c d e f : ℝ) : |a + b + c + d + e + f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := by
  have h1 := abs_add_le (a + b + c + d + e) f
  have h2 := abs_add_le (a + b + c + d) e
  have h3 := abs_add_le (a + b + c) d
  have h4 := abs_add_le (a + b) c
  have h5 := abs_add_le a b
  linarith

/-- **The pointwise bound of `N_low`** (`ei:44, 133–134`). -/
theorem abs_Nlow_le {k m p q u0 a1 a2 a3 a4 w0 w1 w2 w3 D010 D100 D200 D110 D300 A0b A1b s : ℝ}
    (h010 : |d010 k m p q (u0 + w0) (a1 + w1) a2| ≤ D010)
    (h100 : |d100 k m p q (u0 + w0) (a1 + w1) a2 a3| ≤ D100)
    (h200 : |d200 k m p q (u0 + w0) (a1 + w1) a2| ≤ D200)
    (h110 : |d110 k m p q (u0 + w0) (a1 + w1)| ≤ D110)
    (h300 : |d300 k m p q (u0 + w0) (a1 + w1)| ≤ D300)
    (hs : |w2| ≤ s)
    (hk : ∀ t : ℝ, |t| ≤ |w0| → 1 - k * (u0 + t) ≠ 0)
    (hA0 : ∀ t : ℝ, |t| ≤ |w0| → |A0C k m p q (u0 + t) (a1 + w1) a2 a3 a4| ≤ A0b)
    (hA1 : ∀ t : ℝ, |t| ≤ |w1| → |A1C k m p q u0 (a1 + t) a2 a3 a4| ≤ A1b) :
    |Nlow k m p q u0 a1 a2 a3 a4 w0 w1 w2 w3|
      ≤ D010 * |w3| + D100 * |w2| + D200 * s * |w2| + D110 * s * |w3| + D300 * s ^ 2 * |w2|
        + (A0b * |w0| + A1b * |w1|) := by
  unfold Nlow
  have hd := abs_d000_le hk hA0 hA1
  set c1 := d010 k m p q (u0 + w0) (a1 + w1) a2
  set c2 := d100 k m p q (u0 + w0) (a1 + w1) a2 a3
  set c3 := d200 k m p q (u0 + w0) (a1 + w1) a2
  set c4 := d110 k m p q (u0 + w0) (a1 + w1)
  set c5 := d300 k m p q (u0 + w0) (a1 + w1)
  have e2 : 0 ≤ |w2| := abs_nonneg _
  have e3 : 0 ≤ |w3| := abs_nonneg _
  have s0 : 0 ≤ s := e2.trans hs
  have D3 : 0 ≤ D200 := (abs_nonneg _).trans h200
  have D4 : 0 ≤ D110 := (abs_nonneg _).trans h110
  have D5 : 0 ≤ D300 := (abs_nonneg _).trans h300
  have t1 : |c1 * w3| ≤ D010 * |w3| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h010 e3
  have t2 : |c2 * w2| ≤ D100 * |w2| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h100 e2
  have t3 : |c3 * w2 ^ 2| ≤ D200 * s * |w2| := by
    rw [abs_mul, abs_pow, sq, mul_assoc]
    exact mul_le_mul h200 (mul_le_mul_of_nonneg_right hs e2) (mul_nonneg e2 e2) D3
  have t4 : |c4 * w2 * w3| ≤ D110 * s * |w3| := by
    rw [abs_mul, abs_mul, mul_assoc, mul_assoc]
    exact mul_le_mul h110 (mul_le_mul_of_nonneg_right hs e3) (mul_nonneg e2 e3) D4
  have t5 : |c5 * w2 ^ 3| ≤ D300 * s ^ 2 * |w2| := by
    rw [abs_mul, abs_pow, mul_assoc]
    have hp : |w2| ^ 3 ≤ s ^ 2 * |w2| := by
      have : |w2| ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ e2 hs 2
      calc |w2| ^ 3 = |w2| ^ 2 * |w2| := by ring
        _ ≤ s ^ 2 * |w2| := mul_le_mul_of_nonneg_right this e2
    exact mul_le_mul h300 hp (by positivity) D5
  have tri := abs_add6 (c1 * w3) (c2 * w2) (c3 * w2 ^ 2) (c4 * w2 * w3) (c5 * w2 ^ 3)
    (d000 k m p q u0 a1 a2 a3 a4 w0 w1)
  linarith

/-! ### Box membership -/

/-- Points `(t, w′)`, `(0, t)` with `|t| ≤ |w|`, resp. `|t| ≤ |w′|`, lie in the IR box when `(w, w′)` does. -/
theorem boxIR_of_le {α ω0 ω1 t0 t1 : ℝ} (h : BoxIR α ω0 ω1) (h0 : |t0| ≤ |ω0|) (h1 : |t1| ≤ |ω1|) :
    BoxIR α t0 t1 := ⟨h.1, h0.trans h.2.1, h1.trans h.2.2⟩

/-- The far box at `x ∈ [16.25, 60]` contains `(t₀, t₁)` with `|t₀| ≤ |w(x)|`, `|t₁| ≤ |w′(x)|` (boxes (B-c), (B-d)). -/
theorem boxF_of_EIBox {S : Shrinker} {α : ℝ} {w : ℝ → ℝ} (hB : EIBox S α w) {x t0 t1 : ℝ}
    (hx : x ∈ Icc xIR1 xOR1) (h0 : |t0| ≤ |w x|) (h1 : |t1| ≤ |deriv w x|) : BoxF x α t0 t1 := by
  refine ⟨hB.Ba, ?_, h1.trans (hB.Bc x hx)⟩
  split_ifs with h26
  · exact h0.trans (hB.Bd.1 x ⟨hx.1, h26.le⟩)
  · exact h0.trans ((hB.Bd.2 x ⟨not_lt.1 h26, hx.2⟩).trans (by norm_num))

theorem boxF_zero {α x : ℝ} (hα : |α| ≤ 2.5e-4) : BoxF x α 0 0 := by
  refine ⟨hα, ?_, by norm_num⟩
  split_ifs <;> norm_num

/-- `atKU ≤ K < 1` gives `1 − k(u₀ + t) ≠ 0`. -/
theorem one_sub_ne_of_atKU {S : Shrinker} {D : SlowData} {α x t K : ℝ} (h : atKU S D α x t ≤ K) (hK : K < 1) :
    1 - S.k x * (u0d D α x 0 + t) ≠ 0 := by
  unfold atKU at h
  have := (abs_lt.1 (h.trans_lt hK)).2
  linarith

/-! ### `(Wζv)′` and the cutoff norm -/

section w

variable {D : SlowData} {B : Finset ℝ} {w : ℝ → ℝ}

theorem hasDerivAt_Wzv (hw : EIReg D B w) {x : ℝ} (hx : x ∈ O61) :
    HasDerivAt (fun y => wW y * zeta y * vOf w y) (wW x * cutoffDer dpsi zeta (zj 1) (vOf w) (vd1 w) x) x := by
  have h := ((hasDerivAt_wW x).mul (hasDerivAt_zetaL0 x)).mul (hasDerivAt_v hw hx)
  refine h.congr_deriv ?_
  unfold cutoffDer; simp only [Pi.mul_apply]; ring

theorem deriv_Wzv (hw : EIReg D B w) {x : ℝ} (hx : x ∈ O61) :
    deriv (fun y => wW y * zeta y * vOf w y) x = wW x * cutoffDer dpsi zeta (zj 1) (vOf w) (vd1 w) x :=
  (hasDerivAt_Wzv hw hx).deriv

theorem continuousOn_vd1 (hw : EIReg D B w) : ContinuousOn (vd1 w) O61 :=
  (continuousOn_v1 hw).congr fun x hx => (deriv_v hw hx).symm

theorem continuous_zetaL0 : Continuous zeta := contDiff_zetaL0.continuous

theorem continuousOn_cutoffDer (hw : EIReg D B w) :
    ContinuousOn (cutoffDer dpsi zeta (zj 1) (vOf w) (vd1 w)) O61 := by
  have c1 := continuousOn_vd1 hw
  have c0 := continuousOn_v hw
  have cz := continuous_zetaL0.continuousOn (s := O61)
  have cz1 := (continuous_zj (j := 1) (by norm_num)).continuousOn (s := O61)
  have cp := (wJet4_wW (-1) 61).toWJet2.p1.c
  have cp' : ContinuousOn dpsi O61 := cp.mono Ioo_subset_Icc_self
  unfold cutoffDer
  exact (cz.mul c1).add ((cz1.sub (cp'.mul cz)).mul c0)

theorem wl2_congr {W f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Icc a b, f x = g x) :
    wl2 W a b f = wl2 W a b g := by
  unfold wl2
  congr 1
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hab] at hx
  simp only [h x hx]

/-- **The cutoff norm on a zone** (`ei:77`): `‖ζv′ + (ζ′ − ψ′ζ)v‖_{W,[p,q]} ≤ V₁ + κV₀` for a zone `[p, q] ⊆ [10.25, 60]`
on which `|ζ′| + ψ′ζ ≤ κ`. -/
theorem wl2_cutoffDer_zone_le (S : Shrinker) (hw : EIReg D B w) {p q κ : ℝ} (hp : xIR0 ≤ p) (hpq : p ≤ q)
    (hq : q ≤ xOR1) (hκ : ∀ x ∈ Icc p q, |zj 1 x| + dpsi x * zeta x ≤ κ) :
    wl2 wW p q (cutoffDer dpsi zeta (zj 1) (vOf w) (vd1 w)) ≤ (normsOf S w).V1 + κ * (normsOf S w).V0 := by
  have sO : Icc p q ⊆ O61 := (Icc_subset_Icc hp hq).trans zone_sub_O61
  have hpx : ∀ x ∈ Icc p q, 0 ≤ x := fun x hx => le_trans (by have := hp; unfold xIR0 at this; linarith) hx.1
  have hκ' : ∀ x ∈ Icc p q, |zj 1 x - dpsi x * zeta x| ≤ κ := fun x hx =>
    abs_sub_le_kappa (mul_nonneg (dpsi_nonneg (hpx x hx)) (zeta_nonneg x)) (hκ x hx)
  have hκ0 : 0 ≤ κ := (abs_nonneg _).trans (hκ' p ⟨le_rfl, hpq⟩)
  have cp := (wJet4_wW p q).toWJet2.p1.c
  have h := wl2_cutoffDer_le hpq (fun x _ => (wW_pos x).le) continuous_wW.continuousOn cp
    continuous_zetaL0.continuousOn ((continuous_zj (j := 1) (by norm_num)).continuousOn)
    ((continuousOn_v hw).mono sO) ((continuousOn_vd1 hw).mono sO)
    (fun x _ => by rw [abs_of_nonneg (zeta_nonneg x)]; exact zeta_le_one x) hκ0 hκ'
  have e1 : wl2 wW p q (vd1 w) = wl2 wW p q (deriv (vOf w)) :=
    wl2_congr hpq fun x hx => (deriv_v hw (sO hx)).symm
  have m1 : wl2 wW p q (deriv (vOf w)) ≤ (normsOf S w).V1 := by
    rw [V1_eq]; exact wl2_zone_le hp hpq hq (continuousOn_v1 hw)
  have m0 : wl2 wW p q (vOf w) ≤ (normsOf S w).V0 := by
    rw [V0_eq]; exact wl2_zone_le hp hpq hq (continuousOn_v hw)
  rw [e1] at h
  linarith [mul_le_mul_of_nonneg_left m0 hκ0]

end w

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.EI.abs_Nlow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abs_Nlow_le
/-- info: 'CWFlow.Hairclip.EI.wl2_cutoffDer_zone_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wl2_cutoffDer_zone_le

end CWFlow.Hairclip.EI
