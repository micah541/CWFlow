import CWFlow.Hairclip.SAD1.PW1Rate

/-!
# D1_L1: assembly of `PW1` from the unit statements (Steps 2–7 of `SA:` §A:sec:proof at level 1)

Records `writeup/lean_wp/D1_L1/`. New file. `pw1_of_specs` proves `Asm1.PW1 B τ′ N2 (Asm1.src1 B)` for every
`SAHypT` instance from the unit statements of `PW1Spec` (sum, base, `L⁴`, ramp cut, outer cut), the region bounds of
the `L⁴` densities, and explicit numeric hypotheses (zone dominations, `Ỹ` checks, dissipation budgets, `κᵒ`); those
are discharged by `norm_num` in `PW1Final.lean`. Pieces `[14, 28, 40, 50, 60, 175, 250, 350, 700]` (`PW0.Pp`).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW1

open Cut (epsF om rem1 rem2 tin tout XiJ)
open CWFlow.Hairclip.Step3.SA.D1.Div
open PW0 (Pp Pp_mono Pp_range lg Th Th1 Th2 K0 Th_nonneg K0_nonneg Ghat cz aS aO core_cut lo_lt_l28 l28_lt_hi
  exp_mem_Icc zeq rampG_eq outer_eq amin_ramp amin_core amin_seg amin_out ramp_sub ramp_basis tin_mem)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700
local notation "l28" => Real.log 28
local notation "l350" => Real.log 350

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

/-- `Θ|z₂|³`. -/
def fC (B : BSData) (τ' τ s : ℝ) : ℝ := Th s * |zJ B τ' τ 2 s| ^ 3
/-- `Θ(LY z₂² + LU z₃²)`. -/
def fL (LY LU : ℝ → ℝ) (B : BSData) (τ' τ s : ℝ) : ℝ :=
  Th s * (LY s * zJ B τ' τ 2 s ^ 2 + LU s * zJ B τ' τ 3 s ^ 2)

/-! ### Generic piece calculus -/

theorem ii_eqOn {f g : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q) (hg : ContinuousOn g (Icc p q)) (h : EqOn f g (Ioo p q)) :
    IntervalIntegrable f volume p q ∧ (∫ s in p..q, f s) = ∫ s in p..q, g s := by
  refine ⟨?_, intervalIntegral.integral_congr_Ioo_of_le hpq h⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpq]
  have hg' : IntegrableOn g (Ioo p q) volume := (hg.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hf : IntegrableOn f (Ioo p q) volume := hg'.congr_fun h.symm measurableSet_Ioo
  exact (integrableOn_Ioc_iff_integrableOn_Ioo enorm_ne_top).2 hf

/-- Splitting `∫_{ln 14}^{ln 700}` into the eight pieces, from piecewise integrability. -/
theorem split8' {f : ℝ → ℝ} (hint : ∀ k < 8, IntervalIntegrable f volume (Pp k) (Pp (k + 1))) :
    IntervalIntegrable f volume lo hi ∧
    (∫ s in lo..hi, f s) = (∫ s in Pp 0..Pp 1, f s) + (∫ s in Pp 1..Pp 2, f s) + (∫ s in Pp 2..Pp 3, f s)
      + (∫ s in Pp 3..Pp 4, f s) + (∫ s in Pp 4..Pp 5, f s) + (∫ s in Pp 5..Pp 6, f s) + (∫ s in Pp 6..Pp 7, f s)
      + (∫ s in Pp 7..Pp 8, f s) := by
  refine ⟨IntervalIntegrable.trans_iterate (a := Pp) hint, ?_⟩
  have := intervalIntegral.sum_integral_adjacent_intervals hint
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd] at this
  exact this.symm

theorem int_mono_Ioo {f g : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q) (hf : IntervalIntegrable f volume p q)
    (hg : IntervalIntegrable g volume p q) (h : ∀ s ∈ Ioo p q, f s ≤ g s) :
    (∫ s in p..q, f s) ≤ ∫ s in p..q, g s :=
  intervalIntegral.integral_mono_on_of_le_Ioo hpq hf hg h

section Fixed

variable (h : SAHypT S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ')
include h hlt hτ

theorem cont_fC {p q : ℝ} (hp : lo ≤ p) (hq : q ≤ hi) : ContinuousOn (fC B τ' τ) (Icc p q) :=
  PW0.continuous_Th.continuousOn.mul ((((cz h hlt hτ 2).mono (Icc_subset_Icc hp hq))).abs.pow 3)

/-- **Base part of a piece**: from the pointwise base bound and `a_min ≤ A₂`. -/
theorem piece_base {p q YC0 YC1 YC2 U W am : ℝ} (hpq : p ≤ q) (hp : lo ≤ p) (hq : q ≤ hi)
    (hbc : ContinuousOn (PW1.bQ1 B τ' τ) (Icc lo hi))
    (hb : ∀ s ∈ Ioo p q, bQ1 B τ' τ s ≤ Th s * (YC0 * zJ B τ' τ 0 s ^ 2 + YC1 * zJ B τ' τ 1 s ^ 2
          + YC2 * zJ B τ' τ 2 s ^ 2 - (2 * aJ B τ 2 0 s - U) * zJ B τ' τ 3 s ^ 2) + Th s * W * |zJ B τ' τ 2 s| ^ 3)
    (ham : ∀ s ∈ Ioo p q, am ≤ aJ B τ 2 0 s) :
    (∫ s in p..q, bQ1 B τ' τ s)
      ≤ YC0 * (∫ s in p..q, fT B τ' τ 0 s) + YC1 * (∫ s in p..q, fT B τ' τ 1 s) + YC2 * (∫ s in p..q, fT B τ' τ 2 s)
        - (2 * am - U) * (∫ s in p..q, fT B τ' τ 3 s) + W * ∫ s in p..q, fC B τ' τ s := by
  have c0 := cont_fT h hlt hτ 0 hp hq; have c1 := cont_fT h hlt hτ 1 hp hq
  have c2 := cont_fT h hlt hτ 2 hp hq; have c3 := cont_fT h hlt hτ 3 hp hq
  have cC := cont_fC h hlt hτ hp hq
  have i0 := c0.intervalIntegrable_of_Icc (μ := volume) hpq; have i1 := c1.intervalIntegrable_of_Icc (μ := volume) hpq
  have i2 := c2.intervalIntegrable_of_Icc (μ := volume) hpq; have i3 := c3.intervalIntegrable_of_Icc (μ := volume) hpq
  have iC := cC.intervalIntegrable_of_Icc (μ := volume) hpq
  set F1 : ℝ → ℝ := fun s => YC0 * fT B τ' τ 0 s with hF1
  set F2 : ℝ → ℝ := fun s => F1 s + YC1 * fT B τ' τ 1 s with hF2
  set F3 : ℝ → ℝ := fun s => F2 s + YC2 * fT B τ' τ 2 s with hF3
  set F4 : ℝ → ℝ := fun s => F3 s - (2 * am - U) * fT B τ' τ 3 s with hF4
  have j1 : IntervalIntegrable F1 volume p q := i0.const_mul _
  have j2 : IntervalIntegrable F2 volume p q := j1.add (i1.const_mul _)
  have j3 : IntervalIntegrable F3 volume p q := j2.add (i2.const_mul _)
  have j4 : IntervalIntegrable F4 volume p q := j3.sub (i3.const_mul _)
  have e1 : (∫ s in p..q, F1 s) = YC0 * ∫ s in p..q, fT B τ' τ 0 s := intervalIntegral.integral_const_mul _ _
  have e2 : (∫ s in p..q, F2 s) = (∫ s in p..q, F1 s) + YC1 * ∫ s in p..q, fT B τ' τ 1 s := by
    rw [hF2, intervalIntegral.integral_add j1 (i1.const_mul _)]; simp only [intervalIntegral.integral_const_mul]
  have e3 : (∫ s in p..q, F3 s) = (∫ s in p..q, F2 s) + YC2 * ∫ s in p..q, fT B τ' τ 2 s := by
    rw [hF3, intervalIntegral.integral_add j2 (i2.const_mul _)]; simp only [intervalIntegral.integral_const_mul]
  have e4 : (∫ s in p..q, F4 s) = (∫ s in p..q, F3 s) - (2 * am - U) * ∫ s in p..q, fT B τ' τ 3 s := by
    rw [hF4, intervalIntegral.integral_sub j3 (i3.const_mul _)]; simp only [intervalIntegral.integral_const_mul]
  have e5 : (∫ s in p..q, (F4 s + W * fC B τ' τ s)) = (∫ s in p..q, F4 s) + W * ∫ s in p..q, fC B τ' τ s := by
    rw [intervalIntegral.integral_add j4 (iC.const_mul _)]; simp only [intervalIntegral.integral_const_mul]
  have e : YC0 * (∫ s in p..q, fT B τ' τ 0 s) + YC1 * (∫ s in p..q, fT B τ' τ 1 s)
        + YC2 * (∫ s in p..q, fT B τ' τ 2 s) - (2 * am - U) * (∫ s in p..q, fT B τ' τ 3 s)
        + W * (∫ s in p..q, fC B τ' τ s) = ∫ s in p..q, (F4 s + W * fC B τ' τ s) := by
    rw [e5, e4, e3, e2, e1]
  rw [e]
  refine int_mono_Ioo hpq ((hbc.mono (Icc_subset_Icc hp hq)).intervalIntegrable_of_Icc hpq)
    (j4.add (iC.const_mul _)) fun s hs => ?_
  refine (hb s hs).trans ?_
  have hT := Th_nonneg s
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ham s hs)
    (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg (zJ B τ' τ 3 s))) hT
  simp only [hF4, hF3, hF2, hF1, fT, fC]
  nlinarith

/-- **`Ỹ` part of a piece**: `YC₂∫Θz₂² + ∫Θ(LY z₂² + LU z₃²) ≤ ∫ΘỸz₂² + LU_k∫Θz₃²`. -/
theorem piece_Y {LY LU : ℝ → ℝ} {p q YC2 LUk : ℝ} (hpq : p ≤ q) (hp : lo ≤ p) (hq : q ≤ hi)
    (hLi : IntervalIntegrable (fL LY LU B τ' τ) volume p q)
    (hY : ∀ s ∈ Ioo p q, YC2 * zJ B τ' τ 2 s ^ 2 + LY s * zJ B τ' τ 2 s ^ 2 ≤ YL s * zJ B τ' τ 2 s ^ 2)
    (hU : ∀ s ∈ Ioo p q, LU s ≤ LUk) :
    YC2 * (∫ s in p..q, fT B τ' τ 2 s) + (∫ s in p..q, fL LY LU B τ' τ s)
      ≤ (∫ s in p..q, fY1 B τ' τ s) + LUk * ∫ s in p..q, fT B τ' τ 3 s := by
  have c2 := cont_fT h hlt hτ 2 hp hq; have c3 := cont_fT h hlt hτ 3 hp hq
  have cY := cont_fY1 h hlt hτ hp hq
  have i2 : IntervalIntegrable (fun s => YC2 * fT B τ' τ 2 s) volume p q :=
    (continuousOn_const.mul c2).intervalIntegrable_of_Icc hpq
  have i3 : IntervalIntegrable (fun s => LUk * fT B τ' τ 3 s) volume p q :=
    (continuousOn_const.mul c3).intervalIntegrable_of_Icc hpq
  have iY := cY.intervalIntegrable_of_Icc (μ := volume) hpq
  have e1 : YC2 * (∫ s in p..q, fT B τ' τ 2 s) + (∫ s in p..q, fL LY LU B τ' τ s)
      = ∫ s in p..q, (YC2 * fT B τ' τ 2 s + fL LY LU B τ' τ s) := by
    rw [intervalIntegral.integral_add i2 hLi, intervalIntegral.integral_const_mul]
  have e2 : (∫ s in p..q, fY1 B τ' τ s) + LUk * (∫ s in p..q, fT B τ' τ 3 s)
      = ∫ s in p..q, (fY1 B τ' τ s + LUk * fT B τ' τ 3 s) := by
    rw [intervalIntegral.integral_add iY i3, intervalIntegral.integral_const_mul]
  rw [e1, e2]
  refine int_mono_Ioo hpq (i2.add hLi) (iY.add i3) fun s hs => ?_
  have hT := Th_nonneg s
  have a := mul_le_mul_of_nonneg_left (hY s hs) hT
  have b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hU s hs) (sq_nonneg (zJ B τ' τ 3 s))) hT
  simp only [fT, fL, fY1]
  nlinarith

/-- `W1f` on the open pieces. -/
theorem W1f_eqOn (k : ℕ) (hk : k < 8) :
    EqOn (fun s => Th s * W1f s * |zJ B τ' τ 2 s| ^ 3)
      (fun s => (if k < 4 then WC1 else if k < 7 then WS1 else WO1) * fC B τ' τ s) (Ioo (Pp k) (Pp (k + 1))) := by
  have l50 : Real.log 50 < Real.log 60 := Real.log_lt_log (by norm_num) (by norm_num)
  have l350' : Real.log 250 < l350 := Real.log_lt_log (by norm_num) (by norm_num)
  have c60 : ∀ {a : ℝ}, 0 < a → a ≤ 60 → Real.log a ≤ Real.log 60 := fun ha h => lg ha h
  intro s hs
  simp only [Pp] at hs
  interval_cases k
  · have : s < Real.log 60 := hs.2.trans_le (c60 (by norm_num) (by norm_num))
    simp only [W1f, this, if_true, fC]; norm_num; ring
  · have : s < Real.log 60 := hs.2.trans_le (c60 (by norm_num) (by norm_num))
    simp only [W1f, this, if_true, fC]; norm_num; ring
  · have : s < Real.log 60 := hs.2.trans l50
    simp only [W1f, this, if_true, fC]; norm_num; ring
  · have : s < Real.log 60 := hs.2
    simp only [W1f, this, if_true, fC]; norm_num; ring
  · have a : ¬ s < Real.log 60 := not_lt.2 hs.1.le
    have b : s < l350 := hs.2.trans (Real.log_lt_log (by norm_num) (by norm_num))
    simp only [W1f, a, b, if_false, if_true, fC]; norm_num; ring
  · have a : ¬ s < Real.log 60 := not_lt.2 ((lg (by norm_num) (by norm_num) : Real.log 60 ≤ Real.log 175).trans hs.1.le)
    have b : s < l350 := hs.2.trans l350'
    simp only [W1f, a, b, if_false, if_true, fC]; norm_num; ring
  · have a : ¬ s < Real.log 60 := not_lt.2 ((lg (by norm_num) (by norm_num) : Real.log 60 ≤ Real.log 250).trans hs.1.le)
    have b : s < l350 := hs.2
    simp only [W1f, a, b, if_false, if_true, fC]; norm_num; ring
  · have a : ¬ s < Real.log 60 := not_lt.2 ((lg (by norm_num) (by norm_num) : Real.log 60 ≤ l350).trans hs.1.le)
    have b : ¬ s < l350 := not_lt.2 hs.1.le
    simp only [W1f, a, b, if_false, fC]; norm_num; ring

/-- `∫ Θ W1f |z₂|³ = Σ_k W_k ∫_k Θ|z₂|³`. -/
theorem W1f_split :
    (∫ s in lo..hi, Th s * W1f s * |zJ B τ' τ 2 s| ^ 3)
      = WC1 * (∫ s in Pp 0..Pp 1, fC B τ' τ s) + WC1 * (∫ s in Pp 1..Pp 2, fC B τ' τ s)
        + WC1 * (∫ s in Pp 2..Pp 3, fC B τ' τ s) + WC1 * (∫ s in Pp 3..Pp 4, fC B τ' τ s)
        + WS1 * (∫ s in Pp 4..Pp 5, fC B τ' τ s) + WS1 * (∫ s in Pp 5..Pp 6, fC B τ' τ s)
        + WS1 * (∫ s in Pp 6..Pp 7, fC B τ' τ s) + WO1 * (∫ s in Pp 7..Pp 8, fC B τ' τ s) := by
  have P : ∀ k < 8, IntervalIntegrable (fun s => Th s * W1f s * |zJ B τ' τ 2 s| ^ 3) volume (Pp k) (Pp (k + 1)) ∧
      (∫ s in Pp k..Pp (k + 1), Th s * W1f s * |zJ B τ' τ 2 s| ^ 3)
        = (if k < 4 then WC1 else if k < 7 then WS1 else WO1) * ∫ s in Pp k..Pp (k + 1), fC B τ' τ s := by
    intro k hk
    have r := ii_eqOn (Pp_mono k hk) (continuousOn_const.mul (cont_fC h hlt hτ (Pp_range k hk.le).1
      (Pp_range (k + 1) hk).2)) (W1f_eqOn h hlt hτ k hk)
    exact ⟨r.1, r.2.trans (intervalIntegral.integral_const_mul _ _)⟩
  rw [(split8' fun k hk => (P k hk).1).2, (P 0 (by norm_num)).2, (P 1 (by norm_num)).2, (P 2 (by norm_num)).2,
    (P 3 (by norm_num)).2, (P 4 (by norm_num)).2, (P 5 (by norm_num)).2, (P 6 (by norm_num)).2, (P 7 (by norm_num)).2]
  norm_num

end Fixed

end CWFlow.Hairclip.Step3.SA.D1.PW1
