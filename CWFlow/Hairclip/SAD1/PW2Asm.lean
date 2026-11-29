import CWFlow.Hairclip.SAD1.PW2Rate
import CWFlow.Hairclip.SAD1.PW1Main

/-!
# D1_L2 (fork M): piece calculus for the assembly of `PW2` (level 2)

Records `writeup/lean_wp/D1_L2/` (LOG_M.md). New file. Level-2 analogue of `PW1Asm.lean` and of the equalities in
`PW1Main.lean`:

* `fCL`, `fCS`: the integrands of `L4Spec2` and `S33Spec`; on every open piece they equal a continuous function
  (`fCL_eqOn`, `fCS_eqOn`: `W2f, W3f` constant per box, `Wsf` with its `[50, 60]` rise), so they are interval integrable and
  split over the eight pieces (`fCL_split`, `fCS_split`);
* `piece_base2`: the base part of a piece from the pointwise `BaseSpec2` bound, `a_min ≤ A₂`, `W2 = W2f`, `W3 = W3f`,
  `Ws ≤ Wsf`;
* `piece_Y2`: the `Ỹ` part of a piece (unit densities `Y2, Y3, U` summed over `L⁴` and S33);
* `XA2_eq`, `fT4_mid`, `rampCS23_eq`, `rampC3_eq`, `inflow_le2`, `piece_Q2`, `cut_zero2`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW2.M

open Cut (epsF om rem1 rem2 tin tout XiJ)
open PW0 (Pp Pp_mono Pp_range lg Th Th_nonneg K0 cz core_cut lo_lt_l28 l28_lt_hi zeq ramp_sub exp_cont_ramp)
open PW1 (fT fW cont_fT cont_fW ii_eqOn split8' int_mono_Ioo)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700
local notation "l28" => Real.log 28
local notation "l350" => Real.log 350

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

/-- The `L⁴` class integrand (`L4Spec2`). -/
def fCL (B : BSData) (τ' τ s : ℝ) : ℝ :=
  Th s * (W2f s * |zJ B τ' τ 2 s| ^ 3 + W3f s * (zJ B τ' τ 2 s ^ 2 * |zJ B τ' τ 3 s|))
/-- The S33 class integrand (`S33Spec`). -/
def fCS (B : BSData) (τ' τ s : ℝ) : ℝ := Th s * (Wsf s * (|zJ B τ' τ 2 s| * zJ B τ' τ 3 s ^ 2))
/-- The unit output densities `Θ(Y2 z₂² + Y3 z₃² + U z₄²)`. -/
def fL2 (Y2 Y3 U : ℝ → ℝ) (B : BSData) (τ' τ s : ℝ) : ℝ :=
  Th s * (Y2 s * zJ B τ' τ 2 s ^ 2 + Y3 s * zJ B τ' τ 3 s ^ 2 + U s * zJ B τ' τ 4 s ^ 2)

/-- Box weights per piece index. -/
def W2k (k : ℕ) : ℝ := if k < 4 then W2C else if k < 7 then W2S else W2O
def W3k (k : ℕ) : ℝ := if k < 4 then W3C else if k < 7 then W3S else W3O
/-- The S33 weight per piece index (continuous on the closed piece). -/
def wsk (k : ℕ) (s : ℝ) : ℝ :=
  if k < 3 then WsC else if k = 3 then WsC + (WsS - WsC) * LemmaO.sstep (t5060 s) else if k < 7 then WsS else WsO

theorem continuous_wsk (k : ℕ) : Continuous (wsk k) := by
  unfold wsk
  split_ifs
  · exact continuous_const
  · have : Continuous t5060 := by unfold t5060; fun_prop
    exact continuous_const.add (continuous_const.mul (LemmaO.contDiff_sstep.continuous.comp this))
  · exact continuous_const
  · exact continuous_const

theorem fCL_eqOn {τ : ℝ} (k : ℕ) (hk : k < 8) :
    EqOn (fCL B τ' τ) (fun s => Th s * (W2k k * |zJ B τ' τ 2 s| ^ 3 + W3k k * (zJ B τ' τ 2 s ^ 2 * |zJ B τ' τ 3 s|)))
      (Ioo (Pp k) (Pp (k + 1))) := by
  have l50 : Real.log 50 < Real.log 60 := Real.log_lt_log (by norm_num) (by norm_num)
  have l350' : Real.log 250 < l350 := Real.log_lt_log (by norm_num) (by norm_num)
  have c60 : ∀ {a : ℝ}, 0 < a → a ≤ 60 → Real.log a ≤ Real.log 60 := fun ha h => lg ha h
  intro s hs
  simp only [Pp] at hs
  interval_cases k
  · have : s < Real.log 60 := hs.2.trans_le (c60 (by norm_num) (by norm_num))
    simp only [fCL, W2f, W3f, W2k, W3k, this, if_true]; norm_num
  · have : s < Real.log 60 := hs.2.trans_le (c60 (by norm_num) (by norm_num))
    simp only [fCL, W2f, W3f, W2k, W3k, this, if_true]; norm_num
  · have : s < Real.log 60 := hs.2.trans l50
    simp only [fCL, W2f, W3f, W2k, W3k, this, if_true]; norm_num
  · have : s < Real.log 60 := hs.2
    simp only [fCL, W2f, W3f, W2k, W3k, this, if_true]; norm_num
  · have a : ¬ s < Real.log 60 := not_lt.2 hs.1.le
    have b : s < l350 := hs.2.trans (Real.log_lt_log (by norm_num) (by norm_num))
    simp only [fCL, W2f, W3f, W2k, W3k, a, b, if_false, if_true]; norm_num
  · have a : ¬ s < Real.log 60 := not_lt.2 ((lg (by norm_num) (by norm_num) : Real.log 60 ≤ Real.log 175).trans hs.1.le)
    have b : s < l350 := hs.2.trans l350'
    simp only [fCL, W2f, W3f, W2k, W3k, a, b, if_false, if_true]; norm_num
  · have a : ¬ s < Real.log 60 := not_lt.2 ((lg (by norm_num) (by norm_num) : Real.log 60 ≤ Real.log 250).trans hs.1.le)
    have b : s < l350 := hs.2
    simp only [fCL, W2f, W3f, W2k, W3k, a, b, if_false, if_true]; norm_num
  · have a : ¬ s < Real.log 60 := not_lt.2 ((lg (by norm_num) (by norm_num) : Real.log 60 ≤ l350).trans hs.1.le)
    have b : ¬ s < l350 := not_lt.2 hs.1.le
    simp only [fCL, W2f, W3f, W2k, W3k, a, b, if_false]; norm_num

theorem fCS_eqOn {τ : ℝ} (k : ℕ) (hk : k < 8) :
    EqOn (fCS B τ' τ) (fun s => Th s * (wsk k s * (|zJ B τ' τ 2 s| * zJ B τ' τ 3 s ^ 2))) (Ioo (Pp k) (Pp (k + 1))) := by
  have L : ∀ {a b : ℝ}, 0 < a → a ≤ b → Real.log a ≤ Real.log b := fun ha hab => lg ha hab
  intro s hs
  simp only [Pp] at hs
  interval_cases k
  · have : s < Real.log 50 := hs.2.trans_le (L (by norm_num) (by norm_num))
    simp only [fCS, Wsf, wsk, this, if_true]; norm_num
  · have : s < Real.log 50 := hs.2.trans_le (L (by norm_num) (by norm_num))
    simp only [fCS, Wsf, wsk, this, if_true]; norm_num
  · have : s < Real.log 50 := hs.2
    simp only [fCS, Wsf, wsk, this, if_true]; norm_num
  · have a : ¬ s < Real.log 50 := not_lt.2 hs.1.le
    have b : s < Real.log 60 := hs.2
    simp only [fCS, Wsf, wsk, a, b, if_false, if_true]; norm_num
  · have a : ¬ s < Real.log 50 := not_lt.2 ((L (by norm_num) (by norm_num) : Real.log 50 ≤ Real.log 60).trans hs.1.le)
    have a' : ¬ s < Real.log 60 := not_lt.2 hs.1.le
    have b : s < l350 := hs.2.trans (Real.log_lt_log (by norm_num) (by norm_num))
    simp only [fCS, Wsf, wsk, a, a', b, if_false, if_true]; norm_num
  · have a : ¬ s < Real.log 50 := not_lt.2 ((L (by norm_num) (by norm_num) : Real.log 50 ≤ Real.log 175).trans hs.1.le)
    have a' : ¬ s < Real.log 60 := not_lt.2 ((L (by norm_num) (by norm_num) : Real.log 60 ≤ Real.log 175).trans hs.1.le)
    have b : s < l350 := hs.2.trans (Real.log_lt_log (by norm_num) (by norm_num))
    simp only [fCS, Wsf, wsk, a, a', b, if_false, if_true]; norm_num
  · have a : ¬ s < Real.log 50 := not_lt.2 ((L (by norm_num) (by norm_num) : Real.log 50 ≤ Real.log 250).trans hs.1.le)
    have a' : ¬ s < Real.log 60 := not_lt.2 ((L (by norm_num) (by norm_num) : Real.log 60 ≤ Real.log 250).trans hs.1.le)
    have b : s < l350 := hs.2
    simp only [fCS, Wsf, wsk, a, a', b, if_false, if_true]; norm_num
  · have a : ¬ s < Real.log 50 := not_lt.2 ((L (by norm_num) (by norm_num) : Real.log 50 ≤ l350).trans hs.1.le)
    have a' : ¬ s < Real.log 60 := not_lt.2 ((L (by norm_num) (by norm_num) : Real.log 60 ≤ l350).trans hs.1.le)
    have b : ¬ s < l350 := not_lt.2 hs.1.le
    simp only [fCS, Wsf, wsk, a, a', b, if_false]; norm_num

section Fixed

variable (h : SAHypT S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ')
include h hlt hτ

theorem fCL_piece (k : ℕ) (hk : k < 8) : IntervalIntegrable (fCL B τ' τ) volume (Pp k) (Pp (k + 1)) := by
  have hs : Icc (Pp k) (Pp (k + 1)) ⊆ Icc lo hi := Icc_subset_Icc (Pp_range k hk.le).1 (Pp_range (k + 1) hk).2
  have c2 := (cz h hlt hτ 2).mono hs; have c3 := (cz h hlt hτ 3).mono hs
  have cg : ContinuousOn (fun s => Th s * (W2k k * |zJ B τ' τ 2 s| ^ 3 + W3k k * (zJ B τ' τ 2 s ^ 2 * |zJ B τ' τ 3 s|)))
      (Icc (Pp k) (Pp (k + 1))) :=
    PW0.continuous_Th.continuousOn.mul ((continuousOn_const.mul (c2.abs.pow 3)).add
      (continuousOn_const.mul ((c2.pow 2).mul c3.abs)))
  exact (ii_eqOn (Pp_mono k hk) cg (fCL_eqOn k hk)).1

theorem fCS_piece (k : ℕ) (hk : k < 8) : IntervalIntegrable (fCS B τ' τ) volume (Pp k) (Pp (k + 1)) := by
  have hs : Icc (Pp k) (Pp (k + 1)) ⊆ Icc lo hi := Icc_subset_Icc (Pp_range k hk.le).1 (Pp_range (k + 1) hk).2
  have c2 := (cz h hlt hτ 2).mono hs; have c3 := (cz h hlt hτ 3).mono hs
  have cg : ContinuousOn (fun s => Th s * (wsk k s * (|zJ B τ' τ 2 s| * zJ B τ' τ 3 s ^ 2))) (Icc (Pp k) (Pp (k + 1))) :=
    PW0.continuous_Th.continuousOn.mul ((continuous_wsk k).continuousOn.mul (c2.abs.mul (c3.pow 2)))
  exact (ii_eqOn (Pp_mono k hk) cg (fCS_eqOn k hk)).1

theorem fCL_split :
    (∫ s in lo..hi, fCL B τ' τ s) = (∫ s in Pp 0..Pp 1, fCL B τ' τ s) + (∫ s in Pp 1..Pp 2, fCL B τ' τ s)
      + (∫ s in Pp 2..Pp 3, fCL B τ' τ s) + (∫ s in Pp 3..Pp 4, fCL B τ' τ s) + (∫ s in Pp 4..Pp 5, fCL B τ' τ s)
      + (∫ s in Pp 5..Pp 6, fCL B τ' τ s) + (∫ s in Pp 6..Pp 7, fCL B τ' τ s) + (∫ s in Pp 7..Pp 8, fCL B τ' τ s) :=
  (split8' fun k hk => fCL_piece h hlt hτ k hk).2

theorem fCS_split :
    (∫ s in lo..hi, fCS B τ' τ s) = (∫ s in Pp 0..Pp 1, fCS B τ' τ s) + (∫ s in Pp 1..Pp 2, fCS B τ' τ s)
      + (∫ s in Pp 2..Pp 3, fCS B τ' τ s) + (∫ s in Pp 3..Pp 4, fCS B τ' τ s) + (∫ s in Pp 4..Pp 5, fCS B τ' τ s)
      + (∫ s in Pp 5..Pp 6, fCS B τ' τ s) + (∫ s in Pp 6..Pp 7, fCS B τ' τ s) + (∫ s in Pp 7..Pp 8, fCS B τ' τ s) :=
  (split8' fun k hk => fCS_piece h hlt hτ k hk).2

/-- **Base part of a piece** at level 2. -/
theorem piece_base2 {p q YC0 YC1 YC2 YC3 U W2 W3 Ws am : ℝ} (hpq : p ≤ q) (hp : lo ≤ p) (hq : q ≤ hi)
    (hbc : ContinuousOn (bQ2 B τ' τ) (Icc lo hi))
    (hb : ∀ s ∈ Ioo p q, bQ2 B τ' τ s ≤ Th s * (YC0 * zJ B τ' τ 0 s ^ 2 + YC1 * zJ B τ' τ 1 s ^ 2
          + YC2 * zJ B τ' τ 2 s ^ 2 + YC3 * zJ B τ' τ 3 s ^ 2 - (2 * aJ B τ 2 0 s - U) * zJ B τ' τ 4 s ^ 2)
        + Th s * (W2 * |zJ B τ' τ 2 s| ^ 3 + W3 * (zJ B τ' τ 2 s ^ 2 * |zJ B τ' τ 3 s|)
          + Ws * (|zJ B τ' τ 2 s| * zJ B τ' τ 3 s ^ 2)))
    (ham : ∀ s ∈ Ioo p q, am ≤ aJ B τ 2 0 s)
    (hW : ∀ s ∈ Ioo p q, W2 = W2f s ∧ W3 = W3f s ∧ Ws ≤ Wsf s)
    (iCL : IntervalIntegrable (fCL B τ' τ) volume p q) (iCS : IntervalIntegrable (fCS B τ' τ) volume p q) :
    (∫ s in p..q, bQ2 B τ' τ s)
      ≤ YC0 * (∫ s in p..q, fT B τ' τ 0 s) + YC1 * (∫ s in p..q, fT B τ' τ 1 s) + YC2 * (∫ s in p..q, fT B τ' τ 2 s)
        + YC3 * (∫ s in p..q, fT B τ' τ 3 s) - (2 * am - U) * (∫ s in p..q, fT B τ' τ 4 s)
        + (∫ s in p..q, fCL B τ' τ s) + (∫ s in p..q, fCS B τ' τ s) := by
  have i0 := (cont_fT h hlt hτ 0 hp hq).intervalIntegrable_of_Icc (μ := volume) hpq
  have i1 := (cont_fT h hlt hτ 1 hp hq).intervalIntegrable_of_Icc (μ := volume) hpq
  have i2 := (cont_fT h hlt hτ 2 hp hq).intervalIntegrable_of_Icc (μ := volume) hpq
  have i3 := (cont_fT h hlt hτ 3 hp hq).intervalIntegrable_of_Icc (μ := volume) hpq
  have i4 := (cont_fT h hlt hτ 4 hp hq).intervalIntegrable_of_Icc (μ := volume) hpq
  set F1 : ℝ → ℝ := fun s => YC0 * fT B τ' τ 0 s with hF1
  set F2 : ℝ → ℝ := fun s => F1 s + YC1 * fT B τ' τ 1 s with hF2
  set F3 : ℝ → ℝ := fun s => F2 s + YC2 * fT B τ' τ 2 s with hF3
  set F4 : ℝ → ℝ := fun s => F3 s + YC3 * fT B τ' τ 3 s with hF4
  set F5 : ℝ → ℝ := fun s => F4 s - (2 * am - U) * fT B τ' τ 4 s with hF5
  set F6 : ℝ → ℝ := fun s => F5 s + fCL B τ' τ s with hF6
  have j1 : IntervalIntegrable F1 volume p q := i0.const_mul _
  have j2 : IntervalIntegrable F2 volume p q := j1.add (i1.const_mul _)
  have j3 : IntervalIntegrable F3 volume p q := j2.add (i2.const_mul _)
  have j4 : IntervalIntegrable F4 volume p q := j3.add (i3.const_mul _)
  have j5 : IntervalIntegrable F5 volume p q := j4.sub (i4.const_mul _)
  have j6 : IntervalIntegrable F6 volume p q := j5.add iCL
  have e1 : (∫ s in p..q, F1 s) = YC0 * ∫ s in p..q, fT B τ' τ 0 s := intervalIntegral.integral_const_mul _ _
  have e2 : (∫ s in p..q, F2 s) = (∫ s in p..q, F1 s) + YC1 * ∫ s in p..q, fT B τ' τ 1 s := by
    rw [hF2, intervalIntegral.integral_add j1 (i1.const_mul _)]; simp only [intervalIntegral.integral_const_mul]
  have e3 : (∫ s in p..q, F3 s) = (∫ s in p..q, F2 s) + YC2 * ∫ s in p..q, fT B τ' τ 2 s := by
    rw [hF3, intervalIntegral.integral_add j2 (i2.const_mul _)]; simp only [intervalIntegral.integral_const_mul]
  have e4 : (∫ s in p..q, F4 s) = (∫ s in p..q, F3 s) + YC3 * ∫ s in p..q, fT B τ' τ 3 s := by
    rw [hF4, intervalIntegral.integral_add j3 (i3.const_mul _)]; simp only [intervalIntegral.integral_const_mul]
  have e5 : (∫ s in p..q, F5 s) = (∫ s in p..q, F4 s) - (2 * am - U) * ∫ s in p..q, fT B τ' τ 4 s := by
    rw [hF5, intervalIntegral.integral_sub j4 (i4.const_mul _)]; simp only [intervalIntegral.integral_const_mul]
  have e6 : (∫ s in p..q, F6 s) = (∫ s in p..q, F5 s) + ∫ s in p..q, fCL B τ' τ s := by
    rw [hF6, intervalIntegral.integral_add j5 iCL]
  have e7 : (∫ s in p..q, (F6 s + fCS B τ' τ s)) = (∫ s in p..q, F6 s) + ∫ s in p..q, fCS B τ' τ s :=
    intervalIntegral.integral_add j6 iCS
  have e : YC0 * (∫ s in p..q, fT B τ' τ 0 s) + YC1 * (∫ s in p..q, fT B τ' τ 1 s)
        + YC2 * (∫ s in p..q, fT B τ' τ 2 s) + YC3 * (∫ s in p..q, fT B τ' τ 3 s)
        - (2 * am - U) * (∫ s in p..q, fT B τ' τ 4 s)
        + (∫ s in p..q, fCL B τ' τ s) + (∫ s in p..q, fCS B τ' τ s) = ∫ s in p..q, (F6 s + fCS B τ' τ s) := by
    rw [e7, e6, e5, e4, e3, e2, e1]
  rw [e]
  refine int_mono_Ioo hpq ((hbc.mono (Icc_subset_Icc hp hq)).intervalIntegrable_of_Icc hpq) (j6.add iCS) fun s hs => ?_
  refine (hb s hs).trans ?_
  obtain ⟨w2, w3, ws⟩ := hW s hs
  have hT := Th_nonneg s
  have A := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ham s hs)
    (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg (zJ B τ' τ 4 s))) hT
  have Bs := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ws
    (mul_nonneg (abs_nonneg (zJ B τ' τ 2 s)) (sq_nonneg (zJ B τ' τ 3 s)))) hT
  simp only [hF6, hF5, hF4, hF3, hF2, hF1, fT, fCL, fCS, ← w2, ← w3]
  nlinarith

/-- **`Ỹ` part of a piece** at level 2: `YC₃∫Θz₃² + ∫Θ(Y2 z₂² + Y3 z₃² + U z₄²) ≤ ∫ΘỸz₃² + A2∫Θz₂² + Uk∫Θz₄²`. -/
theorem piece_Y2 {Y2 Y3 U : ℝ → ℝ} {p q YC3 A2 Uk : ℝ} (hpq : p ≤ q) (hp : lo ≤ p) (hq : q ≤ hi)
    (hLi : IntervalIntegrable (fL2 Y2 Y3 U B τ' τ) volume p q)
    (hY : ∀ s ∈ Ioo p q, YC3 + Y3 s ≤ YL s) (hA : ∀ s ∈ Ioo p q, Y2 s ≤ A2) (hU : ∀ s ∈ Ioo p q, U s ≤ Uk) :
    YC3 * (∫ s in p..q, fT B τ' τ 3 s) + (∫ s in p..q, fL2 Y2 Y3 U B τ' τ s)
      ≤ (∫ s in p..q, fY2 B τ' τ s) + A2 * (∫ s in p..q, fT B τ' τ 2 s) + Uk * ∫ s in p..q, fT B τ' τ 4 s := by
  have i2 : IntervalIntegrable (fun s => A2 * fT B τ' τ 2 s) volume p q :=
    (continuousOn_const.mul (cont_fT h hlt hτ 2 hp hq)).intervalIntegrable_of_Icc hpq
  have i3 : IntervalIntegrable (fun s => YC3 * fT B τ' τ 3 s) volume p q :=
    (continuousOn_const.mul (cont_fT h hlt hτ 3 hp hq)).intervalIntegrable_of_Icc hpq
  have i4 : IntervalIntegrable (fun s => Uk * fT B τ' τ 4 s) volume p q :=
    (continuousOn_const.mul (cont_fT h hlt hτ 4 hp hq)).intervalIntegrable_of_Icc hpq
  have iY := (cont_fY2 h hlt hτ hp hq).intervalIntegrable_of_Icc (μ := volume) hpq
  have e1 : YC3 * (∫ s in p..q, fT B τ' τ 3 s) + (∫ s in p..q, fL2 Y2 Y3 U B τ' τ s)
      = ∫ s in p..q, (YC3 * fT B τ' τ 3 s + fL2 Y2 Y3 U B τ' τ s) := by
    rw [intervalIntegral.integral_add i3 hLi, intervalIntegral.integral_const_mul]
  have e2 : (∫ s in p..q, fY2 B τ' τ s) + A2 * (∫ s in p..q, fT B τ' τ 2 s) + Uk * (∫ s in p..q, fT B τ' τ 4 s)
      = ∫ s in p..q, (fY2 B τ' τ s + A2 * fT B τ' τ 2 s + Uk * fT B τ' τ 4 s) := by
    rw [intervalIntegral.integral_add (iY.add i2) i4, intervalIntegral.integral_add iY i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [e1, e2]
  refine int_mono_Ioo hpq (i3.add hLi) ((iY.add i2).add i4) fun s hs => ?_
  have hT := Th_nonneg s
  have a := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hY s hs) (sq_nonneg (zJ B τ' τ 3 s))) hT
  have b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hA s hs) (sq_nonneg (zJ B τ' τ 2 s))) hT
  have c := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hU s hs) (sq_nonneg (zJ B τ' τ 4 s))) hT
  simp only [fT, fL2, fY2]
  nlinarith

theorem XA2_eq : XA B 2 τ = ∫ s in l28..l350, SA.epsOm s * zJ B τ' τ 4 s ^ 2 := by
  unfold XA Xd
  refine intervalIntegral.integral_congr_Ioo_of_le (lg (by norm_num) (by norm_num)) fun s hs => ?_
  have hs' : s ∈ Ioo lo hi := ⟨(lo_lt_l28).trans hs.1, hs.2.trans (Real.log_lt_log (by norm_num) (by norm_num))⟩
  simp only [Fin.isValue, zeq h hlt hτ hs']
  norm_num

theorem fT4_mid {p q : ℝ} (hpq : p ≤ q) (hp : l28 ≤ p) (hq : q ≤ l350) :
    (∫ s in p..q, fT B τ' τ 4 s) = ∫ s in p..q, SA.epsOm s * zJ B τ' τ 4 s ^ 2 := by
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le hpq] at hs
  obtain ⟨-, -, -, hw, -, -⟩ := Cut.rem_core (hp.trans hs.1) (hs.2.trans hq)
  simp only [fT, Th, hw, SA.epsOm, NumD1.om_eq, epsF]

theorem rampCS23_eq (F : ℝ → ℝ) :
    Asm1.rampCS2 B F 2 3 τ = ∫ s in lo..l28, F (Real.exp s) * |zJ B τ' τ 2 s * zJ B τ' τ 3 s| := by
  unfold Asm1.rampCS2
  exact intervalIntegral.integral_congr_Ioo_of_le lo_lt_l28.le fun s hs => by
    simp only [zeq h hlt hτ (ramp_sub hs) 2, zeq h hlt hτ (ramp_sub hs) 3]

theorem rampC3_eq (F : ℝ → ℝ) :
    Asm2.rampC3 B F τ = ∫ s in lo..l28, F (Real.exp s) * |zJ B τ' τ 2 s| ^ 3 := by
  unfold Asm2.rampC3
  exact intervalIntegral.integral_congr_Ioo_of_le lo_lt_l28.le fun s hs => by
    simp only [zeq h hlt hτ (ramp_sub hs) 2]

theorem inflow_le2 :
    (∫ s in lo..l28, Cut.om s * Cut.rem1 s * zJ B τ' τ 2 s ^ 2)
      ≤ ∫ s in lo..l28, Asm0.Finf (Real.exp s) * zJ B τ' τ 2 s ^ 2 := by
  have hsub : Icc lo l28 ⊆ Icc lo hi := Icc_subset_Icc le_rfl l28_lt_hi.le
  have cz1 := (cz h hlt hτ 2).mono hsub
  have cr : Continuous Cut.rem1 := by
    unfold Cut.rem1; exact (continuous_const.mul Cut.continuous_eta).mul Cut.continuous_eta1
  have c1 : ContinuousOn (fun s => Cut.om s * Cut.rem1 s * zJ B τ' τ 2 s ^ 2) (Icc lo l28) :=
    ((Cut.continuous_om.mul cr).continuousOn).mul (cz1.pow 2)
  have c2 : ContinuousOn (fun s => Asm0.Finf (Real.exp s) * zJ B τ' τ 2 s ^ 2) (Icc lo l28) :=
    (exp_cont_ramp Asm0.Finf_cont).mul (cz1.pow 2)
  refine intervalIntegral.integral_mono_on_of_le_Ioo lo_lt_l28.le (c1.intervalIntegrable_of_Icc lo_lt_l28.le)
    (c2.intervalIntegrable_of_Icc lo_lt_l28.le) fun s hs => ?_
  have ht : tin s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (PW0.tin_mem hs)
  have e := NumD1.dS2_eq ht
  rw [PW0.sR_tin] at e
  have hF : Asm0.Finf (Real.exp s) = |Cut.rem1 s * Cut.om s| := by
    simp only [Asm0.Finf, PW0.tOfR_exp, e, NumD1.om_eq]
  rw [hF]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [mul_comm]; exact le_abs_self _

theorem piece_Q2 {p q : ℝ} (hpq : p ≤ q) (hp : lo ≤ p) (hq : q ≤ hi)
    (hQi : IntervalIntegrable (Qs2 B τ' τ) volume lo hi) (hbc : ContinuousOn (bQ2 B τ' τ) (Icc lo hi)) :
    IntervalIntegrable (cQ2 B τ' τ) volume p q ∧
      (∫ s in p..q, Qs2 B τ' τ s) = (∫ s in p..q, bQ2 B τ' τ s) + ∫ s in p..q, cQ2 B τ' τ s := by
  have iQ : IntervalIntegrable (Qs2 B τ' τ) volume p q :=
    hQi.mono_set (by rw [uIcc_of_le Cut.lohi, uIcc_of_le hpq]; exact Icc_subset_Icc hp hq)
  have ib : IntervalIntegrable (bQ2 B τ' τ) volume p q :=
    (hbc.mono (Icc_subset_Icc hp hq)).intervalIntegrable_of_Icc hpq
  have ec : cQ2 B τ' τ = fun s => Qs2 B τ' τ s - bQ2 B τ' τ s := by funext s; simp only [Qs2]; ring
  have ic : IntervalIntegrable (cQ2 B τ' τ) volume p q := by rw [ec]; exact iQ.sub ib
  refine ⟨ic, ?_⟩
  rw [← intervalIntegral.integral_add ib ic]
  rfl

theorem cut_zero2 {p q : ℝ} (hpq : p ≤ q) (hp : l28 ≤ p) (hq : q ≤ l350) : (∫ s in p..q, cQ2 B τ' τ s) = 0 := by
  rw [show (0 : ℝ) = ∫ s in p..q, (0 : ℝ) by simp]
  refine intervalIntegral.integral_congr_Ioo_of_le hpq fun s hs => ?_
  obtain ⟨r1, r2, r3⟩ := core_cut (hp.trans hs.1.le) (hs.2.le.trans hq)
  simp [cQ2, cutQ2, r1, r2, r3]

end Fixed

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.M.piece_base2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms piece_base2
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.M.piece_Y2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms piece_Y2
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.M.fCS_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fCS_split

end CWFlow.Hairclip.Step3.SA.D1.PW2.M
