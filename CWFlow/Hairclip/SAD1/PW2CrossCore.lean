import CWFlow.Hairclip.SAD1.Cutoff
import CWFlow.Hairclip.SA.Consts
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# WP23b_X: the `c_ss` cross term at level 2 (review `R_L2S` R-1, route (a)) — the analytic core

Records `writeup/lean_wp/WP23b_X/`. New file. Review `lean_wp/R_L2S/REVIEW_L2S.md` §1.

For `z₁, z₂` continuous on `[ln 14, ln 700]` with `z₁′ = z₂` on the interior (`cross_core`):

`2ā ∫_{ln14}^{ln700} wA e^{−s}|z₁z₂| ≤ (ā/14)∫_{ln14}^{ln700} wA z₂² + KX2 ∫_{ln14}^{ln28} wA z₂² + KX1 ∫_{ln14}^{ln28} wA z₁²`,

`KX2 = 4ā/19`, `KX1 = ā(1/14 + 15/(19 ln 2))`. Proof (review §1): AM–GM `2|z₁z₂| ≤ z₁² + z₂²`; on the core/outer part
`[ln 28, ln 700]` the `z₁²` piece is `∫ H z₁²` with `H = 28 e^{−2s} ζ η_o²`, `ζ = S(2t_in − 1)`, and the Hardy step
(`hardy`: one IBP, `H(ln 14) = 0 = H(ln 700)`, `(η_o²)′ ≤ 0`) gives `∫H z₁² ≤ ∫ 28e^{−2s}ζ′η_o² z₁² + ∫H z₂²`; `ζ′` lives on
`J = [ln 14√2, ln 28]`, where `η_in ≥ S(½) = ½`, `e^{−s} ≤ 1/19`, `S′ ≤ 15/8`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.Cross

open Cut (tin tout eta om wA_eq tin_ge_one sstep_ge_one sstep1_ge_one sstep_le_zero sstep1_le_zero log2_pos)
open LemmaO (sstep sstep1 hasDerivAt_sstep continuous_sstep1 sstep_nonneg sstep_le_one sstep1_nonneg sstep1_le)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700
local notation "l28" => Real.log 28

/-- `KX2 = 4ā/19`. -/
def KX2 : ℝ := 4 * abar / 19
/-- `KX1 = ā(1/14 + 15/(19 ln 2))`. -/
def KX1 : ℝ := abar * (1 / 14 + 15 / (19 * Real.log 2))

/-- `ζ = S(2 t_in − 1)`. -/
def zst (s : ℝ) : ℝ := sstep (2 * tin s - 1)
/-- `ζ′`. -/
def zst1 (s : ℝ) : ℝ := sstep1 (2 * tin s - 1) * (2 / Real.log 2)
/-- `η_o = 1 − S(t′)`. -/
def eo (s : ℝ) : ℝ := 1 - sstep (tout s)
/-- `η_o′`. -/
def eo1 (s : ℝ) : ℝ := -(sstep1 (tout s) / Real.log 2)
/-- The Hardy weight `H = 28 e^{−2s} ζ η_o²` (`h̃ = ā H`). -/
def Hh (s : ℝ) : ℝ := 28 * Real.exp (-s) ^ 2 * zst s * eo s ^ 2
/-- `H′`. -/
def HhD (s : ℝ) : ℝ :=
  28 * Real.exp (-s) ^ 2 * (-2 * zst s * eo s ^ 2 + zst1 s * eo s ^ 2 + zst s * (2 * eo s * eo1 s))
/-- The Hardy source density `28 e^{−2s} ζ′ η_o²`. -/
def Kz (s : ℝ) : ℝ := 28 * Real.exp (-s) ^ 2 * zst1 s * eo s ^ 2

theorem continuous_tin : Continuous tin := by unfold tin; fun_prop
theorem continuous_tout : Continuous tout := by unfold tout; fun_prop
theorem continuous_sstep : Continuous sstep := LemmaO.contDiff_sstep.continuous

theorem continuous_Hh : Continuous Hh := by
  have := continuous_sstep; have := continuous_tin; have := continuous_tout
  unfold Hh zst eo; fun_prop
theorem continuous_Kz : Continuous Kz := by
  have := continuous_sstep1; have := continuous_tin; have := continuous_tout; have := continuous_sstep
  unfold Kz zst1 eo; fun_prop
theorem continuous_HhD : Continuous HhD := by
  have := continuous_sstep1; have := continuous_tin; have := continuous_tout; have := continuous_sstep
  unfold HhD zst zst1 eo eo1; fun_prop

theorem hasDerivAt_Hh (s : ℝ) : HasDerivAt Hh (HhD s) s := by
  have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-s) * (-1)) s := (hasDerivAt_neg s).exp
  have ht : HasDerivAt tin (1 / Real.log 2) s := Cut.hasDerivAt_tin s
  have ht' : HasDerivAt tout (1 / Real.log 2) s := Cut.hasDerivAt_tout s
  have hz : HasDerivAt zst (sstep1 (2 * tin s - 1) * (2 * (1 / Real.log 2))) s :=
    (hasDerivAt_sstep (2 * tin s - 1)).comp s ((ht.const_mul 2).sub_const 1)
  have ho : HasDerivAt eo (-(sstep1 (tout s) * (1 / Real.log 2))) s :=
    ((hasDerivAt_sstep (tout s)).comp s ht').const_sub 1
  have h := (((he.pow 2).const_mul 28).mul hz).mul (ho.pow 2)
  refine h.congr_deriv ?_
  simp only [HhD, zst1, eo1, Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat]
  ring

theorem tin_l28 : tin l28 = 1 := by
  have : Real.log 28 = Real.log 14 + Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  simp only [tin, this, add_sub_cancel_left, div_self log2_pos.ne']

theorem Hh_lo : Hh lo = 0 := by
  simp only [Hh, zst, Cut.tin_14]
  rw [sstep_le_zero (by norm_num)]; ring

theorem Hh_hi : Hh hi = 0 := by
  simp only [Hh, eo, Cut.tout_700, Cut.sstep_one]; ring

theorem lo_le_l28 : lo ≤ l28 := Real.log_le_log (by norm_num) (by norm_num)
theorem l28_le_hi : l28 ≤ hi := Real.log_le_log (by norm_num) (by norm_num)
theorem lo_le_hi : lo ≤ hi := lo_le_l28.trans l28_le_hi

theorem eo_nonneg (s : ℝ) : 0 ≤ eo s := by unfold eo; linarith [sstep_le_one (tout s)]
theorem eo1_nonpos (s : ℝ) : eo1 s ≤ 0 := by
  unfold eo1; have := sstep1_nonneg (tout s); have := log2_pos
  rw [neg_nonpos]; positivity
theorem zst_nonneg (s : ℝ) : 0 ≤ zst s := sstep_nonneg _
theorem Hh_nonneg (s : ℝ) : 0 ≤ Hh s := by
  unfold Hh; have := zst_nonneg s; positivity

/-! ### The Hardy step -/

/-- **Hardy step** (review §1): `∫ H z₁² ≤ ∫ 28e^{−2s}ζ′η_o² z₁² + ∫ H z₂²` on `[ln 14, ln 700]`. -/
theorem hardy {z1 z2 : ℝ → ℝ} (c1 : ContinuousOn z1 (Icc lo hi)) (c2 : ContinuousOn z2 (Icc lo hi))
    (d : ∀ s ∈ Ioo lo hi, HasDerivAt z1 (z2 s) s) :
    (∫ s in lo..hi, Hh s * z1 s ^ 2) ≤ (∫ s in lo..hi, Kz s * z1 s ^ 2) + ∫ s in lo..hi, Hh s * z2 s ^ 2 := by
  have hab := lo_le_hi
  have hF : ∀ x ∈ Ioo lo hi, HasDerivAt (fun x => Hh x * z1 x ^ 2)
      (HhD x * z1 x ^ 2 + Hh x * (2 * z1 x * z2 x)) x := fun x hx => by
    have := (hasDerivAt_Hh x).mul ((d x hx).pow 2)
    exact this.congr_deriv (by simp only [Pi.pow_apply, Nat.cast_ofNat]; ring)
  have cF : ContinuousOn (fun x => Hh x * z1 x ^ 2) (Icc lo hi) := continuous_Hh.continuousOn.mul (c1.pow 2)
  have iF : IntervalIntegrable (fun x => HhD x * z1 x ^ 2 + Hh x * (2 * z1 x * z2 x)) volume lo hi :=
    ((continuous_HhD.continuousOn.mul (c1.pow 2)).add
      (continuous_Hh.continuousOn.mul ((continuousOn_const.mul c1).mul c2))).intervalIntegrable_of_Icc hab
  have h0 := integral_eq_sub_of_hasDerivAt_of_le hab cF hF iF
  rw [Hh_lo, Hh_hi] at h0
  simp only [zero_mul, sub_zero] at h0
  have iA : IntervalIntegrable (fun x => Hh x * z1 x ^ 2) volume lo hi :=
    (continuous_Hh.continuousOn.mul (c1.pow 2)).intervalIntegrable_of_Icc hab
  have iB : IntervalIntegrable (fun x => Kz x * z1 x ^ 2) volume lo hi :=
    (continuous_Kz.continuousOn.mul (c1.pow 2)).intervalIntegrable_of_Icc hab
  have iC : IntervalIntegrable (fun x => Hh x * z2 x ^ 2) volume lo hi :=
    (continuous_Hh.continuousOn.mul (c2.pow 2)).intervalIntegrable_of_Icc hab
  have hle : (∫ x in lo..hi, (HhD x * z1 x ^ 2 + Hh x * (2 * z1 x * z2 x))) + (∫ x in lo..hi, Hh x * z1 x ^ 2)
      ≤ (∫ x in lo..hi, Kz x * z1 x ^ 2) + ∫ x in lo..hi, Hh x * z2 x ^ 2 := by
    rw [← integral_add iF iA, ← integral_add iB iC]
    refine integral_mono_on hab (iF.add iA) (iB.add iC) fun x _ => ?_
    have key : HhD x * z1 x ^ 2 + Hh x * (2 * z1 x * z2 x) + Hh x * z1 x ^ 2
        = (Kz x * z1 x ^ 2 + Hh x * z2 x ^ 2)
          + (56 * Real.exp (-x) ^ 2 * (zst x * (eo x * eo1 x)) * z1 x ^ 2 - Hh x * (z1 x - z2 x) ^ 2) := by
      simp only [HhD, Hh, Kz]; ring
    have p1 : zst x * (eo x * eo1 x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (zst_nonneg x) (mul_nonpos_of_nonneg_of_nonpos (eo_nonneg x) (eo1_nonpos x))
    have p2 : 56 * Real.exp (-x) ^ 2 * (zst x * (eo x * eo1 x)) * z1 x ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) p1) (sq_nonneg _)
    have p3 : 0 ≤ Hh x * (z1 x - z2 x) ^ 2 := mul_nonneg (Hh_nonneg x) (sq_nonneg _)
    rw [key]; linarith
  rw [h0] at hle
  linarith

/-! ### Pointwise facts -/

theorem exp_neg_le_14 {s : ℝ} (hs : lo ≤ s) : Real.exp (-s) ≤ 1 / 14 := by
  have h : Real.exp (-s) ≤ Real.exp (-lo) := Real.exp_le_exp.2 (by linarith)
  have e : Real.exp (-lo) = 1 / 14 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  rwa [e] at h

theorem exp_neg_le_28 {s : ℝ} (hs : l28 ≤ s) : Real.exp (-s) ≤ 1 / 28 := by
  have h : Real.exp (-s) ≤ Real.exp (-l28) := Real.exp_le_exp.2 (by linarith)
  have e : Real.exp (-l28) = 1 / 28 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  rwa [e] at h

/-- On `J` (`t_in ≥ ½`): `e^{−s} ≤ 1/19` (`e^{2s} ≥ 392 > 19²`). -/
theorem exp_neg_le_19 {s : ℝ} (ht : 1 / 2 ≤ tin s) : Real.exp (-s) ≤ 1 / 19 := by
  have L := log2_pos
  have h2s : Real.log 392 ≤ 2 * s := by
    have e : Real.log 392 = 2 * Real.log 14 + Real.log 2 := by
      rw [two_mul, ← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have : 1 / 2 * Real.log 2 ≤ s - Real.log 14 := by
      have := (le_div_iff₀ L).1 ht; linarith
    rw [e]; linarith
  have h392 : (392 : ℝ) ≤ Real.exp s ^ 2 := by
    rw [← Real.exp_nat_mul]; push_cast
    calc (392 : ℝ) = Real.exp (Real.log 392) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.2 h2s
  have hpos := Real.exp_pos s
  have h19 : 19 ≤ Real.exp s := by nlinarith
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h19

/-- `S(t) ≥ ½` for `t ≥ ½`. -/
theorem sstep_ge_half {t : ℝ} (ht : 1 / 2 ≤ t) : 1 / 2 ≤ sstep t := by
  rcases le_total 1 t with h | h
  · rw [sstep_ge_one h]; norm_num
  · simp only [sstep, LemmaO.clamp01_of_mem (by linarith) h, LemmaO.sPoly]
    have q : 0 < 6 * t ^ 4 - 12 * t ^ 3 + 4 * t ^ 2 + 2 * t + 1 := by
      have : 6 * t ^ 4 - 12 * t ^ 3 + 4 * t ^ 2 + 2 * t + 1 = 6 * (t * (t - 1)) ^ 2 + 2 * t * (1 - t) + 1 := by ring
      rw [this]; have : 0 ≤ t * (1 - t) := mul_nonneg (by linarith) (by linarith); nlinarith [sq_nonneg (t * (t - 1))]
    have e : 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5 - 1 / 2 = (2 * t - 1) * (6 * t ^ 4 - 12 * t ^ 3 + 4 * t ^ 2 + 2 * t + 1) / 2 := by
      ring
    have : 0 ≤ (2 * t - 1) * (6 * t ^ 4 - 12 * t ^ 3 + 4 * t ^ 2 + 2 * t + 1) := mul_nonneg (by linarith) q.le
    linarith

/-- `wA = 28 e^{−s} η_in² η_o²`. -/
theorem wA_split (s : ℝ) : wA s = 28 * Real.exp (-s) * sstep (tin s) ^ 2 * eo s ^ 2 := by
  rw [wA_eq]; simp only [om, eta, eo]; ring

/-- Core/outer: `H = e^{−s} wA` on `[ln 28, ∞)`. -/
theorem Hh_core {s : ℝ} (hs : l28 ≤ s) : Hh s = Real.exp (-s) * wA s := by
  have ht := tin_ge_one hs
  rw [wA_split, Hh, zst, sstep_ge_one (by linarith), sstep_ge_one ht]; ring

/-- Core/outer: `Kz = 0` on `[ln 28, ∞)`. -/
theorem Kz_core {s : ℝ} (hs : l28 ≤ s) : Kz s = 0 := by
  have ht := tin_ge_one hs
  rw [Kz, zst1, sstep1_ge_one (by linarith)]; ring

theorem wA_nonneg (s : ℝ) : 0 ≤ wA s := by rw [wA_split]; positivity

/-- Ramp: `H ≤ (4/19) wA`. -/
theorem Hh_ramp (s : ℝ) : Hh s ≤ 4 / 19 * wA s := by
  rw [wA_split]
  have he := Real.exp_pos (-s)
  have ho := sq_nonneg (eo s)
  rcases le_total (tin s) (1 / 2) with h | h
  · rw [Hh, zst, sstep_le_zero (by linarith)]
    have : 0 ≤ 4 / 19 * (28 * Real.exp (-s) * sstep (tin s) ^ 2 * eo s ^ 2) := by positivity
    linarith
  · have e19 := exp_neg_le_19 h
    have hz1 := sstep_le_one (2 * tin s - 1)
    have hz0 := sstep_nonneg (2 * tin s - 1)
    have hη := sstep_ge_half h
    have hη2 : 1 / 4 ≤ sstep (tin s) ^ 2 := by nlinarith
    rw [Hh, zst]
    have a1 : Real.exp (-s) * sstep (2 * tin s - 1) ≤ 1 / 19 := by nlinarith
    have a2 : 28 * Real.exp (-s) ^ 2 * sstep (2 * tin s - 1) * eo s ^ 2
        = 28 * Real.exp (-s) * eo s ^ 2 * (Real.exp (-s) * sstep (2 * tin s - 1)) := by ring
    have a3 : 4 / 19 * (28 * Real.exp (-s) * sstep (tin s) ^ 2 * eo s ^ 2)
        = 28 * Real.exp (-s) * eo s ^ 2 * (4 / 19 * sstep (tin s) ^ 2) := by ring
    rw [a2, a3]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Ramp: `28e^{−2s}ζ′η_o² ≤ (15/(19 ln 2)) wA`. -/
theorem Kz_ramp (s : ℝ) : Kz s ≤ 15 / (19 * Real.log 2) * wA s := by
  rw [wA_split]
  have L := log2_pos
  have he := Real.exp_pos (-s)
  have ho := sq_nonneg (eo s)
  rcases le_total (tin s) (1 / 2) with h | h
  · rw [Kz, zst1, sstep1_le_zero (by linarith)]
    have : 0 ≤ 15 / (19 * Real.log 2) * (28 * Real.exp (-s) * sstep (tin s) ^ 2 * eo s ^ 2) := by positivity
    linarith
  · have e19 := exp_neg_le_19 h
    have hz1 := sstep1_le (2 * tin s - 1)
    have hz0 := sstep1_nonneg (2 * tin s - 1)
    have hη := sstep_ge_half h
    have hη2 : 1 / 4 ≤ sstep (tin s) ^ 2 := by nlinarith
    simp only [LemmaO.S1] at hz1
    rw [Kz, zst1]
    have a1 : Real.exp (-s) * sstep1 (2 * tin s - 1) ≤ 1 / 19 * (15 / 8) := by nlinarith
    have a2 : 28 * Real.exp (-s) ^ 2 * (sstep1 (2 * tin s - 1) * (2 / Real.log 2)) * eo s ^ 2
        = 28 * Real.exp (-s) * eo s ^ 2 * (Real.exp (-s) * sstep1 (2 * tin s - 1) * 2 / Real.log 2) := by
      field_simp
    have a3 : 15 / (19 * Real.log 2) * (28 * Real.exp (-s) * sstep (tin s) ^ 2 * eo s ^ 2)
        = 28 * Real.exp (-s) * eo s ^ 2 * (15 * sstep (tin s) ^ 2 / 19 / Real.log 2) := by
      field_simp
    rw [a2, a3]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_div_iff_of_pos_right L]
    nlinarith

/-! ### The cross-term bound -/

section Core

variable {z1 z2 : ℝ → ℝ}

theorem ii {f : ℝ → ℝ} (hf : ContinuousOn f (Icc lo hi)) {a b : ℝ} (ha : lo ≤ a) (hab : a ≤ b) (hb : b ≤ hi) :
    IntervalIntegrable f volume a b :=
  (hf.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab

/-- **The cross-term bound, unscaled** (`ā` factored out). -/
theorem cross_unit (c1 : ContinuousOn z1 (Icc lo hi)) (c2 : ContinuousOn z2 (Icc lo hi))
    (d : ∀ s ∈ Ioo lo hi, HasDerivAt z1 (z2 s) s) :
    2 * (∫ s in lo..hi, wA s * Real.exp (-s) * |z1 s * z2 s|)
      ≤ 1 / 14 * (∫ s in lo..hi, wA s * z2 s ^ 2) + 4 / 19 * (∫ s in lo..l28, wA s * z2 s ^ 2)
        + (1 / 14 + 15 / (19 * Real.log 2)) * (∫ s in lo..l28, wA s * z1 s ^ 2) := by
  have h1 := lo_le_l28; have h2 := l28_le_hi; have h12 := lo_le_hi
  have cw := continuous_wA.continuousOn (s := Icc lo hi)
  have ce := (Real.continuous_exp.comp continuous_neg).continuousOn (s := Icc lo hi)
  have cH := continuous_Hh.continuousOn (s := Icc lo hi)
  have cK := continuous_Kz.continuousOn (s := Icc lo hi)
  -- functions
  have cf : ContinuousOn (fun s => wA s * Real.exp (-s) * |z1 s * z2 s|) (Icc lo hi) :=
    (cw.mul ce).mul (c1.mul c2).abs
  have cA1 : ContinuousOn (fun s => wA s * Real.exp (-s) * z1 s ^ 2) (Icc lo hi) := (cw.mul ce).mul (c1.pow 2)
  have cA2 : ContinuousOn (fun s => wA s * Real.exp (-s) * z2 s ^ 2) (Icc lo hi) := (cw.mul ce).mul (c2.pow 2)
  have cW1 : ContinuousOn (fun s => wA s * z1 s ^ 2) (Icc lo hi) := cw.mul (c1.pow 2)
  have cW2 : ContinuousOn (fun s => wA s * z2 s ^ 2) (Icc lo hi) := cw.mul (c2.pow 2)
  have cH1 : ContinuousOn (fun s => Hh s * z1 s ^ 2) (Icc lo hi) := cH.mul (c1.pow 2)
  have cH2 : ContinuousOn (fun s => Hh s * z2 s ^ 2) (Icc lo hi) := cH.mul (c2.pow 2)
  have cK1 : ContinuousOn (fun s => Kz s * z1 s ^ 2) (Icc lo hi) := cK.mul (c1.pow 2)
  -- (1) AM–GM on all of [lo, hi]
  have s1 : 2 * (∫ s in lo..hi, wA s * Real.exp (-s) * |z1 s * z2 s|)
      ≤ (∫ s in lo..hi, wA s * Real.exp (-s) * z1 s ^ 2) + ∫ s in lo..hi, wA s * Real.exp (-s) * z2 s ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, ← integral_add (ii cA1 le_rfl h12 le_rfl) (ii cA2 le_rfl h12 le_rfl)]
    refine integral_mono_on h12 ((ii cf le_rfl h12 le_rfl).const_mul 2)
      ((ii cA1 le_rfl h12 le_rfl).add (ii cA2 le_rfl h12 le_rfl)) fun s _ => ?_
    have hw : 0 ≤ wA s * Real.exp (-s) := mul_nonneg (wA_nonneg s) (Real.exp_pos _).le
    have : 2 * |z1 s * z2 s| ≤ z1 s ^ 2 + z2 s ^ 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|z1 s| - |z2 s|), sq_abs (z1 s), sq_abs (z2 s)]
    nlinarith
  -- (2) split the z₁² part at ln 28
  have s2 := integral_add_adjacent_intervals (ii cA1 le_rfl h1 h2) (ii cA1 h1 h2 le_rfl)
  -- (3) on [ln 28, ln 700]: = ∫ H z₁² ≤ ∫_{lo}^{hi} H z₁²
  have s3 : (∫ s in l28..hi, wA s * Real.exp (-s) * z1 s ^ 2) ≤ ∫ s in lo..hi, Hh s * z1 s ^ 2 := by
    have e : (∫ s in l28..hi, wA s * Real.exp (-s) * z1 s ^ 2) = ∫ s in l28..hi, Hh s * z1 s ^ 2 := by
      refine integral_congr fun s hs => ?_
      rw [uIcc_of_le h2] at hs
      rw [Hh_core hs.1]; ring
    rw [e, ← integral_add_adjacent_intervals (ii cH1 le_rfl h1 h2) (ii cH1 h1 h2 le_rfl)]
    have : 0 ≤ ∫ s in lo..l28, Hh s * z1 s ^ 2 :=
      integral_nonneg h1 fun s _ => mul_nonneg (Hh_nonneg s) (sq_nonneg _)
    linarith
  -- (4) Hardy
  have s4 := hardy c1 c2 d
  -- (5) the Hardy source lives on the ramp
  have s5 : (∫ s in lo..hi, Kz s * z1 s ^ 2) ≤ 15 / (19 * Real.log 2) * ∫ s in lo..l28, wA s * z1 s ^ 2 := by
    rw [← integral_add_adjacent_intervals (ii cK1 le_rfl h1 h2) (ii cK1 h1 h2 le_rfl)]
    have z : (∫ s in l28..hi, Kz s * z1 s ^ 2) = 0 := by
      rw [← intervalIntegral.integral_zero]
      refine integral_congr fun s hs => ?_
      rw [uIcc_of_le h2] at hs
      rw [Kz_core hs.1]; ring
    rw [z, add_zero, ← intervalIntegral.integral_const_mul]
    refine integral_mono_on h1 (ii cK1 le_rfl h1 h2) ((ii cW1 le_rfl h1 h2).const_mul _) fun s _ => ?_
    have := Kz_ramp s
    have := sq_nonneg (z1 s)
    calc Kz s * z1 s ^ 2 ≤ (15 / (19 * Real.log 2) * wA s) * z1 s ^ 2 := by gcongr
      _ = _ := by ring
  -- (6) the z₂² parts
  have s6 : (∫ s in lo..hi, wA s * Real.exp (-s) * z2 s ^ 2) + (∫ s in lo..hi, Hh s * z2 s ^ 2)
      ≤ 1 / 14 * (∫ s in lo..hi, wA s * z2 s ^ 2) + 4 / 19 * (∫ s in lo..l28, wA s * z2 s ^ 2) := by
    have cS : ContinuousOn (fun s => wA s * Real.exp (-s) * z2 s ^ 2 + Hh s * z2 s ^ 2) (Icc lo hi) := cA2.add cH2
    rw [← integral_add (ii cA2 le_rfl h12 le_rfl) (ii cH2 le_rfl h12 le_rfl),
      ← integral_add_adjacent_intervals (ii cS le_rfl h1 h2) (ii cS h1 h2 le_rfl),
      ← integral_add_adjacent_intervals (ii cW2 le_rfl h1 h2) (ii cW2 h1 h2 le_rfl)]
    have r : (∫ s in lo..l28, (wA s * Real.exp (-s) * z2 s ^ 2 + Hh s * z2 s ^ 2))
        ≤ ∫ s in lo..l28, (1 / 14 + 4 / 19) * (wA s * z2 s ^ 2) := by
      refine integral_mono_on h1 (ii cS le_rfl h1 h2) ((ii cW2 le_rfl h1 h2).const_mul _) fun s hs => ?_
      have e14 := exp_neg_le_14 hs.1
      have := Hh_ramp s
      have q := sq_nonneg (z2 s)
      have : wA s * Real.exp (-s) ≤ wA s * (1 / 14) := mul_le_mul_of_nonneg_left e14 (wA_nonneg s)
      calc wA s * Real.exp (-s) * z2 s ^ 2 + Hh s * z2 s ^ 2 = (wA s * Real.exp (-s) + Hh s) * z2 s ^ 2 := by ring
        _ ≤ (wA s * (1 / 14) + 4 / 19 * wA s) * z2 s ^ 2 := mul_le_mul_of_nonneg_right (by linarith) q
        _ = _ := by ring
    have c : (∫ s in l28..hi, (wA s * Real.exp (-s) * z2 s ^ 2 + Hh s * z2 s ^ 2))
        ≤ ∫ s in l28..hi, 1 / 14 * (wA s * z2 s ^ 2) := by
      refine integral_mono_on h2 (ii cS h1 h2 le_rfl) ((ii cW2 h1 h2 le_rfl).const_mul _) fun s hs => ?_
      have e28' := exp_neg_le_28 hs.1
      have q := sq_nonneg (z2 s)
      rw [Hh_core hs.1]
      have : wA s * Real.exp (-s) ≤ wA s * (1 / 28) := mul_le_mul_of_nonneg_left e28' (wA_nonneg s)
      calc wA s * Real.exp (-s) * z2 s ^ 2 + Real.exp (-s) * wA s * z2 s ^ 2
          = (2 * (wA s * Real.exp (-s))) * z2 s ^ 2 := by ring
        _ ≤ (2 * (wA s * (1 / 28))) * z2 s ^ 2 := by gcongr
        _ = _ := by ring
    rw [intervalIntegral.integral_const_mul] at r
    rw [intervalIntegral.integral_const_mul] at c
    linarith
  -- (7) the ramp z₁² part
  have s7 : (∫ s in lo..l28, wA s * Real.exp (-s) * z1 s ^ 2) ≤ 1 / 14 * ∫ s in lo..l28, wA s * z1 s ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine integral_mono_on h1 (ii cA1 le_rfl h1 h2) ((ii cW1 le_rfl h1 h2).const_mul _) fun s hs => ?_
    have e14 := exp_neg_le_14 hs.1
    have q := sq_nonneg (z1 s)
    have : wA s * Real.exp (-s) ≤ wA s * (1 / 14) := mul_le_mul_of_nonneg_left e14 (wA_nonneg s)
    calc wA s * Real.exp (-s) * z1 s ^ 2 ≤ wA s * (1 / 14) * z1 s ^ 2 := by gcongr
      _ = _ := by ring
  linarith

/-- **Cross-term bound** (review `R_L2S` §1, route (a)):
`2ā∫ wA e^{−s}|z₁z₂| ≤ (ā/14)∫ wA z₂² + KX2 ∫_{ramp} wA z₂² + KX1 ∫_{ramp} wA z₁²`. -/
theorem cross_core (c1 : ContinuousOn z1 (Icc lo hi)) (c2 : ContinuousOn z2 (Icc lo hi))
    (d : ∀ s ∈ Ioo lo hi, HasDerivAt z1 (z2 s) s) :
    2 * abar * (∫ s in lo..hi, wA s * Real.exp (-s) * |z1 s * z2 s|)
      ≤ abar / 14 * (∫ s in lo..hi, wA s * z2 s ^ 2) + KX2 * (∫ s in lo..l28, wA s * z2 s ^ 2)
        + KX1 * (∫ s in lo..l28, wA s * z1 s ^ 2) := by
  have h := cross_unit c1 c2 d
  have ha : 0 ≤ abar := by unfold abar; norm_num
  have := mul_le_mul_of_nonneg_left h ha
  unfold KX2 KX1
  linarith

end Core

/-- **Unit-M comparison** `KX1 ≤ G21·28⁻⁴` (`ln 2 > 0.6931471803`, Mathlib). -/
theorem KX1_le : KX1 ≤ G21 * e28 := by
  have hL := Real.log_two_gt_d9
  have hL0 : 0 < Real.log 2 := by linarith
  have : 15 / (19 * Real.log 2) ≤ 15 / (19 * 0.6931471803) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  unfold KX1 G21 e28 abar
  have ha : (0 : ℝ) ≤ 2.140390000000001e-7 := by norm_num
  calc (2.140390000000001e-7 : ℝ) * (1 / 14 + 15 / (19 * Real.log 2))
      ≤ 2.140390000000001e-7 * (1 / 14 + 15 / (19 * 0.6931471803)) := by gcongr
    _ ≤ _ := by norm_num

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Cross.hardy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hardy
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Cross.cross_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cross_core
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Cross.KX1_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KX1_le

end CWFlow.Hairclip.Step3.SA.D1.Cross
