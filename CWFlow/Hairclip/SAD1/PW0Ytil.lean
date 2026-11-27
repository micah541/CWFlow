import CWFlow.Hairclip.SAD1.PW0Num
import CWFlow.Hairclip.SAD1.Cutoff
import CWFlow.Hairclip.SAD1.DivCut
import CWFlow.Hairclip.SAProof.LemmaLPw

/-!
# D1_PW0: the `C^{1,1}` majorant `Ỹ` of level 0 and the weight `Θ = εΞ`

Records `writeup/lean_wp/D1_PW0/`. New file. Chain `C/t2_A/rigor/weights_t2.py:1–30` (repair (b)); G2 F-2, F-6.

* `Yt = Ya + (Y1 − Ya)·S(t₁) + (Y2 − Y1)·S(t₂)`, `t₁ = (s − ln 40)/ln(50/40)`, `t₂ = (s − ln 175)/ln(250/175)`
  (`S = LemmaO.sstep`, `C²`): `Ya` on `[14, 40]` (G2 F-2: the literal inside `q_0_0`), quintic rise to `Y1` on
  `[40, 50]`, `Y1` on `[50, 175]`, rise to `Y2` on `[175, 250]`, `Y2` on `[250, 700]` (no partition `χ` on
  `[250, 350]`, F-6). `Yt1 = Yt′`, `Yt2 = Yt″` everywhere.
* `Th = εΞ`, `Th1 = Th′ = −5Th + εω·rem₁`, `Th2 = Th″ = 25Th + εω(rem₂ − 8rem₁)` (everywhere); `Th, Th1` vanish at
  `ln 14`, `ln 700`.
* `lemmaLK_le`: the Lemma L(ii) weight `K_c ≤ Th(Ỹ²/(4c) + 25Ỹ/2 + 5|Ỹ′| + |Ỹ″|/2) + Ỹ εω|rem₂ − 8rem₁|/2 +
  |Ỹ′| εω |rem₁|`.
-/

open Set Real Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW0

open LemmaO (sstep sstep1 sstep2 hasDerivAt_sstep hasDerivAt_sstep1 sstep_nonneg sstep_le_one sstep1_nonneg
  sstep1_le abs_sstep2_le continuous_sstep1 continuous_sstep2)
open Cut (epsF om rem1 rem2 Xi1 Xi2)

/-! ### `Ỹ` -/

def l1 : ℝ := Real.log 50 - Real.log 40
def l2 : ℝ := Real.log 250 - Real.log 175
def t1 (s : ℝ) : ℝ := (s - Real.log 40) / l1
def t2 (s : ℝ) : ℝ := (s - Real.log 175) / l2

def Yt (s : ℝ) : ℝ := Ya + (Y1 - Ya) * sstep (t1 s) + (Y2 - Y1) * sstep (t2 s)
def Yt1 (s : ℝ) : ℝ := (Y1 - Ya) * (sstep1 (t1 s) / l1) + (Y2 - Y1) * (sstep1 (t2 s) / l2)
def Yt2 (s : ℝ) : ℝ := (Y1 - Ya) * (sstep2 (t1 s) / l1 ^ 2) + (Y2 - Y1) * (sstep2 (t2 s) / l2 ^ 2)

theorem l1_ge : 1 - 40 / 50 ≤ l1 := by
  have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 50 / 40 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at this
  unfold l1; norm_num at this ⊢; linarith
theorem l2_ge : 1 - 175 / 250 ≤ l2 := by
  have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 250 / 175 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at this
  unfold l2; norm_num at this ⊢; linarith
theorem l1_pos : 0 < l1 := lt_of_lt_of_le (by norm_num) l1_ge
theorem l2_pos : 0 < l2 := lt_of_lt_of_le (by norm_num) l2_ge

theorem hasDerivAt_t1 (s : ℝ) : HasDerivAt t1 (1 / l1) s :=
  ((hasDerivAt_id s).sub_const _).div_const _ |>.congr_deriv (by simp)
theorem hasDerivAt_t2 (s : ℝ) : HasDerivAt t2 (1 / l2) s :=
  ((hasDerivAt_id s).sub_const _).div_const _ |>.congr_deriv (by simp)

theorem hasDerivAt_Yt (s : ℝ) : HasDerivAt Yt (Yt1 s) s := by
  have a := ((hasDerivAt_sstep (t1 s)).comp s (hasDerivAt_t1 s)).const_mul (Y1 - Ya)
  have b := ((hasDerivAt_sstep (t2 s)).comp s (hasDerivAt_t2 s)).const_mul (Y2 - Y1)
  exact ((a.const_add Ya).add b).congr_deriv (by simp only [Yt1]; ring)

theorem hasDerivAt_Yt1 (s : ℝ) : HasDerivAt Yt1 (Yt2 s) s := by
  have a := (((hasDerivAt_sstep1 (t1 s)).comp s (hasDerivAt_t1 s)).div_const l1).const_mul (Y1 - Ya)
  have b := (((hasDerivAt_sstep1 (t2 s)).comp s (hasDerivAt_t2 s)).div_const l2).const_mul (Y2 - Y1)
  exact (a.add b).congr_deriv (by simp only [Yt2]; ring)

theorem continuous_t1 : Continuous t1 := by unfold t1; fun_prop
theorem continuous_t2 : Continuous t2 := by unfold t2; fun_prop
theorem continuous_Yt : Continuous Yt := continuous_iff_continuousAt.2 fun s => (hasDerivAt_Yt s).continuousAt
theorem continuous_Yt1 : Continuous Yt1 := continuous_iff_continuousAt.2 fun s => (hasDerivAt_Yt1 s).continuousAt
theorem continuous_Yt2 : Continuous Yt2 := by
  unfold Yt2
  exact (continuous_const.mul ((continuous_sstep2.comp continuous_t1).div_const _)).add
    (continuous_const.mul ((continuous_sstep2.comp continuous_t2).div_const _))

theorem Y1mYa : 0 ≤ Y1 - Ya := by unfold Y1 Ya; norm_num
theorem Y2mY1 : 0 ≤ Y2 - Y1 := by unfold Y2 Y1; norm_num

theorem Ya_le_Yt (s : ℝ) : Ya ≤ Yt s := by
  unfold Yt
  have := mul_nonneg Y1mYa (sstep_nonneg (t1 s)); have := mul_nonneg Y2mY1 (sstep_nonneg (t2 s)); linarith
theorem Yt_nonneg (s : ℝ) : 0 ≤ Yt s := (by unfold Ya; norm_num : (0 : ℝ) ≤ Ya).trans (Ya_le_Yt s)
theorem Yt_le_Y2 (s : ℝ) : Yt s ≤ Y2 := by
  unfold Yt
  have := mul_le_mul_of_nonneg_left (sstep_le_one (t1 s)) Y1mYa
  have := mul_le_mul_of_nonneg_left (sstep_le_one (t2 s)) Y2mY1
  linarith

theorem log_lt {a b : ℝ} (ha : 0 < a) (h : a < b) : Real.log a < Real.log b := Real.log_lt_log ha h

theorem t1_le0 {s : ℝ} (h : s ≤ Real.log 40) : t1 s ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) l1_pos.le
theorem t2_le0 {s : ℝ} (h : s ≤ Real.log 175) : t2 s ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) l2_pos.le
theorem t1_ge1 {s : ℝ} (h : Real.log 50 ≤ s) : 1 ≤ t1 s := by
  unfold t1; rw [le_div_iff₀ l1_pos]; unfold l1; linarith
theorem t2_ge1 {s : ℝ} (h : Real.log 250 ≤ s) : 1 ≤ t2 s := by
  unfold t2; rw [le_div_iff₀ l2_pos]; unfold l2; linarith

theorem l40_l175 : Real.log 40 < Real.log 175 := log_lt (by norm_num) (by norm_num)
theorem l50_l175 : Real.log 50 ≤ Real.log 175 := (log_lt (by norm_num) (by norm_num)).le

/-- `Ỹ = Ya`, `Ỹ′ = Ỹ″ = 0` on `s ≤ ln 40`. -/
theorem Yt_low {s : ℝ} (h : s ≤ Real.log 40) : Yt s = Ya ∧ Yt1 s = 0 ∧ Yt2 s = 0 := by
  have a := t1_le0 h; have b := t2_le0 (h.trans l40_l175.le)
  simp only [Yt, Yt1, Yt2, Cut.sstep_le_zero a, Cut.sstep_le_zero b, Cut.sstep1_le_zero a, Cut.sstep1_le_zero b,
    Cut.sstep2_le_zero a, Cut.sstep2_le_zero b]; ring_nf; simp

/-- `Ỹ = Y1`, `Ỹ′ = Ỹ″ = 0` on `[ln 50, ln 175]`. -/
theorem Yt_mid {s : ℝ} (h1 : Real.log 50 ≤ s) (h2 : s ≤ Real.log 175) : Yt s = Y1 ∧ Yt1 s = 0 ∧ Yt2 s = 0 := by
  have a := t1_ge1 h1; have b := t2_le0 h2
  simp only [Yt, Yt1, Yt2, Cut.sstep_ge_one a, Cut.sstep_le_zero b, Cut.sstep1_ge_one a, Cut.sstep1_le_zero b,
    Cut.sstep2_ge_one a, Cut.sstep2_le_zero b]; ring_nf; simp

/-- `Ỹ = Y2`, `Ỹ′ = Ỹ″ = 0` on `s ≥ ln 250`. -/
theorem Yt_high {s : ℝ} (h : Real.log 250 ≤ s) : Yt s = Y2 ∧ Yt1 s = 0 ∧ Yt2 s = 0 := by
  have b := t2_ge1 h
  have a := t1_ge1 ((show Real.log 50 ≤ Real.log 250 from (log_lt (by norm_num) (by norm_num)).le).trans h)
  simp only [Yt, Yt1, Yt2, Cut.sstep_ge_one a, Cut.sstep_ge_one b, Cut.sstep1_ge_one a, Cut.sstep1_ge_one b,
    Cut.sstep2_ge_one a, Cut.sstep2_ge_one b]; ring_nf; simp

theorem S2_le_six : LemmaO.S2 ≤ 6 := by
  unfold LemmaO.S2
  rw [div_le_iff₀ (by positivity)]
  have h3 : (1.7 : ℝ) ≤ √3 := by
    rw [show (1.7 : ℝ) = √(1.7 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith

theorem abs_sstep1_le (σ : ℝ) : |sstep1 σ| ≤ 15 / 8 := by
  rw [abs_of_nonneg (sstep1_nonneg σ)]; exact (sstep1_le σ).trans (by unfold LemmaO.S1; norm_num)
theorem abs_sstep2_le6 (σ : ℝ) : |sstep2 σ| ≤ 6 := (abs_sstep2_le σ).trans S2_le_six

/-- The rise on `[ln 40, ln 50]` (crude bounds). -/
theorem Yt_rise1 {s : ℝ} (h2 : s ≤ Real.log 50) :
    Yt s ≤ Y1 ∧ |Yt1 s| ≤ (Y1 - Ya) * (15 / 8) / (1 - 40 / 50) ∧ |Yt2 s| ≤ (Y1 - Ya) * 6 / (1 - 40 / 50) ^ 2 := by
  have b := t2_le0 (h2.trans l50_l175)
  have hl := l1_ge; have hl0 : (0 : ℝ) < 1 - 40 / 50 := by norm_num
  simp only [Yt, Yt1, Yt2, Cut.sstep_le_zero b, Cut.sstep1_le_zero b, Cut.sstep2_le_zero b, mul_zero, zero_div,
    add_zero]
  refine ⟨?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (sstep_le_one (t1 s)) Y1mYa; linarith
  · rw [abs_mul, abs_of_nonneg Y1mYa, abs_div, abs_of_pos l1_pos, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ Y1mYa
    exact div_le_div₀ (by norm_num) (abs_sstep1_le _) hl0 hl
  · rw [abs_mul, abs_of_nonneg Y1mYa, abs_div, abs_of_pos (pow_pos l1_pos 2), mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ Y1mYa
    exact div_le_div₀ (by norm_num) (abs_sstep2_le6 _) (by positivity) (pow_le_pow_left₀ hl0.le hl 2)

/-- The rise on `[ln 175, ln 250]` (crude bounds). -/
theorem Yt_rise2 {s : ℝ} (h1 : Real.log 175 ≤ s) :
    Yt s ≤ Y2 ∧ |Yt1 s| ≤ (Y2 - Y1) * (15 / 8) / (1 - 175 / 250) ∧
      |Yt2 s| ≤ (Y2 - Y1) * 6 / (1 - 175 / 250) ^ 2 := by
  have a := t1_ge1 (l50_l175.trans h1)
  have hl := l2_ge; have hl0 : (0 : ℝ) < 1 - 175 / 250 := by norm_num
  refine ⟨Yt_le_Y2 s, ?_, ?_⟩
  · simp only [Yt1, Cut.sstep1_ge_one a, zero_div, mul_zero, zero_add]
    rw [abs_mul, abs_of_nonneg Y2mY1, abs_div, abs_of_pos l2_pos, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ Y2mY1
    exact div_le_div₀ (by norm_num) (abs_sstep1_le _) hl0 hl
  · simp only [Yt2, Cut.sstep2_ge_one a, zero_div, mul_zero, zero_add]
    rw [abs_mul, abs_of_nonneg Y2mY1, abs_div, abs_of_pos (pow_pos l2_pos 2), mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ Y2mY1
    exact div_le_div₀ (by norm_num) (abs_sstep2_le6 _) (by positivity) (pow_le_pow_left₀ hl0.le hl 2)

theorem Yt_ge_Y1 {s : ℝ} (h : Real.log 50 ≤ s) : Y1 ≤ Yt s := by
  have a := t1_ge1 h
  unfold Yt; rw [Cut.sstep_ge_one a]
  have := mul_nonneg Y2mY1 (sstep_nonneg (t2 s)); linarith

/-! ### `Θ = εΞ` -/

def Th (s : ℝ) : ℝ := epsF s * wA s
def Th1 (s : ℝ) : ℝ := epsF s * (Xi1 s - 4 * wA s)
def Th2 (s : ℝ) : ℝ := epsF s * (Xi2 s - 8 * Xi1 s + 16 * wA s)
/-- `εω`. -/
def K0 (s : ℝ) : ℝ := epsF s * om s

theorem hasDerivAt_Th (s : ℝ) : HasDerivAt Th (Th1 s) s :=
  ((Cut.hasDerivAt_epsF s).mul (Cut.hasDerivAt_Xi0 s)).congr_deriv (by simp only [Th1]; ring)
theorem hasDerivAt_Th1 (s : ℝ) : HasDerivAt Th1 (Th2 s) s := by
  have := (Cut.hasDerivAt_epsF s).mul ((Cut.hasDerivAt_Xi1 s).sub ((Cut.hasDerivAt_Xi0 s).const_mul 4))
  exact this.congr_deriv (by simp only [Th2, Pi.sub_apply]; ring)
theorem continuous_Th : Continuous Th := Cut.continuous_epsF.mul continuous_wA
theorem continuous_Th1 : Continuous Th1 :=
  Cut.continuous_epsF.mul (Cut.continuous_Xi1.sub (continuous_const.mul continuous_wA))
theorem continuous_Th2 : Continuous Th2 :=
  Cut.continuous_epsF.mul ((Cut.continuous_Xi2.sub (continuous_const.mul Cut.continuous_Xi1)).add
    (continuous_const.mul continuous_wA))
theorem continuous_K0 : Continuous K0 := Cut.continuous_epsF.mul Cut.continuous_om

theorem epsF_pos (s : ℝ) : 0 < epsF s := Real.exp_pos _
theorem om_pos (s : ℝ) : 0 < om s := by unfold om; positivity
theorem K0_nonneg (s : ℝ) : 0 ≤ K0 s := (mul_pos (epsF_pos s) (om_pos s)).le
theorem wA_nonneg (s : ℝ) : 0 ≤ wA s := by rw [Cut.wA_eq]; exact mul_nonneg (om_pos s).le (sq_nonneg _)
theorem Th_nonneg (s : ℝ) : 0 ≤ Th s := mul_nonneg (epsF_pos s).le (wA_nonneg s)

theorem Th1_eq (s : ℝ) : Th1 s = -5 * Th s + K0 s * rem1 s := by
  simp only [Th1, Th, K0, Xi1, Cut.wA_eq]; ring
theorem Th2_eq (s : ℝ) : Th2 s = 25 * Th s + K0 s * (rem2 s - 8 * rem1 s) := by
  simp only [Th2, Th, K0, Xi1, Xi2, Cut.wA_eq]; ring

theorem Th_lo : Th (Real.log 14) = 0 ∧ Th1 (Real.log 14) = 0 := by
  obtain ⟨h0, h1, -⟩ := Cut.Xi_end_14; simp [Th, Th1, h0, h1]
theorem Th_hi : Th (Real.log 700) = 0 ∧ Th1 (Real.log 700) = 0 := by
  obtain ⟨h0, h1, -⟩ := Cut.Xi_end_700; simp [Th, Th1, h0, h1]

/-- **The Lemma L(ii) weight, bounded.** -/
theorem lemmaLK_le (c s : ℝ) (hc : 0 < c) :
    lemmaLK c Th Th1 Th2 Yt Yt1 Yt2 s
      ≤ Th s * (Yt s ^ 2 / (4 * c) + 25 * Yt s / 2 + 5 * |Yt1 s| + |Yt2 s| / 2)
        + Yt s * (K0 s * |rem2 s - 8 * rem1 s|) / 2 + |Yt1 s| * (K0 s * |rem1 s|) := by
  have hT := Th_nonneg s; have hK := K0_nonneg s; have hY := Yt_nonneg s
  have a2 : |Th2 s| ≤ 25 * Th s + K0 s * |rem2 s - 8 * rem1 s| := by
    rw [Th2_eq]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hT, abs_of_nonneg hK, abs_of_pos (by norm_num : (0 : ℝ) < 25)]
  have a1 : |Th1 s| ≤ 5 * Th s + K0 s * |rem1 s| := by
    rw [Th1_eq]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hT, abs_of_nonneg hK, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
  have k2 := mul_le_mul_of_nonneg_left a2 hY
  have k1 := mul_le_mul_of_nonneg_left a1 (abs_nonneg (Yt1 s))
  have k2' : Yt s * |Th2 s| / 2 ≤ Yt s * (25 * Th s + K0 s * |rem2 s - 8 * rem1 s|) / 2 := by linarith
  unfold lemmaLK
  calc _ ≤ Th s * Yt s ^ 2 / (4 * c) + Yt s * (25 * Th s + K0 s * |rem2 s - 8 * rem1 s|) / 2
        + |Yt1 s| * (5 * Th s + K0 s * |rem1 s|) + Th s * |Yt2 s| / 2 := by linarith
    _ = _ := by ring

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW0.Yt_rise1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Yt_rise1
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW0.lemmaLK_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lemmaLK_le

end CWFlow.Hairclip.Step3.SA.D1.PW0
