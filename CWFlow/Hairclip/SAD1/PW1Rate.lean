import CWFlow.Hairclip.SAD1.PW1Split

/-!
# D1_L1: the `z₁²` and `z₀²` budgets of the pieces at level 1 (rate domination, Step 2 rate, Step 3 ramp share)

Records `writeup/lean_wp/D1_L1/`. New file. Level-1 analogue of `PW0Rate`/`PW0Rate2` (index `0 → 1` for the rate, the
level-1 majorant `Ỹ₁ = YL`; the `z₀²` coefficient is the coupling `G10`):

* `rate_pt1`, `rate_mid1`: on a core/segment piece, `YC₁∫Θz₁² + ∫K_c z₁² ≤ 28⁻⁴G ∫Ξz₁²` from
  `y_a⁻⁴Ĝ(YC₁, Ỹ_max, c, |Ỹ′|_max, |Ỹ″|_max) ≤ 28⁻⁴G`;
* `rate0_piece`: on any piece above `y_a`, `YC₀∫Θz₀² ≤ 28⁻⁴G∫Ξz₀²` from `y_a⁻⁴YC₀ ≤ 28⁻⁴G` (`Θ = εΞ`);
* `rate_out1`: on `O` plus the interpolation remainder `Y2L·sup_ρ ∫_O z₁²`;
* `rate_ramp1`, `rate_ramp0`: the ramp shares into the `q`-table weights `Asm1.Fq11`, `Asm1.Fq10`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW1

open Cut (epsF om rem1 rem2 tin tout)
open PW0 (Th Th1 Th2 K0 Th_nonneg K0_nonneg Ghat Ghat_mono epsF_le core_cut cz lg wA_nonneg Th_ramp K0_eq tOfR_exp
  yO_tout ramp_basis out_basis exp_cont_ramp lo_lt_l28 l28_lt_hi)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700
local notation "l28" => Real.log 28
local notation "l350" => Real.log 350

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

/-- **The pointwise `z₁²` weight on a piece without cutoff** (level 1). -/
theorem rate_pt1 {s c YC1 ya Yhi P1 P2 G : ℝ} (hc : 0 < c) (hya : 0 < ya) (hs : Real.log ya ≤ s)
    (hr1 : rem1 s = 0) (hr2 : rem2 s = 0) (hY : YL s ≤ Yhi) (h1 : |YL1 s| ≤ P1) (h2 : |YL2 s| ≤ P2)
    (hG0 : 0 ≤ Ghat YC1 Yhi c P1 P2) (hnum : (ya ^ 4)⁻¹ * Ghat YC1 Yhi c P1 P2 ≤ e28 * G) :
    YC1 * Th s + lemmaLK c Th Th1 Th2 YL YL1 YL2 s ≤ e28 * G * wA s := by
  have hK := lemmaLK_le c s hc
  rw [hr1, hr2] at hK
  simp only [sub_zero, mul_zero, abs_zero, add_zero, zero_div] at hK
  have hT := Th_nonneg s
  have hG : YC1 * Th s + Th s * (YL s ^ 2 / (4 * c) + 25 * YL s / 2 + 5 * |YL1 s| + |YL2 s| / 2)
      = Th s * Ghat YC1 (YL s) c |YL1 s| |YL2 s| := by unfold Ghat; ring
  have hm := mul_le_mul_of_nonneg_left (Ghat_mono (Y0 := YC1) hc (YL_nonneg s) hY h1 h2) hT
  have hw := wA_nonneg s
  have he : Th s * Ghat YC1 Yhi c P1 P2 ≤ (ya ^ 4)⁻¹ * Ghat YC1 Yhi c P1 P2 * wA s := by
    unfold Th
    have := mul_le_mul_of_nonneg_right (epsF_le hya hs) (mul_nonneg hw hG0)
    linarith
  have hn := mul_le_mul_of_nonneg_right hnum hw
  linarith

section Fixed

variable (h : SAHypT S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ')
include h hlt hτ

/-- **Rate domination (index 1) on a piece of `[ln 28, ln 350]`.** -/
theorem rate_mid1 {p q c YC1 ya Yhi P1 P2 G : ℝ} (hpq : p ≤ q) (hp : l28 ≤ p) (hq : q ≤ l350)
    (hya : 0 < ya) (hpa : Real.log ya ≤ p) (hc : 0 < c)
    (hYt : ∀ s ∈ Ioo p q, YL s ≤ Yhi ∧ |YL1 s| ≤ P1 ∧ |YL2 s| ≤ P2)
    (hG0 : 0 ≤ Ghat YC1 Yhi c P1 P2) (hnum : (ya ^ 4)⁻¹ * Ghat YC1 Yhi c P1 P2 ≤ e28 * G) :
    YC1 * (∫ s in p..q, fT B τ' τ 1 s) + (∫ s in p..q, fK1 c B τ' τ s) ≤ e28 * G * ∫ s in p..q, fW B τ' τ 1 s := by
  have hp' : lo ≤ p := (lg (by norm_num) (by norm_num)).trans hp
  have hq' : q ≤ hi := hq.trans (lg (by norm_num) (by norm_num))
  have c1 := cont_fT h hlt hτ 1 hp' hq'
  have cK := cont_fK1 h hlt hτ c hp' hq'
  have cW := cont_fW h hlt hτ 1 hp' hq'
  have cL : ContinuousOn (fun s => YC1 * fT B τ' τ 1 s + fK1 c B τ' τ s) (Icc p q) := (continuousOn_const.mul c1).add cK
  have cR : ContinuousOn (fun s => e28 * G * fW B τ' τ 1 s) (Icc p q) := continuousOn_const.mul cW
  have c1' : ContinuousOn (fun s => YC1 * fT B τ' τ 1 s) (Icc p q) := continuousOn_const.mul c1
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (c1'.intervalIntegrable_of_Icc (μ := volume) hpq)
      (cK.intervalIntegrable_of_Icc (μ := volume) hpq)]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hpq (cL.intervalIntegrable_of_Icc hpq)
    (cR.intervalIntegrable_of_Icc hpq) fun s hs => ?_
  obtain ⟨r1, r2, -⟩ := core_cut (hp.trans hs.1.le) (hs.2.le.trans hq)
  obtain ⟨y1, y2, y3⟩ := hYt s hs
  have := rate_pt1 hc hya (hpa.trans hs.1.le) r1 r2 y1 y2 y3 hG0 hnum
  have := mul_le_mul_of_nonneg_right this (sq_nonneg (zJ B τ' τ 1 s))
  simp only [fT, fK1, fW]
  nlinarith

/-- **Coupling domination (index 0) on a piece above `y_a`** (`Θ = εΞ`, `ε ≤ y_a⁻⁴`). -/
theorem rate0_piece {p q YC0 ya G : ℝ} (hpq : p ≤ q) (hp : lo ≤ p) (hq : q ≤ hi) (hya : 0 < ya)
    (hpa : Real.log ya ≤ p) (hY0 : 0 ≤ YC0) (hnum : (ya ^ 4)⁻¹ * YC0 ≤ e28 * G) :
    YC0 * (∫ s in p..q, fT B τ' τ 0 s) ≤ e28 * G * ∫ s in p..q, fW B τ' τ 0 s := by
  have c0 := cont_fT h hlt hτ 0 hp hq
  have cW := cont_fW h hlt hτ 0 hp hq
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hpq ((continuousOn_const.mul c0).intervalIntegrable_of_Icc hpq)
    ((continuousOn_const.mul cW).intervalIntegrable_of_Icc hpq) fun s hs => ?_
  have he := epsF_le hya (hpa.trans hs.1.le)
  have hw := wA_nonneg s
  have hz := sq_nonneg (zJ B τ' τ 0 s)
  simp only [fT, fW, Th]
  have k1 : YC0 * (epsF s * wA s * zJ B τ' τ 0 s ^ 2) ≤ YC0 * ((ya ^ 4)⁻¹ * wA s * zJ B τ' τ 0 s ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hw) hz) hY0
  have k2 := mul_le_mul_of_nonneg_right hnum (mul_nonneg hw hz)
  calc _ ≤ _ := k1
    _ = (ya ^ 4)⁻¹ * YC0 * (wA s * zJ B τ' τ 0 s ^ 2) := by ring
    _ ≤ e28 * G * (wA s * zJ B τ' τ 0 s ^ 2) := k2

/-- **Rate domination on `O`** (index 1), plus the interpolation remainder `Y2L·sup_ρ ∫_O z₁²`. -/
theorem rate_out1 (hN : NumD1.NumD1) {c YC1 G : ℝ} (hc : 0 < c) (hG0 : 0 ≤ Ghat YC1 Y2L c 0 0)
    (hnum : ((350 : ℝ) ^ 4)⁻¹ * Ghat YC1 Y2L c 0 0 ≤ e28 * G) :
    YC1 * (∫ s in l350..hi, fT B τ' τ 1 s) + (∫ s in l350..hi, fK1 c B τ' τ s)
      ≤ e28 * G * (∫ s in l350..hi, fW B τ' τ 1 s) + Y2L * 2.5701748939521e-11 * ∫ s in l350..hi, zJ B τ' τ 1 s ^ 2 := by
  have h350 : lo ≤ l350 := lg (by norm_num) (by norm_num)
  have hpq : l350 ≤ hi := lg (by norm_num) (by norm_num)
  have c1 := cont_fT h hlt hτ 1 h350 le_rfl
  have cK := cont_fK1 h hlt hτ c h350 le_rfl
  have cW := cont_fW h hlt hτ 1 h350 le_rfl
  have cZ : ContinuousOn (fun s => zJ B τ' τ 1 s ^ 2) (Icc l350 hi) :=
    ((cz h hlt hτ 1).mono (Icc_subset_Icc h350 le_rfl)).pow 2
  have cL : ContinuousOn (fun s => YC1 * fT B τ' τ 1 s + fK1 c B τ' τ s) (Icc l350 hi) :=
    (continuousOn_const.mul c1).add cK
  have cR1 : ContinuousOn (fun s => e28 * G * fW B τ' τ 1 s) (Icc l350 hi) := continuousOn_const.mul cW
  have cR2 : ContinuousOn (fun s => Y2L * 2.5701748939521e-11 * zJ B τ' τ 1 s ^ 2) (Icc l350 hi) :=
    continuousOn_const.mul cZ
  have c1' : ContinuousOn (fun s => YC1 * fT B τ' τ 1 s) (Icc l350 hi) := continuousOn_const.mul c1
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (c1'.intervalIntegrable_of_Icc (μ := volume) hpq)
      (cK.intervalIntegrable_of_Icc (μ := volume) hpq),
    ← intervalIntegral.integral_add (cR1.intervalIntegrable_of_Icc (μ := volume) hpq)
      (cR2.intervalIntegrable_of_Icc (μ := volume) hpq)]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hpq (cL.intervalIntegrable_of_Icc hpq)
    ((cR1.add cR2).intervalIntegrable_of_Icc hpq) fun s hs => ?_
  have hK := lemmaLK_le c s hc
  obtain ⟨y0, y1, y2⟩ := YL_high ((lg (by norm_num) (by norm_num) : Real.log 250 ≤ l350).trans hs.1.le)
  rw [y0, y1, y2] at hK
  simp only [abs_zero, mul_zero, zero_mul, add_zero, zero_div] at hK
  obtain ⟨-, -, -, br⟩ := out_basis hs
  have ht : tout s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (PW0.tout_mem hs)
  have hrho := hN.outer.sup_rho (tout s) ht
  rw [yO_tout] at hrho
  rw [br, K0_eq] at hK
  have hT := Th_nonneg s
  have hY2 : (0 : ℝ) ≤ Y2L := by unfold Y2L; norm_num
  have hG : YC1 * Th s + Th s * (Y2L ^ 2 / (4 * c) + 25 * Y2L / 2 + 5 * 0 + 0 / 2) = Th s * Ghat YC1 Y2L c 0 0 := by
    unfold Ghat; ring
  have hw := wA_nonneg s
  have he : Th s * Ghat YC1 Y2L c 0 0 ≤ ((350 : ℝ) ^ 4)⁻¹ * Ghat YC1 Y2L c 0 0 * wA s := by
    unfold Th
    have := mul_le_mul_of_nonneg_right (epsF_le (by norm_num : (0 : ℝ) < 350) hs.1.le) (mul_nonneg hw hG0)
    linarith
  have hn := mul_le_mul_of_nonneg_right hnum hw
  have hr : Y2L * (NumD1.epsOmY (Real.exp s) * |NumD1.rhoO (tout s)|) / 2 ≤ Y2L * 2.5701748939521e-11 := by
    have := mul_le_mul_of_nonneg_left hrho hY2
    calc Y2L * (NumD1.epsOmY (Real.exp s) * |NumD1.rhoO (tout s)|) / 2
        = Y2L * (NumD1.epsOmY (Real.exp s) * |NumD1.rhoO (tout s)| / 2) := by ring
      _ ≤ _ := this
  have tot : YC1 * Th s + lemmaLK c Th Th1 Th2 YL YL1 YL2 s ≤ e28 * G * wA s + Y2L * 2.5701748939521e-11 := by
    simp only [mul_zero, zero_div, add_zero] at hG
    nlinarith
  have := mul_le_mul_of_nonneg_right tot (sq_nonneg (zJ B τ' τ 1 s))
  simp only [fT, fK1, fW]
  nlinarith

theorem Fq11_cont : ContinuousOn Asm1.Fq11 (Icc (14 : ℝ) 28) := by
  unfold Asm1.Fq11
  have ht := Asm0.tOfR_cont; have he := Asm0.epsOmY_cont
  have hp := (Asm0.prof_cont Asm0.DR_cont NumD1.c_F2_ramp_1_q_1_1).comp_continuousOn ht
  have hs := ((by unfold LemmaO.sPoly; fun_prop : Continuous LemmaO.sPoly).comp_continuousOn ht)
  have hr := ((by unfold NumD1.rhoR; fun_prop : Continuous NumD1.rhoR).comp_continuousOn ht)
  exact (hp.mul he).add ((continuousOn_const.mul (he.mul (hs.pow 2))).add
    (continuousOn_const.mul ((he.mul hr.abs).div_const 2)))

theorem Fq10_cont : ContinuousOn Asm1.Fq10 (Icc (14 : ℝ) 28) := by
  unfold Asm1.Fq10
  have ht := Asm0.tOfR_cont; have he := Asm0.epsOmY_cont
  have hp := (Asm0.prof_cont Asm0.DR_cont NumD1.c_F2_ramp_1_q_0_0).comp_continuousOn ht
  have hs := ((by unfold LemmaO.sPoly; fun_prop : Continuous LemmaO.sPoly).comp_continuousOn ht)
  have hr := ((by unfold NumD1.rhoR; fun_prop : Continuous NumD1.rhoR).comp_continuousOn ht)
  exact (hp.mul he).add ((continuousOn_const.mul (he.mul (hs.pow 2))).add
    (continuousOn_const.mul ((he.mul hr.abs).div_const 2)))

/-- **The ramp `z₁²` budget**: base `YC₁`, Lemma L weight and the class part `q₁` give the field weight `Fq11`. -/
theorem rate_ramp1 {YC1 : ℝ} (hnum : Ghat YC1 YaL (3 / 2 * Asm0.aminR) 0 0 ≤ 2.428951457826e3) :
    YC1 * (∫ s in lo..l28, fT B τ' τ 1 s) + (∫ s in lo..l28, fK1 (3 / 2 * Asm0.aminR) B τ' τ s)
        + (∫ s in lo..l28, K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_q_1_1 (tin s) * zJ B τ' τ 1 s ^ 2)
      ≤ ∫ s in lo..l28, Asm1.Fq11 (Real.exp s) * zJ B τ' τ 1 s ^ 2 := by
  have hpq : lo ≤ l28 := lo_lt_l28.le
  have hq : l28 ≤ hi := l28_lt_hi.le
  have c1 := cont_fT h hlt hτ 1 le_rfl hq
  have cK := cont_fK1 h hlt hτ (3 / 2 * Asm0.aminR) le_rfl hq
  have hsub : Icc lo l28 ⊆ Icc lo hi := Icc_subset_Icc le_rfl hq
  have cz1 := (cz h hlt hτ 1).mono hsub
  have ht : Continuous tin := by unfold tin; fun_prop
  have cq : ContinuousOn (fun s => K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_q_1_1 (tin s) * zJ B τ' τ 1 s ^ 2)
      (Icc lo l28) :=
    (PW0.continuous_K0.continuousOn.mul ((Asm0.prof_cont Asm0.DR_cont _).comp ht).continuousOn).mul (cz1.pow 2)
  have cF : ContinuousOn (fun s => Asm1.Fq11 (Real.exp s) * zJ B τ' τ 1 s ^ 2) (Icc lo l28) :=
    (exp_cont_ramp (Fq11_cont h hlt hτ)).mul (cz1.pow 2)
  have c1' : ContinuousOn (fun s => YC1 * fT B τ' τ 1 s) (Icc lo l28) := continuousOn_const.mul c1
  have c1K : ContinuousOn (fun s => YC1 * fT B τ' τ 1 s + fK1 (3 / 2 * Asm0.aminR) B τ' τ s) (Icc lo l28) :=
    c1'.add cK
  have cL : ContinuousOn (fun s => YC1 * fT B τ' τ 1 s + fK1 (3 / 2 * Asm0.aminR) B τ' τ s
      + K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_q_1_1 (tin s) * zJ B τ' τ 1 s ^ 2) (Icc lo l28) := c1K.add cq
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (c1'.intervalIntegrable_of_Icc (μ := volume) hpq)
      (cK.intervalIntegrable_of_Icc (μ := volume) hpq),
    ← intervalIntegral.integral_add (c1K.intervalIntegrable_of_Icc (μ := volume) hpq)
      (cq.intervalIntegrable_of_Icc (μ := volume) hpq)]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hpq (cL.intervalIntegrable_of_Icc hpq)
    (cF.intervalIntegrable_of_Icc hpq) fun s hs => ?_
  have hc : (0 : ℝ) < 3 / 2 * Asm0.aminR := by unfold Asm0.aminR; norm_num
  have hK := lemmaLK_le (3 / 2 * Asm0.aminR) s hc
  obtain ⟨y0, y1, y2⟩ := YL_low (hs.2.le.trans (lg (by norm_num) (by norm_num)))
  rw [y0, y1, y2] at hK
  simp only [abs_zero, mul_zero, zero_mul, add_zero, zero_div] at hK
  obtain ⟨-, -, -, -, -, br, -⟩ := ramp_basis hs
  rw [br] at hK
  have hT := Th_nonneg s
  have hGr := mul_le_mul_of_nonneg_left hnum hT
  have e1 : YC1 * Th s + Th s * (YaL ^ 2 / (4 * (3 / 2 * Asm0.aminR)) + 25 * YaL / 2 + 5 * 0 + 0 / 2)
      = Th s * Ghat YC1 YaL (3 / 2 * Asm0.aminR) 0 0 := by unfold Ghat; ring
  simp only [mul_zero, zero_div, add_zero] at e1
  have eFq : Asm1.Fq11 (Real.exp s) = K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_q_1_1 (tin s)
      + (2.428951457826e3 * Th s + YaL * (K0 s * |NumD1.rhoR (tin s)| / 2)) := by
    simp only [Asm1.Fq11, tOfR_exp, ← K0_eq, Th_ramp h hlt hτ hs, YaL]; ring
  have tot : YC1 * Th s + lemmaLK (3 / 2 * Asm0.aminR) Th Th1 Th2 YL YL1 YL2 s
      + K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_q_1_1 (tin s) ≤ Asm1.Fq11 (Real.exp s) := by
    rw [eFq]; linarith
  have := mul_le_mul_of_nonneg_right tot (sq_nonneg (zJ B τ' τ 1 s))
  simp only [fT, fK1]
  nlinarith

/-- **The ramp `z₀²` budget**: base `YC₀` and the class part `q₀` give the field weight `Fq10`. -/
theorem rate_ramp0 {YC0 : ℝ} (hY0 : 0 ≤ YC0) (hnum : YC0 ≤ 5.9177781334618e-1) :
    YC0 * (∫ s in lo..l28, fT B τ' τ 0 s)
        + (∫ s in lo..l28, K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_q_0_0 (tin s) * zJ B τ' τ 0 s ^ 2)
      ≤ ∫ s in lo..l28, Asm1.Fq10 (Real.exp s) * zJ B τ' τ 0 s ^ 2 := by
  have hpq : lo ≤ l28 := lo_lt_l28.le
  have hq : l28 ≤ hi := l28_lt_hi.le
  have c0 := cont_fT h hlt hτ 0 le_rfl hq
  have hsub : Icc lo l28 ⊆ Icc lo hi := Icc_subset_Icc le_rfl hq
  have cz0 := (cz h hlt hτ 0).mono hsub
  have ht : Continuous tin := by unfold tin; fun_prop
  have cq : ContinuousOn (fun s => K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_q_0_0 (tin s) * zJ B τ' τ 0 s ^ 2)
      (Icc lo l28) :=
    (PW0.continuous_K0.continuousOn.mul ((Asm0.prof_cont Asm0.DR_cont _).comp ht).continuousOn).mul (cz0.pow 2)
  have cF : ContinuousOn (fun s => Asm1.Fq10 (Real.exp s) * zJ B τ' τ 0 s ^ 2) (Icc lo l28) :=
    (exp_cont_ramp (Fq10_cont h hlt hτ)).mul (cz0.pow 2)
  have c0' : ContinuousOn (fun s => YC0 * fT B τ' τ 0 s) (Icc lo l28) := continuousOn_const.mul c0
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (c0'.intervalIntegrable_of_Icc (μ := volume) hpq)
      (cq.intervalIntegrable_of_Icc (μ := volume) hpq)]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hpq ((c0'.add cq).intervalIntegrable_of_Icc hpq)
    (cF.intervalIntegrable_of_Icc hpq) fun s hs => ?_
  have hT := Th_nonneg s
  have eFq : Asm1.Fq10 (Real.exp s) = K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_q_0_0 (tin s)
      + (5.9177781334618e-1 * Th s + 0 * (K0 s * |NumD1.rhoR (tin s)| / 2)) := by
    simp only [Asm1.Fq10, tOfR_exp, ← K0_eq, Th_ramp h hlt hτ hs]; ring
  have tot : YC0 * Th s + K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_q_0_0 (tin s) ≤ Asm1.Fq10 (Real.exp s) := by
    rw [eFq]; have := mul_le_mul_of_nonneg_right hnum hT; linarith
  have := mul_le_mul_of_nonneg_right tot (sq_nonneg (zJ B τ' τ 0 s))
  simp only [fT]
  nlinarith

end Fixed

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.rate_mid1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rate_mid1
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.rate0_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rate0_piece
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.rate_out1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rate_out1
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.rate_ramp1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rate_ramp1
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.rate_ramp0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rate_ramp0

end CWFlow.Hairclip.Step3.SA.D1.PW1
