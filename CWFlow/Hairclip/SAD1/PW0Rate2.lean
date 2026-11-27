import CWFlow.Hairclip.SAD1.PW0Rate

/-!
# D1_PW0: the `z₀²` budget on `O` and on the ramp

Records `writeup/lean_wp/D1_PW0/`. New file. See `PW0Rate.lean`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW0

open Cut (epsF om rem1 rem2 tin tout)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700
local notation "l28" => Real.log 28
local notation "l350" => Real.log 350

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

section Fixed

variable (h : SAHypT S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ')
include h hlt hτ

/-- **Rate domination on `O`**, plus the interpolation remainder `Y2·sup_ρ ∫_O z₀²`. -/
theorem rate_out (hN : NumD1.NumD1) :
    YC0O * (∫ s in l350..hi, fz0 B τ' τ s) + (∫ s in l350..hi, fK (bcO * aO) B τ' τ s)
      ≤ e28 * Asm0.Gh00 * (∫ s in l350..hi, fw0 B τ' τ s)
        + Y2 * 2.5701748939521e-11 * ∫ s in l350..hi, zJ B τ' τ 0 s ^ 2 := by
  have h350 : lo ≤ l350 := Real.log_le_log (by norm_num) (by norm_num)
  have hpq : l350 ≤ hi := Real.log_le_log (by norm_num) (by norm_num)
  have c0 := (cont_fz h hlt hτ h350 le_rfl).2.1
  have cK := cont_fK h hlt hτ (bcO * aO) h350 le_rfl
  have cW := cont_fw0 h hlt hτ h350 le_rfl
  have cZ : ContinuousOn (fun s => zJ B τ' τ 0 s ^ 2) (Icc l350 hi) :=
    ((cz h hlt hτ 0).mono (Icc_subset_Icc h350 le_rfl)).pow 2
  have cL : ContinuousOn (fun s => YC0O * fz0 B τ' τ s + fK (bcO * aO) B τ' τ s) (Icc l350 hi) :=
    (continuousOn_const.mul c0).add cK
  have cR1 : ContinuousOn (fun s => e28 * Asm0.Gh00 * fw0 B τ' τ s) (Icc l350 hi) := continuousOn_const.mul cW
  have cR2 : ContinuousOn (fun s => Y2 * 2.5701748939521e-11 * zJ B τ' τ 0 s ^ 2) (Icc l350 hi) :=
    continuousOn_const.mul cZ
  have c0' : ContinuousOn (fun s => YC0O * fz0 B τ' τ s) (Icc l350 hi) := continuousOn_const.mul c0
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (c0'.intervalIntegrable_of_Icc (μ := volume) hpq)
      (cK.intervalIntegrable_of_Icc (μ := volume) hpq),
    ← intervalIntegral.integral_add (cR1.intervalIntegrable_of_Icc (μ := volume) hpq)
      (cR2.intervalIntegrable_of_Icc (μ := volume) hpq)]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hpq (cL.intervalIntegrable_of_Icc hpq)
    ((cR1.add cR2).intervalIntegrable_of_Icc hpq) fun s hs => ?_
  have hc : (0 : ℝ) < bcO * aO := by unfold bcO aO; norm_num
  have hK := lemmaLK_le (bcO * aO) s hc
  obtain ⟨y0, y1, y2⟩ := Yt_high ((Real.log_le_log (by norm_num) (by norm_num) : Real.log 250 ≤ l350).trans hs.1.le)
  rw [y0, y1, y2] at hK
  simp only [abs_zero, mul_zero, zero_mul, add_zero, zero_div] at hK
  obtain ⟨-, -, -, br⟩ := out_basis hs
  have ht := tout_mem hs
  have hsr := hN.outer.sup_rho (tout s) (Ioo_subset_Icc_self ht)
  rw [yO_tout, ← K0_eq, ← br] at hsr
  have hT := Th_nonneg s
  have hw := wA_nonneg s
  have hG : (Real.log 350) ≤ s := hs.1.le
  have hrate := rate_pt (YC0 := YC0O) (ya := 350) (Yhi := Y2) (P1 := 0) (P2 := 0) (s := s) hc (by norm_num) hG
  -- `rate_pt` needs `rem = 0`; on `O` we redo its estimate with the remainder kept
  have e1 : YC0O * Th s + Th s * (Y2 ^ 2 / (4 * (bcO * aO)) + 25 * Y2 / 2 + 5 * 0 + 0 / 2)
      = Th s * Ghat YC0O Y2 (bcO * aO) 0 0 := by unfold Ghat; ring
  have hG0 : 0 ≤ Ghat YC0O Y2 (bcO * aO) 0 0 := by
    unfold Ghat YC0O; norm_num [YC0f, g01, Ab00, Ab01, Ab02, At02, Ab10, Ab20, Ab21, FaO, FbO, pExp, aO, Y2, bcO]
  have he : Th s * Ghat YC0O Y2 (bcO * aO) 0 0 ≤ ((350 : ℝ) ^ 4)⁻¹ * Ghat YC0O Y2 (bcO * aO) 0 0 * wA s := by
    unfold Th
    have := mul_le_mul_of_nonneg_right (epsF_le (by norm_num : (0 : ℝ) < 350) hG) (mul_nonneg hw hG0)
    linarith
  have hn := mul_le_mul_of_nonneg_right zO hw
  have hY2 : 0 ≤ Y2 := by unfold Y2; norm_num
  have hrem : Y2 * (K0 s * |rem2 s - 8 * rem1 s|) / 2 ≤ Y2 * 2.5701748939521e-11 := by
    have := mul_le_mul_of_nonneg_left hsr hY2; linarith
  have q0 := sq_nonneg (zJ B τ' τ 0 s)
  have tot : YC0O * Th s + lemmaLK (bcO * aO) Th Th1 Th2 Yt Yt1 Yt2 s
      ≤ e28 * Asm0.Gh00 * wA s + Y2 * 2.5701748939521e-11 := by
    have := hrate  -- unused form kept out of the estimate
    clear this
    simp only [mul_zero, zero_div, add_zero] at e1
    linarith
  have := mul_le_mul_of_nonneg_right tot q0
  simp only [fz0, fK, fw0]
  nlinarith

/-- **The ramp `z₀²` budget**: base `YC0C`, Lemma L weight and the class part `q₀` give the field weight `Fq`. -/
theorem rate_ramp :
    YC0C * (∫ s in lo..l28, fz0 B τ' τ s) + (∫ s in lo..l28, fK (3 / 2 * Asm0.aminR) B τ' τ s)
        + (∫ s in lo..l28, K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_0_q_0_0 (tin s) * zJ B τ' τ 0 s ^ 2)
      ≤ ∫ s in lo..l28, Asm0.Fq (Real.exp s) * zJ B τ' τ 0 s ^ 2 := by
  have hpq : lo ≤ l28 := lo_lt_l28.le
  have hq : l28 ≤ hi := l28_lt_hi.le
  have c0 := (cont_fz h hlt hτ le_rfl hq).2.1
  have cK := cont_fK h hlt hτ (3 / 2 * Asm0.aminR) le_rfl hq
  have hsub : Icc lo l28 ⊆ Icc lo hi := Icc_subset_Icc le_rfl hq
  have cz0 := (cz h hlt hτ 0).mono hsub
  have ht : Continuous tin := by unfold tin; fun_prop
  have cq : ContinuousOn (fun s => K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_0_q_0_0 (tin s) * zJ B τ' τ 0 s ^ 2)
      (Icc lo l28) :=
    (continuous_K0.continuousOn.mul ((Asm0.prof_cont Asm0.DR_cont _).comp ht).continuousOn).mul (cz0.pow 2)
  have cF : ContinuousOn (fun s => Asm0.Fq (Real.exp s) * zJ B τ' τ 0 s ^ 2) (Icc lo l28) :=
    (exp_cont_ramp Asm0.Fq_cont).mul (cz0.pow 2)
  have cL : ContinuousOn (fun s => YC0C * fz0 B τ' τ s + fK (3 / 2 * Asm0.aminR) B τ' τ s
      + K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_0_q_0_0 (tin s) * zJ B τ' τ 0 s ^ 2) (Icc lo l28) :=
    ((continuousOn_const.mul c0).add cK).add cq
  have c0' : ContinuousOn (fun s => YC0C * fz0 B τ' τ s) (Icc lo l28) := continuousOn_const.mul c0
  have c0K : ContinuousOn (fun s => YC0C * fz0 B τ' τ s + fK (3 / 2 * Asm0.aminR) B τ' τ s) (Icc lo l28) :=
    c0'.add cK
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (c0'.intervalIntegrable_of_Icc (μ := volume) hpq)
      (cK.intervalIntegrable_of_Icc (μ := volume) hpq),
    ← intervalIntegral.integral_add (c0K.intervalIntegrable_of_Icc (μ := volume) hpq)
      (cq.intervalIntegrable_of_Icc (μ := volume) hpq)]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hpq (cL.intervalIntegrable_of_Icc hpq)
    (cF.intervalIntegrable_of_Icc hpq) fun s hs => ?_
  have hc : (0 : ℝ) < 3 / 2 * Asm0.aminR := by unfold Asm0.aminR; norm_num
  have hK := lemmaLK_le (3 / 2 * Asm0.aminR) s hc
  obtain ⟨y0, y1, y2⟩ := Yt_low (hs.2.le.trans (Real.log_le_log (by norm_num) (by norm_num)))
  rw [y0, y1, y2] at hK
  simp only [abs_zero, mul_zero, zero_mul, add_zero, zero_div] at hK
  obtain ⟨-, -, -, -, -, br, -⟩ := ramp_basis hs
  rw [br] at hK
  have hT := Th_nonneg s
  have hGr := mul_le_mul_of_nonneg_left Ghat_ramp_le hT
  have e1 : YC0C * Th s + Th s * (Ya ^ 2 / (4 * (3 / 2 * Asm0.aminR)) + 25 * Ya / 2 + 5 * 0 + 0 / 2)
      = Th s * Ghat YC0C Ya (3 / 2 * Asm0.aminR) 0 0 := by unfold Ghat; ring
  simp only [mul_zero, zero_div, add_zero] at e1
  have eFq : Asm0.Fq (Real.exp s) = K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_0_q_0_0 (tin s)
      + (2.2589502367863e3 * Th s + Ya * (K0 s * |NumD1.rhoR (tin s)| / 2)) := by
    simp only [Asm0.Fq, tOfR_exp, ← K0_eq, Th_ramp h hlt hτ hs, Ya]; ring
  have tot : YC0C * Th s + lemmaLK (3 / 2 * Asm0.aminR) Th Th1 Th2 Yt Yt1 Yt2 s
      + K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_0_q_0_0 (tin s) ≤ Asm0.Fq (Real.exp s) := by
    rw [eFq]; linarith
  have := mul_le_mul_of_nonneg_right tot (sq_nonneg (zJ B τ' τ 0 s))
  simp only [fz0, fK]
  nlinarith

end Fixed

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW0.rate_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rate_out
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW0.rate_ramp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rate_ramp

end CWFlow.Hairclip.Step3.SA.D1.PW0
