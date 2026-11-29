import CWFlow.Hairclip.SAD1.PW2Main
import CWFlow.Hairclip.SAD1.PW2L4Main
import CWFlow.Hairclip.SAD1.PW2S33
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# D1_L2 (fork M): the region bounds `Reg2` of the two class units (C1 `L⁴`, C2 S33), the integrability of the S33 density,
and the F3 link on `[250, 350]`

Records `writeup/lean_wp/D1_L2/` (LOG_M.md; pre-checks `tools/m_zone.py`, `tools/m_link.py`). New file.

* S33 densities (`C2.LS2, LS3, LSU`) per region: exact on `(14, 50)`, `[60, 250]`, `(350, 700)`; crude on the `[50, 60]` rise
  (`w₁ ≤ w_S`, `|w₁′| ≤ (w_S − w_C)·(15/8)·6` from `log(6/5) ≥ 1/6`) and on `[250, 350]` (`|cos|, |sin| ≤ 1`, `q ≤ Qm`,
  `Qm = (63/20)(15/8)/(2/7) ≥ π(15/8)/log(7/5)`).
* `S33_int`: interval integrability of `Θ(LS2 z₂² + LS3 z₃² + LSU z₄²)` (C2's term split `C2.dens_eq`).
* `link_M`: on `(250, 350)`, `YC₃ˢ + LY3 + LS3 ≤ Yz2(t)` (the F3 field function, `t = tz s`), from four coefficient
  inequalities (side a: `A, B, C`; side b: `A`) and the side-b weight bounds `w_b ≤ wBz`, `w_b′ ≤ wB1z`, `KG2 ≤ K_g`.
* `reg2_of`: `Reg2` from the numeric facts.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW2.M

open PW0 (Th Th_nonneg lg)
open LemmaO (sstep sstep1 sPoly sPoly1)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700
local notation "l350" => Real.log 350

/-! ### Region states -/

theorem st_low {s : ℝ} (h : s ≤ Real.log 250) : C2.cc s = 1 ∧ C2.ss s = 0 ∧ C2.qq s = 0 := by
  obtain ⟨e1, e2⟩ := PW1.th_low h
  unfold C2.cc C2.ss C2.qq; rw [e1, e2]; simp

theorem st_high {s : ℝ} (h : l350 ≤ s) : C2.cc s = 0 ∧ C2.ss s = 1 ∧ C2.qq s = 0 := by
  obtain ⟨e1, e2⟩ := PW1.th_high h
  unfold C2.cc C2.ss C2.qq; rw [e1, e2]; simp

theorem w1_low {s : ℝ} (h : s ≤ Real.log 50) : C2.w1 s = WsC ∧ C2.wd1 s = 0 := by
  have t0 : t5060 s ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) C2.l65_pos.le
  unfold C2.w1 C2.wd1; rw [Cut.sstep_le_zero t0, Cut.sstep1_le_zero t0]; simp

theorem log60_sub : Real.log 60 - Real.log 50 = Real.log (6 / 5) := by
  rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num

theorem w1_high {s : ℝ} (h : Real.log 60 ≤ s) : C2.w1 s = WsS ∧ C2.wd1 s = 0 := by
  have t1 : 1 ≤ t5060 s := by unfold t5060; rw [le_div_iff₀ C2.l65_pos]; linarith [log60_sub]
  unfold C2.w1 C2.wd1; rw [Cut.sstep_ge_one t1, Cut.sstep1_ge_one t1]; simp

theorem w2_out {s : ℝ} (h : l350 < s) : C2.w2 s = WsO ∧ C2.wd2 s = 0 := by
  have t1 : ¬ PW1.tz s ≤ 1 := by
    unfold PW1.tz; rw [not_le, lt_div_iff₀ PW1.l75_pos]; linarith [PW1.log350_sub]
  unfold C2.w2 C2.wd2; rw [if_neg t1, if_neg t1]; simp

theorem M1f_core {s : ℝ} (h : s < Real.log 60) : PW1.M1f s = 13 / 25 := by unfold PW1.M1f; rw [if_pos h]
theorem M1f_seg {s : ℝ} (h1 : Real.log 60 ≤ s) (h2 : s < l350) : PW1.M1f s = 61 / 100 := by
  unfold PW1.M1f; rw [if_neg (not_lt.2 h1), if_pos h2]
theorem M1f_out {s : ℝ} (h : l350 ≤ s) : PW1.M1f s = 583 / 500 := by
  have h60 : ¬ s < Real.log 60 := not_lt.2 ((lg (by norm_num) (by norm_num)).trans h)
  unfold PW1.M1f; rw [if_neg h60, if_neg (not_lt.2 h)]

/-! ### The S33 region constants -/

def S2C : ℝ := C2.KR1 * 25 * (13 / 25) ^ 2
def S3C : ℝ := C2.KG1 * (5 * WsC) ^ 2 + C2.KQ1 * (13 / 25) ^ 2
def SUC : ℝ := C2.KU1 * WsC ^ 2
def S3R : ℝ := C2.KG1 * (5 * WsS + (WsS - WsC) * (15 / 8 * 6)) ^ 2 + C2.KQ1 * (13 / 25) ^ 2
def SUR : ℝ := C2.KU1 * WsS ^ 2
def S2S : ℝ := C2.KR1 * 25 * (61 / 100) ^ 2
def S3S : ℝ := C2.KG1 * (5 * WsS) ^ 2 + C2.KQ1 * (61 / 100) ^ 2
def S2O : ℝ := C2.KR2 * 25 * (583 / 500) ^ 2 + cHs2 / 2 * muHs2 * 1 ^ 2 * (583 / 500 / Z1) ^ 2
def S3O : ℝ := C2.KG2 * (5 * WsO) ^ 2 + C2.KQ2 * (583 / 500) ^ 2 + cHs3 / 2 * muHs3 * (583 / 500 / Z1) ^ 2
def SUO : ℝ := C2.KU2 * WsO ^ 2
/-- Crude `q` bound on `[250, 350]`. -/
def Qm : ℝ := 63 / 20 * (15 / 8) / (2 / 7)
def S2M : ℝ := (C2.KR1 + C2.KR2) * (5 + Qm) ^ 2 * (61 / 100) ^ 2 + cHs2 / 2 * muHs2 * (1 + Qm / 5) ^ 2 * (61 / 100 / Z1) ^ 2
def L2M : ℝ := W2S ^ 2 * (C1.K21 + C1.K22) + (5 + Qm) ^ 2 * (61 / 100) ^ 2 * (C1.Bq1 + C1.Bq2)

theorem l75_ge : 2 / 7 ≤ PW1.l75 := by
  unfold PW1.l75; have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 7 / 5); norm_num at this ⊢; linarith
theorem l65_ge : 1 / 6 ≤ Real.log (6 / 5) := by
  have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 6 / 5); norm_num at this ⊢; linarith
theorem qmax_le : π * (15 / 8 / PW1.l75) ≤ Qm := by
  have hl := PW1.l75_pos; have hp := Real.pi_lt_d2; have hp0 := Real.pi_pos
  unfold Qm
  have : 15 / 8 / PW1.l75 ≤ 15 / 8 / (2 / 7) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) l75_ge
  have h2 : π * (15 / 8 / PW1.l75) ≤ 63 / 20 * (15 / 8 / (2 / 7)) :=
    mul_le_mul (by linarith [hp] : π ≤ 63 / 20) this (by positivity) (by norm_num)
  linarith
theorem qmaxC_le : C1.Qmax ≤ Qm := by
  unfold C1.Qmax; have := qmax_le; rwa [mul_div_assoc]

theorem LS_core {s : ℝ} (h : s ≤ Real.log 50) : C2.LS2 s = S2C ∧ C2.LS3 s = S3C ∧ C2.LSU s = SUC := by
  obtain ⟨c1, c2, c3⟩ := st_low (h.trans (lg (by norm_num) (by norm_num)))
  obtain ⟨w, wd⟩ := w1_low h
  have hM := M1f_core (h.trans_lt (Real.log_lt_log (by norm_num) (by norm_num)))
  unfold C2.LS2 C2.LS3 C2.LSU C2.gs1 C2.gs2 S2C S3C SUC
  simp only [c1, c2, c3, w, wd, hM, abs_zero]
  refine ⟨by ring, by ring, by ring⟩

theorem LS_rise {s : ℝ} (h1 : Real.log 50 ≤ s) (h2 : s < Real.log 60) :
    C2.LS2 s = S2C ∧ C2.LS3 s ≤ S3R ∧ C2.LSU s ≤ SUR := by
  obtain ⟨c1, c2, c3⟩ := st_low (h2.le.trans (lg (by norm_num) (by norm_num)))
  have hM := M1f_core h2
  have w := C2.w1_le s; have wd := C2.wd1_le s
  have hk := C2.KG1_pos; have hu := C2.KU1_pos
  have e6 : 15 / 8 / Real.log (6 / 5) ≤ 15 / 8 * 6 := by
    rw [div_le_iff₀ C2.l65_pos]; have := l65_ge; nlinarith
  have hWW := C2.WsC_le_WsS
  have wd' : |C2.wd1 s| ≤ (WsS - WsC) * (15 / 8 * 6) :=
    wd.trans (mul_le_mul_of_nonneg_left e6 (by linarith))
  have g0 : 0 ≤ 5 * C2.w1 s + |C2.wd1 s| := by have := C2.w1_nonneg s; positivity
  have g1 : 5 * C2.w1 s + |C2.wd1 s| ≤ 5 * WsS + (WsS - WsC) * (15 / 8 * 6) := by linarith [w.2]
  have g2 := pow_le_pow_left₀ g0 g1 2
  have w2' := pow_le_pow_left₀ (C2.w1_nonneg s) w.2 2
  unfold C2.LS2 C2.LS3 C2.LSU C2.gs1 C2.gs2 S2C S3R SUR
  simp only [c1, c2, c3, hM, abs_zero]
  refine ⟨by ring, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left g2 hk.le; nlinarith
  · have := mul_le_mul_of_nonneg_left w2' hu.le; nlinarith

theorem LS_seg {s : ℝ} (h1 : Real.log 60 ≤ s) (h2 : s ≤ Real.log 250) :
    C2.LS2 s = S2S ∧ C2.LS3 s = S3S ∧ C2.LSU s = SUR := by
  obtain ⟨c1, c2, c3⟩ := st_low h2
  obtain ⟨w, wd⟩ := w1_high h1
  have hM := M1f_seg h1 (h2.trans_lt (Real.log_lt_log (by norm_num) (by norm_num)))
  unfold C2.LS2 C2.LS3 C2.LSU C2.gs1 C2.gs2 S2S S3S SUR
  simp only [c1, c2, c3, w, wd, hM, abs_zero]
  refine ⟨by ring, by ring, by ring⟩

theorem LS_out {s : ℝ} (h : l350 < s) : C2.LS2 s = S2O ∧ C2.LS3 s = S3O ∧ C2.LSU s = SUO := by
  obtain ⟨c1, c2, c3⟩ := st_high h.le
  obtain ⟨w, wd⟩ := w2_out h
  have hM := M1f_out h.le
  unfold C2.LS2 C2.LS3 C2.LSU C2.gs1 C2.gs2 S2O S3O SUO
  simp only [c1, c2, c3, w, wd, hM, abs_zero]
  refine ⟨by ring, by ring, by ring⟩

theorem LS_mid {s : ℝ} (h1 : Real.log 250 < s) (h2 : s < l350) (hU : C2.KU2 * WsO ^ 2 ≤ C2.KU1 * WsS ^ 2) :
    C2.LS2 s ≤ S2M ∧ C2.LSU s ≤ SUR := by
  have h60 : Real.log 60 ≤ s := (lg (by norm_num) (by norm_num)).trans h1.le
  have hM := M1f_seg h60 h2
  obtain ⟨w, -⟩ := w1_high h60
  have cc1 := C2.cc_le s; have ss1 := C2.ss_le s
  have cc0 : 0 ≤ C2.cc s := abs_nonneg _; have ss0 : 0 ≤ C2.ss s := abs_nonneg _
  have qq0 : 0 ≤ C2.qq s := by unfold C2.qq; positivity
  have qq1 : C2.qq s ≤ Qm := (C2.qq_le s).trans qmax_le
  have sc : C2.cc s ^ 2 + C2.ss s ^ 2 = 1 := by
    unfold C2.cc C2.ss; rw [sq_abs, sq_abs, add_comm]; exact Real.sin_sq_add_cos_sq _
  have hk1 := C2.KR1_pos; have hk2 := C2.KR2_pos; have hc2 := C2.cHs2_pos; have hm2 := C2.muHs2_pos
  have hu1 := C2.KU1_pos
  have a1 : (5 * C2.cc s + C2.qq s) ^ 2 ≤ (5 + Qm) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have a2 : (5 * C2.ss s + C2.qq s) ^ 2 ≤ (5 + Qm) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have a3 : (C2.ss s + C2.qq s / 5) ^ 2 ≤ (1 + Qm / 5) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have w2 := C2.w2_le s
  have b2 : C2.w2 s ^ 2 ≤ WsO ^ 2 := pow_le_pow_left₀ (C2.w2_nonneg s) w2.2 2
  have hu2 := C2.KU2_pos
  unfold C2.LS2 C2.LSU S2M SUR
  rw [hM, w]
  constructor
  · have m1 := mul_le_mul_of_nonneg_left a1 (mul_nonneg hk1.le (by norm_num : (0 : ℝ) ≤ (61 / 100) ^ 2))
    have m2 := mul_le_mul_of_nonneg_left a2 (mul_nonneg hk2.le (by norm_num : (0 : ℝ) ≤ (61 / 100) ^ 2))
    have m3 := mul_le_mul_of_nonneg_left a3 (mul_nonneg (by positivity : (0 : ℝ) ≤ cHs2 / 2 * muHs2)
      (by unfold Z1; norm_num : (0 : ℝ) ≤ (61 / 100 / Z1) ^ 2))
    nlinarith
  · have m1 := mul_le_mul_of_nonneg_left b2 hu2.le
    have e : C2.KU1 * WsS ^ 2 = C2.KU1 * WsS ^ 2 * (C2.cc s ^ 2 + C2.ss s ^ 2) := by rw [sc, mul_one]
    nlinarith [sq_nonneg (C2.cc s), sq_nonneg (C2.ss s)]

/-! ### Integrability of the S33 density -/

section Fixed

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}
variable (h : SAHypT S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ')
include h hlt hτ

theorem S33_int : IntervalIntegrable (fL2 C2.LS2 C2.LS3 C2.LSU B τ' τ) volume lo hi := by
  have hab := Cut.lohi
  have z2 := PW0.cz h hlt hτ 2; have z3 := PW0.cz h hlt hτ 3; have z4 := PW0.cz h hlt hτ 4
  have sT : Continuous fun s => √(Th s) := Real.continuous_sqrt.comp PW0.continuous_Th
  have t1 : IntervalIntegrable (fun s => (√(Th s) * C2.gs1 s) ^ 2 * zJ B τ' τ 3 s ^ 2) volume lo hi :=
    (by have := C2.cont_gs1; fun_prop : ContinuousOn (fun s => (√(Th s) * C2.gs1 s) ^ 2 * zJ B τ' τ 3 s ^ 2) (Icc lo hi)).intervalIntegrable_of_Icc hab
  have t2 : IntervalIntegrable (fun s => PW1.phi1 s * PW1.M1f s ^ 2 * zJ B τ' τ 3 s ^ 2) volume lo hi :=
    PW1.ii_conv (PW1.ii_M 2 (PW1.cont_phi1.continuousOn.mul (z3.pow 2))) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply]; ring)
  have t3 : IntervalIntegrable (fun s => PW1.k11 s ^ 2 * PW1.M1f s ^ 2 * zJ B τ' τ 2 s ^ 2) volume lo hi :=
    PW1.ii_conv (PW1.ii_M 2 ((PW1.cont_k11.pow 2).continuousOn.mul (z2.pow 2))) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply]; ring)
  have t4 : IntervalIntegrable (fun s => PW1.phi1 s * C2.w1 s ^ 2 * zJ B τ' τ 4 s ^ 2) volume lo hi :=
    (by have := C2.cont_w1; have := PW1.cont_phi1; fun_prop : ContinuousOn (fun s => PW1.phi1 s * C2.w1 s ^ 2 * zJ B τ' τ 4 s ^ 2) (Icc lo hi)).intervalIntegrable_of_Icc hab
  have t5 : IntervalIntegrable (fun s => (√(Th s) * C2.gs2 s) ^ 2 * zJ B τ' τ 3 s ^ 2) volume lo hi := by
    have := PW1.ii_sm (F := fun s => (√(Th s)) ^ 2 * zJ B τ' τ 3 s ^ 2) hab ((sT.continuousOn.pow 2).mul (z3.pow 2)) (C2.meas_gs2.pow_const 2)
      (fun s => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (C2.gs2_le s) 2)
    exact this.congr fun s _ => by ring
  have t6 : IntervalIntegrable (fun s => PW1.phi2 s * PW1.M1f s ^ 2 * zJ B τ' τ 3 s ^ 2) volume lo hi :=
    PW1.ii_conv (PW1.ii_M 2 (PW1.cont_phi2.continuousOn.mul (z3.pow 2))) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply]; ring)
  have t7 : IntervalIntegrable (fun s => PW1.k12 s ^ 2 * PW1.M1f s ^ 2 * zJ B τ' τ 2 s ^ 2) volume lo hi :=
    PW1.ii_conv (PW1.ii_M 2 ((PW1.cont_k12.pow 2).continuousOn.mul (z2.pow 2))) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply]; ring)
  have t8 : IntervalIntegrable (fun s => PW1.phi2 s * C2.w2 s ^ 2 * zJ B τ' τ 4 s ^ 2) volume lo hi :=
    (by have := C2.cont_w2; have := PW1.cont_phi2; fun_prop : ContinuousOn (fun s => PW1.phi2 s * C2.w2 s ^ 2 * zJ B τ' τ 4 s ^ 2) (Icc lo hi)).intervalIntegrable_of_Icc hab
  have hs := ((((((((t1.const_mul C2.KG1).add (t2.const_mul C2.KQ1)).add (t3.const_mul C2.KR1)).add
    (t4.const_mul C2.KU1)).add (t5.const_mul C2.KG2)).add (t6.const_mul (C2.KQ2 + cHs3 / 2 * muHs3 / Z1 ^ 2))).add
    (t7.const_mul (C2.KR2 + cHs2 / 2 * muHs2 / (25 * Z1 ^ 2)))).add (t8.const_mul C2.KU2))
  refine hs.congr fun s _ => ?_
  simp only [fL2]
  rw [C2.dens_eq]

end Fixed

/-! ### The F3 link on `[250, 350]` -/

/-- The four field coefficients that the zone densities must meet (`NumD1L2.Yz2`, comps rows `a`, `b`). -/
def CAa (YC3S : ℝ) : ℝ := YC3S + C1.LY3a + 25 * WsS ^ 2 * C2.KG1 + C2.KQ1 * (61 / 100) ^ 2
def CBa : ℝ := 10 * WsS ^ 2 * C2.KG1
def CCa : ℝ := WsS ^ 2 * C2.KG1
def CAb (YC3S : ℝ) : ℝ := YC3S + C1.LY3b + C2.KQ2 * (61 / 100) ^ 2 + cHs3 / 2 * muHs3 * (61 / 100 / Z1) ^ 2

theorem link_M (hN2 : NumD1L2.NumD1L2) {YC3S s : ℝ} (h1 : Real.log 250 < s) (h2 : s < l350)
    (ha : CAa YC3S ≤ 8.4096366057958e2 + 1.1901112992203e1 / Real.log 2)
    (hb : CBa ≤ 2.2013882107988e1 + 1.031900729494e0 / Real.log 2)
    (hc : CCa ≤ 2.2013882106975e0 + 1.0319007237768e-1 / Real.log 2)
    (hd : CAb YC3S ≤ 1.8059374786437e3 + 0 / Real.log 2) :
    YC3S + (C1.LY3 s + C2.LS3 s) ≤ NumD1L2.Yz2 (PW1.tz s) := by
  have h60 : Real.log 60 ≤ s := (lg (by norm_num) (by norm_num)).trans h1.le
  have hM := M1f_seg h60 h2
  obtain ⟨w, wd⟩ := w1_high h60
  set t := PW1.tz s with ht
  have t0 : 0 ≤ t := div_nonneg (by linarith) PW1.l75_pos.le
  have t1 : t ≤ 1 := by rw [ht]; unfold PW1.tz; rw [div_le_one PW1.l75_pos]; linarith [PW1.log350_sub]
  have hS : sstep t = sPoly t := by unfold sstep; rw [LemmaO.clamp01_of_mem t0 t1]
  have hS1 : sstep1 t = sPoly1 t := by unfold sstep1; rw [LemmaO.clamp01_of_mem t0 t1]
  set c := Real.cos (PW1.th s) with hcdef
  set sn := Real.sin (PW1.th s) with hsdef
  set Q := NumD1.qZ t with hQdef
  have hcA : NumD1.chiA t = c ^ 2 := by unfold NumD1.chiA; rw [← hS]; rfl
  have hcB : NumD1.chiB t = sn ^ 2 := by unfold NumD1.chiB; rw [← hS]; rfl
  have hQ : 2 * |PW1.thd s| = Q := by
    simp only [Q, NumD1.qZ, PW1.thd, ← ht, hS1]
    rw [abs_mul, abs_div, abs_div, abs_of_pos Real.pi_pos, abs_two, abs_of_pos PW1.l75_pos]
    unfold PW1.l75; ring
  have hQ0 : 0 ≤ Q := by rw [← hQ]; positivity
  have sc : c ^ 2 + sn ^ 2 = 1 := by rw [add_comm]; exact Real.sin_sq_add_cos_sq _
  -- the side-b weight
  have hw2 : C2.w2 s = wB s := by unfold C2.w2; rw [if_pos (by rw [← ht]; exact t1)]
  have hwd2 : C2.wd2 s = wB1 s := by unfold C2.wd2; rw [if_pos (by rw [← ht]; exact t1)]
  have wle : wB s ≤ NumD1L2.wBz t := by
    have e1 := C2.WsS_le; have e2 := C2.dW_le
    unfold wB NumD1L2.wBz; rw [← ht]
    split_ifs with hh
    · exact e1
    · have : 0 ≤ 5 * t - 4 := by linarith [not_le.1 hh]
      nlinarith
  have wdle : wB1 s ≤ NumD1L2.wB1z t := by
    have e2 := C2.dW_le
    unfold wB1 NumD1L2.wB1z; rw [← ht]
    split_ifs
    · exact le_rfl
    · unfold PW1.l75
      exact div_le_div_of_nonneg_right (by linarith) (Real.log_pos (by norm_num)).le
  have wb0 : 0 ≤ wB s := by rw [← hw2]; exact C2.w2_nonneg s
  have wd0 : 0 ≤ wB1 s := by rw [← hwd2]; exact C2.wd2_nonneg s
  have hssq : √(NumD1.chiB t) = |sn| := by rw [hcB, Real.sqrt_sq_eq_abs]
  have hcsq : √(NumD1.chiA t) = |c| := by rw [hcA, Real.sqrt_sq_eq_abs]
  have gle : C2.gs2 s ≤ NumD1L2.gZ2 t := by
    unfold C2.gs2 NumD1L2.gZ2; rw [hssq, hw2, hwd2]
    unfold C2.ss C2.qq; rw [← hsdef, hQ, abs_of_nonneg wd0]
    have k1 : 0 ≤ 5 * |sn| + Q := by positivity
    have := mul_le_mul_of_nonneg_left wle k1
    have := mul_le_mul_of_nonneg_left wdle (abs_nonneg sn)
    linarith
  have g0 : 0 ≤ C2.gs2 s := C2.gs2_nonneg s
  have gsq : C2.gs2 s ^ 2 ≤ NumD1L2.gZ2 t ^ 2 := pow_le_pow_left₀ g0 gle 2
  have kg := C2.KG2_le
  have G : C2.KG2 * C2.gs2 s ^ 2 ≤ 9.3380108272694e-2 * NumD1L2.gZ2 t ^ 2 :=
    mul_le_mul (by norm_num at kg ⊢; linarith) gsq (sq_nonneg _) (by norm_num)
  have hc2 : |c| ^ 2 = c ^ 2 := sq_abs c
  have hs2 : |sn| ^ 2 = sn ^ 2 := sq_abs sn
  -- expand the densities
  rw [C1.L4_mix_Y3 h1 h2]
  unfold NumD1L2.Yz2 C2.LS3 C2.gs1
  rw [hcsq, hssq, hcA, hcB, hM, w, wd]
  unfold PW1.chi1 PW1.chi2 C2.cc C2.ss C2.qq
  rw [← hcdef, ← hsdef, hQ, hc2, hs2]
  simp only [abs_zero, mul_zero, add_zero, zero_div]
  have expA : C2.KG1 * ((5 * |c| + Q) * WsS) ^ 2 = 25 * WsS ^ 2 * C2.KG1 * c ^ 2 + CBa * (|c| * Q) + CCa * Q ^ 2 := by
    unfold CBa CCa; rw [← hc2]; ring
  have qa : 0 ≤ |c| * Q := mul_nonneg (abs_nonneg _) hQ0
  have qb : 0 ≤ |sn| * Q := mul_nonneg (abs_nonneg _) hQ0
  have k1 := mul_le_mul_of_nonneg_right ha (sq_nonneg c)
  have k2 := mul_le_mul_of_nonneg_right hd (sq_nonneg sn)
  have k3 := mul_le_mul_of_nonneg_right hb qa
  have k4 := mul_le_mul_of_nonneg_right hc (sq_nonneg Q)
  simp only [zero_div, add_zero] at k2
  unfold CAa at k1; unfold CAb at k2
  have ec : YC3S = YC3S * c ^ 2 + YC3S * sn ^ 2 := by rw [← mul_add, sc, mul_one]
  have nb : 0 ≤ 1.5689171680607e-9 * |sn| * Q := by positivity
  have nc : 0 ≤ 1.2532387051915e-12 * Q ^ 2 := by positivity
  linarith [k1, k2, k3, k4, ec, nb, nc, expA, G]

/-! ### `Reg2` -/

/-- **`Reg2` for the two units** (C1 `L⁴` + C2 S33) from the numeric facts. -/
theorem reg2_of (hN2 : NumD1L2.NumD1L2) {YC3C YC3S YC3O : ℝ}
    (hYc : YC3C + (C1.LY3C + S3C) ≤ YaL) (hYr : YC3C + (C1.LY3C + S3R) ≤ Y1L)
    (hYs : YC3S + (C1.LY3S + S3S) ≤ Y1L) (hYo : YC3O + (C1.LY3O + S3O) ≤ Y2L)
    (ha : CAa YC3S ≤ 8.4096366057958e2 + 1.1901112992203e1 / Real.log 2)
    (hb : CBa ≤ 2.2013882107988e1 + 1.031900729494e0 / Real.log 2)
    (hc : CCa ≤ 2.2013882106975e0 + 1.0319007237768e-1 / Real.log 2)
    (hd : CAb YC3S ≤ 1.8059374786437e3 + 0 / Real.log 2)
    (hF : (5.6631530503167e3 : ℝ) ≤ Y2L) (hU : C2.KU2 * WsO ^ 2 ≤ C2.KU1 * WsS ^ 2) :
    Reg2 (tL2 C1.LY2 C2.LS2) (tL2 C1.LY3 C2.LS3) (tL2 C1.LU C2.LSU) YC3C YC3S YC3O
      (C1.LY2C + S2C) (C1.LY2C + S2C) (C1.LY2S + S2S) (L2M + S2M) (C1.LY2O + S2O) SUC SUR SUR SUR SUO where
  c := fun s hs => by
    have h50 := hs.2.le
    have h60 : s < Real.log 60 := hs.2.trans (Real.log_lt_log (by norm_num) (by norm_num))
    obtain ⟨a1, a2⟩ := C1.L4_core h60
    obtain ⟨b1, b2, b3⟩ := LS_core h50
    unfold tL2; rw [a1, a2, b1, b2, b3]; unfold C1.LU
    exact ⟨le_rfl, hYc, by linarith⟩
  r := fun s hs => by
    obtain ⟨a1, a2⟩ := C1.L4_core hs.2
    obtain ⟨b1, b2, b3⟩ := LS_rise hs.1.le hs.2
    unfold tL2; rw [a1, a2, b1]; unfold C1.LU
    exact ⟨le_rfl, by linarith, by linarith⟩
  sg := fun s hs => by
    obtain ⟨a1, a2⟩ := C1.L4_seg hs.1.le hs.2.le
    obtain ⟨b1, b2, b3⟩ := LS_seg hs.1.le hs.2.le
    unfold tL2; rw [a1, a2, b1, b2, b3]; unfold C1.LU
    exact ⟨le_rfl, hYs, by linarith⟩
  m := fun s hs => by
    obtain ⟨b1, b3⟩ := LS_mid hs.1 hs.2 hU
    have a1 := C1.L4_mix_Y2_le hs.1 hs.2
    have q := qmaxC_le
    have q0 : 0 ≤ C1.Qmax := by unfold C1.Qmax; have := PW1.l75_pos; have := Real.pi_pos; positivity
    have B0 : 0 ≤ C1.Bq1 + C1.Bq2 := by have := C1.Bq1_pos; have := C1.Bq2_pos; linarith
    have qq : (5 + C1.Qmax) ^ 2 ≤ (5 + Qm) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have a1' : C1.LY2 s ≤ L2M := by
      unfold L2M; refine a1.trans ?_
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right qq (by norm_num : (0 : ℝ) ≤ (61 / 100) ^ 2)) B0
      linarith
    have hl := link_M hN2 hs.1 hs.2 ha hb hc hd
    have ht : PW1.tz s ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [hs.1]) PW1.l75_pos.le,
      by unfold PW1.tz; rw [div_le_one PW1.l75_pos]; linarith [PW1.log350_sub, hs.2]⟩
    have hz := hN2.zone.Ycoef_250_350_lvl2 (PW1.tz s) ht
    unfold tL2; unfold C1.LU
    exact ⟨by linarith, by linarith, by linarith⟩
  o := fun s hs => by
    obtain ⟨a1, a2⟩ := C1.L4_out hs.1.le
    obtain ⟨b1, b2, b3⟩ := LS_out hs.1
    unfold tL2; rw [a1, a2, b1, b2, b3]; unfold C1.LU
    exact ⟨le_rfl, hYo, by linarith⟩

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.M.link_M' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms link_M
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.M.reg2_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reg2_of
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.M.S33_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms S33_int

end CWFlow.Hairclip.Step3.SA.D1.PW2.M
