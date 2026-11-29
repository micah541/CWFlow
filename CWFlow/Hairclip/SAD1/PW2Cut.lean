import CWFlow.Hairclip.SAD1.PW2CutFTC
import CWFlow.Hairclip.SAD1.PW2CutPt
import CWFlow.Hairclip.SAD1.PW2CutSplit

/-!
# D1_L2 fork D1: **`CutRampSpec2`** — the inner-ramp cutoff terms at level 2

Records `writeup/lean_wp/D1_L2/` (`LOG_D1.md`). New file. Chain `ramp_rep.level_terms` at `j = 2` (pairs mode J, top pair
route IBP, Lemma P(i)), `assembly_rep.py:154–208`:

* `PW2CutFTC.cQ2_ramp_eq`: one FTC replaces the integrations by parts (pairs (0,3), (1,3), (2,3), top pair twice, (2,2,3));
  the boundary function vanishes at `ln 14` and its value at `ln 28` is `−εω(28)A₂(28)(120/ln³2)z₂(28)² ≤ 0`
  (**Lemma P(i): point term dropped by its sign**, `Bd2_l28_nonpos`);
* `ramp2_pt` (pointwise, box bounds of the `A`-jets, `PW2.PW2.B.coef_bounds2`, top-jet splits `r12_bound`, `r23_bound`) and
  `T?_le` (merged coefficients ≤ the `NumD1L2Comps` lists, `PW2CutNum`);
* Young for the top pair (`δ_top a_min(0.05)`) and class (2,4) (`δ₂₄ a_min(0.05)`) against `Θz₄²` (`Θ = εωS²` on the ramp);
* the cubic classes against `Kcls` via the `RampPlain2` fields;
* `cutRampSpec2_holds : PW2.CutRampSpec2`.
-/

open Set Real MeasureTheory intervalIntegral

set_option linter.dupNamespace false

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW2.D1

open Cut (tin)
open PW0 (K0 Th Vk)
open LemmaO (coefA coefA1 coefA2 coefB coefB1)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700
local notation "l28" => Real.log 28

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

theorem BR_cont (m q : ℕ) : Continuous (NumD1L2.BR m q) := by
  unfold NumD1L2.BR
  split
  all_goals first
    | exact continuous_const
    | (unfold NumD1L2.BR_1_0; fun_prop) | (unfold NumD1L2.BR_1_1; fun_prop) | (unfold NumD1L2.BR_1_2; fun_prop)
    | (unfold NumD1L2.BR_2_0; fun_prop) | (unfold NumD1L2.BR_2_1; fun_prop) | (unfold NumD1L2.BR_2_2; fun_prop)
    | (unfold NumD1L2.BR_3_0; fun_prop) | (unfold NumD1L2.BR_3_1; fun_prop)

theorem BR3_cont (m q : ℕ) : Continuous (NumD1L2.BR3 m q) := by
  unfold NumD1L2.BR3
  split
  all_goals first
    | exact continuous_const | (unfold NumD1L2.BR3_1_0; fun_prop) | (unfold NumD1L2.BR3_2_0; fun_prop)

theorem continuous_tin : Continuous tin := by unfold tin; fun_prop

theorem cont_profR2 (l : NumD1.Comps) : Continuous fun s => NumD1.prof NumD1L2.BR l (tin s) :=
  (Asm0.prof_cont BR_cont l).comp continuous_tin

/-! ### The ramp weights along `y = e^s` -/

theorem Ftop2_exp (s : ℝ) :
    Asm2.Ftop2 (Real.exp s) = K0 s * NumD1.prof NumD1L2.BR NumD1L2.c_F2_ramp_2_top2_1 (tin s) := by
  simp only [Asm2.Ftop2, PW0.tOfR_exp, PW0.K0_eq]; try ring
theorem F22_exp (s : ℝ) :
    Asm2.F22 (Real.exp s) = K0 s * NumD1.prof NumD1L2.BR NumD1L2.c_F2_ramp_2_cls22_data_2_1 (tin s) := by
  simp only [Asm2.F22, PW0.tOfR_exp, PW0.K0_eq]; try ring
theorem F23_exp (s : ℝ) :
    Asm2.F23 (Real.exp s) = K0 s * NumD1.prof NumD1L2.BR NumD1L2.c_F2_ramp_2_cls23_data_2_1 (tin s) := by
  simp only [Asm2.F23, PW0.tOfR_exp, PW0.K0_eq]; try ring
theorem FtopY_exp (s : ℝ) :
    Asm2.FtopY (Real.exp s) = (NumD1.prof NumD1L2.BR3 NumD1L2.c_F2_ramp_2_topY_1 (tin s)
      / (10 - 15 * tin s + 6 * tin s ^ 2)) ^ 2 * K0 s := by
  simp only [Asm2.FtopY, PW0.tOfR_exp, PW0.K0_eq]; try rfl
theorem Fy24_exp (s : ℝ) :
    Asm2.Fy24 (Real.exp s) = (NumD1.prof NumD1L2.BR3 NumD1L2.c_F2_ramp_2_cls24_young_1 (tin s)
      / (10 - 15 * tin s + 6 * tin s ^ 2)) ^ 2 * K0 s := by
  simp only [Asm2.Fy24, PW0.tOfR_exp, PW0.K0_eq]; try rfl

theorem cont_young (l : NumD1.Comps) : Continuous fun s => (NumD1.prof NumD1L2.BR3 l (tin s)
      / (10 - 15 * tin s + 6 * tin s ^ 2)) ^ 2 * K0 s := by
  have hp := (Asm0.prof_cont BR3_cont l).comp continuous_tin
  have hq : Continuous fun s => 10 - 15 * tin s + 6 * tin s ^ 2 := by have := continuous_tin; fun_prop
  exact ((hp.div hq fun s => (Asm0.quad_pos (tin s)).ne').pow 2).mul PW0.continuous_K0

/-! ### `prof BR = S · (prof BR3 / (10 − 15t + 6t²))` for the two Young lists -/

theorem prof_young_eq {l : NumD1.Comps} (hl : l = NumD1L2.c_F2_ramp_2_topY_1 ∨ l = NumD1L2.c_F2_ramp_2_cls24_young_1)
    {t : ℝ} (ht : 0 ≤ t) :
    NumD1.prof NumD1L2.BR l t = LemmaO.sPoly t * (NumD1.prof NumD1L2.BR3 l t / (10 - 15 * t + 6 * t ^ 2)) := by
  obtain ⟨e1, e2⟩ := NumD1L2.BR_eq_t3 t
  have hq := (Asm0.quad_pos t).ne'
  rw [NumD1.sPoly_eq t, mul_assoc, mul_div_cancel₀ _ hq]
  rcases hl with rfl | rfl <;>
  · simp only [NumD1.prof, NumD1L2.c_F2_ramp_2_topY_1, NumD1L2.c_F2_ramp_2_cls24_young_1, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, e1, e2, abs_mul, abs_pow, abs_of_nonneg ht]
    ring

/-- Young against `δ a_min(0.05) Θ z₄²` (`Θ = K S²`). -/
theorem young2 {l : NumD1.Comps} (hl : l = NumD1L2.c_F2_ramp_2_topY_1 ∨ l = NumD1L2.c_F2_ramp_2_cls24_young_1)
    {t K δ z2 z4 : ℝ} (ht : 0 ≤ t) (hK : 0 < K) (hδ : 0 < δ) :
    K * NumD1.prof NumD1L2.BR l t * (|z2| * |z4|)
      ≤ δ * Asm0.aminR * (K * LemmaO.sPoly t ^ 2) * z4 ^ 2
        + (4 * Asm0.aminR * δ)⁻¹ * ((NumD1.prof NumD1L2.BR3 l t / (10 - 15 * t + 6 * t ^ 2)) ^ 2 * K) * z2 ^ 2 := by
  set R := NumD1.prof NumD1L2.BR3 l t / (10 - 15 * t + 6 * t ^ 2)
  have hS0 : 0 ≤ LemmaO.sPoly t := by
    rw [NumD1.sPoly_eq]; exact mul_nonneg (pow_nonneg ht 3) (Asm0.quad_pos t).le
  have hd : 0 < δ * Asm0.aminR * K := by unfold Asm0.aminR; positivity
  have hy := PW0.young_abs (w := K * R) (x := z2) (y := LemmaO.sPoly t * z4) hd
  rw [abs_mul (LemmaO.sPoly t), abs_of_nonneg hS0] at hy
  rw [prof_young_eq hl ht]
  have e1 : K * (LemmaO.sPoly t * R) * (|z2| * |z4|) = K * R * (|z2| * (LemmaO.sPoly t * |z4|)) := by ring
  have e2 : (K * R) ^ 2 / (4 * (δ * Asm0.aminR * K)) = (4 * Asm0.aminR * δ)⁻¹ * (R ^ 2 * K) := by
    have : Asm0.aminR ≠ 0 := by unfold Asm0.aminR; positivity
    field_simp
  rw [e1]
  refine hy.trans (le_of_eq ?_)
  rw [e2]; ring

/-! ### The pointwise bound and the integral -/

/-- The integrand of the right-hand side of `CutRampSpec2`. -/
def Gs (B : BSData) (τ' τ s : ℝ) : ℝ :=
  K0 s * NumD1.prof NumD1L2.BR NumD1L2.c_F2_ramp_2_q_0_0 (tin s) * zJ B τ' τ 0 s ^ 2
    + K0 s * NumD1.prof NumD1L2.BR NumD1L2.c_F2_ramp_2_q_1_1 (tin s) * zJ B τ' τ 1 s ^ 2
    + K0 s * NumD1.prof NumD1L2.BR NumD1L2.c_F2_ramp_2_q_2_1 (tin s) * zJ B τ' τ 2 s ^ 2
    + Asm2.Ktop * (Asm2.FtopY (Real.exp s) * zJ B τ' τ 2 s ^ 2)
    + Asm2.Ftop2 (Real.exp s) * zJ B τ' τ 2 s ^ 2
    + Asm2.F22 (Real.exp s) * zJ B τ' τ 2 s ^ 2
    + Asm2.F23 (Real.exp s) * |zJ B τ' τ 2 s * zJ B τ' τ 3 s|
    + Asm2.Ky24 * (Asm2.Fy24 (Real.exp s) * zJ B τ' τ 2 s ^ 2)
    + Kcls * (NumD1.epsOmY (Real.exp s) * |zJ B τ' τ 2 s| ^ 3)
    + (Asm2.deltaTop + Asm2.delta24) * Asm0.aminR * (Th s * zJ B τ' τ 4 s ^ 2)

section Fixed

variable (h : SAHypT S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ')
include h hlt hτ

theorem Vk1_eq {s : ℝ} (hs : s ∈ Ioo lo hi) : Vk B τ 1 s = derivWithin (Vsl B τ) (Icc lo hi) s := by
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]; simp [PW0.Vk, iteratedDeriv_one]

theorem cut2_pt (hN : NumD1.NumD1) (hN2 : NumD1L2.NumD1L2) {s : ℝ} (hs : s ∈ Ioo lo l28) :
    Fi B τ' τ s ≤ Gs B τ' τ s := by
  have hs' := PW0.ramp_sub hs
  have hy : Real.exp s ∈ Icc (14 : ℝ) 28 := PW0.exp_mem_Icc (by norm_num) (by norm_num) ⟨hs.1.le, hs.2.le⟩
  have hR := h.toReg
  have hb0 := h.box_ramp τ hτ _ hy
  have hb : BoxAt B (1 / 20) (9 / 10) (1 / 50) (52 / 100) τ (Real.exp s) :=
    PW0.box_mono hb0 le_rfl (by norm_num) le_rfl le_rfl
  have hU : |Usl B τ s| ≤ 1 / 20 := PW0.U_le h hτ (hy.2.trans (by norm_num)) hN.uprof.U_60 (by norm_num)
  have hA := PW0.supsA_R hN.fab
  have hBs := PW0.supsB_R hN.fab
  obtain ⟨⟨⟨c00, c01, c02, c10, c11, c20, c21, c22, -⟩, -⟩, c03, c13, -⟩ :=
    PW2.B.coef_bounds2 hR hlt hτ hs' hb hU (by norm_num) (by unfold pExp; norm_num) (by norm_num) hA hBs (PW2.B.sups4_R hN2.fab)
  have c12 := (PW2.B.coef_bounds2 hR hlt hτ hs' hb hU (by norm_num) (by unfold pExp; norm_num) (by norm_num) hA hBs
    (PW2.B.sups4_R hN2.fab)).1.2
  have q12 := r12_bound (τ' := τ') hR hlt hτ hs' hb hU (by norm_num) hA hBs
  have q23 := r23_bound (τ' := τ') hR hlt hτ hs' hb hU (by norm_num) hA
  have hV0 : |Vsl B τ s| ≤ 1 / 20 := by rw [← PW0.Vk_zero B τ s]; exact PW0.abs_V0_le hb
  have hV1 : |derivWithin (Vsl B τ) (Icc lo hi) s| ≤ 9 / 10 := by
    rw [← Vk1_eq h hlt hτ hs']; exact PW0.abs_V1_le hR hτ hs' hb (by norm_num)
  obtain ⟨-, hcA, hcA2, -⟩ := hA _ hV0
  obtain ⟨hcB, hcB1, -, -⟩ := hBs _ hV0
  obtain ⟨hz0, hz1⟩ := PW0.zbox hR hlt hτ hs' hb
  have hK' : 0 < K0 s := mul_pos (PW0.epsF_pos s) (PW0.om_pos s)
  have hK := hK'.le
  have pt := ramp2_pt (t := tin s) (K := K0 s) (cB := coefB (Vsl B τ s)) (cA := coefA1 (Vsl B τ s))
    (cB1 := coefB1 (Vsl B τ s)) (cA2 := coefA2 (Vsl B τ s)) (V1 := derivWithin (Vsl B τ) (Icc lo hi) s)
    hK c00 c01 c02 c03 c10 c11 c12 c13 c20 c21 c22 q12 q23 hcB hcA hcB1 hcA2 hV1 hz0 (hz1.trans (by norm_num))
  have pt' : Fi B τ' τ s ≤ _ := pt
  refine pt'.trans ?_
  -- the group comparisons
  have ht := PW0.tin_mem hs
  have htI : tin s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  set z0 := zJ B τ' τ 0 s; set z1 := zJ B τ' τ 1 s; set z2 := zJ B τ' τ 2 s; set z3 := zJ B τ' τ 3 s
  set z4 := zJ B τ' τ 4 s
  have X := abs_nonneg z2; have Y := abs_nonneg z4
  have g0 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Tz0_le (tin s)) hK) (sq_nonneg z0)
  have g1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Tz1_le (tin s)) hK) (sq_nonneg z1)
  have g2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Tz2_le (tin s)) hK) (sq_nonneg z2)
  have g23 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Tz23_le (tin s)) hK) (abs_nonneg (z2 * z3))
  have g24 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Tz24_le (tin s)) hK) (mul_nonneg X Y)
  have gtop := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Ttop_le (tin s)) hK) (mul_nonneg X Y)
  have gcub := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Tcub_le (tin s)) hK) (pow_nonneg X 3)
  have yt := young2 (l := NumD1L2.c_F2_ramp_2_topY_1) (Or.inl rfl) (z2 := z2) (z4 := z4) ht.1.le hK'
    (δ := Asm2.deltaTop) (by unfold Asm2.deltaTop; norm_num)
  have y24 := young2 (l := NumD1L2.c_F2_ramp_2_cls24_young_1) (Or.inr rfl) (z2 := z2) (z4 := z4) ht.1.le hK'
    (δ := Asm2.delta24) (by unfold Asm2.delta24; norm_num)
  have hc := hN2.ramp
  have kc : TcubL (tin s) ≤ Kcls := by
    have p1 := hc.cls222_sup_w _ htI; have p2 := hc.top222_sup_w _ htI
    have p3 := hc.cls223a1_sup_dw _ htI; have p4 := hc.cls223b0_sup_dw _ htI
    have p5 := hc.top223a1_sup_dw _ htI; have p6 := hc.top223b0_sup_dw _ htI
    unfold TcubL Kcls; linarith
  have gk := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left kc hK) (pow_nonneg X 3)
  have hTh : Th s = K0 s * LemmaO.sPoly (tin s) ^ 2 := PW0.Th_ramp h hlt hτ hs
  simp only [Tz0L, Tz1L, Tz2L, Tz23L, Tz24L, TtopL] at g0 g1 g2 g23 g24 gtop
  unfold Gs
  rw [Ftop2_exp, F22_exp, F23_exp, FtopY_exp, Fy24_exp, ← PW0.K0_eq, hTh]
  unfold Asm2.Ktop Asm2.Ky24
  linarith [g0, g1, g2, g23, g24, gtop, gcub, gk, yt, y24]

theorem cont_Gs : ContinuousOn (Gs B τ' τ) (Icc lo l28) := by
  have hsub : Icc lo l28 ⊆ Icc lo hi := Icc_subset_Icc le_rfl PW0.l28_lt_hi.le
  have hz := fun k => (PW0.cz h hlt hτ k).mono hsub
  have cK := PW0.continuous_K0.continuousOn (s := Icc lo l28)
  have e1 : (fun s => Asm2.FtopY (Real.exp s)) = fun s => (NumD1.prof NumD1L2.BR3 NumD1L2.c_F2_ramp_2_topY_1 (tin s)
      / (10 - 15 * tin s + 6 * tin s ^ 2)) ^ 2 * K0 s := funext FtopY_exp
  have e2 : (fun s => Asm2.Fy24 (Real.exp s)) = fun s => (NumD1.prof NumD1L2.BR3 NumD1L2.c_F2_ramp_2_cls24_young_1 (tin s)
      / (10 - 15 * tin s + 6 * tin s ^ 2)) ^ 2 * K0 s := funext Fy24_exp
  have f1 : ContinuousOn (fun s => Asm2.FtopY (Real.exp s)) (Icc lo l28) := by rw [e1]; exact (cont_young _).continuousOn
  have f2 : ContinuousOn (fun s => Asm2.Fy24 (Real.exp s)) (Icc lo l28) := by rw [e2]; exact (cont_young _).continuousOn
  have f3 : ContinuousOn (fun s => Asm2.Ftop2 (Real.exp s)) (Icc lo l28) := by
    rw [show (fun s => Asm2.Ftop2 (Real.exp s)) = _ from funext Ftop2_exp]; exact cK.mul (cont_profR2 _).continuousOn
  have f4 : ContinuousOn (fun s => Asm2.F22 (Real.exp s)) (Icc lo l28) := by
    rw [show (fun s => Asm2.F22 (Real.exp s)) = _ from funext F22_exp]; exact cK.mul (cont_profR2 _).continuousOn
  have f5 : ContinuousOn (fun s => Asm2.F23 (Real.exp s)) (Icc lo l28) := by
    rw [show (fun s => Asm2.F23 (Real.exp s)) = _ from funext F23_exp]; exact cK.mul (cont_profR2 _).continuousOn
  have f6 : ContinuousOn (fun s => NumD1.epsOmY (Real.exp s)) (Icc lo l28) := by
    rw [show (fun s => NumD1.epsOmY (Real.exp s)) = K0 from funext fun s => (PW0.K0_eq s).symm]; exact cK
  have p0 := (cont_profR2 NumD1L2.c_F2_ramp_2_q_0_0).continuousOn (s := Icc lo l28)
  have p1 := (cont_profR2 NumD1L2.c_F2_ramp_2_q_1_1).continuousOn (s := Icc lo l28)
  have p2 := (cont_profR2 NumD1L2.c_F2_ramp_2_q_2_1).continuousOn (s := Icc lo l28)
  have cT := PW0.continuous_Th.continuousOn (s := Icc lo l28)
  have z0 := hz 0; have z1 := hz 1; have z2 := hz 2; have z3 := hz 3; have z4 := hz 4
  unfold Gs
  fun_prop

/-- **The ramp cutoff terms at level 2** (one `τ`). -/
theorem cutRamp2_at (hN : NumD1.NumD1) (hN2 : NumD1L2.NumD1L2) :
    (∫ s in lo..l28, cQ2 B τ' τ s) ≤ ∫ s in lo..l28, Gs B τ' τ s := by
  have hpq : lo ≤ l28 := PW0.lo_lt_l28.le
  rw [cQ2_ramp_eq h hlt hτ, Bd2_lo]
  have hP := Bd2_l28_nonpos h hlt hτ
  have iF := (cont_Fi h hlt hτ).intervalIntegrable_of_Icc (μ := volume) hpq
  have iG := (cont_Gs h hlt hτ).intervalIntegrable_of_Icc (μ := volume) hpq
  have key := intervalIntegral.integral_mono_on_of_le_Ioo hpq iF iG fun s hs => cut2_pt h hlt hτ hN hN2 hs
  linarith

end Fixed

/-- `∫ Gs` splits into the ten integrals of `CutRampSpec2`. -/
theorem int_Gs (h : SAHypT S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    (∫ s in lo..l28, Gs B τ' τ s)
      = (∫ s in lo..l28, PW0.K0 s * NumD1.prof NumD1L2.BR NumD1L2.c_F2_ramp_2_q_0_0 (tin s) * zJ B τ' τ 0 s ^ 2)
        + (∫ s in lo..l28, PW0.K0 s * NumD1.prof NumD1L2.BR NumD1L2.c_F2_ramp_2_q_1_1 (tin s) * zJ B τ' τ 1 s ^ 2)
        + (∫ s in lo..l28, PW0.K0 s * NumD1.prof NumD1L2.BR NumD1L2.c_F2_ramp_2_q_2_1 (tin s) * zJ B τ' τ 2 s ^ 2)
        + Asm2.Ktop * (∫ s in lo..l28, Asm2.FtopY (Real.exp s) * zJ B τ' τ 2 s ^ 2)
        + (∫ s in lo..l28, Asm2.Ftop2 (Real.exp s) * zJ B τ' τ 2 s ^ 2)
        + (∫ s in lo..l28, Asm2.F22 (Real.exp s) * zJ B τ' τ 2 s ^ 2)
        + (∫ s in lo..l28, Asm2.F23 (Real.exp s) * |zJ B τ' τ 2 s * zJ B τ' τ 3 s|)
        + Asm2.Ky24 * (∫ s in lo..l28, Asm2.Fy24 (Real.exp s) * zJ B τ' τ 2 s ^ 2)
        + Kcls * (∫ s in lo..l28, NumD1.epsOmY (Real.exp s) * |zJ B τ' τ 2 s| ^ 3)
        + (Asm2.deltaTop + Asm2.delta24) * Asm0.aminR * (∫ s in lo..l28, Th s * zJ B τ' τ 4 s ^ 2) := by
  have hpq : lo ≤ l28 := PW0.lo_lt_l28.le
  have hsub : Icc lo l28 ⊆ Icc lo hi := Icc_subset_Icc le_rfl PW0.l28_lt_hi.le
  have hz := fun k => (PW0.cz h hlt hτ k).mono hsub
  have cK := PW0.continuous_K0.continuousOn (s := Icc lo l28)
  have e1 : (fun s => Asm2.FtopY (Real.exp s)) = fun s => (NumD1.prof NumD1L2.BR3 NumD1L2.c_F2_ramp_2_topY_1 (tin s)
      / (10 - 15 * tin s + 6 * tin s ^ 2)) ^ 2 * PW0.K0 s := funext FtopY_exp
  have e2 : (fun s => Asm2.Fy24 (Real.exp s)) = fun s => (NumD1.prof NumD1L2.BR3 NumD1L2.c_F2_ramp_2_cls24_young_1 (tin s)
      / (10 - 15 * tin s + 6 * tin s ^ 2)) ^ 2 * PW0.K0 s := funext Fy24_exp
  have f1 : ContinuousOn (fun s => Asm2.FtopY (Real.exp s)) (Icc lo l28) := by rw [e1]; exact (cont_young _).continuousOn
  have f2 : ContinuousOn (fun s => Asm2.Fy24 (Real.exp s)) (Icc lo l28) := by rw [e2]; exact (cont_young _).continuousOn
  have f3 : ContinuousOn (fun s => Asm2.Ftop2 (Real.exp s)) (Icc lo l28) := by
    rw [show (fun s => Asm2.Ftop2 (Real.exp s)) = _ from funext Ftop2_exp]; exact cK.mul (cont_profR2 _).continuousOn
  have f4 : ContinuousOn (fun s => Asm2.F22 (Real.exp s)) (Icc lo l28) := by
    rw [show (fun s => Asm2.F22 (Real.exp s)) = _ from funext F22_exp]; exact cK.mul (cont_profR2 _).continuousOn
  have f5 : ContinuousOn (fun s => Asm2.F23 (Real.exp s)) (Icc lo l28) := by
    rw [show (fun s => Asm2.F23 (Real.exp s)) = _ from funext F23_exp]; exact cK.mul (cont_profR2 _).continuousOn
  have f6 : ContinuousOn (fun s => NumD1.epsOmY (Real.exp s)) (Icc lo l28) := by
    rw [show (fun s => NumD1.epsOmY (Real.exp s)) = PW0.K0 from funext fun s => (PW0.K0_eq s).symm]; exact cK
  have cT := PW0.continuous_Th.continuousOn (s := Icc lo l28)
  have I : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc lo l28) → IntervalIntegrable f volume lo l28 :=
    fun hf => hf.intervalIntegrable_of_Icc hpq
  have i1 : IntervalIntegrable (fun s => PW0.K0 s * NumD1.prof NumD1L2.BR NumD1L2.c_F2_ramp_2_q_0_0 (tin s) * zJ B τ' τ 0 s ^ 2) volume lo l28 := I ((cK.mul (cont_profR2 NumD1L2.c_F2_ramp_2_q_0_0).continuousOn).mul ((hz 0).pow 2))
  have i2 : IntervalIntegrable (fun s => PW0.K0 s * NumD1.prof NumD1L2.BR NumD1L2.c_F2_ramp_2_q_1_1 (tin s) * zJ B τ' τ 1 s ^ 2) volume lo l28 := I ((cK.mul (cont_profR2 NumD1L2.c_F2_ramp_2_q_1_1).continuousOn).mul ((hz 1).pow 2))
  have i3 : IntervalIntegrable (fun s => PW0.K0 s * NumD1.prof NumD1L2.BR NumD1L2.c_F2_ramp_2_q_2_1 (tin s) * zJ B τ' τ 2 s ^ 2) volume lo l28 := I ((cK.mul (cont_profR2 NumD1L2.c_F2_ramp_2_q_2_1).continuousOn).mul ((hz 2).pow 2))
  have i4 : IntervalIntegrable (fun s => Asm2.Ktop * (Asm2.FtopY (Real.exp s) * zJ B τ' τ 2 s ^ 2)) volume lo l28 := I ((continuousOn_const (c := Asm2.Ktop)).mul (f1.mul ((hz 2).pow 2)))
  have i5 : IntervalIntegrable (fun s => Asm2.Ftop2 (Real.exp s) * zJ B τ' τ 2 s ^ 2) volume lo l28 := I (f3.mul ((hz 2).pow 2))
  have i6 : IntervalIntegrable (fun s => Asm2.F22 (Real.exp s) * zJ B τ' τ 2 s ^ 2) volume lo l28 := I (f4.mul ((hz 2).pow 2))
  have i7 : IntervalIntegrable (fun s => Asm2.F23 (Real.exp s) * |zJ B τ' τ 2 s * zJ B τ' τ 3 s|) volume lo l28 := I (f5.mul ((hz 2).mul (hz 3)).abs)
  have i8 : IntervalIntegrable (fun s => Asm2.Ky24 * (Asm2.Fy24 (Real.exp s) * zJ B τ' τ 2 s ^ 2)) volume lo l28 := I ((continuousOn_const (c := Asm2.Ky24)).mul (f2.mul ((hz 2).pow 2)))
  have i9 : IntervalIntegrable (fun s => Kcls * (NumD1.epsOmY (Real.exp s) * |zJ B τ' τ 2 s| ^ 3)) volume lo l28 := I ((continuousOn_const (c := Kcls)).mul (f6.mul ((hz 2).abs.pow 3)))
  have i10 : IntervalIntegrable (fun s => (Asm2.deltaTop + Asm2.delta24) * Asm0.aminR * (Th s * zJ B τ' τ 4 s ^ 2)) volume lo l28 := I ((continuousOn_const (c := (Asm2.deltaTop + Asm2.delta24) * Asm0.aminR)).mul (cT.mul ((hz 4).pow 2)))
  unfold Gs
  rw [intervalIntegral.integral_add ((((((((i1.add i2).add i3).add i4).add i5).add i6).add i7).add i8).add i9) i10,
    intervalIntegral.integral_add (((((((i1.add i2).add i3).add i4).add i5).add i6).add i7).add i8) i9,
    intervalIntegral.integral_add ((((((i1.add i2).add i3).add i4).add i5).add i6).add i7) i8,
    intervalIntegral.integral_add (((((i1.add i2).add i3).add i4).add i5).add i6) i7,
    intervalIntegral.integral_add ((((i1.add i2).add i3).add i4).add i5) i6,
    intervalIntegral.integral_add (((i1.add i2).add i3).add i4) i5,
    intervalIntegral.integral_add ((i1.add i2).add i3) i4,
    intervalIntegral.integral_add (i1.add i2) i3,
    intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- **`CutRampSpec2`** (fork D1). -/
theorem cutRampSpec2_holds : CutRampSpec2 := fun _ _ _ _ _ h hN hN2 hlt _ hτ =>
  (cutRamp2_at h hlt hτ hN hN2).trans (le_of_eq (int_Gs h hlt hτ))

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.D1.cutRampSpec2_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cutRampSpec2_holds
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.D1.cut2_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cut2_pt
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.D1.int_Gs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms int_Gs

end CWFlow.Hairclip.Step3.SA.D1.PW2.D1
