import CWFlow.Hairclip.SAD1.PW2Phi
import CWFlow.Hairclip.SAD1.NumD1L2Link

/-!
# D1_L2 fork D2, level 2: the ramp source `𝔰₂ = src2` and its source triple

Records `writeup/lean_wp/D1_L2/LOG_D2.md`. New file. Mirror of `Asm1Src.lean` at `j = 2` (the eleven parts of
`Asm2Stmt.src2`; chain `assembly_rep.py:133–208`; Lean-shaped tree `tools/d2_tree.py`):

* continuity, nonnegativity and the `NumD1L2` table links of the weights `Fq20, Fq21, Fq22, FtopY, Ftop2, F22, F23, Fy24`;
* `cv3` (the triple `cv(3, tab3 T₁ T₂ T₃)`, via `Asm2.S.ramp_tr3`), `phiT` (the Φ triple of `PW2.D2.rampC3_tr`);
* `tot2` (the total triple, symbolic), `src2_tr`, `src2_nonneg`, `src2_continuousOn`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.Asm2.S

open Time (TrBound)
open Conv TR
open LemmaO (sPoly)
open Asm0 (rampG Finf cbar0 aminR prof_cont prof_nonneg tOfR_cont epsOmY_cont epsOmY_nonneg quad_pos Finf_cont
  Finf_nonneg tab0 tab1 htab1_of htab0_of tab_nonneg0 tab_nonneg1 cv0 cv1 trpT cv0_tr cv1_tr rampG_continuousOn
  rampG_nonneg pos_of_mem cbar0_nonneg trB_smul trB_mono Je convDg_nonneg Glit_nonneg rhoT_one_nonneg)
open Asm1 (rampCS2 Ffrm tab2 htab2_of tab2_nonneg cv2 cv2_tr rampCS2_le rampCS2_continuousOn rampCS2_nonneg
  Ffrm_cont Ffrm_nonneg Ffrm_tab1 Ffrm_tab2)
open PW2.D2 (tab3 htab3_of tab3_nonneg)

/-! ### Bases -/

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

theorem profBR_nonneg {l : NumD1.Comps} (hl : ∀ c ∈ l, 0 ≤ c.2.2) (t : ℝ) : 0 ≤ NumD1.prof NumD1L2.BR l t :=
  prof_nonneg hl t

/-! ### Weights: continuity, nonnegativity -/

theorem plain_cont (l : NumD1.Comps) :
    ContinuousOn (fun y => NumD1.prof NumD1L2.BR l (NumD1.tOfR y) * NumD1.epsOmY y) (Icc (14 : ℝ) 28) :=
  ((prof_cont BR_cont l).comp_continuousOn tOfR_cont).mul epsOmY_cont

theorem young_cont (l : NumD1.Comps) :
    ContinuousOn (fun y => (NumD1.prof NumD1L2.BR3 l (NumD1.tOfR y)
      / (10 - 15 * NumD1.tOfR y + 6 * NumD1.tOfR y ^ 2)) ^ 2 * NumD1.epsOmY y) (Icc (14 : ℝ) 28) := by
  have ht := tOfR_cont
  have hq : ContinuousOn (fun y => 10 - 15 * NumD1.tOfR y + 6 * NumD1.tOfR y ^ 2) (Icc (14 : ℝ) 28) :=
    (continuousOn_const.sub (continuousOn_const.mul ht)).add (continuousOn_const.mul (ht.pow 2))
  exact ((((prof_cont BR3_cont _).comp_continuousOn ht).div hq fun y _ => (quad_pos _).ne').pow 2).mul epsOmY_cont

theorem q_cont (l : NumD1.Comps) (G Y : ℝ) :
    ContinuousOn (fun y => NumD1.prof NumD1L2.BR l (NumD1.tOfR y) * NumD1.epsOmY y
      + (G * (NumD1.epsOmY y * sPoly (NumD1.tOfR y) ^ 2) + Y * (NumD1.epsOmY y * |NumD1.rhoR (NumD1.tOfR y)| / 2)))
      (Icc (14 : ℝ) 28) := by
  have ht := tOfR_cont; have he := epsOmY_cont
  have hs := ((by unfold sPoly; fun_prop : Continuous sPoly).comp_continuousOn ht)
  have hr := ((by unfold NumD1.rhoR; fun_prop : Continuous NumD1.rhoR).comp_continuousOn ht)
  exact (plain_cont l).add ((continuousOn_const.mul (he.mul (hs.pow 2))).add
    (continuousOn_const.mul ((he.mul hr.abs).div_const 2)))

theorem Fq20_cont : ContinuousOn Fq20 (Icc (14 : ℝ) 28) := q_cont _ _ _
theorem Fq21_cont : ContinuousOn Fq21 (Icc (14 : ℝ) 28) := q_cont _ _ _
theorem Fq22_cont : ContinuousOn Fq22 (Icc (14 : ℝ) 28) := q_cont _ _ _
theorem FtopY_cont : ContinuousOn FtopY (Icc (14 : ℝ) 28) := young_cont _
theorem Ftop2_cont : ContinuousOn Ftop2 (Icc (14 : ℝ) 28) := plain_cont _
theorem F22_cont : ContinuousOn F22 (Icc (14 : ℝ) 28) := plain_cont _
theorem F23_cont : ContinuousOn F23 (Icc (14 : ℝ) 28) := plain_cont _
theorem Fy24_cont : ContinuousOn Fy24 (Icc (14 : ℝ) 28) := young_cont _

theorem pos_lists : (∀ c ∈ NumD1L2.c_F2_ramp_2_q_0_0, 0 ≤ c.2.2) ∧ (∀ c ∈ NumD1L2.c_F2_ramp_2_q_1_1, 0 ≤ c.2.2) ∧
    (∀ c ∈ NumD1L2.c_F2_ramp_2_q_2_1, 0 ≤ c.2.2) ∧ (∀ c ∈ NumD1L2.c_F2_ramp_2_top2_1, 0 ≤ c.2.2) ∧
    (∀ c ∈ NumD1L2.c_F2_ramp_2_cls22_data_2_1, 0 ≤ c.2.2) ∧ (∀ c ∈ NumD1L2.c_F2_ramp_2_cls23_data_2_1, 0 ≤ c.2.2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro c hc
    simp only [NumD1L2.c_F2_ramp_2_q_0_0, NumD1L2.c_F2_ramp_2_q_1_1, NumD1L2.c_F2_ramp_2_q_2_1,
      NumD1L2.c_F2_ramp_2_top2_1, NumD1L2.c_F2_ramp_2_cls22_data_2_1, NumD1L2.c_F2_ramp_2_cls23_data_2_1,
      List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with h | h | h | h | h | h | h | h | h | h <;> (try subst h) <;> norm_num at *

theorem q_nonneg {l : NumD1.Comps} (hl : ∀ c ∈ l, 0 ≤ c.2.2) {G Y y : ℝ} (hG : 0 ≤ G) (hY : 0 ≤ Y) (hy : 0 < y) :
    0 ≤ NumD1.prof NumD1L2.BR l (NumD1.tOfR y) * NumD1.epsOmY y
      + (G * (NumD1.epsOmY y * sPoly (NumD1.tOfR y) ^ 2) + Y * (NumD1.epsOmY y * |NumD1.rhoR (NumD1.tOfR y)| / 2)) := by
  have he := epsOmY_nonneg hy
  have hp := profBR_nonneg hl (NumD1.tOfR y)
  positivity

theorem Fq20_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ Fq20 y := q_nonneg pos_lists.1 (by norm_num) le_rfl hy
theorem Fq21_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ Fq21 y := q_nonneg pos_lists.2.1 (by norm_num) le_rfl hy
theorem Fq22_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ Fq22 y := q_nonneg pos_lists.2.2.1 (by norm_num) (by norm_num) hy
theorem FtopY_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ FtopY y := mul_nonneg (sq_nonneg _) (epsOmY_nonneg hy)
theorem Ftop2_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ Ftop2 y :=
  mul_nonneg (profBR_nonneg pos_lists.2.2.2.1 _) (epsOmY_nonneg hy)
theorem F22_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ F22 y :=
  mul_nonneg (profBR_nonneg pos_lists.2.2.2.2.1 _) (epsOmY_nonneg hy)
theorem F23_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ F23 y :=
  mul_nonneg (profBR_nonneg pos_lists.2.2.2.2.2 _) (epsOmY_nonneg hy)
theorem Fy24_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ Fy24 y := mul_nonneg (sq_nonneg _) (epsOmY_nonneg hy)

/-! ### Tables -/

theorem Finf_tab21 (hN : NumD1L2.NumD1L2) :
    ∀ y ∈ Icc (14 : ℝ) 28, Finf y * y ^ (2 * ((1 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 3.64368408125e7 :=
  NumD1.tab_of_field (g := fun t => |NumD1.dS2 t / Real.log 2 * (28 / NumD1.yR t)|) hN.rampAux.infl_tab_2_1
    fun y hy => by simp only [Finf, NumD1.yR_tOfR (by linarith [hy.1] : (0 : ℝ) < y), le_refl]
theorem Finf_tab22 (hN : NumD1L2.NumD1L2) :
    ∀ y ∈ Icc (14 : ℝ) 28, Finf y * y ^ (2 * ((2 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 1.9788995744e10 :=
  NumD1.tab_of_field (g := fun t => |NumD1.dS2 t / Real.log 2 * (28 / NumD1.yR t)|) hN.rampAux.infl_tab_2_2
    fun y hy => by simp only [Finf, NumD1.yR_tOfR (by linarith [hy.1] : (0 : ℝ) < y), le_refl]

theorem Fq20_tab (hN : NumD1L2.NumD1L2) :
    ∀ y ∈ Icc (14 : ℝ) 28, Fq20 y * y ^ (2 * ((0 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 2.2375062007936e0 :=
  NumD1L2.rampQ2_link hN.ramp.q_0_0 fun _ _ => le_refl _
theorem Fq21_tab (hN : NumD1L2.NumD1L2) :
    ∀ y ∈ Icc (14 : ℝ) 28, Fq21 y * y ^ (2 * ((1 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 7.1504510596001e4 :=
  NumD1L2.rampQ2_link hN.ramp.q_1_1 fun _ _ => le_refl _
theorem Fq22_tab1 (hN : NumD1L2.NumD1L2) :
    ∀ y ∈ Icc (14 : ℝ) 28, Fq22 y * y ^ (2 * ((1 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 4.320093203643e6 :=
  NumD1L2.rampQ2_link hN.ramp.q_2_1 fun _ _ => le_refl _
theorem Fq22_tab2 (hN : NumD1L2.NumD1L2) :
    ∀ y ∈ Icc (14 : ℝ) 28, Fq22 y * y ^ (2 * ((2 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 2.9815543021256e9 :=
  NumD1L2.rampQ2_link hN.ramp.q_2_2 fun _ _ => by
    simp only [Fq22, NumD1L2.c_F2_ramp_2_q_2_1, NumD1L2.c_F2_ramp_2_q_2_2, le_refl]
theorem FtopY_tab1 (hN : NumD1L2.NumD1L2) :
    ∀ y ∈ Icc (14 : ℝ) 28, FtopY y * y ^ (2 * ((1 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 3.7498336115534e6 :=
  NumD1L2.rampYoung2_link hN.ramp.topY_1 fun _ _ => le_refl _
theorem FtopY_tab2 (hN : NumD1L2.NumD1L2) :
    ∀ y ∈ Icc (14 : ℝ) 28, FtopY y * y ^ (2 * ((2 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 1.0541625384787e9 :=
  NumD1L2.rampYoung2_link hN.ramp.topY_2 fun _ _ => by
    simp only [FtopY, NumD1L2.c_F2_ramp_2_topY_1, NumD1L2.c_F2_ramp_2_topY_2, le_refl]
theorem Ftop2_tab1 (hN : NumD1L2.NumD1L2) :
    ∀ y ∈ Icc (14 : ℝ) 28, Ftop2 y * y ^ (2 * ((1 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 4.5509648516289e5 :=
  NumD1L2.rampTab2_link hN.ramp.top2_1 fun _ _ => le_refl _
theorem Ftop2_tab2 (hN : NumD1L2.NumD1L2) :
    ∀ y ∈ Icc (14 : ℝ) 28, Ftop2 y * y ^ (2 * ((2 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 3.4291709739806e8 :=
  NumD1L2.rampTab2_link hN.ramp.top2_2 fun _ _ => by
    simp only [Ftop2, NumD1L2.c_F2_ramp_2_top2_1, NumD1L2.c_F2_ramp_2_top2_2, le_refl]
theorem F22_tab1 (hN : NumD1L2.NumD1L2) :
    ∀ y ∈ Icc (14 : ℝ) 28, F22 y * y ^ (2 * ((1 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 4.8621585516867e4 :=
  NumD1L2.rampTab2_link hN.ramp.cls22_data_2_1 fun _ _ => le_refl _
theorem F22_tab2 (hN : NumD1L2.NumD1L2) :
    ∀ y ∈ Icc (14 : ℝ) 28, F22 y * y ^ (2 * ((2 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 2.7888683877841e7 :=
  NumD1L2.rampTab2_link hN.ramp.cls22_data_2_2 fun _ _ => by
    simp only [F22, NumD1L2.c_F2_ramp_2_cls22_data_2_1, NumD1L2.c_F2_ramp_2_cls22_data_2_2, le_refl]
theorem F23_tab21 (hN : NumD1L2.NumD1L2) :
    ∀ y ∈ Icc (14 : ℝ) 28, F23 y * y ^ (2 * ((1 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 3.3906566661822e3 :=
  NumD1L2.rampTab2_link hN.ramp.cls23_data_2_1 fun _ _ => le_refl _
theorem F23_tab22 (hN : NumD1L2.NumD1L2) :
    ∀ y ∈ Icc (14 : ℝ) 28, F23 y * y ^ (2 * ((2 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 1.7008704385929e6 :=
  NumD1L2.rampTab2_link hN.ramp.cls23_data_2_2 fun _ _ => by
    simp only [F23, NumD1L2.c_F2_ramp_2_cls23_data_2_1, NumD1L2.c_F2_ramp_2_cls23_data_2_2, le_refl]
theorem F23_tab31 (hN : NumD1L2.NumD1L2) :
    ∀ y ∈ Icc (14 : ℝ) 28, F23 y * y ^ (2 * ((1 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 3.3906566661822e3 :=
  NumD1L2.rampTab2_link hN.ramp.cls23_data_3_1 fun _ _ => by
    simp only [F23, NumD1L2.c_F2_ramp_2_cls23_data_2_1, NumD1L2.c_F2_ramp_2_cls23_data_3_1, le_refl]
theorem F23_tab32 (hN : NumD1L2.NumD1L2) :
    ∀ y ∈ Icc (14 : ℝ) 28, F23 y * y ^ (2 * ((2 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 1.7008704385929e6 :=
  NumD1L2.rampTab2_link hN.ramp.cls23_data_3_2 fun _ _ => by
    simp only [F23, NumD1L2.c_F2_ramp_2_cls23_data_2_1, NumD1L2.c_F2_ramp_2_cls23_data_3_2, le_refl]
theorem F23_tab33 (hN : NumD1L2.NumD1L2) :
    ∀ y ∈ Icc (14 : ℝ) 28, F23 y * y ^ (2 * ((3 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 9.0563925248641e8 :=
  NumD1L2.rampTab2_link hN.ramp.cls23_data_3_3 fun _ _ => by
    simp only [F23, NumD1L2.c_F2_ramp_2_cls23_data_2_1, NumD1L2.c_F2_ramp_2_cls23_data_3_3, le_refl]
theorem Fy24_tab1 (hN : NumD1L2.NumD1L2) :
    ∀ y ∈ Icc (14 : ℝ) 28, Fy24 y * y ^ (2 * ((1 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 9.1814653565846e1 :=
  NumD1L2.rampYoung2_link hN.ramp.cls24_young_1 fun _ _ => le_refl _
theorem Fy24_tab2 (hN : NumD1L2.NumD1L2) :
    ∀ y ∈ Icc (14 : ℝ) 28, Fy24 y * y ^ (2 * ((2 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 3.6696749684594e4 :=
  NumD1L2.rampYoung2_link hN.ramp.cls24_young_2 fun _ _ => by
    simp only [Fy24, NumD1L2.c_F2_ramp_2_cls24_young_1, NumD1L2.c_F2_ramp_2_cls24_young_2, le_refl]

/-! ### The source -/

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

theorem Ktop_nonneg : 0 ≤ Ktop := by unfold Ktop aminR deltaTop; norm_num
theorem Ky24_nonneg : 0 ≤ Ky24 := by unfold Ky24 aminR delta24; norm_num
theorem Kphi_nonneg : 0 ≤ Kphi := by unfold Kphi W33; norm_num
theorem footw2_nonneg : 0 ≤ footw2 := by unfold footw2; norm_num

theorem rampC3_nonneg (B : BSData) (τ : ℝ) : 0 ≤ rampC3 B NumD1.epsOmY τ :=
  intervalIntegral.integral_nonneg Asm0.log14_le_log28 fun s hs =>
    mul_nonneg (epsOmY_nonneg (Real.exp_pos s)) (by positivity)

theorem src2_nonneg (τ : ℝ) : 0 ≤ src2 B τ := by
  unfold src2
  have := rampG_nonneg (B := B) (fun y _ => Finf_nonneg y) 2 τ
  have := rampG_nonneg (B := B) (fun y hy => Fq20_nonneg (pos_of_mem hy)) 0 τ
  have := rampG_nonneg (B := B) (fun y hy => Fq21_nonneg (pos_of_mem hy)) 1 τ
  have := rampG_nonneg (B := B) (fun y hy => Fq22_nonneg (pos_of_mem hy)) 2 τ
  have := rampG_nonneg (B := B) (fun y hy => FtopY_nonneg (pos_of_mem hy)) 2 τ
  have := rampG_nonneg (B := B) (fun y hy => Ftop2_nonneg (pos_of_mem hy)) 2 τ
  have := rampG_nonneg (B := B) (fun y hy => F22_nonneg (pos_of_mem hy)) 2 τ
  have := rampCS2_nonneg (B := B) (fun y hy => F23_nonneg (pos_of_mem hy)) 2 3 τ
  have := rampG_nonneg (B := B) (fun y hy => Fy24_nonneg (pos_of_mem hy)) 2 τ
  have := rampC3_nonneg B τ
  have := rampG_nonneg (B := B) (fun y hy => Ffrm_nonneg (pos_of_mem hy)) 2 τ
  have := cbar0_nonneg; have := Ktop_nonneg; have := Ky24_nonneg; have := Kphi_nonneg; have := footw2_nonneg
  positivity

theorem src2_continuousOn (h : SAHypT S D B τ' N2) : ContinuousOn (src2 B) (Icc B.τ₁ τ') := by
  unfold src2
  have hC3 : ContinuousOn (rampC3 B NumD1.epsOmY) (Icc B.τ₁ τ') := PW2.D2.rampC3_continuousOn h
  exact (((((((((((continuousOn_const.mul (rampG_continuousOn h Finf_cont 2)).add (rampG_continuousOn h Fq20_cont 0)).add
    (rampG_continuousOn h Fq21_cont 1)).add (rampG_continuousOn h Fq22_cont 2)).add
    (continuousOn_const.mul (rampG_continuousOn h FtopY_cont 2))).add (rampG_continuousOn h Ftop2_cont 2)).add
    (rampG_continuousOn h F22_cont 2)).add (rampCS2_continuousOn h F23_cont 2 3)).add
    (continuousOn_const.mul (rampG_continuousOn h Fy24_cont 2))).add (continuousOn_const.mul hC3)).add
    (continuousOn_const.mul (rampG_continuousOn h Ffrm_cont 2)))

/-- The `k = 3` triple `cv(3, tab3 T₁ T₂ T₃)` (time jets `Jx γ`). -/
def cv3 (ρc γ ρ e T1 T2 T3 : ℝ) : ℝ × ℝ × ℝ :=
  ((1 + e) * convWg ρc b22R b32R b33R (tab3 T1 T2 T3) (Jx γ) NumD1.Glit 3
      + (1 + e⁻¹) * convDg ρc dW XRamp (tab3 T1 T2 T3) 3 / γ,
   (1 + e) * convWg ρc b22R b32R b33R (tab3 T1 T2 T3) (Jx γ) NumD1.Glit 3,
   (1 + e) * ρ * convWg ρc b22R b32R b33R (tab3 T1 T2 T3) (Jx γ) NumD1.Glit 3
      + (1 + e⁻¹) * convDg ρc dW XRamp (tab3 T1 T2 T3) 3)

theorem cv3_tr (h : SAHypT S D B τ' N2) (hN : NumD1.NumD1) {F : ℝ → ℝ} {T1 T2 T3 γ ρ e : ℝ}
    (hF0 : ∀ y ∈ Icc (14 : ℝ) 28, 0 ≤ F y) (hFc : ContinuousOn F (Icc (14 : ℝ) 28))
    (h1 : ∀ y ∈ Icc (14 : ℝ) 28, F y * y ^ (2 * ((1 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ T1)
    (h2 : ∀ y ∈ Icc (14 : ℝ) 28, F y * y ^ (2 * ((2 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ T2)
    (h3 : ∀ y ∈ Icc (14 : ℝ) 28, F y * y ^ (2 * ((3 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ T3)
    (hT1 : 0 ≤ T1) (hT2 : 0 ≤ T2) (hT3 : 0 ≤ T3) (he : 0 < e) (hγ : 0 < γ) (hρ : 0 ≤ ρ)
    (hs0 : sm 0 ≤ ρ * (Jm 0 * (1 + kappaJ))) (hs1 : sm 1 ≤ ρ * (Jm 1 * (1 + kappaJ)))
    (hs2 : sm 2 ≤ ρ * (Jm 2 * (1 + kappaJ))) (hs4 : sm 4 ≤ ρ * (Jm 4 * (1 + kappaJ))) :
    TrBound γ (rampG B F 3) B.τ₁ τ' (cv3 (rhoT (-S.sigmaTip)) γ ρ e T1 T2 T3).1
      (cv3 (rhoT (-S.sigmaTip)) γ ρ e T1 T2 T3).2.1 (cv3 (rhoT (-S.sigmaTip)) γ ρ e T1 T2 T3).2.2 :=
  ramp_tr3 h hN.sliver hF0 hFc (htab3_of hF0 h1 h2 h3) (tab3_nonneg hT1 hT2 hT3 0) (tab3_nonneg hT1 hT2 hT3 1)
    (tab3_nonneg hT1 hT2 hT3 2) (tab3_nonneg hT1 hT2 hT3 3) he hγ hρ hs0 hs1 hs2 hs4

/-- The Φ triple (`PW2.D2.rampC3_tr`). -/
def phiT (γ ρ : ℝ) : ℝ × ℝ × ℝ :=
  (PW2.D2.cA * PW2.D2.k2T γ + PW2.D2.cB * PW2.D2.ggT γ + PW2.D2.C0 / γ,
   PW2.D2.cA * PW2.D2.k2T γ + PW2.D2.cB * PW2.D2.ggT γ,
   ρ * (PW2.D2.cA * PW2.D2.k2T γ + PW2.D2.cB * PW2.D2.ggT γ) + PW2.D2.C0)

/-- The point values (pre-check `tools/d2_tree.py`, `out/d2_tree_d9.json` `points`; any positive values are admissible). -/
def eInf : ℝ := 1237645963 / 953904228817
def eq0 : ℝ := 25834419370 / 636568962183
def eq1 : ℝ := 3294455645 / 954506668624
def eq2 : ℝ := 1149342158 / 898490323417
def eTY : ℝ := 1112488617 / 814273980797
def eT2 : ℝ := 1219910046 / 958138620167
def e22 : ℝ := 516384357 / 399361065496
def eX23 : ℝ := 270910056 / 207722231339
def eY23 : ℝ := 8855938 / 343032042811
def l23 : ℝ := 247759024326610 / 503963292257
def e24 : ℝ := 837893269 / 632070825221
def eF2 : ℝ := 458581704 / 355118387461

theorem pts_pos : 0 < eInf ∧ 0 < eq0 ∧ 0 < eq1 ∧ 0 < eq2 ∧ 0 < eTY ∧ 0 < eT2 ∧ 0 < e22 ∧ 0 < eX23 ∧ 0 < eY23 ∧
    0 < l23 ∧ 0 < e24 ∧ 0 < eF2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  norm_num [eInf, eq0, eq1, eq2, eTY, eT2, e22, eX23, eY23, l23, e24, eF2]

/-- **The total level-2 source triple** (symbolic in `ρc = rhoT(−σ_tip)`, `γ`, `ρ`). -/
def tot2 (ρc γ ρ : ℝ) : ℝ × ℝ × ℝ :=
  let ti := cv2 ρc γ ρ eInf 3.64368408125e7 1.9788995744e10
  let t0 := cv0 ρc γ ρ eq0 2.2375062007936e0
  let t1 := cv1 ρc γ ρ eq1 7.1504510596001e4
  let t2 := cv2 ρc γ ρ eq2 4.320093203643e6 2.9815543021256e9
  let tY := cv2 ρc γ ρ eTY 3.7498336115534e6 1.0541625384787e9
  let tT := cv2 ρc γ ρ eT2 4.5509648516289e5 3.4291709739806e8
  let t22 := cv2 ρc γ ρ e22 4.8621585516867e4 2.7888683877841e7
  let tp := trpT (cv2 ρc γ ρ eX23 3.3906566661822e3 1.7008704385929e6)
    (cv3 ρc γ ρ eY23 3.3906566661822e3 1.7008704385929e6 9.0563925248641e8) l23
  let t24 := cv2 ρc γ ρ e24 9.1814653565846e1 3.6696749684594e4
  let tΦ := phiT γ ρ
  let tf := cv2 ρc γ ρ eF2 5.1592067778111e1 3.0227651245118e4
  (cbar0 * ti.1 + t0.1 + t1.1 + t2.1 + Ktop * tY.1 + tT.1 + t22.1 + tp.1 + Ky24 * t24.1 + Kphi * tΦ.1 + footw2 * tf.1,
   cbar0 * ti.2.1 + t0.2.1 + t1.2.1 + t2.2.1 + Ktop * tY.2.1 + tT.2.1 + t22.2.1 + tp.2.1 + Ky24 * t24.2.1
     + Kphi * tΦ.2.1 + footw2 * tf.2.1,
   cbar0 * ti.2.2 + t0.2.2 + t1.2.2 + t2.2.2 + Ktop * tY.2.2 + tT.2.2 + t22.2.2 + tp.2.2 + Ky24 * t24.2.2
     + Kphi * tΦ.2.2 + footw2 * tf.2.2)

/-- **The source triple of `𝔰₂`** (`asm/2/D`, `asm/2/D_window_const`, `asm/2/D_window_slope`, symbolic). -/
theorem src2_tr (h : SAHypT S D B τ' N2) (hN : NumD1.NumD1) (hN2 : NumD1L2.NumD1L2) {γ ρ : ℝ} (hγ : 0 < γ)
    (hρ : 0 ≤ ρ) (hs0 : sm 0 ≤ ρ * (Jm 0 * (1 + kappaJ))) (hs1 : sm 1 ≤ ρ * (Jm 1 * (1 + kappaJ)))
    (hs2 : sm 2 ≤ ρ * (Jm 2 * (1 + kappaJ))) (hs4 : sm 4 ≤ ρ * (Jm 4 * (1 + kappaJ))) :
    TrBound γ (src2 B) B.τ₁ τ' (tot2 (rhoT (-S.sigmaTip)) γ ρ).1 (tot2 (rhoT (-S.sigmaTip)) γ ρ).2.1
      (tot2 (rhoT (-S.sigmaTip)) γ ρ).2.2 := by
  have hle := h.le
  obtain ⟨pInf, pq0, pq1, pq2, pTY, pT2, p22, pX, pY, pl, p24, pF⟩ := pts_pos
  have P : ∀ {F : ℝ → ℝ}, (∀ y, 0 < y → 0 ≤ F y) → ∀ y ∈ Icc (14 : ℝ) 28, 0 ≤ F y :=
    fun hF y hy => hF y (pos_of_mem hy)
  have hi := trB_smul cbar0_nonneg (cv2_tr h hN (P fun y _ => Finf_nonneg y) Finf_cont (Finf_tab21 hN2)
    (Finf_tab22 hN2) (by norm_num) (by norm_num) pInf hγ hρ hs0 hs1 hs2)
  have h0 := cv0_tr h hN (P fun y hy => Fq20_nonneg hy) Fq20_cont (Fq20_tab hN2) (by norm_num) pq0 hγ hρ hs0
  have h1 := cv1_tr h hN (P fun y hy => Fq21_nonneg hy) Fq21_cont (Fq21_tab hN2) (by norm_num) pq1 hγ hρ hs0 hs1
  have h2 := cv2_tr h hN (P fun y hy => Fq22_nonneg hy) Fq22_cont (Fq22_tab1 hN2) (Fq22_tab2 hN2) (by norm_num)
    (by norm_num) pq2 hγ hρ hs0 hs1 hs2
  have hY := trB_smul Ktop_nonneg (cv2_tr h hN (P fun y hy => FtopY_nonneg hy) FtopY_cont (FtopY_tab1 hN2)
    (FtopY_tab2 hN2) (by norm_num) (by norm_num) pTY hγ hρ hs0 hs1 hs2)
  have hT := cv2_tr h hN (P fun y hy => Ftop2_nonneg hy) Ftop2_cont (Ftop2_tab1 hN2) (Ftop2_tab2 hN2) (by norm_num)
    (by norm_num) pT2 hγ hρ hs0 hs1 hs2
  have h22 := cv2_tr h hN (P fun y hy => F22_nonneg hy) F22_cont (F22_tab1 hN2) (F22_tab2 hN2) (by norm_num)
    (by norm_num) p22 hγ hρ hs0 hs1 hs2
  have hX := cv2_tr h hN (P fun y hy => F23_nonneg hy) F23_cont (F23_tab21 hN2) (F23_tab22 hN2) (by norm_num)
    (by norm_num) pX hγ hρ hs0 hs1 hs2
  have hY3 := cv3_tr h hN (P fun y hy => F23_nonneg hy) F23_cont (F23_tab31 hN2) (F23_tab32 hN2) (F23_tab33 hN2)
    (by norm_num) (by norm_num) (by norm_num) pY hγ hρ hs0 hs1 hs2 hs4
  have hp := Time.tr_prod (src := rampCS2 B F23 2 3) hle pl (rampG_continuousOn h F23_cont 2)
    (rampG_continuousOn h F23_cont 3) (fun σ _ => rampG_nonneg (P fun y hy => F23_nonneg hy) 2 σ)
    (fun σ _ => rampG_nonneg (P fun y hy => F23_nonneg hy) 3 σ)
    ((rampCS2_continuousOn h F23_cont 2 3).intervalIntegrable_of_Icc hle)
    (fun σ hσ => rampCS2_le h (P fun y hy => F23_nonneg hy) F23_cont 2 3 hσ) hX hY3
  have h24 := trB_smul Ky24_nonneg (cv2_tr h hN (P fun y hy => Fy24_nonneg hy) Fy24_cont (Fy24_tab1 hN2)
    (Fy24_tab2 hN2) (by norm_num) (by norm_num) p24 hγ hρ hs0 hs1 hs2)
  obtain ⟨iΦ, tΦ⟩ := PW2.D2.rampC3_tr h hN hγ hρ hs0 hs1 hs2 hs4
  have hΦ := trB_smul Kphi_nonneg tΦ
  have hf := trB_smul footw2_nonneg (cv2_tr h hN (P fun y hy => Ffrm_nonneg hy) Ffrm_cont (Ffrm_tab1 hN)
    (Ffrm_tab2 hN) (by norm_num) (by norm_num) pF hγ hρ hs0 hs1 hs2)
  have ii : ∀ (F : ℝ → ℝ) (k : ℕ), ContinuousOn F (Icc (14 : ℝ) 28) →
      IntervalIntegrable (rampG B F k) volume B.τ₁ τ' :=
    fun _ k hFc => (rampG_continuousOn h hFc k).intervalIntegrable_of_Icc hle
  have iCS : IntervalIntegrable (rampCS2 B F23 2 3) volume B.τ₁ τ' :=
    (rampCS2_continuousOn h F23_cont 2 3).intervalIntegrable_of_Icc hle
  have j1 := (ii _ 2 Finf_cont).const_mul cbar0
  have s1 := Time.tr_add hle j1 (ii _ 0 Fq20_cont) hi h0
  have j2 := j1.add (ii _ 0 Fq20_cont)
  have s2 := Time.tr_add hle j2 (ii _ 1 Fq21_cont) s1 h1
  have j3 := j2.add (ii _ 1 Fq21_cont)
  have s3 := Time.tr_add hle j3 (ii _ 2 Fq22_cont) s2 h2
  have j4 := j3.add (ii _ 2 Fq22_cont)
  have s4 := Time.tr_add hle j4 ((ii _ 2 FtopY_cont).const_mul Ktop) s3 hY
  have j5 := j4.add ((ii _ 2 FtopY_cont).const_mul Ktop)
  have s5 := Time.tr_add hle j5 (ii _ 2 Ftop2_cont) s4 hT
  have j6 := j5.add (ii _ 2 Ftop2_cont)
  have s6 := Time.tr_add hle j6 (ii _ 2 F22_cont) s5 h22
  have j7 := j6.add (ii _ 2 F22_cont)
  have s7 := Time.tr_add hle j7 iCS s6 hp
  have j8 := j7.add iCS
  have s8 := Time.tr_add hle j8 ((ii _ 2 Fy24_cont).const_mul Ky24) s7 h24
  have j9 := j8.add ((ii _ 2 Fy24_cont).const_mul Ky24)
  have s9 := Time.tr_add hle j9 (iΦ.const_mul Kphi) s8 hΦ
  have j10 := j9.add (iΦ.const_mul Kphi)
  exact Time.tr_add hle j10 ((ii _ 2 Ffrm_cont).const_mul _) s9 hf

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm2.S.src2_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms src2_continuousOn
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm2.S.src2_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms src2_tr

end CWFlow.Hairclip.Step3.SA.D1.Asm2.S
