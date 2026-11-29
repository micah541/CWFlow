import CWFlow.Hairclip.SAD1.Asm1Time
import CWFlow.Hairclip.SAD1.Asm1Main

/-!
# D1_L1, level 1: the ramp source `𝔰₁ = src1` and its source triple

Records `writeup/lean_wp/D1_L1/`. New file; nothing existing is edited. Mirror of `Asm0Src.lean` at `j = 1`
(the seven parts of `Asm1Stmt.src1`; chain `assembly_rep.py:133–206`, trace `D1_L1/out/asm1_trace.json`).

* continuity and nonnegativity of the weights `Fq10, Fq11, Ftop1, F12, Fy13, Ffrm`;
* `tab2 T₁ T₂` (`a₀ = T₁/196`, chain `convk`) and the table links from the `NumD1` fields;
* `rampCS2_le` (Cauchy–Schwarz), `rampCS2_continuousOn`; `src1_nonneg`, `src1_continuousOn`;
* `cv2` (the triple `cv(2, tab2 T₁ T₂)`), `tot1` (the total triple, symbolic), `src1_tr`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.Asm1

open Time (TrBound)
open Conv TR
open LemmaO (sPoly)
open Asm0 (rampG Finf cbar0 aminR prof_cont prof_nonneg DR_cont D3R_cont tOfR_cont epsOmY_cont epsOmY_nonneg
  quad_pos Finf_cont Finf_nonneg tab0 tab1 htab1_of htab0_of tab_nonneg0 tab_nonneg1 cv0 cv1 trpT cv0_tr cv1_tr
  rampG_continuousOn rampG_nonneg exp_maps wj wj_cont sDer_eq_wj rampG_eq_wj log14_le_log28 pos_of_mem
  cbar0_nonneg trB_smul Je convDg_nonneg Glit_nonneg rhoT_one_nonneg)

/-! ### Weights -/

theorem Fq10_cont : ContinuousOn Fq10 (Icc (14 : ℝ) 28) := by
  unfold Fq10
  have ht := tOfR_cont; have he := epsOmY_cont
  have hp := (prof_cont DR_cont NumD1.c_F2_ramp_1_q_0_0).comp_continuousOn ht
  have hs := ((by unfold sPoly; fun_prop : Continuous sPoly).comp_continuousOn ht)
  have hr := ((by unfold NumD1.rhoR; fun_prop : Continuous NumD1.rhoR).comp_continuousOn ht)
  exact (hp.mul he).add ((continuousOn_const.mul (he.mul (hs.pow 2))).add
    (continuousOn_const.mul ((he.mul hr.abs).div_const 2)))

theorem Fq11_cont : ContinuousOn Fq11 (Icc (14 : ℝ) 28) := by
  unfold Fq11
  have ht := tOfR_cont; have he := epsOmY_cont
  have hp := (prof_cont DR_cont NumD1.c_F2_ramp_1_q_1_1).comp_continuousOn ht
  have hs := ((by unfold sPoly; fun_prop : Continuous sPoly).comp_continuousOn ht)
  have hr := ((by unfold NumD1.rhoR; fun_prop : Continuous NumD1.rhoR).comp_continuousOn ht)
  exact (hp.mul he).add ((continuousOn_const.mul (he.mul (hs.pow 2))).add
    (continuousOn_const.mul ((he.mul hr.abs).div_const 2)))

theorem Ftop1_cont : ContinuousOn Ftop1 (Icc (14 : ℝ) 28) :=
  ((prof_cont DR_cont _).comp_continuousOn tOfR_cont).mul epsOmY_cont

theorem F12_cont : ContinuousOn F12 (Icc (14 : ℝ) 28) :=
  ((prof_cont DR_cont _).comp_continuousOn tOfR_cont).mul epsOmY_cont

theorem Fy13_cont : ContinuousOn Fy13 (Icc (14 : ℝ) 28) := by
  unfold Fy13
  have ht := tOfR_cont
  have hq : ContinuousOn (fun y => 10 - 15 * NumD1.tOfR y + 6 * NumD1.tOfR y ^ 2) (Icc (14 : ℝ) 28) :=
    (continuousOn_const.sub (continuousOn_const.mul ht)).add (continuousOn_const.mul (ht.pow 2))
  exact ((((prof_cont D3R_cont _).comp_continuousOn ht).div hq fun y _ => (quad_pos _).ne').pow 2).mul epsOmY_cont

theorem Ffrm_cont : ContinuousOn Ffrm (Icc (14 : ℝ) 28) := epsOmY_cont

theorem Fq10_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ Fq10 y := by
  unfold Fq10
  have he := epsOmY_nonneg hy
  have hp : 0 ≤ NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_q_0_0 (NumD1.tOfR y) :=
    prof_nonneg (by intro c hc; simp [NumD1.c_F2_ramp_1_q_0_0] at hc; rcases hc with rfl; norm_num) _
  positivity

theorem Fq11_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ Fq11 y := by
  unfold Fq11
  have he := epsOmY_nonneg hy
  have hp : 0 ≤ NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_q_1_1 (NumD1.tOfR y) :=
    prof_nonneg (by intro c hc; simp [NumD1.c_F2_ramp_1_q_1_1] at hc; rcases hc with rfl | rfl | rfl | rfl <;> norm_num) _
  positivity

theorem Ftop1_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ Ftop1 y :=
  mul_nonneg (prof_nonneg (by intro c hc; simp [NumD1.c_F2_ramp_1_topJ_1] at hc; rcases hc with rfl | rfl <;> norm_num) _)
    (epsOmY_nonneg hy)

theorem F12_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ F12 y :=
  mul_nonneg (prof_nonneg (by
    intro c hc; simp [NumD1.c_F2_ramp_1_cls12_data_1_1] at hc; rcases hc with rfl | rfl | rfl | rfl <;> norm_num) _)
    (epsOmY_nonneg hy)

theorem Fy13_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ Fy13 y := mul_nonneg (sq_nonneg _) (epsOmY_nonneg hy)

theorem Ffrm_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ Ffrm y := epsOmY_nonneg hy

/-! ### Tables -/

/-- A `k = 2` table from the `M = 1, 2` fields: `a₀ = T₁/196`, `a₁ = T₁`, `a₂ = T₂`. -/
def tab2 (T1 T2 : ℝ) : ℕ → ℝ := fun m => if m = 0 then T1 / 196 else if m = 1 then T1 else T2

theorem zpow_m2 (y : ℝ) : y ^ (2 * ((2 : ℕ) : ℤ) - 1) = y ^ 3 := by norm_num

theorem htab2_of {F : ℝ → ℝ} {T1 T2 : ℝ} (hF0 : ∀ y ∈ Icc (14 : ℝ) 28, 0 ≤ F y)
    (h1 : ∀ y ∈ Icc (14 : ℝ) 28, F y * y ^ (2 * ((1 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ T1)
    (h2 : ∀ y ∈ Icc (14 : ℝ) 28, F y * y ^ (2 * ((2 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ T2) :
    ∀ y ∈ Icc (14 : ℝ) 28, ∀ m : ℕ, m ≤ 2 → F y * y ^ (2 * (m : ℤ) - 1) / wW (y + yShift) ≤ tab2 T1 T2 m := by
  intro y hy m hm
  have h01 := htab1_of hF0 h1 y hy
  interval_cases m
  · have := h01 0 (by norm_num); simpa [tab1, tab2] using this
  · have := h01 1 (by norm_num); simpa [tab1, tab2] using this
  · simpa [tab2] using h2 y hy

theorem tab2_nonneg {T1 T2 : ℝ} (h1 : 0 ≤ T1) (h2 : 0 ≤ T2) (m : ℕ) : 0 ≤ tab2 T1 T2 m := by
  unfold tab2; split_ifs <;> positivity

theorem Finf_tab1 (hN : NumD1.NumD1) :
    ∀ y ∈ Icc (14 : ℝ) 28, Finf y * y ^ (2 * ((1 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 3.64368408125e7 :=
  NumD1.tab_of_field (g := fun t => |NumD1.dS2 t / Real.log 2 * (28 / NumD1.yR t)|) hN.rampAux.infl_1_1
    fun y hy => by simp only [Finf, NumD1.yR_tOfR (by linarith [hy.1] : (0 : ℝ) < y), le_refl]

theorem Fq10_tab (hN : NumD1.NumD1) :
    ∀ y ∈ Icc (14 : ℝ) 28, Fq10 y * y ^ (2 * ((0 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 1.4450358061672e-1 :=
  NumD1.rampQ_link hN.ramp1.q_0_0 fun _ _ => le_refl _

theorem Fq11_tab (hN : NumD1.NumD1) :
    ∀ y ∈ Icc (14 : ℝ) 28, Fq11 y * y ^ (2 * ((1 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 2.0506254732939e5 :=
  NumD1.rampQ_link hN.ramp1.q_1_1 fun _ _ => le_refl _

theorem Ftop1_tab1 (hN : NumD1.NumD1) :
    ∀ y ∈ Icc (14 : ℝ) 28, Ftop1 y * y ^ (2 * ((1 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 4.6417019158254e3 :=
  NumD1.rampTab_link hN.ramp1.topJ_1 fun _ _ => le_refl _

theorem Ftop1_tab2 (hN : NumD1.NumD1) :
    ∀ y ∈ Icc (14 : ℝ) 28, Ftop1 y * y ^ (2 * ((2 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 2.7606569409412e6 :=
  NumD1.rampTab_link hN.ramp1.topJ_2 fun _ _ => by
    simp only [Ftop1, NumD1.c_F2_ramp_1_topJ_1, NumD1.c_F2_ramp_1_topJ_2, le_refl]

theorem F12_tab11 (hN : NumD1.NumD1) :
    ∀ y ∈ Icc (14 : ℝ) 28, F12 y * y ^ (2 * ((1 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 2.7628145416716e4 :=
  NumD1.rampTab_link hN.ramp1.cls12_data_1_1 fun _ _ => le_refl _

theorem F12_tab21 (hN : NumD1.NumD1) :
    ∀ y ∈ Icc (14 : ℝ) 28, F12 y * y ^ (2 * ((1 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 2.7628145416716e4 :=
  NumD1.rampTab_link hN.ramp1.cls12_data_2_1 fun _ _ => by
    simp only [F12, NumD1.c_F2_ramp_1_cls12_data_1_1, NumD1.c_F2_ramp_1_cls12_data_2_1, le_refl]

theorem F12_tab22 (hN : NumD1.NumD1) :
    ∀ y ∈ Icc (14 : ℝ) 28, F12 y * y ^ (2 * ((2 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 2.1660466081626e7 :=
  NumD1.rampTab_link hN.ramp1.cls12_data_2_2 fun _ _ => by
    simp only [F12, NumD1.c_F2_ramp_1_cls12_data_1_1, NumD1.c_F2_ramp_1_cls12_data_2_2, le_refl]

theorem Fy13_tab (hN : NumD1.NumD1) :
    ∀ y ∈ Icc (14 : ℝ) 28, Fy13 y * y ^ (2 * ((1 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 2.0658297052316e2 :=
  NumD1.rampYoung_link hN.ramp1.cls13_young_1 fun _ _ => le_refl _

theorem Ffrm_tab1 (hN : NumD1.NumD1) :
    ∀ y ∈ Icc (14 : ℝ) 28, Ffrm y * y ^ (2 * ((1 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 5.1592067778111e1 :=
  NumD1.tab_of_field (g := fun t => NumD1.epsOmY (NumD1.yR t)) hN.rampAux.frm_1
    fun y hy => by simp only [Ffrm, NumD1.yR_tOfR (by linarith [hy.1] : (0 : ℝ) < y), le_refl]

theorem Ffrm_tab2 (hN : NumD1.NumD1) :
    ∀ y ∈ Icc (14 : ℝ) 28, Ffrm y * y ^ (2 * ((2 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 3.0227651245118e4 :=
  NumD1.tab_of_field (g := fun t => NumD1.epsOmY (NumD1.yR t)) hN.rampAux.frm_2
    fun y hy => by simp only [Ffrm, NumD1.yR_tOfR (by linarith [hy.1] : (0 : ℝ) < y), le_refl]

/-! ### The Cauchy–Schwarz density of class (1,2) -/

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

theorem rampCS2_le (h : SAHypT S D B τ' N2) {F : ℝ → ℝ} (hF0 : ∀ y ∈ Icc (14 : ℝ) 28, 0 ≤ F y)
    (hFc : ContinuousOn F (Icc (14 : ℝ) 28)) (i k : ℕ) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    rampCS2 B F i k τ ≤ √(rampG B F i τ * rampG B F k τ) := by
  have e : rampCS2 B F i k τ = ∫ s in (Real.log 14)..(Real.log 28), F (Real.exp s) * |wj B τ i s * wj B τ k s| := by
    unfold rampCS2
    exact intervalIntegral.integral_congr_Ioo_of_le log14_le_log28 fun _ hs => by
      rw [sDer_eq_wj h hτ i hs, sDer_eq_wj h hτ k hs]
  have hWc : ContinuousOn (fun s => F (Real.exp s)) (Icc (Real.log 14) (Real.log 28)) :=
    hFc.comp Real.continuous_exp.continuousOn exp_maps
  have CS := K6.integral_W_abs_mul_le log14_le_log28 (fun s hs => hF0 _ (exp_maps hs)) hWc
    (wj_cont h hτ i) (wj_cont h hτ k)
  rw [e, rampG_eq_wj h hτ, rampG_eq_wj h hτ]
  refine CS.trans (le_of_eq ?_)
  unfold K6.wl2
  rw [← Real.sqrt_mul (intervalIntegral.integral_nonneg log14_le_log28 fun s hs =>
    mul_nonneg (hF0 _ (exp_maps hs)) (sq_nonneg _))]

theorem rampCS2_continuousOn (h : SAHypT S D B τ' N2) {F : ℝ → ℝ} (hFc : ContinuousOn F (Icc (14 : ℝ) 28))
    (i k : ℕ) : ContinuousOn (rampCS2 B F i k) (Icc B.τ₁ τ') := by
  rcases h.le.lt_or_eq with hlt | heq
  · have hmap : MapsTo (fun q : ℝ × ℝ => Real.exp q.2) (Icc B.τ₁ τ' ×ˢ Icc (Real.log 14) (Real.log 28))
        (Icc (14 : ℝ) 28) := fun q hq => exp_maps hq.2
    have hsub : Icc B.τ₁ τ' ×ˢ Icc (Real.log 14) (Real.log 28) ⊆ RA B τ' :=
      prod_mono le_rfl (Icc_subset_Icc le_rfl (Real.log_le_log (by norm_num) (by norm_num)))
    have hc : ContinuousOn
        (fun τ => ∫ s in Real.log 14..Real.log 28, F (Real.exp s) * |zeta B τ' i (τ, s) * zeta B τ' k (τ, s)|)
        (Icc B.τ₁ τ') :=
      continuousOn_paramIntegral (F := fun q => F (Real.exp q.2) * |zeta B τ' i q * zeta B τ' k q|) log14_le_log28
        ((hFc.comp (Real.continuous_exp.comp continuous_snd).continuousOn hmap).mul
          ((((zeta_continuousOnR h.toReg hlt i).mono hsub).mul ((zeta_continuousOnR h.toReg hlt k).mono hsub)).abs))
    refine hc.congr fun τ hτ => ?_
    unfold rampCS2
    refine intervalIntegral.integral_congr_Ioo_of_le log14_le_log28 fun s hs => ?_
    have hs' : s ∈ Ioo (Real.log 14) (Real.log 700) :=
      ⟨hs.1, hs.2.trans_le (Real.log_le_log (by norm_num) (by norm_num))⟩
    simp only [zeta_eqR h.toReg hlt hτ i hs', zeta_eqR h.toReg hlt hτ k hs']
  · rw [← heq, Icc_self]; exact continuousOn_singleton _ _

theorem rampCS2_nonneg {F : ℝ → ℝ} (hF0 : ∀ y ∈ Icc (14 : ℝ) 28, 0 ≤ F y) (i k : ℕ) (τ : ℝ) :
    0 ≤ rampCS2 B F i k τ :=
  intervalIntegral.integral_nonneg log14_le_log28 fun _s hs => mul_nonneg (hF0 _ (exp_maps hs)) (abs_nonneg _)

/-! ### The level-1 source -/

theorem Ky13_nonneg : 0 ≤ Ky13 := by unfold Ky13 aminR delta13; norm_num
theorem footw1_nonneg : 0 ≤ footw1 := by unfold footw1; norm_num

theorem src1_nonneg (τ : ℝ) : 0 ≤ src1 B τ := by
  unfold src1
  have := rampG_nonneg (B := B) (fun y _ => Finf_nonneg y) 1 τ
  have := rampG_nonneg (B := B) (fun y hy => Fq10_nonneg (pos_of_mem hy)) 0 τ
  have := rampG_nonneg (B := B) (fun y hy => Fq11_nonneg (pos_of_mem hy)) 1 τ
  have := rampG_nonneg (B := B) (fun y hy => Ftop1_nonneg (pos_of_mem hy)) 2 τ
  have := rampCS2_nonneg (B := B) (fun y hy => F12_nonneg (pos_of_mem hy)) 1 2 τ
  have := rampG_nonneg (B := B) (fun y hy => Fy13_nonneg (pos_of_mem hy)) 1 τ
  have := rampG_nonneg (B := B) (fun y hy => Ffrm_nonneg (pos_of_mem hy)) 2 τ
  have := cbar0_nonneg; have := Ky13_nonneg; have := footw1_nonneg
  positivity

theorem src1_continuousOn (h : SAHypT S D B τ' N2) : ContinuousOn (src1 B) (Icc B.τ₁ τ') := by
  unfold src1
  exact ((((((continuousOn_const.mul (rampG_continuousOn h Finf_cont 1)).add (rampG_continuousOn h Fq10_cont 0)).add
    (rampG_continuousOn h Fq11_cont 1)).add (rampG_continuousOn h Ftop1_cont 2)).add
    (rampCS2_continuousOn h F12_cont 1 2)).add (continuousOn_const.mul (rampG_continuousOn h Fy13_cont 1))).add
    (continuousOn_const.mul (rampG_continuousOn h Ffrm_cont 2))

/-- The `k = 2` triple `cv(2, tab2 T₁ T₂)`. -/
def cv2 (ρc γ ρ e T1 T2 : ℝ) : ℝ × ℝ × ℝ :=
  ((1 + e) * convWg ρc b22R b32R b33R (tab2 T1 T2) (Je γ) NumD1.Glit 2
      + (1 + e⁻¹) * convDg ρc dW XRamp (tab2 T1 T2) 2 / γ,
   (1 + e) * convWg ρc b22R b32R b33R (tab2 T1 T2) (Je γ) NumD1.Glit 2,
   (1 + e) * ρ * convWg ρc b22R b32R b33R (tab2 T1 T2) (Je γ) NumD1.Glit 2
      + (1 + e⁻¹) * convDg ρc dW XRamp (tab2 T1 T2) 2)

/-- The point values of the level-1 chain trace (`D1_L1/out/asm1_trace.json`; any positive values are admissible). -/
def eA1 : ℝ := 0.002430564886266
def eq01 : ℝ := 0.02857957507322
def eT1 : ℝ := 0.0009085573282639
def eY1 : ℝ := 0.0008947827815592
def eF1 : ℝ := 0.0009093814382145
def l12 : ℝ := 18.66766735028

theorem eA1_pos : 0 < eA1 := by unfold eA1; norm_num
theorem eq01_pos : 0 < eq01 := by unfold eq01; norm_num
theorem eT1_pos : 0 < eT1 := by unfold eT1; norm_num
theorem eY1_pos : 0 < eY1 := by unfold eY1; norm_num
theorem eF1_pos : 0 < eF1 := by unfold eF1; norm_num
theorem l12_pos : 0 < l12 := by unfold l12; norm_num

/-- **The total level-1 source triple** (symbolic in `ρc = rhoT(−σ_tip)`, `γ`, `ρ`). -/
def tot1 (ρc γ ρ : ℝ) : ℝ × ℝ × ℝ :=
  let ti := cv1 ρc γ ρ eA1 3.64368408125e7
  let t0 := cv0 ρc γ ρ eq01 1.4450358061672e-1
  let t1 := cv1 ρc γ ρ eA1 2.0506254732939e5
  let tt := cv2 ρc γ ρ eT1 4.6417019158254e3 2.7606569409412e6
  let tp := trpT (cv1 ρc γ ρ eA1 2.7628145416716e4) (cv2 ρc γ ρ eY1 2.7628145416716e4 2.1660466081626e7) l12
  let ty := cv1 ρc γ ρ eA1 2.0658297052316e2
  let tf := cv2 ρc γ ρ eF1 5.1592067778111e1 3.0227651245118e4
  (cbar0 * ti.1 + t0.1 + t1.1 + tt.1 + tp.1 + Ky13 * ty.1 + footw1 * tf.1,
   cbar0 * ti.2.1 + t0.2.1 + t1.2.1 + tt.2.1 + tp.2.1 + Ky13 * ty.2.1 + footw1 * tf.2.1,
   cbar0 * ti.2.2 + t0.2.2 + t1.2.2 + tt.2.2 + tp.2.2 + Ky13 * ty.2.2 + footw1 * tf.2.2)

theorem cv2_tr (h : SAHypT S D B τ' N2) (hN : NumD1.NumD1) {F : ℝ → ℝ} {T1 T2 γ ρ e : ℝ}
    (hF0 : ∀ y ∈ Icc (14 : ℝ) 28, 0 ≤ F y) (hFc : ContinuousOn F (Icc (14 : ℝ) 28))
    (h1 : ∀ y ∈ Icc (14 : ℝ) 28, F y * y ^ (2 * ((1 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ T1)
    (h2 : ∀ y ∈ Icc (14 : ℝ) 28, F y * y ^ (2 * ((2 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ T2)
    (hT1 : 0 ≤ T1) (hT2 : 0 ≤ T2) (he : 0 < e) (hγ : 0 < γ) (hρ : 0 ≤ ρ)
    (hs0 : sm 0 ≤ ρ * (Jm 0 * (1 + kappaJ))) (hs1 : sm 1 ≤ ρ * (Jm 1 * (1 + kappaJ)))
    (hs2 : sm 2 ≤ ρ * (Jm 2 * (1 + kappaJ))) :
    TrBound γ (rampG B F 2) B.τ₁ τ' (cv2 (rhoT (-S.sigmaTip)) γ ρ e T1 T2).1 (cv2 (rhoT (-S.sigmaTip)) γ ρ e T1 T2).2.1
      (cv2 (rhoT (-S.sigmaTip)) γ ρ e T1 T2).2.2 :=
  ramp_tr2 h hN.sliver hF0 hFc (htab2_of hF0 h1 h2) (tab2_nonneg hT1 hT2 0) (tab2_nonneg hT1 hT2 1)
    (tab2_nonneg hT1 hT2 2) he hγ hρ hs0 hs1 hs2

/-- **The source triple of `𝔰₁`** (`asm/1/D`, `asm/1/D_window_const`, `asm/1/D_window_slope`, symbolic). -/
theorem src1_tr (h : SAHypT S D B τ' N2) (hN : NumD1.NumD1) {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 ≤ ρ)
    (hs0 : sm 0 ≤ ρ * (Jm 0 * (1 + kappaJ))) (hs1 : sm 1 ≤ ρ * (Jm 1 * (1 + kappaJ)))
    (hs2 : sm 2 ≤ ρ * (Jm 2 * (1 + kappaJ))) :
    TrBound γ (src1 B) B.τ₁ τ' (tot1 (rhoT (-S.sigmaTip)) γ ρ).1 (tot1 (rhoT (-S.sigmaTip)) γ ρ).2.1
      (tot1 (rhoT (-S.sigmaTip)) γ ρ).2.2 := by
  have hle := h.le
  have P : ∀ {F : ℝ → ℝ}, (∀ y, 0 < y → 0 ≤ F y) → ∀ y ∈ Icc (14 : ℝ) 28, 0 ≤ F y :=
    fun hF y hy => hF y (pos_of_mem hy)
  have hi := trB_smul cbar0_nonneg (cv1_tr h hN (P fun y _ => Finf_nonneg y) Finf_cont (Finf_tab1 hN) (by norm_num)
    eA1_pos hγ hρ hs0 hs1)
  have h0 := cv0_tr h hN (P fun y hy => Fq10_nonneg hy) Fq10_cont (Fq10_tab hN) (by norm_num) eq01_pos hγ hρ hs0
  have h1 := cv1_tr h hN (P fun y hy => Fq11_nonneg hy) Fq11_cont (Fq11_tab hN) (by norm_num) eA1_pos hγ hρ hs0 hs1
  have ht := cv2_tr h hN (P fun y hy => Ftop1_nonneg hy) Ftop1_cont (Ftop1_tab1 hN) (Ftop1_tab2 hN) (by norm_num)
    (by norm_num) eT1_pos hγ hρ hs0 hs1 hs2
  have hX := cv1_tr h hN (P fun y hy => F12_nonneg hy) F12_cont (F12_tab11 hN) (by norm_num) eA1_pos hγ hρ hs0 hs1
  have hY := cv2_tr h hN (P fun y hy => F12_nonneg hy) F12_cont (F12_tab21 hN) (F12_tab22 hN) (by norm_num)
    (by norm_num) eY1_pos hγ hρ hs0 hs1 hs2
  have hp := Time.tr_prod (src := rampCS2 B F12 1 2) hle l12_pos (rampG_continuousOn h F12_cont 1)
    (rampG_continuousOn h F12_cont 2) (fun σ _ => rampG_nonneg (P fun y hy => F12_nonneg hy) 1 σ)
    (fun σ _ => rampG_nonneg (P fun y hy => F12_nonneg hy) 2 σ)
    ((rampCS2_continuousOn h F12_cont 1 2).intervalIntegrable_of_Icc hle)
    (fun σ hσ => rampCS2_le h (P fun y hy => F12_nonneg hy) F12_cont 1 2 hσ) hX hY
  have hy := trB_smul Ky13_nonneg (cv1_tr h hN (P fun y hy => Fy13_nonneg hy) Fy13_cont (Fy13_tab hN) (by norm_num)
    eA1_pos hγ hρ hs0 hs1)
  have hf := trB_smul footw1_nonneg (cv2_tr h hN (P fun y hy => Ffrm_nonneg hy) Ffrm_cont (Ffrm_tab1 hN)
    (Ffrm_tab2 hN) (by norm_num) (by norm_num) eF1_pos hγ hρ hs0 hs1 hs2)
  have ii : ∀ (F : ℝ → ℝ) (k : ℕ), ContinuousOn F (Icc (14 : ℝ) 28) →
      IntervalIntegrable (rampG B F k) volume B.τ₁ τ' :=
    fun _ k hFc => (rampG_continuousOn h hFc k).intervalIntegrable_of_Icc hle
  have iCS : IntervalIntegrable (rampCS2 B F12 1 2) volume B.τ₁ τ' :=
    (rampCS2_continuousOn h F12_cont 1 2).intervalIntegrable_of_Icc hle
  have j1 := (ii _ 1 Finf_cont).const_mul cbar0
  have s1 := Time.tr_add hle j1 (ii _ 0 Fq10_cont) hi h0
  have j2 := j1.add (ii _ 0 Fq10_cont)
  have s2 := Time.tr_add hle j2 (ii _ 1 Fq11_cont) s1 h1
  have j3 := j2.add (ii _ 1 Fq11_cont)
  have s3 := Time.tr_add hle j3 (ii _ 2 Ftop1_cont) s2 ht
  have j4 := j3.add (ii _ 2 Ftop1_cont)
  have s4 := Time.tr_add hle j4 iCS s3 hp
  have j5 := j4.add iCS
  have s5 := Time.tr_add hle j5 ((ii _ 1 Fy13_cont).const_mul _) s4 hy
  have j6 := j5.add ((ii _ 1 Fy13_cont).const_mul Ky13)
  exact Time.tr_add hle j6 ((ii _ 2 Ffrm_cont).const_mul _) s5 hf

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm1.htab2_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms htab2_of
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm1.rampCS2_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rampCS2_le
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm1.src1_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms src1_continuousOn
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm1.src1_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms src1_tr

end CWFlow.Hairclip.Step3.SA.D1.Asm1
