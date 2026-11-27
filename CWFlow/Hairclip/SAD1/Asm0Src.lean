import CWFlow.Hairclip.SAD1.Asm0Time

/-!
# D1_ASM, level 0: the ramp source `𝔰₀` and its source triple (Step 3 data side + U11)

Records `writeup/lean_wp/D1_ASM/`. New file; nothing existing is edited.

The level-0 ramp source of the chain (`assembly_rep.py:133–206`, traced in `D1_ASM/out/asm0_trace.json`):

| d1_tree node | density (`y = e^s ∈ [14, 28]`) | chain call | Lean |
|---|---|---|---|
| `asm/0/inflow` | `c̄ ∫ |(S²)′/ln2·ω| z₀²` | `cv(0, infl_tab(0)).sc(c̄)` | `Finf`, `NumRampAux.infl_0_0` |
| `asm/0/ramp_comm` | `∫ (prof q₀ εω + Ĝ^ramp εωS² + Y_C εω|ρ_R|/2) z₀²` | `cv(0, q₀)` | `Fq`, `NumRamp0.q_0_0` |
| `asm/0/top` | `∫ prof topJ εω z₁²` (route J) | `cv(1, topJ)` | `Ftop`, `NumRamp0.topJ_1` (+ `a₀ = a₁/196`) |
| `asm/0/cls`, class (0,1) | `∫ prof cls01 εω |z₀ z₁|` (data, Cauchy–Schwarz) | `trp(cv(0, data0), cv(1, data1))` | `F01`, `cls01_data_0_0`, `cls01_data_1_1` |
| `asm/0/cls`, class (0,2) | `(4 a_min(0.05) δ)⁻¹ ∫ (prof D3 young/(10−15t+6t²))² εω z₀²` (Young, `δ = 0.3034`) | `cv(0, young).sc(1/(4AMIN_R))/δ` | `Fy`, `cls02_young_0` |

`src0` is the sum; `src0_tr` proves its source triple (damped at any rate `γ > 0`, windows) with the symbolic chain values.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.Asm0

open Time (TrBound)
open Conv TR
open LemmaO (sPoly)

/-! ### Continuity of the basis -/

theorem DR_cont (m q : ℕ) : Continuous (NumD1.DR m q) := by
  unfold NumD1.DR
  split
  all_goals first
    | exact continuous_const
    | (unfold NumD1.DR_1_0; fun_prop) | (unfold NumD1.DR_1_1; fun_prop) | (unfold NumD1.DR_2_0; fun_prop)
    | (unfold NumD1.DR_2_1; fun_prop) | (unfold NumD1.DR_3_0; fun_prop)

theorem D3R_cont (m q : ℕ) : Continuous (NumD1.D3R m q) := by
  unfold NumD1.D3R
  split
  all_goals first
    | exact continuous_const | (unfold NumD1.D3R_1_0; fun_prop) | (unfold NumD1.D3R_2_0; fun_prop)

theorem prof_cont {Bf : ℕ → ℕ → ℝ → ℝ} (hB : ∀ m q, Continuous (Bf m q)) (l : NumD1.Comps) :
    Continuous (NumD1.prof Bf l) := by
  induction l with
  | nil =>
    have e : NumD1.prof Bf [] = fun _ => 0 := by funext t; simp [NumD1.prof]
    rw [e]; exact continuous_const
  | cons c l ih =>
    have e : NumD1.prof Bf (c :: l) = fun t => c.2.2 * |Bf c.1 c.2.1 t| + NumD1.prof Bf l t := by
      funext t; simp [NumD1.prof]
    rw [e]; exact (continuous_const.mul (hB _ _).abs).add ih

theorem prof_nonneg {Bf : ℕ → ℕ → ℝ → ℝ} {l : NumD1.Comps} (hl : ∀ c ∈ l, 0 ≤ c.2.2) (t : ℝ) :
    0 ≤ NumD1.prof Bf l t := by
  induction l with
  | nil => simp [NumD1.prof]
  | cons c l ih =>
    have e : NumD1.prof Bf (c :: l) t = c.2.2 * |Bf c.1 c.2.1 t| + NumD1.prof Bf l t := by simp [NumD1.prof]
    rw [e]
    exact add_nonneg (mul_nonneg (hl c (by simp)) (abs_nonneg _)) (ih fun c' hc' => hl c' (by simp [hc']))

theorem tOfR_cont : ContinuousOn NumD1.tOfR (Icc (14 : ℝ) 28) := by
  unfold NumD1.tOfR
  refine ContinuousOn.div_const (ContinuousOn.log (continuousOn_id.div_const 14) fun y hy => ?_) _
  have : (0 : ℝ) < y := by linarith [hy.1]
  show y / 14 ≠ 0; positivity

theorem epsOmY_cont : ContinuousOn NumD1.epsOmY (Icc (14 : ℝ) 28) := by
  unfold NumD1.epsOmY
  refine ContinuousOn.mul (ContinuousOn.inv₀ (continuousOn_id.pow 4) fun y hy => ?_)
    (continuousOn_const.div continuousOn_id fun y hy => ?_)
  · have : (0 : ℝ) < y := by linarith [hy.1]
    show y ^ 4 ≠ 0; positivity
  · have : (0 : ℝ) < y := by linarith [hy.1]
    exact this.ne'

theorem epsOmY_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ NumD1.epsOmY y := by unfold NumD1.epsOmY; positivity

/-! ### The five ramp weights -/

/-- Inflow weight `|(S²)′(t)/ln 2 · 28/y|`, `t = tOfR y`. -/
def Finf (y : ℝ) : ℝ := |NumD1.dS2 (NumD1.tOfR y) / Real.log 2 * (28 / y)|

/-- `q₀` weight: `prof q₀·εω + Ĝ^ramp εω S² + Y_C εω |ρ_R|/2` (the literals of `NumRamp0.q_0_0`). -/
def Fq (y : ℝ) : ℝ :=
  NumD1.prof NumD1.DR NumD1.c_F2_ramp_0_q_0_0 (NumD1.tOfR y) * NumD1.epsOmY y
    + (2.2589502367863e3 * (NumD1.epsOmY y * sPoly (NumD1.tOfR y) ^ 2)
      + 8.3704656982539e1 * (NumD1.epsOmY y * |NumD1.rhoR (NumD1.tOfR y)| / 2))

/-- Top-pair weight (route J). -/
def Ftop (y : ℝ) : ℝ := NumD1.prof NumD1.DR NumD1.c_F2_ramp_0_topJ_1 (NumD1.tOfR y) * NumD1.epsOmY y

/-- Class (0,1) weight. -/
def F01 (y : ℝ) : ℝ := NumD1.prof NumD1.DR NumD1.c_F2_ramp_0_cls01_data_0_0 (NumD1.tOfR y) * NumD1.epsOmY y

/-- Class (0,2) Young weight. -/
def Fy (y : ℝ) : ℝ :=
  (NumD1.prof NumD1.D3R NumD1.c_F2_ramp_0_cls02_young_0 (NumD1.tOfR y)
    / (10 - 15 * NumD1.tOfR y + 6 * NumD1.tOfR y ^ 2)) ^ 2 * NumD1.epsOmY y

theorem quad_pos (t : ℝ) : 0 < 10 - 15 * t + 6 * t ^ 2 := by nlinarith [sq_nonneg (t - 5 / 4)]

theorem Finf_cont : ContinuousOn Finf (Icc (14 : ℝ) 28) := by
  unfold Finf
  refine ContinuousOn.abs (ContinuousOn.mul ?_ (continuousOn_const.div continuousOn_id fun y hy => ?_))
  · exact ((by unfold NumD1.dS2; fun_prop : Continuous NumD1.dS2).comp_continuousOn tOfR_cont).div_const _
  · have : (0 : ℝ) < y := by linarith [hy.1]
    exact this.ne'

theorem Fq_cont : ContinuousOn Fq (Icc (14 : ℝ) 28) := by
  unfold Fq
  have ht := tOfR_cont; have he := epsOmY_cont
  have hp := (prof_cont DR_cont NumD1.c_F2_ramp_0_q_0_0).comp_continuousOn ht
  have hs := ((by unfold sPoly; fun_prop : Continuous sPoly).comp_continuousOn ht)
  have hr := ((by unfold NumD1.rhoR; fun_prop : Continuous NumD1.rhoR).comp_continuousOn ht)
  exact (hp.mul he).add ((continuousOn_const.mul (he.mul (hs.pow 2))).add
    (continuousOn_const.mul ((he.mul hr.abs).div_const 2)))

theorem Ftop_cont : ContinuousOn Ftop (Icc (14 : ℝ) 28) :=
  ((prof_cont DR_cont _).comp_continuousOn tOfR_cont).mul epsOmY_cont

theorem F01_cont : ContinuousOn F01 (Icc (14 : ℝ) 28) :=
  ((prof_cont DR_cont _).comp_continuousOn tOfR_cont).mul epsOmY_cont

theorem Fy_cont : ContinuousOn Fy (Icc (14 : ℝ) 28) := by
  unfold Fy
  have ht := tOfR_cont
  have hq : ContinuousOn (fun y => 10 - 15 * NumD1.tOfR y + 6 * NumD1.tOfR y ^ 2) (Icc (14 : ℝ) 28) :=
    (continuousOn_const.sub (continuousOn_const.mul ht)).add (continuousOn_const.mul (ht.pow 2))
  exact ((((prof_cont D3R_cont _).comp_continuousOn ht).div hq fun y _ => (quad_pos _).ne').pow 2).mul epsOmY_cont

theorem Finf_nonneg (y : ℝ) : 0 ≤ Finf y := abs_nonneg _

theorem Fq_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ Fq y := by
  unfold Fq
  have he := epsOmY_nonneg hy
  have hp : 0 ≤ NumD1.prof NumD1.DR NumD1.c_F2_ramp_0_q_0_0 (NumD1.tOfR y) :=
    prof_nonneg (by intro c hc; simp [NumD1.c_F2_ramp_0_q_0_0] at hc; rcases hc with rfl | rfl | rfl | rfl <;> norm_num) _
  positivity

theorem Ftop_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ Ftop y :=
  mul_nonneg (prof_nonneg (by intro c hc; simp [NumD1.c_F2_ramp_0_topJ_1] at hc; rcases hc with rfl | rfl <;> norm_num) _) (epsOmY_nonneg hy)

theorem F01_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ F01 y :=
  mul_nonneg (prof_nonneg (by intro c hc; simp [NumD1.c_F2_ramp_0_cls01_data_0_0] at hc; rcases hc with rfl; norm_num) _) (epsOmY_nonneg hy)

theorem Fy_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ Fy y := mul_nonneg (sq_nonneg _) (epsOmY_nonneg hy)

/-! ### Tables from the `NumD1` fields -/

/-- Tables of a level-`k ≤ 1` density with only the `M = 1` field: `a₀ = a₁/196` (chain `convk`, `y ≥ 14`). -/
def tab1 (T : ℝ) : ℕ → ℝ := fun m => if m = 0 then T / 196 else T

/-- A `k = 0` table. -/
def tab0 (T : ℝ) : ℕ → ℝ := fun _ => T

theorem zpow_m0 (y : ℝ) : y ^ (2 * ((0 : ℕ) : ℤ) - 1) = y⁻¹ := by norm_num
theorem zpow_m1 (y : ℝ) : y ^ (2 * ((1 : ℕ) : ℤ) - 1) = y := by norm_num

theorem htab1_of {F : ℝ → ℝ} {T : ℝ} (hF0 : ∀ y ∈ Icc (14 : ℝ) 28, 0 ≤ F y)
    (h1 : ∀ y ∈ Icc (14 : ℝ) 28, F y * y ^ (2 * ((1 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ T) :
    ∀ y ∈ Icc (14 : ℝ) 28, ∀ m : ℕ, m ≤ 1 → F y * y ^ (2 * (m : ℤ) - 1) / wW (y + yShift) ≤ tab1 T m := by
  intro y hy m hm
  have hy0 : 0 < y := by linarith [hy.1]
  have hW : 0 < wW (y + yShift) := wW_pos _
  have hb := h1 y hy
  rw [zpow_m1] at hb
  interval_cases m
  · simp only [tab1, if_true]
    rw [zpow_m0]
    have hA : 0 ≤ F y * y / wW (y + yShift) := div_nonneg (mul_nonneg (hF0 y hy) hy0.le) hW.le
    have e : F y * y⁻¹ / wW (y + yShift) = F y * y / wW (y + yShift) * (y ^ 2)⁻¹ := by
      field_simp
    rw [e]
    have hy2 : (y ^ 2)⁻¹ ≤ 1 / 196 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith [hy.1])
    calc F y * y / wW (y + yShift) * (y ^ 2)⁻¹ ≤ T * (1 / 196) :=
          mul_le_mul hb hy2 (by positivity) (hA.trans hb)
      _ = T / 196 := by ring
  · simp only [tab1, one_ne_zero, if_false]; rw [zpow_m1]; exact hb

theorem htab0_of {F : ℝ → ℝ} {T : ℝ}
    (h0 : ∀ y ∈ Icc (14 : ℝ) 28, F y * y ^ (2 * ((0 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ T) :
    ∀ y ∈ Icc (14 : ℝ) 28, F y * y ^ (2 * ((0 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ tab0 T 0 := h0

theorem Finf_tab (hN : NumD1.NumD1) :
    ∀ y ∈ Icc (14 : ℝ) 28, Finf y * y ^ (2 * ((0 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 7.1027276489258e4 :=
  NumD1.tab_of_field (g := fun t => |NumD1.dS2 t / Real.log 2 * (28 / NumD1.yR t)|) hN.rampAux.infl_0_0
    fun y hy => by simp only [Finf, NumD1.yR_tOfR (by linarith [hy.1] : (0 : ℝ) < y), le_refl]

theorem Fq_tab (hN : NumD1.NumD1) :
    ∀ y ∈ Icc (14 : ℝ) 28, Fq y * y ^ (2 * ((0 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 4.7288617550925e2 :=
  NumD1.rampQ_link hN.ramp0.q_0_0 fun _ _ => le_refl _

theorem Ftop_tab (hN : NumD1.NumD1) :
    ∀ y ∈ Icc (14 : ℝ) 28, Ftop y * y ^ (2 * ((1 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 5.8566419238058e3 :=
  NumD1.rampTab_link hN.ramp0.topJ_1 fun _ _ => le_refl _

theorem F01_tab0 (hN : NumD1.NumD1) :
    ∀ y ∈ Icc (14 : ℝ) 28, F01 y * y ^ (2 * ((0 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 3.7634520440921e1 :=
  NumD1.rampTab_link hN.ramp0.cls01_data_0_0 fun _ _ => le_refl _

theorem F01_tab1 (hN : NumD1.NumD1) :
    ∀ y ∈ Icc (14 : ℝ) 28, F01 y * y ^ (2 * ((1 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 2.7625915216545e4 :=
  NumD1.rampTab_link hN.ramp0.cls01_data_1_1 fun _ _ => le_refl _

theorem Fy_tab (hN : NumD1.NumD1) :
    ∀ y ∈ Icc (14 : ℝ) 28, Fy y * y ^ (2 * ((0 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ 4.2517811177559e-2 :=
  NumD1.rampYoung_link hN.ramp0.cls02_young_0 fun _ _ => le_refl _

/-! ### The Cauchy–Schwarz density of class (0,1) -/

/-- `∫_ramp F(e^s)|z₀ z₁| ds`. -/
def rampCS (B : BSData) (F : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ s in (Real.log 14)..(Real.log 28), F (Real.exp s) * |sDer 0 (B.vA τ) s * sDer 1 (B.vA τ) s|

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

theorem exp_maps : MapsTo Real.exp (Icc (Real.log 14) (Real.log 28)) (Icc (14 : ℝ) 28) := by
  intro s hs
  have h1 := Real.exp_le_exp.2 hs.1; have h2 := Real.exp_le_exp.2 hs.2
  rw [Real.exp_log (by norm_num)] at h1 h2; exact ⟨h1, h2⟩

/-- The within-jets of the slice (continuous on the closed `s`-interval). -/
def wj (B : BSData) (τ : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  iteratedDerivWithin k (fun s => B.vA τ (Real.exp s)) (Icc (Real.log 14) (Real.log 700)) s

theorem wj_cont (h : SAHypT S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') (k : ℕ) :
    ContinuousOn (wj B τ k) (Icc (Real.log 14) (Real.log 28)) :=
  ((slice_smoothR h.toReg hτ).continuousOn_iteratedDerivWithin (by exact_mod_cast le_top)
    (uniqueDiffOn_Icc log14_lt_log700)).mono (Icc_subset_Icc le_rfl (Real.log_le_log (by norm_num) (by norm_num)))

theorem sDer_eq_wj (h : SAHypT S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') (k : ℕ) {s : ℝ}
    (hs : s ∈ Ioo (Real.log 14) (Real.log 28)) : sDer k (B.vA τ) s = wj B τ k s :=
  sDer_eq_withinR h.toReg hτ k ⟨hs.1, hs.2.trans_le (Real.log_le_log (by norm_num) (by norm_num))⟩

theorem rampG_eq_wj (h : SAHypT S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') (F : ℝ → ℝ) (k : ℕ) :
    rampG B F k τ = ∫ s in (Real.log 14)..(Real.log 28), F (Real.exp s) * wj B τ k s ^ 2 := by
  unfold rampG
  exact intervalIntegral.integral_congr_Ioo_of_le log14_le_log28 fun _ hs => by rw [sDer_eq_wj h hτ k hs]

theorem rampCS_le (h : SAHypT S D B τ' N2) {F : ℝ → ℝ} (hF0 : ∀ y ∈ Icc (14 : ℝ) 28, 0 ≤ F y)
    (hFc : ContinuousOn F (Icc (14 : ℝ) 28)) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    rampCS B F τ ≤ √(rampG B F 0 τ * rampG B F 1 τ) := by
  have e : rampCS B F τ = ∫ s in (Real.log 14)..(Real.log 28), F (Real.exp s) * |wj B τ 0 s * wj B τ 1 s| := by
    unfold rampCS
    exact intervalIntegral.integral_congr_Ioo_of_le log14_le_log28 fun _ hs => by
      rw [sDer_eq_wj h hτ 0 hs, sDer_eq_wj h hτ 1 hs]
  have hWc : ContinuousOn (fun s => F (Real.exp s)) (Icc (Real.log 14) (Real.log 28)) :=
    hFc.comp Real.continuous_exp.continuousOn exp_maps
  have CS := K6.integral_W_abs_mul_le log14_le_log28 (fun s hs => hF0 _ (exp_maps hs)) hWc
    (wj_cont h hτ 0) (wj_cont h hτ 1)
  rw [e, rampG_eq_wj h hτ, rampG_eq_wj h hτ]
  refine CS.trans (le_of_eq ?_)
  unfold K6.wl2
  rw [← Real.sqrt_mul (intervalIntegral.integral_nonneg log14_le_log28 fun s hs =>
    mul_nonneg (hF0 _ (exp_maps hs)) (sq_nonneg _))]

theorem rampCS_continuousOn (h : SAHypT S D B τ' N2) {F : ℝ → ℝ} (hFc : ContinuousOn F (Icc (14 : ℝ) 28)) :
    ContinuousOn (rampCS B F) (Icc B.τ₁ τ') := by
  rcases h.le.lt_or_eq with hlt | heq
  · have hmap : MapsTo (fun q : ℝ × ℝ => Real.exp q.2) (Icc B.τ₁ τ' ×ˢ Icc (Real.log 14) (Real.log 28))
        (Icc (14 : ℝ) 28) := fun q hq => exp_maps hq.2
    have hsub : Icc B.τ₁ τ' ×ˢ Icc (Real.log 14) (Real.log 28) ⊆ RA B τ' :=
      prod_mono le_rfl (Icc_subset_Icc le_rfl (Real.log_le_log (by norm_num) (by norm_num)))
    have hc : ContinuousOn
        (fun τ => ∫ s in Real.log 14..Real.log 28, F (Real.exp s) * |zeta B τ' 0 (τ, s) * zeta B τ' 1 (τ, s)|)
        (Icc B.τ₁ τ') :=
      continuousOn_paramIntegral (F := fun q => F (Real.exp q.2) * |zeta B τ' 0 q * zeta B τ' 1 q|) log14_le_log28
        ((hFc.comp (Real.continuous_exp.comp continuous_snd).continuousOn hmap).mul
          ((((zeta_continuousOnR h.toReg hlt 0).mono hsub).mul ((zeta_continuousOnR h.toReg hlt 1).mono hsub)).abs))
    refine hc.congr fun τ hτ => ?_
    unfold rampCS
    refine intervalIntegral.integral_congr_Ioo_of_le log14_le_log28 fun s hs => ?_
    have hs' : s ∈ Ioo (Real.log 14) (Real.log 700) :=
      ⟨hs.1, hs.2.trans_le (Real.log_le_log (by norm_num) (by norm_num))⟩
    simp only [zeta_eqR h.toReg hlt hτ 0 hs', zeta_eqR h.toReg hlt hτ 1 hs']
  · rw [← heq, Icc_self]; exact continuousOn_singleton _ _

theorem rampG_nonneg {F : ℝ → ℝ} (hF0 : ∀ y ∈ Icc (14 : ℝ) 28, 0 ≤ F y) (k : ℕ) (τ : ℝ) : 0 ≤ rampG B F k τ :=
  intervalIntegral.integral_nonneg log14_le_log28 fun _s hs => mul_nonneg (hF0 _ (exp_maps hs)) (sq_nonneg _)

theorem rampCS_nonneg {F : ℝ → ℝ} (hF0 : ∀ y ∈ Icc (14 : ℝ) 28, 0 ≤ F y) (τ : ℝ) : 0 ≤ rampCS B F τ :=
  intervalIntegral.integral_nonneg log14_le_log28 fun _s hs => mul_nonneg (hF0 _ (exp_maps hs)) (abs_nonneg _)

/-! ### The level-0 source -/

/-- `c̄ = 1/4 + ā + ā/14`. -/
def cbar0 : ℝ := 1 / 4 + abar + abar / 14
/-- `a_min(0.05) = (1 + 0.05²)⁻²` (chain `AMIN_R`). -/
def aminR : ℝ := ((1 + (5 / 100 : ℝ) ^ 2) ^ 2)⁻¹
/-- The Young parameter of class (0,2) (chain `deltas`, `rat_floor(SLACK·0.999)`). -/
def delta02 : ℝ := 0.3034
/-- `K_y = (4 a_min δ)⁻¹`. -/
def Ky : ℝ := (4 * aminR * delta02)⁻¹

theorem cbar0_nonneg : 0 ≤ cbar0 := by unfold cbar0 abar; norm_num
theorem Ky_nonneg : 0 ≤ Ky := by unfold Ky aminR delta02; norm_num

/-- **The level-0 ramp source** `𝔰₀(τ)`. -/
def src0 (B : BSData) (τ : ℝ) : ℝ :=
  cbar0 * rampG B Finf 0 τ + rampG B Fq 0 τ + rampG B Ftop 1 τ + rampCS B F01 τ + Ky * rampG B Fy 0 τ

theorem pos_of_mem {y : ℝ} (hy : y ∈ Icc (14 : ℝ) 28) : 0 < y := by linarith [hy.1]

theorem src0_nonneg (τ : ℝ) : 0 ≤ src0 B τ := by
  unfold src0
  have := rampG_nonneg (B := B) (fun y _ => Finf_nonneg y) 0 τ
  have := rampG_nonneg (B := B) (fun y hy => Fq_nonneg (pos_of_mem hy)) 0 τ
  have := rampG_nonneg (B := B) (fun y hy => Ftop_nonneg (pos_of_mem hy)) 1 τ
  have := rampCS_nonneg (B := B) (fun y hy => F01_nonneg (pos_of_mem hy)) τ
  have := rampG_nonneg (B := B) (fun y hy => Fy_nonneg (pos_of_mem hy)) 0 τ
  have := cbar0_nonneg; have := Ky_nonneg
  positivity

theorem src0_continuousOn (h : SAHypT S D B τ' N2) : ContinuousOn (src0 B) (Icc B.τ₁ τ') := by
  unfold src0
  exact ((((continuousOn_const.mul (rampG_continuousOn h Finf_cont 0)).add (rampG_continuousOn h Fq_cont 0)).add
    (rampG_continuousOn h Ftop_cont 1)).add (rampCS_continuousOn h F01_cont)).add
    (continuousOn_const.mul (rampG_continuousOn h Fy_cont 0))

/-- The `k = 0` source triple of the chain's `cv(0, T)` at rate `γ`, `η = e`, slope ratio `ρ` (symbolic). -/
def cv0 (ρc γ ρ e T : ℝ) : ℝ × ℝ × ℝ :=
  ((1 + e) * convWg ρc b22R b32R b33R (tab0 T) (Je γ) NumD1.Glit 0 + (1 + e⁻¹) * convDg ρc dW XRamp (tab0 T) 0 / γ,
   (1 + e) * convWg ρc b22R b32R b33R (tab0 T) (Je γ) NumD1.Glit 0,
   (1 + e) * ρ * convWg ρc b22R b32R b33R (tab0 T) (Je γ) NumD1.Glit 0 + (1 + e⁻¹) * convDg ρc dW XRamp (tab0 T) 0)

/-- The `k = 1` triple `cv(1, T)` (tables `tab1 T`). -/
def cv1 (ρc γ ρ e T : ℝ) : ℝ × ℝ × ℝ :=
  ((1 + e) * convWg ρc b22R b32R b33R (tab1 T) (Je γ) NumD1.Glit 1 + (1 + e⁻¹) * convDg ρc dW XRamp (tab1 T) 1 / γ,
   (1 + e) * convWg ρc b22R b32R b33R (tab1 T) (Je γ) NumD1.Glit 1,
   (1 + e) * ρ * convWg ρc b22R b32R b33R (tab1 T) (Je γ) NumD1.Glit 1 + (1 + e⁻¹) * convDg ρc dW XRamp (tab1 T) 1)

/-- The chain's `trp` triple. -/
def trpT (X Y : ℝ × ℝ × ℝ) (l : ℝ) : ℝ × ℝ × ℝ :=
  (√(X.1 * Y.1), (l * X.2.1 + Y.2.1 / l) / 2, (l * X.2.2 + Y.2.2 / l) / 2)

/-- The point values of the chain trace (`D1_ASM/out/asm0_trace.json`; any positive values are admissible). -/
def e0p : ℝ := 0.02846984244738
def e1p : ℝ := 0.0024212326178
def l01 : ℝ := 31.70980987593

/-- **The total level-0 source triple** (symbolic in `ρc = rhoT(−σ_tip)`, `γ`, `ρ`). -/
def tot0 (ρc γ ρ : ℝ) : ℝ × ℝ × ℝ :=
  let ti := cv0 ρc γ ρ e0p 7.1027276489258e4
  let tq := cv0 ρc γ ρ e0p 4.7288617550925e2
  let tt := cv1 ρc γ ρ e1p 5.8566419238058e3
  let tp := trpT (cv0 ρc γ ρ e0p 3.7634520440921e1) (cv1 ρc γ ρ e1p 2.7625915216545e4) l01
  let ty := cv0 ρc γ ρ e0p 4.2517811177559e-2
  (cbar0 * ti.1 + tq.1 + tt.1 + tp.1 + Ky * ty.1,
   cbar0 * ti.2.1 + tq.2.1 + tt.2.1 + tp.2.1 + Ky * ty.2.1,
   cbar0 * ti.2.2 + tq.2.2 + tt.2.2 + tp.2.2 + Ky * ty.2.2)

theorem tab_nonneg0 {T : ℝ} (hT : 0 ≤ T) : 0 ≤ tab0 T 0 := hT
theorem tab_nonneg1 {T : ℝ} (hT : 0 ≤ T) (m : ℕ) : 0 ≤ tab1 T m := by
  unfold tab1; split_ifs <;> positivity

theorem e0p_pos : 0 < e0p := by unfold e0p; norm_num
theorem e1p_pos : 0 < e1p := by unfold e1p; norm_num
theorem l01_pos : 0 < l01 := by unfold l01; norm_num

theorem cv0_tr (h : SAHypT S D B τ' N2) (hN : NumD1.NumD1) {F : ℝ → ℝ} {T γ ρ e : ℝ}
    (hF0 : ∀ y ∈ Icc (14 : ℝ) 28, 0 ≤ F y) (hFc : ContinuousOn F (Icc (14 : ℝ) 28))
    (htab : ∀ y ∈ Icc (14 : ℝ) 28, F y * y ^ (2 * ((0 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ T) (hT : 0 ≤ T)
    (he : 0 < e) (hγ : 0 < γ) (hρ : 0 ≤ ρ) (hs0 : sm 0 ≤ ρ * (Jm 0 * (1 + kappaJ))) :
    TrBound γ (rampG B F 0) B.τ₁ τ' (cv0 (rhoT (-S.sigmaTip)) γ ρ e T).1 (cv0 (rhoT (-S.sigmaTip)) γ ρ e T).2.1
      (cv0 (rhoT (-S.sigmaTip)) γ ρ e T).2.2 :=
  ramp_tr0 h hN.sliver hF0 hFc (htab0_of htab) (tab_nonneg0 hT) he hγ hρ hs0

theorem cv1_tr (h : SAHypT S D B τ' N2) (hN : NumD1.NumD1) {F : ℝ → ℝ} {T γ ρ e : ℝ}
    (hF0 : ∀ y ∈ Icc (14 : ℝ) 28, 0 ≤ F y) (hFc : ContinuousOn F (Icc (14 : ℝ) 28))
    (htab : ∀ y ∈ Icc (14 : ℝ) 28, F y * y ^ (2 * ((1 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ T) (hT : 0 ≤ T)
    (he : 0 < e) (hγ : 0 < γ) (hρ : 0 ≤ ρ) (hs0 : sm 0 ≤ ρ * (Jm 0 * (1 + kappaJ)))
    (hs1 : sm 1 ≤ ρ * (Jm 1 * (1 + kappaJ))) :
    TrBound γ (rampG B F 1) B.τ₁ τ' (cv1 (rhoT (-S.sigmaTip)) γ ρ e T).1 (cv1 (rhoT (-S.sigmaTip)) γ ρ e T).2.1
      (cv1 (rhoT (-S.sigmaTip)) γ ρ e T).2.2 :=
  ramp_tr1 h hN.sliver hF0 hFc (htab1_of hF0 htab) (tab_nonneg1 hT 0) (tab_nonneg1 hT 1) he hγ hρ hs0 hs1

/-- **The source triple of `𝔰₀`** (`asm/0/D`, `asm/0/D_window_const`, `asm/0/D_window_slope`, symbolic). -/
theorem src0_tr (h : SAHypT S D B τ' N2) (hN : NumD1.NumD1) {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 ≤ ρ)
    (hs0 : sm 0 ≤ ρ * (Jm 0 * (1 + kappaJ))) (hs1 : sm 1 ≤ ρ * (Jm 1 * (1 + kappaJ))) :
    TrBound γ (src0 B) B.τ₁ τ' (tot0 (rhoT (-S.sigmaTip)) γ ρ).1 (tot0 (rhoT (-S.sigmaTip)) γ ρ).2.1
      (tot0 (rhoT (-S.sigmaTip)) γ ρ).2.2 := by
  have hle := h.le
  have P : ∀ {F : ℝ → ℝ}, (∀ y, 0 < y → 0 ≤ F y) → ∀ y ∈ Icc (14 : ℝ) 28, 0 ≤ F y :=
    fun hF y hy => hF y (pos_of_mem hy)
  have hi := trB_smul cbar0_nonneg (cv0_tr h hN (P fun y _ => Finf_nonneg y) Finf_cont (Finf_tab hN) (by norm_num)
    e0p_pos hγ hρ hs0)
  have hq := cv0_tr h hN (P fun y hy => Fq_nonneg hy) Fq_cont (Fq_tab hN) (by norm_num) e0p_pos hγ hρ hs0
  have ht := cv1_tr h hN (P fun y hy => Ftop_nonneg hy) Ftop_cont (Ftop_tab hN) (by norm_num) e1p_pos hγ hρ hs0 hs1
  have hX := cv0_tr h hN (P fun y hy => F01_nonneg hy) F01_cont (F01_tab0 hN) (by norm_num) e0p_pos hγ hρ hs0
  have hY := cv1_tr h hN (P fun y hy => F01_nonneg hy) F01_cont (F01_tab1 hN) (by norm_num) e1p_pos hγ hρ hs0 hs1
  have hp := Time.tr_prod (src := rampCS B F01) hle l01_pos (rampG_continuousOn h F01_cont 0)
    (rampG_continuousOn h F01_cont 1) (fun σ _ => rampG_nonneg (P fun y hy => F01_nonneg hy) 0 σ)
    (fun σ _ => rampG_nonneg (P fun y hy => F01_nonneg hy) 1 σ)
    ((rampCS_continuousOn h F01_cont).intervalIntegrable_of_Icc hle)
    (fun σ hσ => rampCS_le h (P fun y hy => F01_nonneg hy) F01_cont hσ) hX hY
  have hy := trB_smul Ky_nonneg (cv0_tr h hN (P fun y hy => Fy_nonneg hy) Fy_cont (Fy_tab hN) (by norm_num)
    e0p_pos hγ hρ hs0)
  have ii : ∀ (F : ℝ → ℝ) (k : ℕ), ContinuousOn F (Icc (14 : ℝ) 28) →
      IntervalIntegrable (rampG B F k) volume B.τ₁ τ' :=
    fun _ k hFc => (rampG_continuousOn h hFc k).intervalIntegrable_of_Icc hle
  have iCS : IntervalIntegrable (rampCS B F01) volume B.τ₁ τ' :=
    (rampCS_continuousOn h F01_cont).intervalIntegrable_of_Icc hle
  have s1 := Time.tr_add hle ((ii _ 0 Finf_cont).const_mul _) (ii _ 0 Fq_cont) hi hq
  have s2 := Time.tr_add hle (((ii _ 0 Finf_cont).const_mul _).add (ii _ 0 Fq_cont)) (ii _ 1 Ftop_cont) s1 ht
  have s3 := Time.tr_add hle ((((ii _ 0 Finf_cont).const_mul _).add (ii _ 0 Fq_cont)).add (ii _ 1 Ftop_cont)) iCS s2 hp
  have s4 := Time.tr_add hle (((((ii _ 0 Finf_cont).const_mul _).add (ii _ 0 Fq_cont)).add (ii _ 1 Ftop_cont)).add iCS)
    ((ii _ 0 Fy_cont).const_mul _) s3 hy
  exact s4

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm0.htab1_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms htab1_of
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm0.rampCS_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rampCS_le
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm0.src0_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms src0_continuousOn
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm0.src0_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms src0_tr

end CWFlow.Hairclip.Step3.SA.D1.Asm0
