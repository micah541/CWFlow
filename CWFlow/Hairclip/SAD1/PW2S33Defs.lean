import CWFlow.Hairclip.SAD1.PW2S33Gen
import CWFlow.Hairclip.SAD1.PW2Spec
import CWFlow.Hairclip.SAD1.PW1L4

/-!
# D1_L2 fork C2: the S33 piece weights, the S33 densities `LS2, LS3, LSU`, `fw`, `of`, and the link facts

Records `writeup/lean_wp/D1_L2/` (`LOG_C2.md`). New file. Formulas = chain `weights_t2.alloc` S33 block + outer foot
(`l2tree.py:190–259` `alloc_arb`, `halves`), checked in exact rationals by `D1_L2/tools/c2_pre.py` (`out/c2_consts.json`).

* Pieces: `P₁` weight `Θχ₁w₁`, `w₁ = WsC + (WsS − WsC)·S(t₅₀₆₀)` (`C¹`; `= Wsf` below `ln 350`), core reference constants
  (`μ₃₃ = 5WsC/M₁`, `μ₂₃ = WsC/M₁`, `δ₃₄ = δ₂₄ = (a_c/10)/WsC²`, ramp foot `D = 1/20`, `g_r = 5WsC`, `δ_f = (a_c/100)/WsC²`,
  `c_f = M₁·(15/8)/ln 2`, `M₁ = 13/25`); `P₂` weight `Θχ₂w₂`, `w₂ = wB` (`t ≤ 1`), `WsO` after (continuous, kinks at
  `t = 4/5, 1`), O reference constants (`μ₃₃ = 5WsO/Z₁`, `μ₂₃ = WsO/Z₁`, `δ₃₄ = (a_O/10)/WsO²`) + outer foot (H3)–(H6).
* Densities (units `Θ z_k²`): `LS3 = KG₁g₁² + KQ₁χ₁M² + KG₂g₂² + KQ₂χ₂M² + c₃/2·μ_{hs3}χ₂(M/Z₁)²`,
  `LS2 = KR₁(5√χ₁+q)²M² + KR₂(5√χ₂+q)²M² + c₂/2·μ_{hs2}(√χ₂+q/5)²(M/Z₁)²`, `LSU = KU₁χ₁w₁² + KU₂χ₂w₂²`,
  `g_i = (5√χ_i + q)w_i + √χ_i|w_i′|`, `M = PW1.M1f`, `q = 2|θ′|`.
* Link facts for unit M: `WsS ≤ 8.0014218296859`, `WsO − WsS ≤ 6.8055271469067`, `KG₂ ≤ 0.093380108272694` (F3 row g),
  `WsC ≤ W33`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW2.C2

open LemmaO (sstep sstep1 sstep2)
open PW0 (Th K0 aO)

/-! ### Weights -/

def w1 (s : ℝ) : ℝ := WsC + (WsS - WsC) * sstep (t5060 s)
def wd1 (s : ℝ) : ℝ := (WsS - WsC) * (sstep1 (t5060 s) / Real.log (6 / 5))
def w2 (s : ℝ) : ℝ := if PW1.tz s ≤ 1 then wB s else WsO
def wd2 (s : ℝ) : ℝ := if PW1.tz s ≤ 1 then wB1 s else 0
/-- The two kinks of `w₂` (`t = 4/5`, `t = 1`). -/
def E2 : Set ℝ := {Real.log 250 + 4 / 5 * PW1.l75, Real.log 250 + PW1.l75}

def cc (s : ℝ) : ℝ := |Real.cos (PW1.th s)|
def ss (s : ℝ) : ℝ := |Real.sin (PW1.th s)|
def qq (s : ℝ) : ℝ := 2 * |PW1.thd s|
def gs1 (s : ℝ) : ℝ := (5 * cc s + qq s) * w1 s + cc s * |wd1 s|
def gs2 (s : ℝ) : ℝ := (5 * ss s + qq s) * w2 s + ss s * |wd2 s|

/-! ### Constants -/

def cfS : ℝ := 13 / 25 * PW1.etap
def mu33c : ℝ := 5 * WsC / (13 / 25)
def mu23c : ℝ := WsC / (13 / 25)
def d34c : ℝ := ac / 10 / WsC ^ 2
def dlS : ℝ := ac / 100 / WsC ^ 2
def grc : ℝ := 5 * WsC
def Df : ℝ := 1 / 20
def mu33o : ℝ := 5 * WsO / Z1
def mu23o : ℝ := WsO / Z1
def d34o : ℝ := aO / 10 / WsO ^ 2
def KG1 : ℝ := 3 / 2 / (2 * mu33c) + 1 / 2 / (2 * mu23c) + cfS * Df / grc
def KQ1 : ℝ := 3 / 2 * mu33c / 2 + 9 / 4 / (4 * d34c)
def KR1 : ℝ := 1 / 2 * mu23c / 2 + 1 / 4 / (4 * d34c)
def KU1 : ℝ := 2 * d34c + dlS
def KG2 : ℝ := 3 / 2 / (2 * mu33o) + 1 / 2 / (2 * mu23o) + Z1 * muS33g / 4
def KQ2 : ℝ := 3 / 2 * mu33o / 2 + 9 / 4 / (4 * d34o)
def KR2 : ℝ := 1 / 2 * mu23o / 2 + 1 / 4 / (4 * d34o)
def KU2 : ℝ := 2 * d34o + dlF
/-- `NumOuter2.HS` literal. -/
def HSl : ℝ := 3.9099510203431e-9

/-! ### The S33 densities and data coefficients -/

def LS3 (s : ℝ) : ℝ :=
  KG1 * gs1 s ^ 2 + KQ1 * cc s ^ 2 * PW1.M1f s ^ 2 + KG2 * gs2 s ^ 2 + KQ2 * ss s ^ 2 * PW1.M1f s ^ 2
    + cHs3 / 2 * muHs3 * ss s ^ 2 * (PW1.M1f s / Z1) ^ 2
def LS2 (s : ℝ) : ℝ :=
  KR1 * (5 * cc s + qq s) ^ 2 * PW1.M1f s ^ 2 + KR2 * (5 * ss s + qq s) ^ 2 * PW1.M1f s ^ 2
    + cHs2 / 2 * muHs2 * (ss s + qq s / 5) ^ 2 * (PW1.M1f s / Z1) ^ 2
def LSU (s : ℝ) : ℝ := KU1 * cc s ^ 2 * w1 s ^ 2 + KU2 * ss s ^ 2 * w2 s ^ 2
/-- The ramp foot datum (coefficient of `∫_ramp εω z₂²`). -/
def fw : ℝ := cfS * grc / (4 * Df) + cfS ^ 2 / (4 * dlS)
/-- The outer foot datum (coefficient of `N̄₂²`). -/
def of : ℝ :=
  Z1 / 4 * PW1.HFl / muS33g + (Z1 / 2) ^ 2 * PW1.HFl / (4 * dlF) + cHs3 / 2 * HSl / muHs3 + cHs2 / 2 * HSl / muHs2
    + WsO / 6 * Z1 * √(PW1.HFl * HSl)

/-! ### Link facts (unit M) -/

theorem WsS_le : WsS ≤ 8.0014218296859 := by unfold WsS PW0.FaS PW0.FbS; norm_num
theorem dW_le : WsO - WsS ≤ 6.8055271469067 := by unfold WsO WsS PW0.FaO PW0.FbO PW0.FaS PW0.FbS; norm_num
theorem WsC_le_W33 : WsC ≤ Asm2.W33 := by unfold WsC Asm2.W33 PW0.FaC PW0.FbC; norm_num
theorem KG2_le : KG2 ≤ 0.093380108272694 := by
  unfold KG2 mu33o mu23o Z1 muS33g WsO PW0.FaO PW0.FbO; norm_num

/-! ### Positivity -/

theorem WsC_pos : 0 < WsC := by unfold WsC PW0.FaC PW0.FbC; norm_num
theorem WsC_le_WsS : WsC ≤ WsS := by unfold WsC WsS PW0.FaC PW0.FbC PW0.FaS PW0.FbS; norm_num
theorem WsS_le_WsO : WsS ≤ WsO := by unfold WsS WsO PW0.FaS PW0.FbS PW0.FaO PW0.FbO; norm_num
theorem WsO_pos : 0 < WsO := by unfold WsO PW0.FaO PW0.FbO; norm_num
theorem ac_pos' : 0 < ac := by unfold ac; norm_num
theorem aO_pos' : 0 < aO := by unfold aO; norm_num
theorem Z1_pos : 0 < Z1 := by unfold Z1; norm_num
theorem cfS_pos : 0 < cfS := by unfold cfS; have := PW1.etap_pos; positivity
theorem mu33c_pos : 0 < mu33c := by unfold mu33c; have := WsC_pos; positivity
theorem mu23c_pos : 0 < mu23c := by unfold mu23c; have := WsC_pos; positivity
theorem d34c_pos : 0 < d34c := by unfold d34c; have := WsC_pos; have := ac_pos'; positivity
theorem dlS_pos : 0 < dlS := by unfold dlS; have := WsC_pos; have := ac_pos'; positivity
theorem grc_pos : 0 < grc := by unfold grc; have := WsC_pos; positivity
theorem mu33o_pos : 0 < mu33o := by unfold mu33o; have := WsO_pos; have := Z1_pos; positivity
theorem mu23o_pos : 0 < mu23o := by unfold mu23o; have := WsO_pos; have := Z1_pos; positivity
theorem d34o_pos : 0 < d34o := by unfold d34o; have := WsO_pos; have := aO_pos'; positivity
theorem dlF_pos : 0 < dlF := by unfold dlF; have := WsO_pos; have := aO_pos'; positivity
theorem muS33g_pos : 0 < muS33g := by unfold muS33g; norm_num
theorem muHs2_pos : 0 < muHs2 := by unfold muHs2; norm_num
theorem muHs3_pos : 0 < muHs3 := by unfold muHs3; norm_num
theorem cHs3_pos : 0 < cHs3 := by unfold cHs3; have := WsO_pos; have := Z1_pos; positivity
theorem cHs2_pos : 0 < cHs2 := by unfold cHs2; have := WsO_pos; have := Z1_pos; positivity
theorem HSl_pos : 0 < HSl := by unfold HSl; norm_num
theorem HFl_pos : 0 < PW1.HFl := by unfold PW1.HFl; norm_num

theorem KG1_pos : 0 < KG1 := by
  unfold KG1 Df; have := mu33c_pos; have := mu23c_pos; have := cfS_pos; have := grc_pos; positivity
theorem KQ1_pos : 0 < KQ1 := by unfold KQ1; have := mu33c_pos; have := d34c_pos; positivity
theorem KR1_pos : 0 < KR1 := by unfold KR1; have := mu23c_pos; have := d34c_pos; positivity
theorem KU1_pos : 0 < KU1 := by unfold KU1; have := dlS_pos; have := d34c_pos; positivity
theorem KG2_pos : 0 < KG2 := by
  unfold KG2; have := mu33o_pos; have := mu23o_pos; have := muS33g_pos; have := Z1_pos; positivity
theorem KQ2_pos : 0 < KQ2 := by unfold KQ2; have := mu33o_pos; have := d34o_pos; positivity
theorem KR2_pos : 0 < KR2 := by unfold KR2; have := mu23o_pos; have := d34o_pos; positivity
theorem KU2_pos : 0 < KU2 := by unfold KU2; have := dlF_pos; have := d34o_pos; positivity

/-! ### The weights: values, bounds, continuity, derivatives -/

theorem l65_pos : 0 < Real.log (6 / 5) := Real.log_pos (by norm_num)

theorem w1_le (s : ℝ) : WsC ≤ w1 s ∧ w1 s ≤ WsS := by
  unfold w1; have := WsC_le_WsS; have h0 := LemmaO.sstep_nonneg (t5060 s); have h1 := LemmaO.sstep_le_one (t5060 s)
  constructor <;> nlinarith
theorem w1_nonneg (s : ℝ) : 0 ≤ w1 s := WsC_pos.le.trans (w1_le s).1
theorem wd1_nonneg (s : ℝ) : 0 ≤ wd1 s := by
  unfold wd1; have := WsC_le_WsS; have := LemmaO.sstep1_nonneg (t5060 s); have := l65_pos
  exact mul_nonneg (by linarith) (by positivity)
theorem wd1_le (s : ℝ) : |wd1 s| ≤ (WsS - WsC) * (15 / 8 / Real.log (6 / 5)) := by
  rw [abs_of_nonneg (wd1_nonneg s)]; unfold wd1
  have := WsC_le_WsS; have hl := l65_pos
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  exact div_le_div_of_nonneg_right ((le_abs_self _).trans (PW0.abs_sstep1_le _)) hl.le

theorem cont_t5060 : Continuous t5060 := by unfold t5060; fun_prop
theorem cont_w1 : Continuous w1 := by unfold w1; exact continuous_const.add (continuous_const.mul (PW1.cont_sstep.comp cont_t5060))
theorem cont_wd1 : Continuous wd1 := by
  unfold wd1; exact continuous_const.mul ((PW1.cont_sstep1.comp cont_t5060).div_const _)
theorem hasDerivAt_w1 (s : ℝ) : HasDerivAt w1 (wd1 s) s := by
  have ht : HasDerivAt t5060 (1 / Real.log (6 / 5)) s := by
    unfold t5060; simpa using ((hasDerivAt_id s).sub_const (Real.log 50)).div_const (Real.log (6 / 5))
  have := ((LemmaO.hasDerivAt_sstep (t5060 s)).comp s ht).const_mul (WsS - WsC)
  unfold w1 wd1; exact (this.const_add WsC).congr_deriv (by ring)

theorem cont_tz : Continuous PW1.tz := PW1.cont_tz

/-- `w₂` as a clamped linear function of `t`. -/
theorem w2_eq (s : ℝ) : w2 s = WsS + (WsO - WsS) * min 1 (max 0 (5 * PW1.tz s - 4)) := by
  unfold w2 wB
  by_cases h1 : PW1.tz s ≤ 1
  · rw [if_pos h1]
    by_cases h45 : PW1.tz s ≤ 4 / 5
    · rw [if_pos h45, max_eq_left (by linarith), min_eq_right (by norm_num)]; ring
    · rw [if_neg h45, max_eq_right (by linarith), min_eq_right (by linarith)]
  · rw [if_neg h1, max_eq_right (by linarith), min_eq_left (by linarith)]; ring

theorem cont_w2 : Continuous w2 := by
  have : w2 = fun s => WsS + (WsO - WsS) * min 1 (max 0 (5 * PW1.tz s - 4)) := funext w2_eq
  rw [this]; have := cont_tz; fun_prop

theorem w2_le (s : ℝ) : WsS ≤ w2 s ∧ w2 s ≤ WsO := by
  rw [w2_eq]; have := WsS_le_WsO
  have h0 : 0 ≤ min 1 (max 0 (5 * PW1.tz s - 4)) := le_min zero_le_one (le_max_left _ _)
  have h1 : min 1 (max 0 (5 * PW1.tz s - 4)) ≤ 1 := min_le_left _ _
  constructor <;> nlinarith
theorem w2_nonneg (s : ℝ) : 0 ≤ w2 s := (WsC_pos.le.trans WsC_le_WsS).trans (w2_le s).1
theorem w1_le_w2 (s : ℝ) : w1 s ≤ w2 s := (w1_le s).2.trans (w2_le s).1

theorem wd2_nonneg (s : ℝ) : 0 ≤ wd2 s := by
  unfold wd2 wB1; have := WsS_le_WsO; have := PW1.l75_pos
  split_ifs <;> first | exact le_rfl | exact div_nonneg (by linarith) this.le
theorem wd2_le (s : ℝ) : |wd2 s| ≤ 5 * (WsO - WsS) / PW1.l75 := by
  rw [abs_of_nonneg (wd2_nonneg s)]; unfold wd2 wB1; have := WsS_le_WsO; have := PW1.l75_pos
  split_ifs <;> first | exact le_rfl | exact div_nonneg (by linarith) this.le
theorem meas_wd2 : Measurable wd2 := by
  unfold wd2 wB1
  exact Measurable.ite (measurableSet_le cont_tz.measurable measurable_const)
    (Measurable.ite (measurableSet_le cont_tz.measurable measurable_const) measurable_const measurable_const)
    measurable_const

theorem E2_countable : E2.Countable := by unfold E2; exact (Set.countable_singleton _).insert _

theorem tz_eq (s : ℝ) : s = Real.log 250 + PW1.tz s * PW1.l75 := by
  unfold PW1.tz; field_simp [PW1.l75_pos.ne']; ring

theorem hasDerivAt_tz (s : ℝ) : HasDerivAt PW1.tz (1 / PW1.l75) s := by
  unfold PW1.tz; simpa using ((hasDerivAt_id s).sub_const (Real.log 250)).div_const PW1.l75

theorem hasDerivAt_w2 {s : ℝ} (hs : s ∉ E2) : HasDerivAt w2 (wd2 s) s := by
  have h45 : PW1.tz s ≠ 4 / 5 := fun h => hs (by unfold E2; left; rw [tz_eq s, h])
  have h1 : PW1.tz s ≠ 1 := fun h => hs (by unfold E2; right; rw [Set.mem_singleton_iff, tz_eq s, h, one_mul])
  have ct := cont_tz
  rcases lt_or_gt_of_ne h45 with ha | ha
  · -- constant WsS near s
    have ev : (fun _ => WsS) =ᶠ[nhds s] w2 := by
      filter_upwards [ct.continuousAt.eventually (Iio_mem_nhds ha)] with x hx
      have hx' : PW1.tz x < 4 / 5 := hx
      have : PW1.tz x ≤ 1 := by linarith
      unfold w2 wB; rw [if_pos this, if_pos hx'.le]
    have hd : wd2 s = 0 := by unfold wd2 wB1; rw [if_pos (by linarith), if_pos ha.le]
    rw [hd]; exact (hasDerivAt_const s WsS).congr_of_eventuallyEq ev.symm
  · rcases lt_or_gt_of_ne h1 with hb | hb
    · have ev : (fun x => WsS + (WsO - WsS) * (5 * PW1.tz x - 4)) =ᶠ[nhds s] w2 := by
        filter_upwards [ct.continuousAt.eventually (Ioo_mem_nhds ha hb)] with x hx
        unfold w2 wB; rw [if_pos hx.2.le, if_neg (not_le.2 hx.1)]
      have hd : wd2 s = 5 * (WsO - WsS) / PW1.l75 := by
        unfold wd2 wB1; rw [if_pos hb.le, if_neg (not_le.2 ha)]
      rw [hd]
      have := ((((hasDerivAt_tz s).const_mul 5).sub_const 4).const_mul (WsO - WsS)).const_add WsS
      exact (this.congr_deriv (by ring)).congr_of_eventuallyEq ev.symm
    · have ev : (fun _ => WsO) =ᶠ[nhds s] w2 := by
        filter_upwards [ct.continuousAt.eventually (Ioi_mem_nhds hb)] with x hx
        unfold w2; rw [if_neg (not_le.2 hx)]
      have hd : wd2 s = 0 := by unfold wd2; rw [if_neg (not_le.2 hb)]
      rw [hd]; exact (hasDerivAt_const s WsO).congr_of_eventuallyEq ev.symm

/-! ### The weight majorant `Wsf ≤ χ₁w₁ + χ₂w₂` -/

theorem Wsf_le (s : ℝ) : Wsf s ≤ PW1.chi1 s * w1 s + PW1.chi2 s * w2 s := by
  have hc := PW1.chi_sum s
  have c1 : 0 ≤ PW1.chi1 s := sq_nonneg _
  have c2 : 0 ≤ PW1.chi2 s := sq_nonneg _
  by_cases h : s < Real.log 350
  · have e : Wsf s = w1 s := by
      unfold Wsf w1
      by_cases h50 : s < Real.log 50
      · rw [if_pos h50, Cut.sstep_le_zero]; · ring
        unfold t5060; exact div_nonpos_of_nonpos_of_nonneg (by linarith) l65_pos.le
      · rw [if_neg h50]
        by_cases h60 : s < Real.log 60
        · rw [if_pos h60]
        · rw [if_neg h60, if_pos h, Cut.sstep_ge_one]; · ring
          unfold t5060; rw [le_div_iff₀ l65_pos, one_mul]
          have : Real.log 60 - Real.log 50 = Real.log (6 / 5) := by
            rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
          linarith [not_lt.1 h60]
    rw [e]
    have := mul_le_mul_of_nonneg_left (w1_le_w2 s) c2
    have e2 : w1 s = PW1.chi1 s * w1 s + PW1.chi2 s * w1 s := by rw [← add_mul, hc, one_mul]
    linarith
  · have hs : Real.log 350 ≤ s := not_lt.1 h
    obtain ⟨e1, -⟩ := PW1.th_high hs
    have hW : Wsf s = WsO := by
      unfold Wsf
      rw [if_neg (fun h' => h (h'.trans_le (PW1.lg (by norm_num) (by norm_num)))),
        if_neg (fun h' => h (h'.trans_le (PW1.lg (by norm_num) (by norm_num)))), if_neg h]
    have hw : w2 s = WsO := by
      have := w2_le s; rw [w2_eq]
      have : 1 ≤ PW1.tz s := PW1.tz_ge1 hs
      rw [max_eq_right (by linarith), min_eq_left (by linarith)]; ring
    have h1 : PW1.chi1 s = 0 := by unfold PW1.chi1; rw [e1, Real.cos_pi_div_two]; ring
    rw [hW, hw, h1]
    have : PW1.chi2 s = 1 := by linarith
    rw [this]; linarith

/-! ### Nonnegativity of the densities -/

theorem LS3_nonneg (s : ℝ) : 0 ≤ LS3 s := by
  unfold LS3; have := KG1_pos; have := KQ1_pos; have := KG2_pos; have := KQ2_pos; have := cHs3_pos
  have := muHs3_pos; positivity
theorem LS2_nonneg (s : ℝ) : 0 ≤ LS2 s := by
  unfold LS2; have := KR1_pos; have := KR2_pos; have := cHs2_pos; have := muHs2_pos; positivity
theorem LSU_nonneg (s : ℝ) : 0 ≤ LSU s := by
  unfold LSU; have := KU1_pos; have := KU2_pos; positivity

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.C2.Wsf_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Wsf_le
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.C2.hasDerivAt_w2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasDerivAt_w2
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.C2.KG2_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KG2_le
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.C2.WsS_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms WsS_le
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.C2.dW_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dW_le

end CWFlow.Hairclip.Step3.SA.D1.PW2.C2
