import CWFlow.Hairclip.SAD1.PW2S33Defs

/-!
# D1_L2 fork C2: the cutoff parts of the S33 piece weights and their derivatives (ramp foot, outer foot)

Records `writeup/lean_wp/D1_L2/` (`LOG_C2.md`). New file. With `Θ = εωη²`, `Θ′ = −5Θ + εω·rem₁` (`PW0.Th1_eq`):

* `P₁`: `εω·rem₁·χ₁w₁ = F₁ := WsC·εω·(η_in²)′` (`F1_eq`; the ramp foot, supported on `[ln 14, ln 28]`), and
  `|F₁′| ≤ 2·WsC·C_η·εω` there, `F₁′ = 0` on `[ln 28, ∞)` (`NumRampAux2.C_eta`);
* `P₂`: `εω·rem₁·χ₂w₂ = F₂ := WsO·εω·(η_out²)′` (`F2_eq`; outer foot, supported on `[ln 350, ln 700]`), and
  `|F₂′| ≤ WsO·√HS·√Θ` there (`NumOuter2.HS`, `(η_o²)″ − 5(η_o²)′ = η_o·E(t)`, `1 − S = (1−t)³(1+3t+6t²)`),
  `F₂′ = 0` on `(−∞, ln 350]`;
* `hA1`, `hA2`: `|ψ′w + ψw′ − F| ≤ √ψ·√Θ·g` for both pieces (the hypothesis `hA` of `s33_gen`).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW2.C2

open LemmaO (sstep sstep1 sstep2 sPoly sPoly1 sPoly2)
open PW0 (Th Th1 K0 aO)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700
local notation "l28" => Real.log 28
local notation "l350" => Real.log 350

def rin (s : ℝ) : ℝ := 2 * sstep (Cut.tin s) * (sstep1 (Cut.tin s) / Real.log 2)
def rin1 (s : ℝ) : ℝ :=
  2 * ((sstep1 (Cut.tin s) / Real.log 2) ^ 2 + sstep (Cut.tin s) * (sstep2 (Cut.tin s) / Real.log 2 ^ 2))
def F1 (s : ℝ) : ℝ := WsC * K0 s * rin s
def Fd1 (s : ℝ) : ℝ := WsC * (-5 * K0 s * rin s + K0 s * rin1 s)
def ro (s : ℝ) : ℝ := 1 - sstep (Cut.tout s)
def ro1 (s : ℝ) : ℝ := -(sstep1 (Cut.tout s) / Real.log 2)
def ro2 (s : ℝ) : ℝ := -(sstep2 (Cut.tout s) / Real.log 2 ^ 2)
def rout (s : ℝ) : ℝ := 2 * ro s * ro1 s
def rout1 (s : ℝ) : ℝ := 2 * (ro1 s ^ 2 + ro s * ro2 s)
def F2 (s : ℝ) : ℝ := WsO * K0 s * rout s
def Fd2 (s : ℝ) : ℝ := WsO * (-5 * K0 s * rout s + K0 s * rout1 s)

theorem hasDerivAt_rin (s : ℝ) : HasDerivAt rin (rin1 s) s := by
  have a := (LemmaO.hasDerivAt_sstep (Cut.tin s)).comp s (Cut.hasDerivAt_tin s)
  have b := ((LemmaO.hasDerivAt_sstep1 (Cut.tin s)).comp s (Cut.hasDerivAt_tin s)).div_const (Real.log 2)
  have := (a.const_mul 2).mul b
  unfold rin rin1; exact this.congr_deriv (by simp only [Function.comp_apply]; field_simp)

theorem hasDerivAt_rout (s : ℝ) : HasDerivAt rout (rout1 s) s := by
  have a := ((LemmaO.hasDerivAt_sstep (Cut.tout s)).comp s (Cut.hasDerivAt_tout s)).const_sub 1
  have b := (((LemmaO.hasDerivAt_sstep1 (Cut.tout s)).comp s (Cut.hasDerivAt_tout s)).div_const (Real.log 2)).neg
  have := (a.const_mul 2).mul b
  unfold rout rout1 ro ro1 ro2; exact this.congr_deriv (by simp only [Function.comp_apply, Pi.neg_apply, Pi.mul_apply]; field_simp)

theorem hasDerivAt_F1 (s : ℝ) : HasDerivAt F1 (Fd1 s) s := by
  have := ((PW0.hasDerivAt_K0 s).const_mul WsC).mul (hasDerivAt_rin s)
  unfold F1 Fd1; exact this.congr_deriv (by ring)
theorem hasDerivAt_F2 (s : ℝ) : HasDerivAt F2 (Fd2 s) s := by
  have := ((PW0.hasDerivAt_K0 s).const_mul WsO).mul (hasDerivAt_rout s)
  unfold F2 Fd2; exact this.congr_deriv (by ring)

theorem cont_tin : Continuous Cut.tin := by unfold Cut.tin; fun_prop
theorem cont_tout : Continuous Cut.tout := by unfold Cut.tout; fun_prop
theorem cont_F1 : Continuous F1 := continuous_iff_continuousAt.2 fun s => (hasDerivAt_F1 s).continuousAt
theorem cont_F2 : Continuous F2 := continuous_iff_continuousAt.2 fun s => (hasDerivAt_F2 s).continuousAt
theorem cont_Fd1 : Continuous Fd1 := by
  unfold Fd1 rin rin1
  have := PW0.continuous_K0; have := LemmaO.continuous_sstep2; have := LemmaO.continuous_sstep1
  have := PW1.cont_sstep; have := cont_tin; fun_prop
theorem cont_Fd2 : Continuous Fd2 := by
  unfold Fd2 rout rout1 ro ro1 ro2
  have := PW0.continuous_K0; have := LemmaO.continuous_sstep2; have := LemmaO.continuous_sstep1
  have := PW1.cont_sstep; have := cont_tout; fun_prop

/-! ### Endpoint values -/

theorem tout_lo : Cut.tout lo ≤ 0 := Cut.tout_le_zero (PW1.lg (by norm_num) (by norm_num))
theorem tin_hi : 1 ≤ Cut.tin hi := Cut.tin_ge_one (PW1.lg (by norm_num) (by norm_num))

theorem F1_lo : F1 lo = 0 := by unfold F1 rin; rw [Cut.tin_14, Cut.sstep1_zero]; ring
theorem F1_hi : F1 hi = 0 := by unfold F1 rin; rw [Cut.sstep1_ge_one tin_hi]; ring
theorem F2_lo : F2 lo = 0 := by unfold F2 rout ro1; rw [Cut.sstep1_le_zero tout_lo]; ring
theorem F2_hi : F2 hi = 0 := by unfold F2 rout ro1; rw [Cut.tout_700, Cut.sstep1_one]; ring

/-! ### The cutoff parts are the foot parts of the piece weights -/

theorem chi1_low {s : ℝ} (h : s ≤ Real.log 250) : PW1.chi1 s = 1 ∧ PW1.chi2 s = 0 := by
  obtain ⟨e, -⟩ := PW1.th_low h; unfold PW1.chi1 PW1.chi2; rw [e]; simp
theorem chi1_high {s : ℝ} (h : Real.log 350 ≤ s) : PW1.chi1 s = 0 ∧ PW1.chi2 s = 1 := by
  obtain ⟨e, -⟩ := PW1.th_high h; unfold PW1.chi1 PW1.chi2; rw [e]; simp

theorem w1_low {s : ℝ} (h : s ≤ Real.log 50) : w1 s = WsC := by
  unfold w1; rw [Cut.sstep_le_zero]; · ring
  unfold t5060; exact div_nonpos_of_nonpos_of_nonneg (by linarith) l65_pos.le
theorem w2_high {s : ℝ} (h : Real.log 350 ≤ s) : w2 s = WsO := by
  rw [w2_eq]; have : 1 ≤ PW1.tz s := PW1.tz_ge1 h
  rw [max_eq_right (by linarith), min_eq_left (by linarith)]; ring

theorem F1_eq (s : ℝ) : K0 s * Cut.rem1 s * PW1.chi1 s * w1 s = F1 s := by
  rcases le_or_gt s l28 with h28 | h28
  · have hb : Cut.tout s ≤ 0 := Cut.tout_le_zero (h28.trans (PW1.lg (by norm_num) (by norm_num)))
    obtain ⟨c1, -⟩ := chi1_low (h28.trans (PW1.lg (by norm_num) (by norm_num)))
    rw [c1, w1_low (h28.trans (PW1.lg (by norm_num) (by norm_num)))]
    unfold F1 rin Cut.rem1 Cut.eta Cut.eta1; rw [Cut.sstep_le_zero hb, Cut.sstep1_le_zero hb]; ring
  · have hr : rin s = 0 := by unfold rin; rw [Cut.sstep1_ge_one (Cut.tin_ge_one h28.le)]; ring
    unfold F1; rw [hr, mul_zero]
    rcases le_or_gt s l350 with h3 | h3
    · obtain ⟨-, e1, -⟩ := Cut.rem_core h28.le h3
      unfold Cut.rem1; rw [e1]; ring
    · rw [(chi1_high h3.le).1]; ring

theorem eta_high {s : ℝ} (h : l28 ≤ s) : Cut.eta s = ro s ∧ Cut.eta1 s = ro1 s := by
  have a := Cut.tin_ge_one h
  unfold Cut.eta Cut.eta1 ro ro1; rw [Cut.sstep_ge_one a, Cut.sstep1_ge_one a]; constructor <;> ring

theorem F2_eq (s : ℝ) : K0 s * Cut.rem1 s * PW1.chi2 s * w2 s = F2 s := by
  rcases le_or_gt s l350 with h3 | h3
  · have hb := Cut.tout_le_zero h3
    have hr : rout s = 0 := by unfold rout ro1; rw [Cut.sstep1_le_zero hb]; ring
    unfold F2; rw [hr, mul_zero]
    rcases le_or_gt s (Real.log 250) with h2 | h2
    · rw [(chi1_low h2).2]; ring
    · obtain ⟨-, e1, -⟩ := Cut.rem_core ((PW1.lg (by norm_num) (by norm_num) : l28 ≤ Real.log 250).trans h2.le) h3
      unfold Cut.rem1; rw [e1]; ring
  · have h28 : l28 ≤ s := (PW1.lg (by norm_num) (by norm_num) : l28 ≤ l350).trans h3.le
    obtain ⟨e0, e1⟩ := eta_high h28
    rw [(chi1_high h3.le).2, w2_high h3.le]
    unfold F2 rout Cut.rem1; rw [e0, e1]; ring

/-! ### Derivative bounds of the cutoff parts -/

theorem Fd1_zero {s : ℝ} (h : l28 ≤ s) : Fd1 s = 0 := by
  have a := Cut.tin_ge_one h
  unfold Fd1 rin rin1; rw [Cut.sstep1_ge_one a, Cut.sstep2_ge_one a]; ring

theorem Fd1_le (hN2 : NumD1L2.NumD1L2) {s : ℝ} (h1 : lo ≤ s) (h2 : s ≤ l28) :
    |Fd1 s| ≤ 2 * WsC * 1.5835312516429e1 * K0 s := by
  set t := Cut.tin s with ht
  have hL := PW1.log2_pos'
  have t0 : 0 ≤ t := div_nonneg (by linarith) hL.le
  have t1 : t ≤ 1 := by
    rw [ht]; unfold Cut.tin; rw [div_le_one hL]
    have : Real.log 28 - Real.log 14 = Real.log 2 := by rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    linarith
  have hC := hN2.rampAux.C_eta t ⟨t0, t1⟩
  have e0 : sstep t = sPoly t := by unfold sstep; rw [LemmaO.clamp01_of_mem t0 t1]
  have e1 : sstep1 t = sPoly1 t := by unfold sstep1; rw [LemmaO.clamp01_of_mem t0 t1]
  have e2 : sstep2 t = sPoly2 t := by unfold sstep2; rw [LemmaO.clamp01_of_mem t0 t1]
  have eF : Fd1 s = 2 * WsC * K0 s * (-5 * sPoly t * sPoly1 t / Real.log 2 + sPoly1 t ^ 2 / Real.log 2 ^ 2
      + sPoly t * sPoly2 t / Real.log 2 ^ 2) := by
    unfold Fd1 rin rin1; rw [← ht, e0, e1, e2]; field_simp; ring
  rw [eF, abs_mul, abs_of_nonneg (by have := WsC_pos; have := PW0.K0_nonneg s; positivity)]
  have := PW0.K0_nonneg s; have := WsC_pos
  calc 2 * WsC * K0 s * |_| ≤ 2 * WsC * K0 s * 1.5835312516429e1 := mul_le_mul_of_nonneg_left hC (by positivity)
    _ = _ := by ring

theorem Fd2_zero {s : ℝ} (h : s ≤ l350) : Fd2 s = 0 := by
  have b := Cut.tout_le_zero h
  unfold Fd2 rout rout1 ro1 ro2; rw [Cut.sstep1_le_zero b, Cut.sstep2_le_zero b]; ring

theorem one_sub_sPoly (t : ℝ) : 1 - sPoly t = (1 - t) ^ 3 * (1 + 3 * t + 6 * t ^ 2) := by unfold sPoly; ring

theorem Fd2_le (hN2 : NumD1L2.NumD1L2) {s : ℝ} (h1 : l350 ≤ s) (h2 : s ≤ hi) :
    |Fd2 s| ≤ WsO * √HSl * √(Th s) := by
  set t := Cut.tout s with ht
  have hL := PW1.log2_pos'
  have t0 : 0 ≤ t := div_nonneg (by linarith) hL.le
  have t1 : t ≤ 1 := by
    rw [ht]; unfold Cut.tout; rw [div_le_one hL]
    have : Real.log 700 - Real.log 350 = Real.log 2 := by rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    linarith
  set E := 2 * 900 * t ^ 4 * (1 - t) / ((1 + 3 * t + 6 * t ^ 2) * Real.log 2 ^ 2) - 2 * sPoly2 t / Real.log 2 ^ 2
    + 10 * sPoly1 t / Real.log 2 with hE
  have hS := hN2.outer.HS t ⟨t0, t1⟩
  rw [← hE, ht, PW0.yO_tout, ← PW0.K0_eq] at hS
  have e0 : sstep t = sPoly t := by unfold sstep; rw [LemmaO.clamp01_of_mem t0 t1]
  have e1 : sstep1 t = sPoly1 t := by unfold sstep1; rw [LemmaO.clamp01_of_mem t0 t1]
  have e2 : sstep2 t = sPoly2 t := by unfold sstep2; rw [LemmaO.clamp01_of_mem t0 t1]
  have hp : 0 < 1 + 3 * t + 6 * t ^ 2 := by nlinarith
  have eF : Fd2 s = WsO * K0 s * ro s * E := by
    have er : ro s = 1 - sPoly t := by unfold ro; rw [← ht, e0]
    unfold Fd2 rout rout1; rw [er]; unfold ro1 ro2; rw [← ht, e1, e2, hE]
    have := one_sub_sPoly t
    field_simp
    rw [this]; unfold sPoly1; ring
  have hK := PW0.K0_nonneg s
  have hT : √(Th s) = √(K0 s) * |ro s| := by
    rw [PW1.sqrt_Th, (eta_high ((PW1.lg (by norm_num) (by norm_num) : l28 ≤ l350).trans h1)).1]
  rw [eF, hT, abs_mul, abs_mul, abs_mul, abs_of_nonneg WsO_pos.le, abs_of_nonneg hK]
  have hKE : K0 s * |E| = √(K0 s * E ^ 2) * √(K0 s) := by
    rw [Real.sqrt_mul hK, Real.sqrt_sq_eq_abs, mul_comm (√(K0 s)), mul_assoc, Real.mul_self_sqrt hK]; ring
  have hs : √(K0 s * E ^ 2) ≤ √HSl := Real.sqrt_le_sqrt (by unfold HSl; exact hS)
  have hW := WsO_pos
  calc WsO * K0 s * |ro s| * |E| = WsO * (K0 s * |E|) * |ro s| := by ring
    _ = WsO * √(K0 s * E ^ 2) * (√(K0 s) * |ro s|) := by rw [hKE]; ring
    _ ≤ WsO * √HSl * (√(K0 s) * |ro s|) := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hW.le); positivity

/-! ### The `hA` bounds of `s33_gen` -/

theorem abs3 (T c n d w v : ℝ) (hT : 0 ≤ T) (hw : 0 ≤ w) (hn : |n| ≤ 1) :
    |T * (-5 * c ^ 2 * w + 2 * c * n * d * w + c ^ 2 * v)| ≤ T * |c| * ((5 * |c| + 2 * |d|) * w + |c| * |v|) := by
  rw [abs_mul, abs_of_nonneg hT]
  have t1 := abs_add_le (-5 * c ^ 2 * w + 2 * c * n * d * w) (c ^ 2 * v)
  have t2 := abs_add_le (-5 * c ^ 2 * w) (2 * c * n * d * w)
  have a1 : |-5 * c ^ 2 * w| = 5 * c ^ 2 * w := by
    rw [abs_mul, abs_mul, abs_of_nonneg hw, abs_of_nonneg (sq_nonneg c)]; norm_num
  have a2 : |2 * c * n * d * w| ≤ 2 * |c| * |d| * w := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hw, abs_two]
    have : |c| * |n| * |d| ≤ |c| * |d| := by
      have := mul_le_mul_of_nonneg_left hn (abs_nonneg c)
      have := mul_le_mul_of_nonneg_right this (abs_nonneg d); linarith
    nlinarith [abs_nonneg c, abs_nonneg d]
  have a3 : |c ^ 2 * v| = c ^ 2 * |v| := by rw [abs_mul, abs_of_nonneg (sq_nonneg c)]
  have hr : T * |c| * ((5 * |c| + 2 * |d|) * w + |c| * |v|) = T * (5 * c ^ 2 * w + 2 * |c| * |d| * w + c ^ 2 * |v|) := by
    rw [← sq_abs c]; ring
  rw [hr]; apply mul_le_mul_of_nonneg_left _ hT; linarith

theorem sqrt_phi1 (s : ℝ) : √(PW1.phi1 s) = √(Th s) * cc s := by
  unfold PW1.phi1 PW1.chi1 cc; rw [Real.sqrt_mul (PW0.Th_nonneg s), Real.sqrt_sq_eq_abs]
theorem sqrt_phi2 (s : ℝ) : √(PW1.phi2 s) = √(Th s) * ss s := by
  unfold PW1.phi2 PW1.chi2 ss; rw [Real.sqrt_mul (PW0.Th_nonneg s), Real.sqrt_sq_eq_abs]

theorem hA1 (s : ℝ) :
    |PW1.phi1d s * w1 s + PW1.phi1 s * wd1 s - F1 s| ≤ √(PW1.phi1 s) * (√(Th s) * gs1 s) := by
  have e : PW1.phi1d s * w1 s + PW1.phi1 s * wd1 s - F1 s
      = Th s * (-5 * Real.cos (PW1.th s) ^ 2 * w1 s + 2 * Real.cos (PW1.th s) * (-Real.sin (PW1.th s)) * PW1.thd s * w1 s
        + Real.cos (PW1.th s) ^ 2 * wd1 s) := by
    rw [← F1_eq]; unfold PW1.phi1d PW1.phi1 PW1.chi1; rw [PW0.Th1_eq]; ring
  rw [e, sqrt_phi1]
  have hT := PW0.Th_nonneg s
  have := abs3 (Th s) (Real.cos (PW1.th s)) (-Real.sin (PW1.th s)) (PW1.thd s) (w1 s) (wd1 s) hT (w1_nonneg s)
    (by rw [abs_neg]; exact Real.abs_sin_le_one _)
  refine this.trans (le_of_eq ?_)
  unfold gs1 cc qq
  rw [show √(Th s) * |Real.cos (PW1.th s)| * (√(Th s) * ((5 * |Real.cos (PW1.th s)| + 2 * |PW1.thd s|) * w1 s
      + |Real.cos (PW1.th s)| * |wd1 s|)) = (√(Th s) * √(Th s)) * |Real.cos (PW1.th s)| * ((5 * |Real.cos (PW1.th s)|
      + 2 * |PW1.thd s|) * w1 s + |Real.cos (PW1.th s)| * |wd1 s|) by ring, Real.mul_self_sqrt hT]

theorem hA2 (s : ℝ) :
    |PW1.phi2d s * w2 s + PW1.phi2 s * wd2 s - F2 s| ≤ √(PW1.phi2 s) * (√(Th s) * gs2 s) := by
  have e : PW1.phi2d s * w2 s + PW1.phi2 s * wd2 s - F2 s
      = Th s * (-5 * Real.sin (PW1.th s) ^ 2 * w2 s + 2 * Real.sin (PW1.th s) * Real.cos (PW1.th s) * PW1.thd s * w2 s
        + Real.sin (PW1.th s) ^ 2 * wd2 s) := by
    rw [← F2_eq]; unfold PW1.phi2d PW1.phi2 PW1.chi2; rw [PW0.Th1_eq]; ring
  rw [e, sqrt_phi2]
  have hT := PW0.Th_nonneg s
  have := abs3 (Th s) (Real.sin (PW1.th s)) (Real.cos (PW1.th s)) (PW1.thd s) (w2 s) (wd2 s) hT (w2_nonneg s)
    (Real.abs_cos_le_one _)
  refine this.trans (le_of_eq ?_)
  unfold gs2 ss qq
  rw [show √(Th s) * |Real.sin (PW1.th s)| * (√(Th s) * ((5 * |Real.sin (PW1.th s)| + 2 * |PW1.thd s|) * w2 s
      + |Real.sin (PW1.th s)| * |wd2 s|)) = (√(Th s) * √(Th s)) * |Real.sin (PW1.th s)| * ((5 * |Real.sin (PW1.th s)|
      + 2 * |PW1.thd s|) * w2 s + |Real.sin (PW1.th s)| * |wd2 s|) by ring, Real.mul_self_sqrt hT]

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.C2.hA1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hA1
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.C2.hA2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hA2
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.C2.Fd1_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Fd1_le
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.C2.Fd2_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Fd2_le

end CWFlow.Hairclip.Step3.SA.D1.PW2.C2
