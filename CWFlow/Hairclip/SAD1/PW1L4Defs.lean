import CWFlow.Hairclip.SAD1.PW1L4Gen

/-!
# D1_L1 unit C: the partition, the allocation densities `L4Yf`, `L4Uf` and their region bounds

Records `writeup/lean_wp/D1_L1/` (`LOG_C.md`). New file.

* Partition on `[250, 350]`: `θ(s) = π/2·S(t)`, `t = (s − ln 250)/ln(7/5)` (clamped smoothstep, so `θ = 0` for
  `s ≤ ln 250`, `θ = π/2` for `s ≥ ln 350`), `χ₁ = cos²θ` (piece `P₁`, core constants), `χ₂ = sin²θ` (piece `P₂`, outer
  constants), `θ′ = π/2·S′(t)/ln(7/5)`; `2|θ′| = q` of `weights_t2.py`.
* Reference constants: `P₁`: `d₁ = (a_c/10)/(13/25)²` (Young), `μ₁ = 5·(13/25)/W_C` (AM–GM), ramp foot
  `c_f = 2·(13/25)·(15/8)/ln 2` with `D = 1/2`; `P₂`: `d₂ = (a_o/10)/(583/500)²`, `μ₂ = 5·(583/500)/W_O`, outer foot
  `Z₁ = 583/500`, `μ_o = 15097908824347929·10⁻¹⁵` (corrected by the main agent, LOG.md), `HF = 3.3420330496712·10⁻¹¹`.
* `L4Yf s = χ₁W(s)²K₁ + g₁²M(s)²/(2μ₁) + χ₂W(s)²K₂ + g₂²M(s)²/(2μ₂)`, `g₁ = 5|cosθ| + 2|θ′|`, `g₂ = 5|sinθ| + 2|θ′|`,
  `K₁ = 9/(4d₁) + μ₁/2 + c_f/(2W_C)`, `K₂ = 9/(4d₂) + μ₂/2 + Z₁μ_o/2`; `L4Uf s = d₁M(s)²χ₁ + d₂M(s)²χ₂`.
  (The outer-foot base half `Z₁μ_o W²/2` is applied on all of `P₂`, including `[250, 350]`; see `LOG_C.md`.)
* Region lemmas `L4_core` (`s < ln 60`), `L4_seg` (`[ln 60, ln 250]`), `L4_mix_Y`, `L4_mix_U` (`(ln 250, ln 350)`),
  `L4_out` (`s ≥ ln 350`); `L4Yf_nonneg`, `L4Uf_nonneg`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW1

open LemmaO (sstep sstep1 sPoly sPoly1)
open PW0 (FaC FbC FaS FbS FaO FbO aO aS)

/-- `ln(7/5)`. -/
def l75 : ℝ := Real.log (7 / 5)
def tz (s : ℝ) : ℝ := (s - Real.log 250) / l75
def th (s : ℝ) : ℝ := π / 2 * sstep (tz s)
def thd (s : ℝ) : ℝ := π / 2 * (sstep1 (tz s) / l75)
def chi1 (s : ℝ) : ℝ := Real.cos (th s) ^ 2
def chi2 (s : ℝ) : ℝ := Real.sin (th s) ^ 2
def g1 (s : ℝ) : ℝ := 5 * |Real.cos (th s)| + 2 * |thd s|
def g2 (s : ℝ) : ℝ := 5 * |Real.sin (th s)| + 2 * |thd s|
/-- The `|z₁|` bound by region (box_ramp/box_core `52/100`, box_seg `61/100`, box_out `1166/1000`). -/
def M1f (s : ℝ) : ℝ := if s < Real.log 60 then 13 / 25 else if s < Real.log 350 then 61 / 100 else 583 / 500

def etap : ℝ := 15 / 8 / Real.log 2
def cf : ℝ := 2 * (13 / 25) * etap
def d1 : ℝ := ac / 10 / (13 / 25) ^ 2
def mu1 : ℝ := 5 * (13 / 25) / WC1
def d2 : ℝ := aO / 10 / (583 / 500) ^ 2
def mu2 : ℝ := 5 * (583 / 500) / WO1
def Z1o : ℝ := 583 / 500
def muo : ℝ := 15097908824347929 / 10 ^ 15
def HFl : ℝ := 3.3420330496712e-11
def K1 : ℝ := 9 / (4 * d1) + mu1 / 2 + cf / (2 * WC1)
def K2 : ℝ := 9 / (4 * d2) + mu2 / 2 + Z1o * muo / 2

/-- The `z₂²` density of the allocation. -/
def L4Yf (s : ℝ) : ℝ :=
  chi1 s * W1f s ^ 2 * K1 + g1 s ^ 2 * M1f s ^ 2 / (2 * mu1) + chi2 s * W1f s ^ 2 * K2 + g2 s ^ 2 * M1f s ^ 2 / (2 * mu2)
/-- The `z₃²` density (dissipation used). -/
def L4Uf (s : ℝ) : ℝ := d1 * M1f s ^ 2 * chi1 s + d2 * M1f s ^ 2 * chi2 s
/-- The outer foot datum coefficient `Z₁ HF/(2μ_o)` (of `N̄₂²`). -/
def ofoot1 : ℝ := Z1o / 2 * HFl / muo

def L4YC : ℝ := WC1 ^ 2 * K1 + 25 * (13 / 25) ^ 2 / (2 * mu1)
def L4YS : ℝ := WS1 ^ 2 * K1 + 25 * (61 / 100) ^ 2 / (2 * mu1)
def L4YO : ℝ := WO1 ^ 2 * K2 + 25 * (583 / 500) ^ 2 / (2 * mu2)

/-! ### Basic facts -/

theorem l75_pos : 0 < l75 := Real.log_pos (by norm_num)
theorem log2_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)
theorem WC1_pos : 0 < WC1 := by unfold WC1 FaC FbC; norm_num
theorem WS1_pos : 0 < WS1 := by unfold WS1 FaS FbS; norm_num
theorem WO1_pos : 0 < WO1 := by unfold WO1 FaO FbO; norm_num
theorem d1_pos : 0 < d1 := by unfold d1 ac; norm_num
theorem d2_pos : 0 < d2 := by unfold d2 aO; norm_num
theorem mu1_pos : 0 < mu1 := by unfold mu1; have := WC1_pos; positivity
theorem mu2_pos : 0 < mu2 := by unfold mu2; have := WO1_pos; positivity
theorem etap_pos : 0 < etap := by unfold etap; have := log2_pos'; positivity
theorem cf_pos : 0 < cf := by unfold cf; have := etap_pos; positivity
theorem K1_pos : 0 < K1 := by
  unfold K1; have := d1_pos; have := mu1_pos; have := cf_pos; have := WC1_pos; positivity
theorem K2_pos : 0 < K2 := by unfold K2 Z1o muo; have := d2_pos; have := mu2_pos; positivity
theorem muo_pos : 0 < muo := by unfold muo; norm_num

theorem log350_sub : Real.log 350 - Real.log 250 = l75 := by
  unfold l75; rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num

theorem tz_le0 {s : ℝ} (h : s ≤ Real.log 250) : tz s ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (by linarith) l75_pos.le
theorem tz_ge1 {s : ℝ} (h : Real.log 350 ≤ s) : 1 ≤ tz s := by
  unfold tz; rw [le_div_iff₀ l75_pos]; linarith [log350_sub]

theorem th_low {s : ℝ} (h : s ≤ Real.log 250) : th s = 0 ∧ thd s = 0 := by
  unfold th thd; rw [Cut.sstep_le_zero (tz_le0 h), Cut.sstep1_le_zero (tz_le0 h)]; simp
theorem th_high {s : ℝ} (h : Real.log 350 ≤ s) : th s = π / 2 ∧ thd s = 0 := by
  unfold th thd; rw [Cut.sstep_ge_one (tz_ge1 h), Cut.sstep1_ge_one (tz_ge1 h)]; simp

theorem chi_sum (s : ℝ) : chi1 s + chi2 s = 1 := by unfold chi1 chi2; rw [add_comm]; exact Real.sin_sq_add_cos_sq _

theorem M1f_nonneg (s : ℝ) : 0 ≤ M1f s := by unfold M1f; split_ifs <;> norm_num
theorem W1f_nonneg (s : ℝ) : 0 ≤ W1f s := by
  unfold W1f; have := WC1_pos; have := WS1_pos; have := WO1_pos; split_ifs <;> linarith

theorem L4Yf_nonneg (s : ℝ) : 0 ≤ L4Yf s := by
  unfold L4Yf chi1 chi2
  have := K1_pos; have := K2_pos; have := mu1_pos; have := mu2_pos; positivity
theorem L4Uf_nonneg (s : ℝ) : 0 ≤ L4Uf s := by
  unfold L4Uf chi1 chi2; have := d1_pos; have := d2_pos; positivity

theorem lg {a b : ℝ} (ha : 0 < a) (h : a ≤ b) : Real.log a ≤ Real.log b := Real.log_le_log ha h

/-! ### Region lemmas -/

theorem L4_core {s : ℝ} (hs : s < Real.log 60) : L4Yf s ≤ L4YC ∧ L4Uf s ≤ ac / 10 := by
  have h250 : s ≤ Real.log 250 := hs.le.trans (lg (by norm_num) (by norm_num))
  obtain ⟨e1, e2⟩ := th_low h250
  have hW : W1f s = WC1 := by unfold W1f; rw [if_pos hs]
  have hM : M1f s = 13 / 25 := by unfold M1f; rw [if_pos hs]
  have hd : d1 * (13 / 25) ^ 2 = ac / 10 := by unfold d1; field_simp
  constructor
  · unfold L4Yf L4YC chi1 chi2 g1 g2; rw [hW, hM, e1, e2]; simp; ring_nf; rfl
  · unfold L4Uf chi1 chi2; rw [hM, e1]; simp [hd]

theorem L4_seg {s : ℝ} (h1 : Real.log 60 ≤ s) (h2 : s ≤ Real.log 250) :
    L4Yf s ≤ L4YS ∧ L4Uf s ≤ ac / 10 * (61 / 52) ^ 2 := by
  obtain ⟨e1, e2⟩ := th_low h2
  have h350 : s < Real.log 350 := h2.trans_lt (Real.log_lt_log (by norm_num) (by norm_num))
  have hW : W1f s = WS1 := by unfold W1f; rw [if_neg (not_lt.2 h1), if_pos h350]
  have hM : M1f s = 61 / 100 := by unfold M1f; rw [if_neg (not_lt.2 h1), if_pos h350]
  have hd : d1 * (61 / 100) ^ 2 = ac / 10 * (61 / 52) ^ 2 := by unfold d1; field_simp; ring
  constructor
  · unfold L4Yf L4YS chi1 chi2 g1 g2; rw [hW, hM, e1, e2]; simp; ring_nf; rfl
  · unfold L4Uf chi1 chi2; rw [hM, e1]; simp [hd]

theorem L4_out {s : ℝ} (hs : Real.log 350 ≤ s) : L4Yf s ≤ L4YO ∧ L4Uf s ≤ aO / 10 := by
  obtain ⟨e1, e2⟩ := th_high hs
  have h60 : ¬ s < Real.log 60 := not_lt.2 ((lg (by norm_num) (by norm_num)).trans hs)
  have hW : W1f s = WO1 := by unfold W1f; rw [if_neg h60, if_neg (not_lt.2 hs)]
  have hM : M1f s = 583 / 500 := by unfold M1f; rw [if_neg h60, if_neg (not_lt.2 hs)]
  have hd : d2 * (583 / 500) ^ 2 = aO / 10 := by unfold d2; field_simp
  constructor
  · unfold L4Yf L4YO chi1 chi2 g1 g2; rw [hW, hM, e1, e2]; simp; ring_nf; rfl
  · unfold L4Uf chi1 chi2; rw [hM, e1]; simp [hd]

theorem L4_mix_U {s : ℝ} (h1 : Real.log 250 < s) (h2 : s < Real.log 350) :
    L4Uf s ≤ ac / 10 * (61 / 52) ^ 2 + aO / 10 * (610 / 1166) ^ 2 := by
  have h60 : ¬ s < Real.log 60 := not_lt.2 ((lg (by norm_num) (by norm_num)).trans h1.le)
  have hM : M1f s = 61 / 100 := by unfold M1f; rw [if_neg h60, if_pos h2]
  have hd1 : d1 * (61 / 100) ^ 2 = ac / 10 * (61 / 52) ^ 2 := by unfold d1; field_simp; ring
  have hd2 : d2 * (61 / 100) ^ 2 = aO / 10 * (610 / 1166) ^ 2 := by unfold d2; field_simp; ring
  unfold L4Uf; rw [hM, hd1, hd2]
  have c1 : chi1 s ≤ 1 := by unfold chi1; exact Real.cos_sq_le_one _
  have c2 : chi2 s ≤ 1 := by unfold chi2; exact Real.sin_sq_le_one _
  have p1 : 0 ≤ ac / 10 * (61 / 52) ^ 2 := by unfold ac; norm_num
  have p2 : 0 ≤ aO / 10 * (610 / 1166) ^ 2 := by unfold aO; norm_num
  nlinarith

/-- The `1/ln 2` (foot) part of side `a` against the field's `A_f/ln 2` (exact, no `ln 2` bound needed). -/
theorem foot_a : WS1 ^ 2 * (cf / (2 * WC1)) ≤ 2.3534577907201e0 / Real.log 2 := by
  have hL := log2_pos'
  have e : WS1 ^ 2 * (cf / (2 * WC1)) = (13 / 25 * (15 / 8) * WS1 ^ 2 / WC1) / Real.log 2 := by
    unfold cf etap; have := WC1_pos; field_simp
  rw [e]
  exact div_le_div_of_nonneg_right (by unfold WS1 WC1 FaS FbS FaC FbC; norm_num) hL.le

/-- **The `[250, 350]` coefficient bound** against the `NumZone` field (side `b` with segment data). The hypotheses
on `c2` (the segment base `YC₂`) are the two plateau coefficients `A_a`, `A_b` of the field. -/
theorem L4_mix_Y (hN : NumD1.NumD1) {c2 s : ℝ} (h1 : Real.log 250 < s) (h2 : s < Real.log 350)
    (ha : c2 + (WS1 ^ 2 * (9 / (4 * d1) + mu1 / 2) + 25 * (61 / 100) ^ 2 / (2 * mu1)) ≤ 1.0450335166041e2)
    (hb : c2 + (WS1 ^ 2 * K2 + 25 * (61 / 100) ^ 2 / (2 * mu2)) ≤ 7.6454044284114e2) :
    c2 + L4Yf s ≤ 8.5852715389352e2 := by
  have h60 : ¬ s < Real.log 60 := not_lt.2 ((lg (by norm_num) (by norm_num)).trans h1.le)
  have hW : W1f s = WS1 := by unfold W1f; rw [if_neg h60, if_pos h2]
  have hM : M1f s = 61 / 100 := by unfold M1f; rw [if_neg h60, if_pos h2]
  set t := tz s with ht
  have t0 : 0 ≤ t := div_nonneg (by linarith) l75_pos.le
  have t1 : t ≤ 1 := by
    rw [ht]; unfold tz; rw [div_le_one l75_pos]; linarith [log350_sub]
  have hS : sstep t = sPoly t := by unfold sstep; rw [LemmaO.clamp01_of_mem t0 t1]
  have hS1 : sstep1 t = sPoly1 t := by unfold sstep1; rw [LemmaO.clamp01_of_mem t0 t1]
  have hF := hN.zone.Ycoef_250_350_lvl1 t ⟨t0, t1⟩
  refine le_trans ?_ hF
  set c := Real.cos (th s) with hcdef
  set sn := Real.sin (th s) with hsdef
  set Q := NumD1.qZ t with hQdef
  have hcA : NumD1.chiA t = c ^ 2 := by unfold NumD1.chiA; rw [← hS]; rfl
  have hcB : NumD1.chiB t = sn ^ 2 := by unfold NumD1.chiB; rw [← hS]; rfl
  have hQ : 2 * |thd s| = Q := by
    simp only [Q, NumD1.qZ, thd, ← ht, hS1]
    rw [abs_mul, abs_div, abs_div, abs_of_pos Real.pi_pos, abs_two, abs_of_pos l75_pos]
    unfold l75; ring
  have hQ0 : 0 ≤ Q := by rw [← hQ]; positivity
  have sc : c ^ 2 + sn ^ 2 = 1 := by rw [add_comm]; exact Real.sin_sq_add_cos_sq _
  unfold NumD1.Yz; rw [hcA, hcB, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, ← hQdef]
  unfold L4Yf chi1 chi2 g1 g2; rw [hW, hM, ← hcdef, ← hsdef, hQ]
  have hc2 : |c| ^ 2 = c ^ 2 := sq_abs c
  have hs2 : |sn| ^ 2 = sn ^ 2 := sq_abs sn
  have fa := foot_a
  have hmu1 := mu1_pos; have hmu2 := mu2_pos
  -- the B, C coefficients
  have hBa : 10 * (61 / 100) ^ 2 / (2 * mu1) ≤ 9.8724707387757e-1 := by
    unfold mu1 WC1 FaC FbC; norm_num
  have hCa : (61 / 100) ^ 2 / (2 * mu1) ≤ 9.8724707378767e-2 := by unfold mu1 WC1 FaC FbC; norm_num
  have hBb : 10 * (61 / 100) ^ 2 / (2 * mu2) ≤ 3.9376093442052e0 := by unfold mu2 WO1 FaO FbO; norm_num
  have hCb : (61 / 100) ^ 2 / (2 * mu2) ≤ 3.9376093439017e-1 := by unfold mu2 WO1 FaO FbO; norm_num
  have qa : 0 ≤ |c| * Q := mul_nonneg (abs_nonneg _) hQ0
  have qb : 0 ≤ |sn| * Q := mul_nonneg (abs_nonneg _) hQ0
  have qq : 0 ≤ Q ^ 2 := sq_nonneg _
  have c0 : 0 ≤ c ^ 2 := sq_nonneg _
  have s0 : 0 ≤ sn ^ 2 := sq_nonneg _
  have eK1 : K1 = 9 / (4 * d1) + mu1 / 2 + cf / (2 * WC1) := rfl
  have expA : (5 * |c| + Q) ^ 2 * (61 / 100) ^ 2 / (2 * mu1)
      = 25 * (61 / 100) ^ 2 / (2 * mu1) * c ^ 2 + 10 * (61 / 100) ^ 2 / (2 * mu1) * (|c| * Q)
        + (61 / 100) ^ 2 / (2 * mu1) * Q ^ 2 := by rw [← hc2]; ring
  have expB : (5 * |sn| + Q) ^ 2 * (61 / 100) ^ 2 / (2 * mu2)
      = 25 * (61 / 100) ^ 2 / (2 * mu2) * sn ^ 2 + 10 * (61 / 100) ^ 2 / (2 * mu2) * (|sn| * Q)
        + (61 / 100) ^ 2 / (2 * mu2) * Q ^ 2 := by rw [← hs2]; ring
  rw [expA, expB]
  have k1 : (c2 + WS1 ^ 2 * K1 + 25 * (61 / 100) ^ 2 / (2 * mu1)) * c ^ 2
      ≤ (1.0450335166041e2 + 2.3534577907201e0 / Real.log 2) * c ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ c0; rw [eK1]; linarith
  have k2 : (c2 + WS1 ^ 2 * K2 + 25 * (61 / 100) ^ 2 / (2 * mu2)) * sn ^ 2
      ≤ (7.6454044284114e2 + 0 / Real.log 2) * sn ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ s0; rw [zero_div, add_zero]; linarith
  have k3 := mul_le_mul_of_nonneg_right hBa qa
  have k4 := mul_le_mul_of_nonneg_right hCa qq
  have k5 := mul_le_mul_of_nonneg_right hBb qb
  have k6 := mul_le_mul_of_nonneg_right hCb qq
  have ec2 : c2 = c2 * c ^ 2 + c2 * sn ^ 2 := by rw [← mul_add, sc, mul_one]
  have ea : 9.8724707387757e-1 * |c| * Q = 9.8724707387757e-1 * (|c| * Q) := by ring
  have eb : 3.9376093442052e0 * |sn| * Q = 3.9376093442052e0 * (|sn| * Q) := by ring
  rw [ea, eb]
  linarith [k1, k2, k3, k4, k5, k6, ec2]

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.L4_mix_Y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms L4_mix_Y
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.L4_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms L4_core
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.L4_seg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms L4_seg
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.L4_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms L4_out
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.L4_mix_U' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms L4_mix_U

end CWFlow.Hairclip.Step3.SA.D1.PW1
