import CWFlow.Hairclip.SAD1.PW2Spec
import CWFlow.Hairclip.SAD1.PW1L4

/-!
# D1_L2 fork C1: the level-2 `L⁴` allocation densities `LY2`, `LY3`, `LU`, the foot constants `fw`, `of`, region lemmas

Records `writeup/lean_wp/D1_L2/` (`LOG_C1.md`, pre-check `tools/c1_pre.py`, `out/c1_consts.json`). New file.
Chain: `weights_t2.py` `alloc` (L4 groups), `piece_constants`, O foot `:193–196`; export `l2tree.py` halves (H1), (H2).

Two `L⁴` groups `r = 2` (`Θ W2f |z₂|³`), `r = 3` (`Θ W3f z₂²|z₃|`), one identity per piece (`P₁`: `φ₁ = Θ cos²θ`, core
constants; `P₂`: `φ₂ = Θ sin²θ`, O constants; partition, `g₁, g₂`, `M1f`, ramp foot `k21`, outer foot `k22` of `PW1L4`).
Per piece `p` and group `r` the AM–GM points `ma = M_ref/W_ref` (`z₃` product), `mb = κM_ref/W_ref` (`z₂` product), and for
the foot `e_{r1} = 2c_fD_r/W_{r,C}` (`D₂ = 1/2`, `D₃ = 1/20`, `weights_t2.DEL`), `e_{r2} = Z₁μ_{L4,r}` (`PW2.muL4_r`):
`K_{rp} = 3ma/2 + mb/2 + e/2`. The densities:

* `LY2 = χ₁W2f²K₂₁ + g₁²M1f²Bq₁ + χ₂W2f²K₂₂ + g₂²M1f²Bq₂`, `Bq_p = 1/(2mb_{2p}) + 1/(2mb_{3p})`;
* `LY3 = χ₁W3f²K₃₁ + χ₁M1f²Aq₁ + χ₂W3f²K₃₂ + χ₂M1f²Aq₂`, `Aq_p = 3/(2ma_{2p}) + 3/(2ma_{3p})`;
* `LU = 0` (at level 2 no `L⁴` product contains `z₄`);
* `fw = c_f(W2C/(4D₂) + W3C/(4D₃))` (ramp foot datum), `of = Z₁HF/(2μ_{L4,2}) + Z₁HF/(2μ_{L4,3})` (outer foot datum).

On side b of `[250, 350]` the `P₂` terms use the segment data (`W2f = W2S`, `W3f = W3S`, `M1f = 61/100`) with the O constants;
`K₂₂`, `K₃₂` contain the outer-foot base halves `Z₁μ_{L4,r}/2` = (H1), (H2) of `PW2Spec` (`L4_half_eq`).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW2.C1

open PW1 (chi1 chi2 g1 g2 M1f cf Z1o HFl th thd tz)

local notation "l350" => Real.log 350

/-! ### Reference constants -/

def ma21 : ℝ := 13 / 25 / W2C
def mb21 : ℝ := 5 * (13 / 25) / W2C
def e21 : ℝ := 2 * cf * (1 / 2) / W2C
def ma31 : ℝ := 13 / 25 / W3C
def mb31 : ℝ := 5 * (13 / 25) / W3C
def e31 : ℝ := 2 * cf * (1 / 20) / W3C
def ma22 : ℝ := Z1o / W2O
def mb22 : ℝ := 5 * Z1o / W2O
def e22 : ℝ := Z1o * muL4_2
def ma32 : ℝ := Z1o / W3O
def mb32 : ℝ := 5 * Z1o / W3O
def e32 : ℝ := Z1o * muL4_3
def K21 : ℝ := 3 * ma21 / 2 + mb21 / 2 + e21 / 2
def K31 : ℝ := 3 * ma31 / 2 + mb31 / 2 + e31 / 2
def K22 : ℝ := 3 * ma22 / 2 + mb22 / 2 + e22 / 2
def K32 : ℝ := 3 * ma32 / 2 + mb32 / 2 + e32 / 2
def Bq1 : ℝ := 1 / (2 * mb21) + 1 / (2 * mb31)
def Bq2 : ℝ := 1 / (2 * mb22) + 1 / (2 * mb32)
def Aq1 : ℝ := 3 / (2 * ma21) + 3 / (2 * ma31)
def Aq2 : ℝ := 3 / (2 * ma22) + 3 / (2 * ma32)

/-! ### The densities and data constants -/

/-- The `Θz₂²` density of the level-2 `L⁴` allocation. -/
def LY2 (s : ℝ) : ℝ :=
  chi1 s * W2f s ^ 2 * K21 + g1 s ^ 2 * M1f s ^ 2 * Bq1 + chi2 s * W2f s ^ 2 * K22 + g2 s ^ 2 * M1f s ^ 2 * Bq2
/-- The `Θz₃²` density of the level-2 `L⁴` allocation. -/
def LY3 (s : ℝ) : ℝ :=
  chi1 s * W3f s ^ 2 * K31 + chi1 s * M1f s ^ 2 * Aq1 + chi2 s * W3f s ^ 2 * K32 + chi2 s * M1f s ^ 2 * Aq2
/-- The `Θz₄²` density: none at level 2. -/
def LU (_s : ℝ) : ℝ := 0
/-- The ramp foot datum coefficient (of `∫_ramp εω z₂²`). -/
def fw : ℝ := cf * (W2C / (4 * (1 / 2)) + W3C / (4 * (1 / 20)))
/-- The outer foot datum coefficient (of `N̄₂²`). -/
def of : ℝ := Z1o * HFl / (2 * muL4_2) + Z1o * HFl / (2 * muL4_3)

/-- Region constants (`χ = 1`, `q = 0`): core `[14, 60)`, segment `[60, 250]`, O `[350, 700]`. -/
def LY2C : ℝ := W2C ^ 2 * K21 + 25 * (13 / 25) ^ 2 * Bq1
def LY3C : ℝ := W3C ^ 2 * K31 + (13 / 25) ^ 2 * Aq1
def LY2S : ℝ := W2S ^ 2 * K21 + 25 * (61 / 100) ^ 2 * Bq1
def LY3S : ℝ := W3S ^ 2 * K31 + (61 / 100) ^ 2 * Aq1
def LY2O : ℝ := W2O ^ 2 * K22 + 25 * (583 / 500) ^ 2 * Bq2
def LY3O : ℝ := W3O ^ 2 * K32 + (583 / 500) ^ 2 * Aq2
/-- `[250, 350]`: the `z₃²` side constants (`LY3 = cos²θ·LY3a + sin²θ·LY3b`, no `q` term). -/
def LY3a : ℝ := W3S ^ 2 * K31 + (61 / 100) ^ 2 * Aq1
def LY3b : ℝ := W3S ^ 2 * K32 + (61 / 100) ^ 2 * Aq2
/-- `sup 2|θ′| ≤ π(15/8)/ln(7/5)`. -/
def Qmax : ℝ := π * (15 / 8) / PW1.l75

/-! ### Positivity -/

theorem W2C_pos : 0 < W2C := by unfold W2C PW0.FaC PW0.FbC; norm_num
theorem W3C_pos : 0 < W3C := by unfold W3C PW0.FaC PW0.FbC; norm_num
theorem W2S_pos : 0 < W2S := by unfold W2S PW0.FaS PW0.FbS; norm_num
theorem W3S_pos : 0 < W3S := by unfold W3S PW0.FaS PW0.FbS; norm_num
theorem W2O_pos : 0 < W2O := by unfold W2O PW0.FaO PW0.FbO; norm_num
theorem W3O_pos : 0 < W3O := by unfold W3O PW0.FaO PW0.FbO; norm_num
theorem muL4_2_pos : 0 < muL4_2 := by unfold muL4_2; norm_num
theorem muL4_3_pos : 0 < muL4_3 := by unfold muL4_3; norm_num
theorem Z1o_pos : 0 < Z1o := by unfold Z1o; norm_num

theorem ma21_pos : 0 < ma21 := by unfold ma21; have := W2C_pos; positivity
theorem mb21_pos : 0 < mb21 := by unfold mb21; have := W2C_pos; positivity
theorem e21_pos : 0 < e21 := by unfold e21; have := W2C_pos; have := PW1.cf_pos; positivity
theorem ma31_pos : 0 < ma31 := by unfold ma31; have := W3C_pos; positivity
theorem mb31_pos : 0 < mb31 := by unfold mb31; have := W3C_pos; positivity
theorem e31_pos : 0 < e31 := by unfold e31; have := W3C_pos; have := PW1.cf_pos; positivity
theorem ma22_pos : 0 < ma22 := by unfold ma22; have := W2O_pos; have := Z1o_pos; positivity
theorem mb22_pos : 0 < mb22 := by unfold mb22; have := W2O_pos; have := Z1o_pos; positivity
theorem e22_pos : 0 < e22 := by unfold e22; have := muL4_2_pos; have := Z1o_pos; positivity
theorem ma32_pos : 0 < ma32 := by unfold ma32; have := W3O_pos; have := Z1o_pos; positivity
theorem mb32_pos : 0 < mb32 := by unfold mb32; have := W3O_pos; have := Z1o_pos; positivity
theorem e32_pos : 0 < e32 := by unfold e32; have := muL4_3_pos; have := Z1o_pos; positivity

theorem K21_pos : 0 < K21 := by unfold K21; have := ma21_pos; have := mb21_pos; have := e21_pos; positivity
theorem K31_pos : 0 < K31 := by unfold K31; have := ma31_pos; have := mb31_pos; have := e31_pos; positivity
theorem K22_pos : 0 < K22 := by unfold K22; have := ma22_pos; have := mb22_pos; have := e22_pos; positivity
theorem K32_pos : 0 < K32 := by unfold K32; have := ma32_pos; have := mb32_pos; have := e32_pos; positivity
theorem Bq1_pos : 0 < Bq1 := by unfold Bq1; have := mb21_pos; have := mb31_pos; positivity
theorem Bq2_pos : 0 < Bq2 := by unfold Bq2; have := mb22_pos; have := mb32_pos; positivity
theorem Aq1_pos : 0 < Aq1 := by unfold Aq1; have := ma21_pos; have := ma31_pos; positivity
theorem Aq2_pos : 0 < Aq2 := by unfold Aq2; have := ma22_pos; have := ma32_pos; positivity
theorem fw_pos : 0 < fw := by unfold fw; have := W2C_pos; have := W3C_pos; have := PW1.cf_pos; positivity
theorem of_nonneg : 0 ≤ of := by
  unfold of HFl; have := muL4_2_pos; have := muL4_3_pos; have := Z1o_pos; positivity

theorem W2f_nonneg (s : ℝ) : 0 ≤ W2f s := by
  unfold W2f; have := W2C_pos; have := W2S_pos; have := W2O_pos; split_ifs <;> linarith
theorem W3f_nonneg (s : ℝ) : 0 ≤ W3f s := by
  unfold W3f; have := W3C_pos; have := W3S_pos; have := W3O_pos; split_ifs <;> linarith

theorem LY2_nonneg (s : ℝ) : 0 ≤ LY2 s := by
  unfold LY2 chi1 chi2; have := K21_pos; have := K22_pos; have := Bq1_pos; have := Bq2_pos; positivity
theorem LY3_nonneg (s : ℝ) : 0 ≤ LY3 s := by
  unfold LY3 chi1 chi2; have := K31_pos; have := K32_pos; have := Aq1_pos; have := Aq2_pos; positivity

/-! ### The halves (H1), (H2) inside `K₂₂`, `K₃₂` -/

/-- `χ₂W_{2,S}²K₂₂ = χ₂W_{2,S}²(3ma/2 + mb/2) + (H1)-L⁴ part of `PW2.halfY2`. -/
theorem L4_half_eq (s : ℝ) :
    chi2 s * W2S ^ 2 * K22 = chi2 s * W2S ^ 2 * (3 * ma22 / 2 + mb22 / 2) + Z1 / 2 * muL4_2 * chi2 s * W2S ^ 2 ∧
    chi2 s * W3S ^ 2 * K32 = chi2 s * W3S ^ 2 * (3 * ma32 / 2 + mb32 / 2) + Z1 / 2 * muL4_3 * chi2 s * W3S ^ 2 := by
  have hz : (Z1o : ℝ) = Z1 := by unfold Z1o Z1; norm_num
  constructor
  · unfold K22 e22; rw [hz]; ring
  · unfold K32 e32; rw [hz]; ring

/-! ### Region lemmas (for unit M) -/

theorem L4_core {s : ℝ} (hs : s < Real.log 60) : LY2 s = LY2C ∧ LY3 s = LY3C := by
  have h250 : s ≤ Real.log 250 := hs.le.trans (PW1.lg (by norm_num) (by norm_num))
  obtain ⟨e1, e2⟩ := PW1.th_low h250
  have hW2 : W2f s = W2C := by unfold W2f; rw [if_pos hs]
  have hW3 : W3f s = W3C := by unfold W3f; rw [if_pos hs]
  have hM : M1f s = 13 / 25 := by unfold PW1.M1f; rw [if_pos hs]
  constructor
  · unfold LY2 LY2C chi1 chi2 g1 g2; rw [hW2, hM, e1, e2]; simp only [Real.cos_zero, Real.sin_zero, abs_zero, abs_one]; ring
  · unfold LY3 LY3C chi1 chi2; rw [hW3, hM, e1]; simp only [Real.cos_zero, Real.sin_zero, abs_zero, abs_one]; ring

theorem L4_seg {s : ℝ} (h1 : Real.log 60 ≤ s) (h2 : s ≤ Real.log 250) : LY2 s = LY2S ∧ LY3 s = LY3S := by
  obtain ⟨e1, e2⟩ := PW1.th_low h2
  have h350 : s < l350 := h2.trans_lt (Real.log_lt_log (by norm_num) (by norm_num))
  have hW2 : W2f s = W2S := by unfold W2f; rw [if_neg (not_lt.2 h1), if_pos h350]
  have hW3 : W3f s = W3S := by unfold W3f; rw [if_neg (not_lt.2 h1), if_pos h350]
  have hM : M1f s = 61 / 100 := by unfold PW1.M1f; rw [if_neg (not_lt.2 h1), if_pos h350]
  constructor
  · unfold LY2 LY2S chi1 chi2 g1 g2; rw [hW2, hM, e1, e2]; simp only [Real.cos_zero, Real.sin_zero, abs_zero, abs_one]; ring
  · unfold LY3 LY3S chi1 chi2; rw [hW3, hM, e1]; simp only [Real.cos_zero, Real.sin_zero, abs_zero, abs_one]; ring

theorem L4_out {s : ℝ} (hs : l350 ≤ s) : LY2 s = LY2O ∧ LY3 s = LY3O := by
  obtain ⟨e1, e2⟩ := PW1.th_high hs
  have h60 : ¬ s < Real.log 60 := not_lt.2 ((PW1.lg (by norm_num) (by norm_num)).trans hs)
  have hW2 : W2f s = W2O := by unfold W2f; rw [if_neg h60, if_neg (not_lt.2 hs)]
  have hW3 : W3f s = W3O := by unfold W3f; rw [if_neg h60, if_neg (not_lt.2 hs)]
  have hM : M1f s = 583 / 500 := by unfold PW1.M1f; rw [if_neg h60, if_neg (not_lt.2 hs)]
  constructor
  · unfold LY2 LY2O chi1 chi2 g1 g2; rw [hW2, hM, e1, e2]; simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, abs_zero, abs_one]; ring
  · unfold LY3 LY3O chi1 chi2; rw [hW3, hM, e1]; simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, abs_zero, abs_one]; ring

/-- `[250, 350]`, `z₃²` part: exact form `cos²θ·LY3a + sin²θ·LY3b`. -/
theorem L4_mix_Y3 {s : ℝ} (h1 : Real.log 250 < s) (h2 : s < l350) :
    LY3 s = chi1 s * LY3a + chi2 s * LY3b := by
  have h60 : ¬ s < Real.log 60 := not_lt.2 ((PW1.lg (by norm_num) (by norm_num)).trans h1.le)
  have hW3 : W3f s = W3S := by unfold W3f; rw [if_neg h60, if_pos h2]
  have hM : M1f s = 61 / 100 := by unfold PW1.M1f; rw [if_neg h60, if_pos h2]
  unfold LY3 LY3a LY3b; rw [hW3, hM]; ring

theorem abs_thd_le (s : ℝ) : 2 * |thd s| ≤ Qmax := by
  unfold thd Qmax
  have hl := PW1.l75_pos
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π / 2), abs_div, abs_of_pos hl]
  have := PW0.abs_sstep1_le (tz s)
  have hp := Real.pi_pos
  rw [show 2 * (π / 2 * (|LemmaO.sstep1 (tz s)| / PW1.l75)) = π * |LemmaO.sstep1 (tz s)| / PW1.l75 by ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this hp.le) hl.le

/-- `[250, 350]`, `z₂²` part: exact form in `(cosθ, sinθ, q = 2|θ′|)`. -/
theorem L4_mix_Y2 {s : ℝ} (h1 : Real.log 250 < s) (h2 : s < l350) :
    LY2 s = chi1 s * W2S ^ 2 * K21 + (5 * |Real.cos (th s)| + 2 * |thd s|) ^ 2 * (61 / 100) ^ 2 * Bq1
      + chi2 s * W2S ^ 2 * K22 + (5 * |Real.sin (th s)| + 2 * |thd s|) ^ 2 * (61 / 100) ^ 2 * Bq2 := by
  have h60 : ¬ s < Real.log 60 := not_lt.2 ((PW1.lg (by norm_num) (by norm_num)).trans h1.le)
  have hW2 : W2f s = W2S := by unfold W2f; rw [if_neg h60, if_pos h2]
  have hM : M1f s = 61 / 100 := by unfold PW1.M1f; rw [if_neg h60, if_pos h2]
  unfold LY2 g1 g2; rw [hW2, hM]

/-- `[250, 350]`, `z₂²` part: crude constant bound (`χ ≤ 1`, `|cos|, |sin| ≤ 1`, `q ≤ Qmax`). -/
theorem L4_mix_Y2_le {s : ℝ} (h1 : Real.log 250 < s) (h2 : s < l350) :
    LY2 s ≤ W2S ^ 2 * (K21 + K22) + (5 + Qmax) ^ 2 * (61 / 100) ^ 2 * (Bq1 + Bq2) := by
  rw [L4_mix_Y2 h1 h2]
  have q := abs_thd_le s
  have q0 : 0 ≤ 2 * |thd s| := by positivity
  have c1 : chi1 s ≤ 1 := by unfold chi1; exact Real.cos_sq_le_one _
  have c2 : chi2 s ≤ 1 := by unfold chi2; exact Real.sin_sq_le_one _
  have hc : 5 * |Real.cos (th s)| + 2 * |thd s| ≤ 5 + Qmax := by
    have := Real.abs_cos_le_one (th s); linarith
  have hs : 5 * |Real.sin (th s)| + 2 * |thd s| ≤ 5 + Qmax := by
    have := Real.abs_sin_le_one (th s); linarith
  have hc2 := pow_le_pow_left₀ (by positivity) hc 2
  have hs2 := pow_le_pow_left₀ (by positivity) hs 2
  have := K21_pos; have := K22_pos; have := Bq1_pos; have := Bq2_pos
  have w0 : 0 ≤ W2S ^ 2 := sq_nonneg _
  have m0 : (0 : ℝ) ≤ (61 / 100) ^ 2 := by norm_num
  have a1 := mul_le_mul_of_nonneg_right c1 (mul_nonneg w0 K21_pos.le)
  have a2 := mul_le_mul_of_nonneg_right c2 (mul_nonneg w0 K22_pos.le)
  have a3 := mul_le_mul_of_nonneg_right hc2 (mul_nonneg m0 Bq1_pos.le)
  have a4 := mul_le_mul_of_nonneg_right hs2 (mul_nonneg m0 Bq2_pos.le)
  nlinarith

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.C1.L4_mix_Y2_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms L4_mix_Y2_le
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.C1.L4_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms L4_core
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.C1.L4_seg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms L4_seg
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.C1.L4_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms L4_out
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.C1.L4_mix_Y3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms L4_mix_Y3
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.C1.L4_half_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms L4_half_eq

end CWFlow.Hairclip.Step3.SA.D1.PW2.C1
