import CWFlow.Hairclip.SAD1.PW2S33Cut

/-!
# D1_L2 fork C2: the two S33 pieces under `SAHypT` (`piece1`, `piece2`)

Records `writeup/lean_wp/D1_L2/` (`LOG_C2.md`). New file. For each piece `Pᵢ` (weight `Θχᵢwᵢ`):

1. `s33_gen` (`ψ = PW1.phiᵢ`, cutoff part `Fᵢ`, `k = √Θ·gᵢ`): `Iᵢ ≤ ½√X(√G + √Z) + (1/6)∫|Fᵢ′||z₂|³`;
2. `C1.l4_X` (`|z₁| ≤ PW1.M1f`, `PW1.hkᵢ_bound`): `√X ≤ 3√Q + √R₁ + √R₂`;
3. feet `PW1.foot1` (`R₂ ≤ c_f²·J_f`, `c_f = 2c_{fS}`) and `PW1.foot2` (`R₂ ≤ Z₁²·HF·N̄₂²`);
4. cubic cutoff term: `P₁` ramp (`Fd1_le`) → `W33·C_η/3·∫_ramp εω|z₂|³`; `P₂` outer (`Fd2_le`, Cauchy–Schwarz on
   `[ln 350, ln 700]`) → `(WsO/6)√HS·√N̄₂²·√X`;
5. allocation `alloc1`, `alloc2` (AM–GM `μ`, Young `δ` with the chain's reference constants).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW2.C2

open LemmaO (sstep sstep1 sstep2)
open PW0 (Th K0 aO)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700
local notation "l28" => Real.log 28
local notation "l350" => Real.log 350

/-! ### Allocation algebra -/

theorem alloc1 {x q r f G Z J : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q) (hr : 0 ≤ r) (hG : 0 ≤ G) (hZ : 0 ≤ Z)
    (hJ : 0 ≤ J) (hX : x ≤ 3 * q + r + f) (hF : f ≤ 2 * cfS * √J) :
    1 / 2 * x * (G + Z) ≤ KG1 * G ^ 2 + KQ1 * q ^ 2 + KR1 * r ^ 2 + KU1 * Z ^ 2 + fw * J := by
  have hGZ : 0 ≤ G + Z := by linarith
  have h0 : 1 / 2 * x * (G + Z) ≤ 1 / 2 * (3 * q + r + 2 * cfS * √J) * (G + Z) :=
    mul_le_mul_of_nonneg_right (by linarith) hGZ
  have m33 := mu33c_pos; have m23 := mu23c_pos; have d34 := d34c_pos; have dl := dlS_pos
  have cs := cfS_pos; have gr := grc_pos
  have sJ := Real.sq_sqrt hJ
  have y1 := Toolkit.mul_le_young q G m33
  have y2 := Toolkit.mul_le_young Z q (show 0 < 4 * d34c / 3 by positivity)
  have y3 := Toolkit.mul_le_young r G m23
  have y4 := Toolkit.mul_le_young Z r (show 0 < 4 * d34c by positivity)
  have y5 := Toolkit.mul_le_young G (√J) (show 0 < 2 * Df / grc by unfold Df; positivity)
  have y6 := Toolkit.mul_le_young Z (√J) (show 0 < 2 * dlS / cfS by positivity)
  rw [sJ] at y5 y6
  have e : 1 / 2 * (3 * q + r + 2 * cfS * √J) * (G + Z)
      = 3 / 2 * (q * G) + 3 / 2 * (Z * q) + 1 / 2 * (r * G) + 1 / 2 * (Z * r) + cfS * (G * √J) + cfS * (Z * √J) := by
    ring
  have k1 : 3 / 2 * (q * G) ≤ 3 / 2 * (mu33c / 2 * q ^ 2 + 1 / (2 * mu33c) * G ^ 2) := by linarith
  have k2 : 3 / 2 * (Z * q) ≤ d34c * Z ^ 2 + 9 / 4 / (4 * d34c) * q ^ 2 := by
    have : 3 / 2 * (4 * d34c / 3 / 2 * Z ^ 2 + 1 / (2 * (4 * d34c / 3)) * q ^ 2) = d34c * Z ^ 2 + 9 / 4 / (4 * d34c) * q ^ 2 := by
      field_simp; try ring
    linarith
  have k3 : 1 / 2 * (r * G) ≤ 1 / 2 * (mu23c / 2 * r ^ 2 + 1 / (2 * mu23c) * G ^ 2) := by linarith
  have k4 : 1 / 2 * (Z * r) ≤ d34c * Z ^ 2 + 1 / 4 / (4 * d34c) * r ^ 2 := by
    have : 1 / 2 * (4 * d34c / 2 * Z ^ 2 + 1 / (2 * (4 * d34c)) * r ^ 2) = d34c * Z ^ 2 + 1 / 4 / (4 * d34c) * r ^ 2 := by
      field_simp; try ring
    linarith
  have k5 : cfS * (G * √J) ≤ cfS * Df / grc * G ^ 2 + cfS * grc / (4 * Df) * J := by
    have h := mul_le_mul_of_nonneg_left y5 cs.le
    have : cfS * (2 * Df / grc / 2 * G ^ 2 + 1 / (2 * (2 * Df / grc)) * J) = cfS * Df / grc * G ^ 2 + cfS * grc / (4 * Df) * J := by
      unfold Df; field_simp; try ring
    linarith
  have k6 : cfS * (Z * √J) ≤ dlS * Z ^ 2 + cfS ^ 2 / (4 * dlS) * J := by
    have h := mul_le_mul_of_nonneg_left y6 cs.le
    have : cfS * (2 * dlS / cfS / 2 * Z ^ 2 + 1 / (2 * (2 * dlS / cfS)) * J) = dlS * Z ^ 2 + cfS ^ 2 / (4 * dlS) * J := by
      field_simp; try ring
    linarith
  have eR : KG1 * G ^ 2 + KQ1 * q ^ 2 + KR1 * r ^ 2 + KU1 * Z ^ 2 + fw * J
      = 3 / 2 * (mu33c / 2 * q ^ 2 + 1 / (2 * mu33c) * G ^ 2) + (d34c * Z ^ 2 + 9 / 4 / (4 * d34c) * q ^ 2)
        + 1 / 2 * (mu23c / 2 * r ^ 2 + 1 / (2 * mu23c) * G ^ 2) + (d34c * Z ^ 2 + 1 / 4 / (4 * d34c) * r ^ 2)
        + (cfS * Df / grc * G ^ 2 + cfS * grc / (4 * Df) * J) + (dlS * Z ^ 2 + cfS ^ 2 / (4 * dlS) * J) := by
    unfold KG1 KQ1 KR1 KU1 fw Df; field_simp; ring
  rw [eR]; linarith

theorem alloc2 {x q r f G Z N : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q) (hr : 0 ≤ r) (hG : 0 ≤ G) (hZ : 0 ≤ Z)
    (hN : 0 ≤ N) (hX : x ≤ 3 * q + r + f) (hF : f ≤ Z1 * √PW1.HFl * √N) :
    1 / 2 * x * (G + Z) + WsO / 6 * √HSl * √N * x
      ≤ KG2 * G ^ 2 + KQ2 * q ^ 2 + KR2 * r ^ 2 + KU2 * Z ^ 2 + cHs3 / 2 * muHs3 / Z1 ^ 2 * q ^ 2
        + cHs2 / 2 * muHs2 / (25 * Z1 ^ 2) * r ^ 2 + of * N := by
  have hGZ : 0 ≤ G + Z := by linarith
  have z1 := Z1_pos; have wO := WsO_pos; have m33 := mu33o_pos; have m23 := mu23o_pos; have d34 := d34o_pos
  have dF := dlF_pos; have mg := muS33g_pos; have m3 := muHs3_pos; have m2 := muHs2_pos
  have c3 := cHs3_pos; have c2 := cHs2_pos
  have sF := Real.sqrt_nonneg PW1.HFl; have sS := Real.sqrt_nonneg HSl; have sN := Real.sqrt_nonneg N
  set u := √PW1.HFl * √N with hu
  set v := √HSl * √N with hv
  have hu0 : 0 ≤ u := mul_nonneg sF sN
  have hv0 : 0 ≤ v := mul_nonneg sS sN
  have u2 : u ^ 2 = PW1.HFl * N := by rw [hu, mul_pow, Real.sq_sqrt HFl_pos.le, Real.sq_sqrt hN]
  have v2 : v ^ 2 = HSl * N := by rw [hv, mul_pow, Real.sq_sqrt HSl_pos.le, Real.sq_sqrt hN]
  have uv : u * v = √(PW1.HFl * HSl) * N := by
    rw [hu, hv, Real.sqrt_mul HFl_pos.le]
    have := Real.mul_self_sqrt hN
    calc √PW1.HFl * √N * (√HSl * √N) = √PW1.HFl * √HSl * (√N * √N) := by ring
      _ = _ := by rw [this]
  have hF' : f ≤ Z1 * u := by rw [hu]; linarith
  have h0 : 1 / 2 * x * (G + Z) ≤ 1 / 2 * (3 * q + r + Z1 * u) * (G + Z) :=
    mul_le_mul_of_nonneg_right (by linarith) hGZ
  have h0' : WsO / 6 * √HSl * √N * x ≤ WsO / 6 * v * (3 * q + r + Z1 * u) := by
    rw [show WsO / 6 * √HSl * √N * x = WsO / 6 * v * x by rw [hv]; ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have y1 := Toolkit.mul_le_young q G m33
  have y2 := Toolkit.mul_le_young Z q (show 0 < 4 * d34o / 3 by positivity)
  have y3 := Toolkit.mul_le_young r G m23
  have y4 := Toolkit.mul_le_young Z r (show 0 < 4 * d34o by positivity)
  have y5 := Toolkit.mul_le_young G u mg
  have y6 := Toolkit.mul_le_young Z u (show 0 < 4 * dlF / Z1 by positivity)
  have y7 := Toolkit.mul_le_young q v (show 0 < muHs3 / Z1 by positivity)
  have y8 := Toolkit.mul_le_young r v (show 0 < muHs2 / (5 * Z1) by positivity)
  rw [u2] at y5 y6; rw [v2] at y7 y8
  have e : 1 / 2 * (3 * q + r + Z1 * u) * (G + Z) + WsO / 6 * v * (3 * q + r + Z1 * u)
      = 3 / 2 * (q * G) + 3 / 2 * (Z * q) + 1 / 2 * (r * G) + 1 / 2 * (Z * r) + Z1 / 2 * (G * u) + Z1 / 2 * (Z * u)
        + cHs3 / Z1 * (q * v) + cHs2 / (5 * Z1) * (r * v) + WsO / 6 * Z1 * (u * v) := by
    unfold cHs3 cHs2; field_simp; ring
  have k1 : 3 / 2 * (q * G) ≤ 3 / 2 * (mu33o / 2 * q ^ 2 + 1 / (2 * mu33o) * G ^ 2) := by linarith
  have k2 : 3 / 2 * (Z * q) ≤ d34o * Z ^ 2 + 9 / 4 / (4 * d34o) * q ^ 2 := by
    have : 3 / 2 * (4 * d34o / 3 / 2 * Z ^ 2 + 1 / (2 * (4 * d34o / 3)) * q ^ 2) = d34o * Z ^ 2 + 9 / 4 / (4 * d34o) * q ^ 2 := by
      field_simp; try ring
    linarith
  have k3 : 1 / 2 * (r * G) ≤ 1 / 2 * (mu23o / 2 * r ^ 2 + 1 / (2 * mu23o) * G ^ 2) := by linarith
  have k4 : 1 / 2 * (Z * r) ≤ d34o * Z ^ 2 + 1 / 4 / (4 * d34o) * r ^ 2 := by
    have : 1 / 2 * (4 * d34o / 2 * Z ^ 2 + 1 / (2 * (4 * d34o)) * r ^ 2) = d34o * Z ^ 2 + 1 / 4 / (4 * d34o) * r ^ 2 := by
      field_simp; try ring
    linarith
  have k5 : Z1 / 2 * (G * u) ≤ Z1 * muS33g / 4 * G ^ 2 + Z1 / 4 * PW1.HFl / muS33g * N := by
    have h := mul_le_mul_of_nonneg_left y5 (show (0 : ℝ) ≤ Z1 / 2 by positivity)
    have : Z1 / 2 * (muS33g / 2 * G ^ 2 + 1 / (2 * muS33g) * (PW1.HFl * N))
        = Z1 * muS33g / 4 * G ^ 2 + Z1 / 4 * PW1.HFl / muS33g * N := by field_simp; try ring
    linarith
  have k6 : Z1 / 2 * (Z * u) ≤ dlF * Z ^ 2 + (Z1 / 2) ^ 2 * PW1.HFl / (4 * dlF) * N := by
    have h := mul_le_mul_of_nonneg_left y6 (show (0 : ℝ) ≤ Z1 / 2 by positivity)
    have : Z1 / 2 * (4 * dlF / Z1 / 2 * Z ^ 2 + 1 / (2 * (4 * dlF / Z1)) * (PW1.HFl * N))
        = dlF * Z ^ 2 + (Z1 / 2) ^ 2 * PW1.HFl / (4 * dlF) * N := by field_simp; try ring
    linarith
  have k7 : cHs3 / Z1 * (q * v) ≤ cHs3 / 2 * muHs3 / Z1 ^ 2 * q ^ 2 + cHs3 / 2 * HSl / muHs3 * N := by
    have h := mul_le_mul_of_nonneg_left y7 (show (0 : ℝ) ≤ cHs3 / Z1 by positivity)
    have : cHs3 / Z1 * (muHs3 / Z1 / 2 * q ^ 2 + 1 / (2 * (muHs3 / Z1)) * (HSl * N))
        = cHs3 / 2 * muHs3 / Z1 ^ 2 * q ^ 2 + cHs3 / 2 * HSl / muHs3 * N := by field_simp; try ring
    linarith
  have k8 : cHs2 / (5 * Z1) * (r * v) ≤ cHs2 / 2 * muHs2 / (25 * Z1 ^ 2) * r ^ 2 + cHs2 / 2 * HSl / muHs2 * N := by
    have h := mul_le_mul_of_nonneg_left y8 (show (0 : ℝ) ≤ cHs2 / (5 * Z1) by positivity)
    have : cHs2 / (5 * Z1) * (muHs2 / (5 * Z1) / 2 * r ^ 2 + 1 / (2 * (muHs2 / (5 * Z1))) * (HSl * N))
        = cHs2 / 2 * muHs2 / (25 * Z1 ^ 2) * r ^ 2 + cHs2 / 2 * HSl / muHs2 * N := by field_simp; try ring
    linarith
  have eR : KG2 * G ^ 2 + KQ2 * q ^ 2 + KR2 * r ^ 2 + KU2 * Z ^ 2 + cHs3 / 2 * muHs3 / Z1 ^ 2 * q ^ 2
        + cHs2 / 2 * muHs2 / (25 * Z1 ^ 2) * r ^ 2 + of * N
      = 3 / 2 * (mu33o / 2 * q ^ 2 + 1 / (2 * mu33o) * G ^ 2) + (d34o * Z ^ 2 + 9 / 4 / (4 * d34o) * q ^ 2)
        + 1 / 2 * (mu23o / 2 * r ^ 2 + 1 / (2 * mu23o) * G ^ 2) + (d34o * Z ^ 2 + 1 / 4 / (4 * d34o) * r ^ 2)
        + (Z1 * muS33g / 4 * G ^ 2 + Z1 / 4 * PW1.HFl / muS33g * N) + (dlF * Z ^ 2 + (Z1 / 2) ^ 2 * PW1.HFl / (4 * dlF) * N)
        + (cHs3 / 2 * muHs3 / Z1 ^ 2 * q ^ 2 + cHs3 / 2 * HSl / muHs3 * N)
        + (cHs2 / 2 * muHs2 / (25 * Z1 ^ 2) * r ^ 2 + cHs2 / 2 * HSl / muHs2 * N) + WsO / 6 * Z1 * (√(PW1.HFl * HSl) * N) := by
    unfold KG2 KQ2 KR2 KU2 of; field_simp; ring
  rw [eR, ← uv]
  have := add_le_add h0 h0'
  linarith

/-! ### Bounds of the piece data -/

theorem abs_thd_le (s : ℝ) : |PW1.thd s| ≤ π / 2 * (15 / 8 / PW1.l75) := by
  unfold PW1.thd; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π / 2), abs_div, abs_of_pos PW1.l75_pos]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (PW0.abs_sstep1_le _) PW1.l75_pos.le) (by positivity)
theorem cc_le (s : ℝ) : cc s ≤ 1 := Real.abs_cos_le_one _
theorem ss_le (s : ℝ) : ss s ≤ 1 := Real.abs_sin_le_one _
theorem qq_le (s : ℝ) : qq s ≤ π * (15 / 8 / PW1.l75) := by unfold qq; have := abs_thd_le s; linarith

theorem gs1_nonneg (s : ℝ) : 0 ≤ gs1 s := by
  unfold gs1 cc qq; have := w1_nonneg s; positivity
theorem gs2_nonneg (s : ℝ) : 0 ≤ gs2 s := by
  unfold gs2 ss qq; have := w2_nonneg s; positivity
theorem gs1_le (s : ℝ) : |gs1 s| ≤ (5 + π * (15 / 8 / PW1.l75)) * WsS + (WsS - WsC) * (15 / 8 / Real.log (6 / 5)) := by
  rw [abs_of_nonneg (gs1_nonneg s)]; unfold gs1
  have h1 := cc_le s; have h2 := qq_le s; have h3 := (w1_le s).2; have h4 := wd1_le s
  have c0 : 0 ≤ cc s := abs_nonneg _; have q0 : 0 ≤ qq s := by unfold qq; positivity
  have w0 := w1_nonneg s
  have a1 : (5 * cc s + qq s) * w1 s ≤ (5 + π * (15 / 8 / PW1.l75)) * WsS :=
    mul_le_mul (by linarith) h3 w0 (by have := Real.pi_pos; have := PW1.l75_pos; positivity)
  have a2 : cc s * |wd1 s| ≤ (WsS - WsC) * (15 / 8 / Real.log (6 / 5)) := by
    have := abs_nonneg (wd1 s); nlinarith
  linarith
theorem gs2_le (s : ℝ) : |gs2 s| ≤ (5 + π * (15 / 8 / PW1.l75)) * WsO + 5 * (WsO - WsS) / PW1.l75 := by
  rw [abs_of_nonneg (gs2_nonneg s)]; unfold gs2
  have h1 := ss_le s; have h2 := qq_le s; have h3 := (w2_le s).2; have h4 := wd2_le s
  have c0 : 0 ≤ ss s := abs_nonneg _; have q0 : 0 ≤ qq s := by unfold qq; positivity
  have w0 := w2_nonneg s
  have a1 : (5 * ss s + qq s) * w2 s ≤ (5 + π * (15 / 8 / PW1.l75)) * WsO :=
    mul_le_mul (by linarith) h3 w0 (by have := Real.pi_pos; have := PW1.l75_pos; positivity)
  have a2 : ss s * |wd2 s| ≤ 5 * (WsO - WsS) / PW1.l75 := by
    have := abs_nonneg (wd2 s); nlinarith
  linarith

theorem cont_cc : Continuous cc := by unfold cc; exact (Real.continuous_cos.comp PW1.cont_th).abs
theorem cont_ss : Continuous ss := by unfold ss; exact (Real.continuous_sin.comp PW1.cont_th).abs
theorem cont_qq : Continuous qq := by unfold qq; exact continuous_const.mul PW1.cont_thd.abs
theorem cont_gs1 : Continuous gs1 := by
  unfold gs1; have := cont_cc; have := cont_qq; have := cont_w1; have := cont_wd1; fun_prop
theorem meas_gs2 : Measurable gs2 := by
  unfold gs2
  exact (((continuous_const.mul cont_ss).add cont_qq).mul cont_w2).measurable.add
    (cont_ss.measurable.mul (continuous_abs.measurable.comp meas_wd2))

/-! ### The two pieces under `SAHypT` -/

theorem phi1_lo : PW1.phi1 lo = 0 := by unfold PW1.phi1; rw [PW0.Th_lo.1, zero_mul]
theorem phi1_hi : PW1.phi1 hi = 0 := by unfold PW1.phi1; rw [PW0.Th_hi.1, zero_mul]
theorem phi2_lo : PW1.phi2 lo = 0 := by unfold PW1.phi2; rw [PW0.Th_lo.1, zero_mul]
theorem phi2_hi : PW1.phi2 hi = 0 := by unfold PW1.phi2; rw [PW0.Th_hi.1, zero_mul]

theorem nnI {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ∀ s, 0 ≤ f s) : 0 ≤ ∫ s in a..b, f s :=
  intervalIntegral.integral_nonneg hab fun s _ => hf s


variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

section Fixed

variable (h : SAHypT S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ')
include h hlt hτ

/-- The `L⁴` quantity of a piece is controlled by `C1.l4_X` (integrability as in `PW1.piece_gen`). -/
theorem pieceX {φ φd k1 k2 : ℝ → ℝ} (cφ : Continuous φ) (cφd : Continuous φd) (ck1 : Continuous k1)
    (ck2 : Continuous k2) (hφd : ∀ s, HasDerivAt φ (φd s) s) (hφ0 : ∀ s, 0 ≤ φ s) (hφa : φ lo = 0)
    (hφb : φ hi = 0) (hk : ∀ s, |φd s| ≤ √(φ s) * (k1 s + k2 s)) (hk1 : ∀ s, 0 ≤ k1 s) (hk2 : ∀ s, 0 ≤ k2 s) :
    √(∫ s in lo..hi, φ s * zJ B τ' τ 2 s ^ 4)
      ≤ 3 * √(∫ s in lo..hi, φ s * PW1.M1f s ^ 2 * zJ B τ' τ 3 s ^ 2)
        + √(∫ s in lo..hi, k1 s ^ 2 * PW1.M1f s ^ 2 * zJ B τ' τ 2 s ^ 2)
        + √(∫ s in lo..hi, k2 s ^ 2 * PW1.M1f s ^ 2 * zJ B τ' τ 2 s ^ 2) := by
  have z2 := PW0.cz h hlt hτ 2; have z3 := PW0.cz h hlt hτ 3
  have sφ : Continuous fun s => √(φ s) := Real.continuous_sqrt.comp cφ
  refine C1.l4_X Cut.lohi (fun s _ => hφd s) cφ.continuousOn cφd.continuousOn hφ0 hφa hφb (PW0.cz h hlt hτ 1) z2 z3
    (fun s hs => PW0.dz h hlt hτ 1 hs) (fun s hs => PW0.dz h hlt hτ 2 hs) (fun s hs => PW1.hM1 h hlt hτ hs)
    PW1.M1f_nonneg (fun s _ => hk s) hk1 hk2 ?_ ?_ ?_ ?_ ?_ ?_
  · exact PW1.ii_conv (PW1.ii_M 2 (cφ.continuousOn.mul (z3.pow 2))) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply]; ring)
  · exact PW1.ii_conv (PW1.ii_M 1 ((cφ.continuousOn.mul (z2.pow 2)).mul z3.abs)) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply, Pi.abs_apply]; ring)
  · exact PW1.ii_conv (PW1.ii_M 2 (((ck1.pow 2).continuousOn).mul (z2.pow 2))) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply]; ring)
  · exact PW1.ii_conv (PW1.ii_M 1 ((sφ.continuousOn.mul ck1.continuousOn).mul (z2.abs.pow 3))) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply, Pi.abs_apply]; ring)
  · exact PW1.ii_conv (PW1.ii_M 2 (((ck2.pow 2).continuousOn).mul (z2.pow 2))) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply]; ring)
  · exact PW1.ii_conv (PW1.ii_M 1 ((sφ.continuousOn.mul ck2.continuousOn).mul (z2.abs.pow 3))) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply, Pi.abs_apply]; ring)

/-- The ramp cubic cutoff term of `P₁`. -/
theorem cub1 (hN2 : NumD1L2.NumD1L2) :
    1 / 6 * (∫ s in lo..hi, |Fd1 s| * |zJ B τ' τ 2 s| ^ 3)
      ≤ Asm2.W33 * 1.5835312516429e1 / 3 * ∫ s in lo..l28, NumD1.epsOmY (Real.exp s) * |zJ B τ' τ 2 s| ^ 3 := by
  have z2 := PW0.cz h hlt hτ 2
  have h28 := PW0.lo_lt_l28.le; have h28' := PW0.l28_lt_hi.le
  have cI : ContinuousOn (fun s => |Fd1 s| * |zJ B τ' τ 2 s| ^ 3) (Icc lo hi) := cont_Fd1.abs.continuousOn.mul (z2.abs.pow 3)
  have iI : IntervalIntegrable _ volume lo hi := cI.intervalIntegrable_of_Icc Cut.lohi
  rw [← intervalIntegral.integral_add_adjacent_intervals (PW1.ii_sub h hlt hτ iI le_rfl h28 h28')
    (PW1.ii_sub h hlt hτ iI h28 h28' le_rfl)]
  have hz : (∫ s in l28..hi, |Fd1 s| * |zJ B τ' τ 2 s| ^ 3) = 0 := by
    rw [← intervalIntegral.integral_zero (a := l28) (b := hi) (μ := volume)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le h28'] at hs
    simp [Fd1_zero hs.1]
  rw [hz, add_zero]
  have cR : ContinuousOn (fun s => 2 * Asm2.W33 * 1.5835312516429e1 * (K0 s * |zJ B τ' τ 2 s| ^ 3)) (Icc lo l28) :=
    continuousOn_const.mul (PW0.continuous_K0.continuousOn.mul ((z2.mono (Icc_subset_Icc le_rfl h28')).abs.pow 3))
  have hm := intervalIntegral.integral_mono_on_of_le_Ioo h28 (PW1.ii_sub h hlt hτ iI le_rfl h28 h28')
    (cR.intervalIntegrable_of_Icc h28) fun s hs => by
      have hF := Fd1_le hN2 hs.1.le hs.2.le
      have hW := WsC_le_W33
      have hK := PW0.K0_nonneg s
      have c0 : (0 : ℝ) ≤ |zJ B τ' τ 2 s| ^ 3 := by positivity
      have : 2 * WsC * 1.5835312516429e1 * K0 s ≤ 2 * Asm2.W33 * 1.5835312516429e1 * K0 s := by nlinarith
      nlinarith
  rw [intervalIntegral.integral_const_mul] at hm
  have eR : (∫ s in lo..l28, NumD1.epsOmY (Real.exp s) * |zJ B τ' τ 2 s| ^ 3)
      = ∫ s in lo..l28, K0 s * |zJ B τ' τ 2 s| ^ 3 := by
    refine intervalIntegral.integral_congr fun s _ => ?_; simp only [PW0.K0_eq]
  rw [eR]; linarith

theorem N2_nonneg : 0 ≤ N2 2 := by
  have o2 := h.outer τ hτ 2
  rw [PW0.outer_eq h hlt hτ] at o2
  simp only [Fin.isValue, Fin.val_two] at o2
  exact (nnI (PW1.lg (by norm_num) (by norm_num) : l350 ≤ hi) fun s => sq_nonneg _).trans o2

/-- The outer cubic cutoff term of `P₂`. -/
theorem cub2 (hN2 : NumD1L2.NumD1L2) :
    1 / 6 * (∫ s in lo..hi, |Fd2 s| * |zJ B τ' τ 2 s| ^ 3)
      ≤ WsO / 6 * √HSl * √(N2 2) * √(∫ s in lo..hi, PW1.phi2 s * zJ B τ' τ 2 s ^ 4) := by
  have z2 := PW0.cz h hlt hτ 2
  have h3 : lo ≤ l350 := PW1.lg (by norm_num) (by norm_num)
  have h3' : l350 ≤ hi := PW1.lg (by norm_num) (by norm_num)
  have cI : ContinuousOn (fun s => |Fd2 s| * |zJ B τ' τ 2 s| ^ 3) (Icc lo hi) := cont_Fd2.abs.continuousOn.mul (z2.abs.pow 3)
  have iI : IntervalIntegrable _ volume lo hi := cI.intervalIntegrable_of_Icc Cut.lohi
  rw [← intervalIntegral.integral_add_adjacent_intervals (PW1.ii_sub h hlt hτ iI le_rfl h3 h3')
    (PW1.ii_sub h hlt hτ iI h3 h3' le_rfl)]
  have hz : (∫ s in lo..l350, |Fd2 s| * |zJ B τ' τ 2 s| ^ 3) = 0 := by
    rw [← intervalIntegral.integral_zero (a := lo) (b := l350) (μ := volume)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le h3] at hs
    simp [Fd2_zero hs.2]
  rw [hz, zero_add]
  have z2O : ContinuousOn (zJ B τ' τ 2) (Icc l350 hi) := z2.mono (Icc_subset_Icc h3 le_rfl)
  have sT : Continuous fun s => √(Th s) := Real.continuous_sqrt.comp PW0.continuous_Th
  have cR : ContinuousOn (fun s => WsO * √HSl * (|zJ B τ' τ 2 s| * (√(Th s) * zJ B τ' τ 2 s ^ 2))) (Icc l350 hi) := by
    exact continuousOn_const.mul (z2O.abs.mul (sT.continuousOn.mul (z2O.pow 2)))
  have hm := intervalIntegral.integral_mono_on_of_le_Ioo h3' (PW1.ii_sub h hlt hτ iI h3 h3' le_rfl)
    (cR.intervalIntegrable_of_Icc h3') fun s hs => by
      have hF := Fd2_le hN2 hs.1.le hs.2.le
      have e : |zJ B τ' τ 2 s| ^ 3 = |zJ B τ' τ 2 s| * zJ B τ' τ 2 s ^ 2 := by rw [← sq_abs (zJ B τ' τ 2 s)]; ring
      have c0 : (0 : ℝ) ≤ |zJ B τ' τ 2 s| ^ 3 := by positivity
      have := mul_le_mul_of_nonneg_right hF c0
      rw [e] at this ⊢
      calc |Fd2 s| * (|zJ B τ' τ 2 s| * zJ B τ' τ 2 s ^ 2)
          ≤ WsO * √HSl * √(Th s) * (|zJ B τ' τ 2 s| * zJ B τ' τ 2 s ^ 2) := this
        _ = _ := by ring
  rw [intervalIntegral.integral_const_mul] at hm
  -- Cauchy–Schwarz on [ln 350, ln 700]
  have iA : IntervalIntegrable (fun s => zJ B τ' τ 2 s ^ 2) volume l350 hi := (z2O.pow 2).intervalIntegrable_of_Icc h3'
  have iB : IntervalIntegrable (fun s => (√(Th s) * zJ B τ' τ 2 s ^ 2) ^ 2) volume l350 hi :=
    ((sT.continuousOn.mul (z2O.pow 2)).pow 2).intervalIntegrable_of_Icc h3'
  have iAB : IntervalIntegrable (fun s => |zJ B τ' τ 2 s * (√(Th s) * zJ B τ' τ 2 s ^ 2)|) volume l350 hi :=
    ((z2O.mul (sT.continuousOn.mul (z2O.pow 2))).abs).intervalIntegrable_of_Icc h3'
  have CS := PW1.cs_ii h3' iA iB iAB
  have e1 : (fun s => |zJ B τ' τ 2 s * (√(Th s) * zJ B τ' τ 2 s ^ 2)|)
      = fun s => |zJ B τ' τ 2 s| * (√(Th s) * zJ B τ' τ 2 s ^ 2) := by
    funext s; rw [abs_mul, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))]
  rw [e1] at CS
  have o2 := h.outer τ hτ 2
  rw [PW0.outer_eq h hlt hτ] at o2
  simp only [Fin.isValue, Fin.val_two] at o2
  have sA : √(∫ s in l350..hi, zJ B τ' τ 2 s ^ 2) ≤ √(N2 2) := Real.sqrt_le_sqrt o2
  have eB : (∫ s in l350..hi, (√(Th s) * zJ B τ' τ 2 s ^ 2) ^ 2) = ∫ s in l350..hi, PW1.phi2 s * zJ B τ' τ 2 s ^ 4 := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le h3'] at hs
    rw [mul_pow, Real.sq_sqrt (PW0.Th_nonneg s)]
    unfold PW1.phi2; rw [(chi1_high hs.1).2]; ring
  have iP : IntervalIntegrable (fun s => PW1.phi2 s * zJ B τ' τ 2 s ^ 4) volume lo hi :=
    ((PW1.cont_phi2.continuousOn).mul (z2.pow 4)).intervalIntegrable_of_Icc Cut.lohi
  have hB : (∫ s in l350..hi, PW1.phi2 s * zJ B τ' τ 2 s ^ 4) ≤ ∫ s in lo..hi, PW1.phi2 s * zJ B τ' τ 2 s ^ 4 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (PW1.ii_sub h hlt hτ iP le_rfl h3 h3')
      (PW1.ii_sub h hlt hτ iP h3 h3' le_rfl)]
    have := nnI h3 fun s => mul_nonneg (PW1.phi2_nonneg s) (by positivity : (0 : ℝ) ≤ zJ B τ' τ 2 s ^ 4)
    linarith
  rw [eB] at CS
  have sB := Real.sqrt_le_sqrt hB
  have hW : 0 ≤ WsO * √HSl := mul_nonneg WsO_pos.le (Real.sqrt_nonneg _)
  have := mul_le_mul sA sB (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h6 : 1 / 6 * (WsO * √HSl * ∫ s in l350..hi, |zJ B τ' τ 2 s| * (√(Th s) * zJ B τ' τ 2 s ^ 2))
      ≤ 1 / 6 * (WsO * √HSl * (√(N2 2) * √(∫ s in lo..hi, PW1.phi2 s * zJ B τ' τ 2 s ^ 4))) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact mul_le_mul_of_nonneg_left (CS.trans this) hW
  calc 1 / 6 * ∫ s in l350..hi, |Fd2 s| * |zJ B τ' τ 2 s| ^ 3
      ≤ 1 / 6 * (WsO * √HSl * ∫ s in l350..hi, |zJ B τ' τ 2 s| * (√(Th s) * zJ B τ' τ 2 s ^ 2)) := by linarith
    _ ≤ _ := h6
    _ = _ := by ring

end Fixed

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.C2.alloc1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms alloc1
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.C2.alloc2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms alloc2
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.C2.cub1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cub1
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.C2.cub2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cub2
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.C2.pieceX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pieceX

end CWFlow.Hairclip.Step3.SA.D1.PW2.C2
