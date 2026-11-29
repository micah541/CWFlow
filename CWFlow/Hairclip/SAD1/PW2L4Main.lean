import CWFlow.Hairclip.SAD1.PW2L4
import CWFlow.Hairclip.SAD1.PW1L4Main

/-!
# D1_L2 fork C1: **`l4Spec2_holds : PW2.L4Spec2 LY2 LY3 LU fw of`** (the localised `L⁴` identities at level 2)

Records `writeup/lean_wp/D1_L2/` (`LOG_C1.md`, pre-check `tools/c1_pre.py`). New file. Per piece `p` (`φ₁ = Θcos²θ`,
`φ₂ = Θsin²θ`) one identity `√(∫φ_p z₂⁴) ≤ 3√Q_p + √R1_p + √R2_p` (`piece_X`), two classes `r = 2, 3`
(`∫φ_p W_r z₂²|z_r| ≤ √P_{rp} √(∫φ_p z₂⁴)`, `l4_cls`), each allocated by `alloc_am` with its own points
`(ma_{rp}, mb_{rp}, e_{rp})`; foot data by `PW1.foot1` (`R2₁ ≤ c_f²∫_ramp εω z₂²`) and `PW1.foot2` (`R2₂ ≤ Z₁²HF N̄₂²`).

* `l4Spec2_holds : L4Spec2 LY2 LY3 LU fw of`;
* `L4_int2`: integrability of `Θ(LY2 z₂² + LY3 z₃² + LU z₄²)` on `[ln 14, ln 700]` (for unit M).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW2.C1

open PW0 (Th K0)
open PW1 (M1f phi1 phi2 k11 k12 k21 k22 cf Z1o HFl)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700
local notation "l28" => Real.log 28

theorem int_lin8 {f1 f2 f3 f4 f5 f6 f7 f8 : ℝ → ℝ} {a b c1 c2 c3 c4 c5 c6 c7 c8 : ℝ}
    (i1 : IntervalIntegrable f1 volume a b) (i2 : IntervalIntegrable f2 volume a b)
    (i3 : IntervalIntegrable f3 volume a b) (i4 : IntervalIntegrable f4 volume a b)
    (i5 : IntervalIntegrable f5 volume a b) (i6 : IntervalIntegrable f6 volume a b)
    (i7 : IntervalIntegrable f7 volume a b) (i8 : IntervalIntegrable f8 volume a b) :
    (∫ s in a..b, (c1 * f1 s + c2 * f2 s + c3 * f3 s + c4 * f4 s + c5 * f5 s + c6 * f6 s + c7 * f7 s + c8 * f8 s))
      = c1 * (∫ s in a..b, f1 s) + c2 * (∫ s in a..b, f2 s) + c3 * (∫ s in a..b, f3 s) + c4 * (∫ s in a..b, f4 s)
        + c5 * (∫ s in a..b, f5 s) + c6 * (∫ s in a..b, f6 s) + c7 * (∫ s in a..b, f7 s)
        + c8 * (∫ s in a..b, f8 s) := by
  have j1 := i1.const_mul c1; have j2 := i2.const_mul c2; have j3 := i3.const_mul c3
  have j4 := i4.const_mul c4; have j5 := i5.const_mul c5; have j6 := i6.const_mul c6
  have j7 := i7.const_mul c7; have j8 := i8.const_mul c8
  rw [intervalIntegral.integral_add ((((((j1.add j2).add j3).add j4).add j5).add j6).add j7) j8,
    intervalIntegral.integral_add (((((j1.add j2).add j3).add j4).add j5).add j6) j7,
    intervalIntegral.integral_add ((((j1.add j2).add j3).add j4).add j5) j6,
    intervalIntegral.integral_add (((j1.add j2).add j3).add j4) j5,
    intervalIntegral.integral_add ((j1.add j2).add j3) j4, intervalIntegral.integral_add (j1.add j2) j3,
    intervalIntegral.integral_add j1 j2]
  simp only [intervalIntegral.integral_const_mul]

/-- The pointwise allocation identity. -/
theorem alloc_eq2 (s z2 z3 z4 : ℝ) :
    Th s * (LY2 s * z2 ^ 2 + LY3 s * z3 ^ 2 + LU s * z4 ^ 2)
      = K21 * (phi1 s * W2f s ^ 2 * z2 ^ 2) + K31 * (phi1 s * W3f s ^ 2 * z3 ^ 2)
        + Aq1 * (phi1 s * M1f s ^ 2 * z3 ^ 2) + Bq1 * (k11 s ^ 2 * M1f s ^ 2 * z2 ^ 2)
        + K22 * (phi2 s * W2f s ^ 2 * z2 ^ 2) + K32 * (phi2 s * W3f s ^ 2 * z3 ^ 2)
        + Aq2 * (phi2 s * M1f s ^ 2 * z3 ^ 2) + Bq2 * (k12 s ^ 2 * M1f s ^ 2 * z2 ^ 2) := by
  rw [PW1.k11_sq, PW1.k12_sq]; unfold LY2 LY3 LU phi1 phi2; ring

/-- The pointwise partition of the two classes. -/
theorem cls_eq2 (s w2 w3 z2 z3 : ℝ) :
    Th s * (w2 * |z2| ^ 3 + w3 * (z2 ^ 2 * |z3|))
      = phi1 s * w2 * (z2 ^ 2 * |z2|) + phi1 s * w3 * (z2 ^ 2 * |z3|)
        + phi2 s * w2 * (z2 ^ 2 * |z2|) + phi2 s * w3 * (z2 ^ 2 * |z3|) := by
  have hc := PW1.chi_sum s
  have h3 : |z2| ^ 3 = z2 ^ 2 * |z2| := by rw [← sq_abs z2]; ring
  rw [h3]; unfold phi1 phi2
  linear_combination (-(Th s * (w2 * (z2 ^ 2 * |z2|) + w3 * (z2 ^ 2 * |z3|)))) * hc

/-- The ramp foot: `R2₁/(2e₂₁) + R2₁/(2e₃₁) ≤ fw·J` from `R2₁ ≤ c_f² J`. -/
theorem foot_sum1 {R J : ℝ} (hR : R ≤ cf ^ 2 * J) : R / (2 * e21) + R / (2 * e31) ≤ fw * J := by
  have hc := PW1.cf_pos; have h2 := W2C_pos; have h3 := W3C_pos
  have e : R / (2 * e21) + R / (2 * e31) = R * ((W2C / 2 + 5 * W3C) / cf) := by
    unfold e21 e31; field_simp; ring
  have e' : fw * J = cf ^ 2 * J * ((W2C / 2 + 5 * W3C) / cf) := by
    unfold fw; field_simp; ring
  rw [e, e']; exact mul_le_mul_of_nonneg_right hR (by positivity)

/-- The outer foot: `R2₂/(2e₂₂) + R2₂/(2e₃₂) ≤ of·N` from `R2₂ ≤ Z₁²HF N`. -/
theorem foot_sum2 {R N : ℝ} (hR : R ≤ Z1o ^ 2 * HFl * N) : R / (2 * e22) + R / (2 * e32) ≤ of * N := by
  have hz := Z1o_pos; have h2 := muL4_2_pos; have h3 := muL4_3_pos
  have e : R / (2 * e22) + R / (2 * e32) = R * (1 / (2 * Z1o * muL4_2) + 1 / (2 * Z1o * muL4_3)) := by
    unfold e22 e32; field_simp
  have e' : of * N = Z1o ^ 2 * HFl * N * (1 / (2 * Z1o * muL4_2) + 1 / (2 * Z1o * muL4_3)) := by
    unfold of; field_simp
  rw [e, e']; exact mul_le_mul_of_nonneg_right hR (by positivity)

/-- `C ≤ √P √X`, `√X ≤ T`, then the allocation. -/
theorem chain_alloc {C P X Q R1 R2 a b e : ℝ} (hC : C ≤ √P * √X) (hX : √X ≤ 3 * √Q + √R1 + √R2)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR1 : 0 ≤ R1) (hR2 : 0 ≤ R2) (ha : 0 < a) (hb : 0 < b) (he : 0 < e) :
    C ≤ (3 * a / 2 + b / 2 + e / 2) * P + 3 / (2 * a) * Q + R1 / (2 * b) + R2 / (2 * e) :=
  (hC.trans (mul_le_mul_of_nonneg_left hX (Real.sqrt_nonneg _))).trans (alloc_am hP hQ hR1 hR2 ha hb he)

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

/-- **Integrability of the allocation densities** (for unit M). -/
theorem L4_int2 : ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHypT S D B τ' N2 →
    B.τ₁ < τ' → ∀ τ ∈ Icc B.τ₁ τ',
      IntervalIntegrable (fun s => Th s * (LY2 s * zJ B τ' τ 2 s ^ 2 + LY3 s * zJ B τ' τ 3 s ^ 2
        + LU s * zJ B τ' τ 4 s ^ 2)) volume lo hi := by
  intro S D B τ' N2 h hlt τ hτ
  obtain ⟨-, a1, b1, -, -⟩ := piece_ii2 h hlt hτ PW1.cont_phi1
  obtain ⟨-, a2, b2, -, -⟩ := piece_ii2 h hlt hτ PW1.cont_phi2
  obtain ⟨c1, d1⟩ := piece_iiM h hlt hτ PW1.cont_phi1 PW1.cont_k11
  obtain ⟨c2, d2⟩ := piece_iiM h hlt hτ PW1.cont_phi2 PW1.cont_k12
  have := (((((((a1.const_mul K21).add (b1.const_mul K31)).add (c1.const_mul Aq1)).add (d1.const_mul Bq1)).add
    (a2.const_mul K22)).add (b2.const_mul K32)).add (c2.const_mul Aq2)).add (d2.const_mul Bq2)
  exact PW1.ii_conv this fun s => by rw [alloc_eq2]

/-- **Unit C1: the localised `L⁴` identities of the two level-2 groups with their allocation.** -/
theorem l4Spec2_holds : L4Spec2 LY2 LY3 LU fw of := by
  intro S D B τ' N2 h hN _hN2 hlt τ hτ
  have hab := Cut.lohi
  obtain ⟨X1i, P21i, P31i, C21i, C31i⟩ := piece_ii2 h hlt hτ PW1.cont_phi1
  obtain ⟨X2i, P22i, P32i, C22i, C32i⟩ := piece_ii2 h hlt hτ PW1.cont_phi2
  obtain ⟨Q1i, R11i⟩ := piece_iiM h hlt hτ PW1.cont_phi1 PW1.cont_k11
  obtain ⟨Q2i, R12i⟩ := piece_iiM h hlt hτ PW1.cont_phi2 PW1.cont_k12
  have e1a : phi1 (Real.log 14) = 0 := by unfold phi1; rw [PW0.Th_lo.1, zero_mul]
  have e1b : phi1 (Real.log 700) = 0 := by unfold phi1; rw [PW0.Th_hi.1, zero_mul]
  have e2a : phi2 (Real.log 14) = 0 := by unfold phi2; rw [PW0.Th_lo.1, zero_mul]
  have e2b : phi2 (Real.log 700) = 0 := by unfold phi2; rw [PW0.Th_hi.1, zero_mul]
  have GX1 := piece_X h hlt hτ PW1.cont_phi1 PW1.cont_phi1d PW1.cont_k11 PW1.cont_k21 PW1.hasDerivAt_phi1
    PW1.phi1_nonneg e1a e1b PW1.hk1_bound PW1.k11_nonneg PW1.k21_nonneg
  have GX2 := piece_X h hlt hτ PW1.cont_phi2 PW1.cont_phi2d PW1.cont_k12 PW1.cont_k22 PW1.hasDerivAt_phi2
    PW1.phi2_nonneg e2a e2b PW1.hk2_bound PW1.k12_nonneg PW1.k22_nonneg
  have CS21 := l4_cls (φ := phi1) (z2 := zJ B τ' τ 2) (y := zJ B τ' τ 2) (W := W2f) hab PW1.phi1_nonneg
    W2f_nonneg X1i P21i C21i
  have CS31 := l4_cls (φ := phi1) (z2 := zJ B τ' τ 2) (y := zJ B τ' τ 3) (W := W3f) hab PW1.phi1_nonneg
    W3f_nonneg X1i P31i C31i
  have CS22 := l4_cls (φ := phi2) (z2 := zJ B τ' τ 2) (y := zJ B τ' τ 2) (W := W2f) hab PW1.phi2_nonneg
    W2f_nonneg X2i P22i C22i
  have CS32 := l4_cls (φ := phi2) (z2 := zJ B τ' τ 2) (y := zJ B τ' τ 3) (W := W3f) hab PW1.phi2_nonneg
    W3f_nonneg X2i P32i C32i
  have nn : ∀ {f : ℝ → ℝ}, (∀ s, 0 ≤ f s) → 0 ≤ ∫ s in lo..hi, f s :=
    fun hf => intervalIntegral.integral_nonneg hab fun s _ => hf s
  have nP21 := nn fun s => mul_nonneg (mul_nonneg (PW1.phi1_nonneg s) (sq_nonneg (W2f s))) (sq_nonneg (zJ B τ' τ 2 s))
  have nP31 := nn fun s => mul_nonneg (mul_nonneg (PW1.phi1_nonneg s) (sq_nonneg (W3f s))) (sq_nonneg (zJ B τ' τ 3 s))
  have nP22 := nn fun s => mul_nonneg (mul_nonneg (PW1.phi2_nonneg s) (sq_nonneg (W2f s))) (sq_nonneg (zJ B τ' τ 2 s))
  have nP32 := nn fun s => mul_nonneg (mul_nonneg (PW1.phi2_nonneg s) (sq_nonneg (W3f s))) (sq_nonneg (zJ B τ' τ 3 s))
  have nQ1 := nn fun s => mul_nonneg (mul_nonneg (PW1.phi1_nonneg s) (sq_nonneg (M1f s))) (sq_nonneg (zJ B τ' τ 3 s))
  have nQ2 := nn fun s => mul_nonneg (mul_nonneg (PW1.phi2_nonneg s) (sq_nonneg (M1f s))) (sq_nonneg (zJ B τ' τ 3 s))
  have nR11 := nn fun s => mul_nonneg (mul_nonneg (sq_nonneg (k11 s)) (sq_nonneg (M1f s))) (sq_nonneg (zJ B τ' τ 2 s))
  have nR12 := nn fun s => mul_nonneg (mul_nonneg (sq_nonneg (k12 s)) (sq_nonneg (M1f s))) (sq_nonneg (zJ B τ' τ 2 s))
  have nR21 := nn fun s => mul_nonneg (mul_nonneg (sq_nonneg (k21 s)) (sq_nonneg (M1f s))) (sq_nonneg (zJ B τ' τ 2 s))
  have nR22 := nn fun s => mul_nonneg (mul_nonneg (sq_nonneg (k22 s)) (sq_nonneg (M1f s))) (sq_nonneg (zJ B τ' τ 2 s))
  have A21 := chain_alloc CS21 GX1 nP21 nQ1 nR11 nR21 ma21_pos mb21_pos e21_pos
  have A31 := chain_alloc CS31 GX1 nP31 nQ1 nR11 nR21 ma31_pos mb31_pos e31_pos
  have A22 := chain_alloc CS22 GX2 nP22 nQ2 nR12 nR22 ma22_pos mb22_pos e22_pos
  have A32 := chain_alloc CS32 GX2 nP32 nQ2 nR12 nR22 ma32_pos mb32_pos e32_pos
  have k21e : 3 * ma21 / 2 + mb21 / 2 + e21 / 2 = K21 := rfl
  have k31e : 3 * ma31 / 2 + mb31 / 2 + e31 / 2 = K31 := rfl
  have k22e : 3 * ma22 / 2 + mb22 / 2 + e22 / 2 = K22 := rfl
  have k32e : 3 * ma32 / 2 + mb32 / 2 + e32 / 2 = K32 := rfl
  rw [k21e] at A21; rw [k31e] at A31; rw [k22e] at A22; rw [k32e] at A32
  have F1 := foot_sum1 (PW1.foot1 h hlt hτ)
  have F2 := foot_sum2 (PW1.foot2 h hlt hτ hN)
  -- the two sides
  have hL : (∫ s in lo..hi, Th s * (W2f s * |zJ B τ' τ 2 s| ^ 3 + W3f s * (zJ B τ' τ 2 s ^ 2 * |zJ B τ' τ 3 s|)))
      = (∫ s in lo..hi, phi1 s * W2f s * (zJ B τ' τ 2 s ^ 2 * |zJ B τ' τ 2 s|))
        + (∫ s in lo..hi, phi1 s * W3f s * (zJ B τ' τ 2 s ^ 2 * |zJ B τ' τ 3 s|))
        + (∫ s in lo..hi, phi2 s * W2f s * (zJ B τ' τ 2 s ^ 2 * |zJ B τ' τ 2 s|))
        + (∫ s in lo..hi, phi2 s * W3f s * (zJ B τ' τ 2 s ^ 2 * |zJ B τ' τ 3 s|)) := by
    rw [← intervalIntegral.integral_add C21i C31i, ← intervalIntegral.integral_add (C21i.add C31i) C22i,
      ← intervalIntegral.integral_add ((C21i.add C31i).add C22i) C32i]
    refine intervalIntegral.integral_congr fun s _ => ?_
    exact cls_eq2 s _ _ _ _
  have hR : (∫ s in lo..hi, Th s * (LY2 s * zJ B τ' τ 2 s ^ 2 + LY3 s * zJ B τ' τ 3 s ^ 2 + LU s * zJ B τ' τ 4 s ^ 2))
      = K21 * (∫ s in lo..hi, phi1 s * W2f s ^ 2 * zJ B τ' τ 2 s ^ 2)
        + K31 * (∫ s in lo..hi, phi1 s * W3f s ^ 2 * zJ B τ' τ 3 s ^ 2)
        + Aq1 * (∫ s in lo..hi, phi1 s * M1f s ^ 2 * zJ B τ' τ 3 s ^ 2)
        + Bq1 * (∫ s in lo..hi, k11 s ^ 2 * M1f s ^ 2 * zJ B τ' τ 2 s ^ 2)
        + K22 * (∫ s in lo..hi, phi2 s * W2f s ^ 2 * zJ B τ' τ 2 s ^ 2)
        + K32 * (∫ s in lo..hi, phi2 s * W3f s ^ 2 * zJ B τ' τ 3 s ^ 2)
        + Aq2 * (∫ s in lo..hi, phi2 s * M1f s ^ 2 * zJ B τ' τ 3 s ^ 2)
        + Bq2 * (∫ s in lo..hi, k12 s ^ 2 * M1f s ^ 2 * zJ B τ' τ 2 s ^ 2) := by
    rw [← int_lin8 P21i P31i Q1i R11i P22i P32i Q2i R12i]
    exact intervalIntegral.integral_congr fun s _ => alloc_eq2 s _ _ _
  rw [hL, hR]
  have hA1 : ∀ Q : ℝ, Aq1 * Q = 3 / (2 * ma21) * Q + 3 / (2 * ma31) * Q := fun Q => by unfold Aq1; ring
  have hA2 : ∀ Q : ℝ, Aq2 * Q = 3 / (2 * ma22) * Q + 3 / (2 * ma32) * Q := fun Q => by unfold Aq2; ring
  have hB1 : ∀ R : ℝ, Bq1 * R = R / (2 * mb21) + R / (2 * mb31) := fun R => by unfold Bq1; ring
  have hB2 : ∀ R : ℝ, Bq2 * R = R / (2 * mb22) + R / (2 * mb32) := fun R => by unfold Bq2; ring
  rw [hA1, hA2, hB1, hB2]
  linarith

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.C1.l4Spec2_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms l4Spec2_holds
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.C1.L4_int2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms L4_int2
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.C1.foot_sum1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms foot_sum1
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.C1.foot_sum2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms foot_sum2

set_option pp.parens true in
#check @l4Spec2_holds

end CWFlow.Hairclip.Step3.SA.D1.PW2.C1
