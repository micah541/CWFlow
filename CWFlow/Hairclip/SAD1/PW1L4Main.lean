import CWFlow.Hairclip.SAD1.PW1L4
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# D1_L1 unit C: **`l4Spec_holds : L4Spec L4Yf L4Uf ofoot1`** and `L4_int`

Records `writeup/lean_wp/D1_L1/` (`LOG_C.md`). New file. Assembly of the two pieces of `PW1L4.lean`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW1

open PW0 (Th K0)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700
local notation "l28" => Real.log 28

theorem int_add6 {f1 f2 f3 f4 f5 f6 : ℝ → ℝ} {a b c1 c2 c3 c4 c5 c6 : ℝ}
    (i1 : IntervalIntegrable f1 volume a b) (i2 : IntervalIntegrable f2 volume a b)
    (i3 : IntervalIntegrable f3 volume a b) (i4 : IntervalIntegrable f4 volume a b)
    (i5 : IntervalIntegrable f5 volume a b) (i6 : IntervalIntegrable f6 volume a b) :
    (∫ s in a..b, (c1 * f1 s + c2 * f2 s + c3 * f3 s + c4 * f4 s + c5 * f5 s + c6 * f6 s))
      = c1 * (∫ s in a..b, f1 s) + c2 * (∫ s in a..b, f2 s) + c3 * (∫ s in a..b, f3 s) + c4 * (∫ s in a..b, f4 s)
        + c5 * (∫ s in a..b, f5 s) + c6 * (∫ s in a..b, f6 s) := by
  have j1 := i1.const_mul c1; have j2 := i2.const_mul c2; have j3 := i3.const_mul c3
  have j4 := i4.const_mul c4; have j5 := i5.const_mul c5; have j6 := i6.const_mul c6
  rw [intervalIntegral.integral_add ((((j1.add j2).add j3).add j4).add j5) j6,
    intervalIntegral.integral_add (((j1.add j2).add j3).add j4) j5,
    intervalIntegral.integral_add ((j1.add j2).add j3) j4, intervalIntegral.integral_add (j1.add j2) j3,
    intervalIntegral.integral_add j1 j2]
  simp only [intervalIntegral.integral_const_mul]

theorem cf_footw : cf * WC1 / 2 ≤ Asm1.footw1 := by
  have hL := Real.log_two_gt_d9
  have hL0 := log2_pos'
  have e : cf * WC1 / 2 = 13 / 25 * (15 / 8) * WC1 / Real.log 2 := by unfold cf etap; field_simp
  rw [e, div_le_iff₀ hL0]
  have h1 : 13 / 25 * (15 / 8) * WC1 ≤ Asm1.footw1 * 0.6931471803 := by
    unfold WC1 PW0.FaC PW0.FbC Asm1.footw1; norm_num
  have h2 : (0 : ℝ) ≤ Asm1.footw1 := by unfold Asm1.footw1; norm_num
  nlinarith

theorem k11_sq (s : ℝ) : k11 s ^ 2 = Th s * g1 s ^ 2 := by
  unfold k11; rw [mul_pow, Real.sq_sqrt (PW0.Th_nonneg s)]
theorem k12_sq (s : ℝ) : k12 s ^ 2 = Th s * g2 s ^ 2 := by
  unfold k12; rw [mul_pow, Real.sq_sqrt (PW0.Th_nonneg s)]

theorem alloc_eq (s z2 z3 : ℝ) :
    Th s * (L4Yf s * z2 ^ 2 + L4Uf s * z3 ^ 2)
      = K1 * (phi1 s * W1f s ^ 2 * z2 ^ 2) + d1 * (phi1 s * M1f s ^ 2 * z3 ^ 2)
        + 1 / (2 * mu1) * (k11 s ^ 2 * M1f s ^ 2 * z2 ^ 2) + K2 * (phi2 s * W1f s ^ 2 * z2 ^ 2)
        + d2 * (phi2 s * M1f s ^ 2 * z3 ^ 2) + 1 / (2 * mu2) * (k12 s ^ 2 * M1f s ^ 2 * z2 ^ 2) := by
  rw [k11_sq, k12_sq]; unfold L4Yf L4Uf phi1 phi2; ring

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

/-- **Integrability of the allocation densities** (requested by the assembly). -/
theorem L4_int : ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHypT S D B τ' N2 →
    B.τ₁ < τ' → ∀ τ ∈ Icc B.τ₁ τ',
      IntervalIntegrable (fun s => Th s * (L4Yf s * zJ B τ' τ 2 s ^ 2 + L4Uf s * zJ B τ' τ 3 s ^ 2)) volume
        (Real.log 14) (Real.log 700) := by
  intro S D B τ' N2 h hlt τ hτ
  obtain ⟨a1, b1, c1⟩ := piece_ii h hlt hτ cont_phi1 cont_k11
  obtain ⟨a2, b2, c2⟩ := piece_ii h hlt hτ cont_phi2 cont_k12
  have := (((((a1.const_mul K1).add (b1.const_mul d1)).add (c1.const_mul (1 / (2 * mu1)))).add
    (a2.const_mul K2)).add (b2.const_mul d2)).add (c2.const_mul (1 / (2 * mu2)))
  exact ii_conv this fun s => by rw [alloc_eq]

/-- **Unit C: the localised `L⁴` identity with its allocation.** -/
theorem l4Spec_holds : L4Spec L4Yf L4Uf ofoot1 := by
  intro S D B τ' N2 h hN hlt τ hτ
  have hab := Cut.lohi
  have z2 := PW0.cz h hlt hτ 2
  obtain ⟨a1, b1, c1⟩ := piece_ii h hlt hτ cont_phi1 cont_k11
  obtain ⟨a2, b2, c2⟩ := piece_ii h hlt hτ cont_phi2 cont_k12
  have e1a : phi1 (Real.log 14) = 0 := by unfold phi1; rw [PW0.Th_lo.1, zero_mul]
  have e1b : phi1 (Real.log 700) = 0 := by unfold phi1; rw [PW0.Th_hi.1, zero_mul]
  have e2a : phi2 (Real.log 14) = 0 := by unfold phi2; rw [PW0.Th_lo.1, zero_mul]
  have e2b : phi2 (Real.log 700) = 0 := by unfold phi2; rw [PW0.Th_hi.1, zero_mul]
  have G1 := piece_gen h hlt hτ cont_phi1 cont_phi1d cont_k11 cont_k21 hasDerivAt_phi1 phi1_nonneg e1a e1b
    hk1_bound k11_nonneg k21_nonneg
  have G2 := piece_gen h hlt hτ cont_phi2 cont_phi2d cont_k12 cont_k22 hasDerivAt_phi2 phi2_nonneg e2a e2b
    hk2_bound k12_nonneg k22_nonneg
  have nn : ∀ {f : ℝ → ℝ}, (∀ s, 0 ≤ f s) → 0 ≤ ∫ s in lo..hi, f s :=
    fun hf => intervalIntegral.integral_nonneg hab fun s _ => hf s
  have P1 := nn fun s => mul_nonneg (mul_nonneg (phi1_nonneg s) (sq_nonneg (W1f s))) (sq_nonneg (zJ B τ' τ 2 s))
  have Q1 := nn fun s => mul_nonneg (mul_nonneg (phi1_nonneg s) (sq_nonneg (M1f s))) (sq_nonneg (zJ B τ' τ 3 s))
  have R11 := nn fun s => mul_nonneg (mul_nonneg (sq_nonneg (k11 s)) (sq_nonneg (M1f s))) (sq_nonneg (zJ B τ' τ 2 s))
  have R21 := nn fun s => mul_nonneg (mul_nonneg (sq_nonneg (k21 s)) (sq_nonneg (M1f s))) (sq_nonneg (zJ B τ' τ 2 s))
  have P2 := nn fun s => mul_nonneg (mul_nonneg (phi2_nonneg s) (sq_nonneg (W1f s))) (sq_nonneg (zJ B τ' τ 2 s))
  have Q2 := nn fun s => mul_nonneg (mul_nonneg (phi2_nonneg s) (sq_nonneg (M1f s))) (sq_nonneg (zJ B τ' τ 3 s))
  have R12 := nn fun s => mul_nonneg (mul_nonneg (sq_nonneg (k12 s)) (sq_nonneg (M1f s))) (sq_nonneg (zJ B τ' τ 2 s))
  have R22 := nn fun s => mul_nonneg (mul_nonneg (sq_nonneg (k22 s)) (sq_nonneg (M1f s))) (sq_nonneg (zJ B τ' τ 2 s))
  have he21 : 0 < cf / WC1 := div_pos cf_pos WC1_pos
  have he22 : 0 < Z1o * muo := by unfold Z1o muo; norm_num
  have A1 := alloc3 P1 Q1 R11 R21 d1_pos mu1_pos he21
  have A2 := alloc3 P2 Q2 R12 R22 d2_pos mu2_pos he22
  -- foot data
  have F1 := foot1 h hlt hτ
  have F2 := foot2 h hlt hτ hN
  set Jf := ∫ s in lo..l28, NumD1.epsOmY (Real.exp s) * zJ B τ' τ 2 s ^ 2
  have hJ : 0 ≤ Jf := intervalIntegral.integral_nonneg PW0.lo_lt_l28.le fun s _ =>
    mul_nonneg (Asm0.epsOmY_nonneg (Real.exp_pos s)) (sq_nonneg _)
  set r21 := ∫ s in lo..hi, k21 s ^ 2 * M1f s ^ 2 * zJ B τ' τ 2 s ^ 2
  set r22 := ∫ s in lo..hi, k22 s ^ 2 * M1f s ^ 2 * zJ B τ' τ 2 s ^ 2
  have hf1 : r21 / (2 * (cf / WC1)) ≤ Asm1.footw1 * Jf := by
    have hc := cf_pos; have hw := WC1_pos
    have e : r21 / (2 * (cf / WC1)) = r21 * WC1 / (2 * cf) := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right F1 hw.le
    have h2 := mul_le_mul_of_nonneg_right cf_footw hJ
    have e2 : cf ^ 2 * Jf * WC1 = (cf * WC1 / 2) * Jf * (2 * cf) := by ring
    nlinarith
  have hf2 : r22 / (2 * (Z1o * muo)) ≤ ofoot1 * N2 2 := by
    have hpos : (0 : ℝ) < 2 * (Z1o * muo) := by positivity
    rw [div_le_iff₀ hpos]
    have e : ofoot1 * N2 2 * (2 * (Z1o * muo)) = Z1o ^ 2 * HFl * N2 2 := by
      unfold ofoot1; have := muo_pos.ne'; field_simp
    rw [e]; exact F2
  -- the class integral split by the partition
  have i81 := ii_conv (ii_W 1 (cont_phi1.continuousOn.mul (z2.abs.pow 3)))
    (f := fun s => phi1 s * W1f s * |zJ B τ' τ 2 s| ^ 3) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply, Pi.abs_apply]; ring)
  have i82 := ii_conv (ii_W 1 (cont_phi2.continuousOn.mul (z2.abs.pow 3)))
    (f := fun s => phi2 s * W1f s * |zJ B τ' τ 2 s| ^ 3) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply, Pi.abs_apply]; ring)
  have hsplit : (∫ s in lo..hi, Th s * W1f s * |zJ B τ' τ 2 s| ^ 3)
      = (∫ s in lo..hi, phi1 s * W1f s * |zJ B τ' τ 2 s| ^ 3) + ∫ s in lo..hi, phi2 s * W1f s * |zJ B τ' τ 2 s| ^ 3 := by
    rw [← intervalIntegral.integral_add i81 i82]
    congr 1; funext s; unfold phi1 phi2
    have := chi_sum s
    calc Th s * W1f s * |zJ B τ' τ 2 s| ^ 3 = Th s * (chi1 s + chi2 s) * W1f s * |zJ B τ' τ 2 s| ^ 3 := by
          rw [this, mul_one]
      _ = _ := by ring
  -- the allocation densities
  have hR : (∫ s in lo..hi, Th s * (L4Yf s * zJ B τ' τ 2 s ^ 2 + L4Uf s * zJ B τ' τ 3 s ^ 2))
      = K1 * (∫ s in lo..hi, phi1 s * W1f s ^ 2 * zJ B τ' τ 2 s ^ 2) + d1 * (∫ s in lo..hi, phi1 s * M1f s ^ 2 * zJ B τ' τ 3 s ^ 2)
        + 1 / (2 * mu1) * (∫ s in lo..hi, k11 s ^ 2 * M1f s ^ 2 * zJ B τ' τ 2 s ^ 2)
        + K2 * (∫ s in lo..hi, phi2 s * W1f s ^ 2 * zJ B τ' τ 2 s ^ 2) + d2 * (∫ s in lo..hi, phi2 s * M1f s ^ 2 * zJ B τ' τ 3 s ^ 2)
        + 1 / (2 * mu2) * (∫ s in lo..hi, k12 s ^ 2 * M1f s ^ 2 * zJ B τ' τ 2 s ^ 2) := by
    rw [← int_add6 a1 b1 c1 a2 b2 c2]
    congr 1; funext s; exact alloc_eq s _ _
  rw [hsplit, hR]
  have eK1 : 9 / (4 * d1) + mu1 / 2 + cf / WC1 / 2 = K1 := by unfold K1; ring
  have eK2 : 9 / (4 * d2) + mu2 / 2 + Z1o * muo / 2 = K2 := by unfold K2; ring
  rw [eK1] at A1; rw [eK2] at A2
  have r1e : (∫ s in lo..hi, k11 s ^ 2 * M1f s ^ 2 * zJ B τ' τ 2 s ^ 2) / (2 * mu1)
      = 1 / (2 * mu1) * (∫ s in lo..hi, k11 s ^ 2 * M1f s ^ 2 * zJ B τ' τ 2 s ^ 2) := by ring
  have r2e : (∫ s in lo..hi, k12 s ^ 2 * M1f s ^ 2 * zJ B τ' τ 2 s ^ 2) / (2 * mu2)
      = 1 / (2 * mu2) * (∫ s in lo..hi, k12 s ^ 2 * M1f s ^ 2 * zJ B τ' τ 2 s ^ 2) := by ring
  linarith

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.l4Spec_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms l4Spec_holds
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.L4_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms L4_int
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.piece_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms piece_gen
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.foot1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms foot1
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.foot2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms foot2

set_option pp.parens true in
#check @l4Spec_holds

end CWFlow.Hairclip.Step3.SA.D1.PW1
