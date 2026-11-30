import CWFlow.Hairclip.ModM.NlPairStmt
import CWFlow.Hairclip.Toolkit.WL2

/-!
# Unit M6a: the `α`-linear part of `NlPair` (generic Cauchy–Schwarz)

For `λ_i = ∫ₐᵇ wΛ_i` with the `Num.Nl` integral bounds `∫Λ_i²/ρ ≤ (m_iα)²`, `|∫Λ₀Λ₁/ρ| ≤ off·α²` and
`∫ρw² ≤ A²`:

* `lam_gram`: `∃ t, |t| ≤ off ∧ ∀ y₁ y₂, (y₁λ₀ + y₂λ₁)² ≤ (m₀²y₁² + 2t y₁y₂ + m₁²y₂²)(|α|A)²` (the B-1 form of
  `Core.NlPairV`, `t = ∫Λ₀Λ₁/(ρα²)`);
* `lam_one`: `|λ| ≤ m|α|A`.

Abstract functions on `[a, b]`, weight `ρ` (positive, continuous); `w` continuous on `[a, b]`.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Toolkit CWFlow.Hairclip.K6 CWFlow.Hairclip.Step3 CWFlow.Hairclip.E02S

section lin

variable {a b A al : ℝ} {w L0 L1 : ℝ → ℝ}

theorem cont_rho' : Continuous rho := continuous_rhoE

/-- `(∫ wG)² ≤ (∫ρw²)(∫G²/ρ)`. -/
theorem sq_integral_le {G : ℝ → ℝ} (hab : a ≤ b) (hw : ContinuousOn w (Icc a b))
    (hG : IntervalIntegrable G volume a b) (hG2 : IntervalIntegrable (fun x => G x ^ 2 / rho x) volume a b) :
    (∫ x in a..b, w x * G x) ^ 2 ≤ (∫ x in a..b, rho x * w x ^ 2) * ∫ x in a..b, G x ^ 2 / rho x := by
  have hW : ∀ x ∈ Icc a b, 0 ≤ rho x := fun x _ => (rho_pos x).le
  have e1 : ∀ x, rho x * w x * (G x / rho x) = w x * G x := fun x => by
    have := (rho_pos x).ne'; field_simp
  have e2 : ∀ x, rho x * (G x / rho x) ^ 2 = G x ^ 2 / rho x := fun x => by
    have := (rho_pos x).ne'; field_simp
  have iw : IntervalIntegrable (fun x => rho x * w x ^ 2) volume a b :=
    (cont_rho'.continuousOn.mul (hw.pow 2)).intervalIntegrable_of_Icc hab
  have ig : IntervalIntegrable (fun x => rho x * (G x / rho x) ^ 2) volume a b := by
    simpa only [e2] using hG2
  have iwg : IntervalIntegrable (fun x => rho x * w x * (G x / rho x)) volume a b := by
    simp only [e1]; exact hG.continuousOn_mul (by rwa [uIcc_of_le hab])
  have h := abs_integral_W_mul_le (W := rho) (f := w) (g := fun x => G x / rho x) hab hW iw ig iwg
  simp only [e1] at h
  have hA0 : 0 ≤ ∫ x in a..b, rho x * w x ^ 2 :=
    intervalIntegral.integral_nonneg hab fun x _ => mul_nonneg (rho_pos x).le (sq_nonneg _)
  have hB0 : 0 ≤ ∫ x in a..b, rho x * (G x / rho x) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun x _ => mul_nonneg (rho_pos x).le (sq_nonneg _)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow] at hsq
  unfold wl2 at hsq
  rw [Real.sq_sqrt hA0, Real.sq_sqrt hB0] at hsq
  simpa only [e2] using hsq

/-- **The (a, b) Gram clause.** -/
theorem lam_gram {m0 m1 off : ℝ} (hoff0 : 0 ≤ off) (hab : a ≤ b) (hw : ContinuousOn w (Icc a b)) (hA : 0 ≤ A)
    (hwA : ∫ x in a..b, rho x * w x ^ 2 ≤ A ^ 2)
    (h0 : IntervalIntegrable L0 volume a b ∧ IntervalIntegrable (fun x => L0 x ^ 2 / rho x) volume a b ∧
      ∫ x in a..b, L0 x ^ 2 / rho x ≤ (m0 * al) ^ 2)
    (h1 : IntervalIntegrable L1 volume a b ∧ IntervalIntegrable (fun x => L1 x ^ 2 / rho x) volume a b ∧
      ∫ x in a..b, L1 x ^ 2 / rho x ≤ (m1 * al) ^ 2)
    (hoff : IntervalIntegrable (fun x => L0 x * L1 x / rho x) volume a b ∧
      |∫ x in a..b, L0 x * L1 x / rho x| ≤ off * al ^ 2) :
    ∃ t : ℝ, |t| ≤ off ∧ ∀ y1 y2 : ℝ, (y1 * (∫ x in a..b, w x * L0 x) + y2 * ∫ x in a..b, w x * L1 x) ^ 2
      ≤ (m0 ^ 2 * y1 ^ 2 + 2 * t * (y1 * y2) + m1 ^ 2 * y2 ^ 2) * (|al| * A) ^ 2 := by
  obtain ⟨c0, i0, b0⟩ := h0
  obtain ⟨c1, i1, b1⟩ := h1
  obtain ⟨i01, boff⟩ := hoff
  set T := ∫ x in a..b, L0 x * L1 x / rho x with hT
  -- t with T = t α²
  obtain ⟨t, ht, hTt⟩ : ∃ t : ℝ, |t| ≤ off ∧ T = t * al ^ 2 := by
    rcases eq_or_ne al 0 with h | h
    · have : |T| ≤ 0 := by simpa [h] using boff
      exact ⟨0, by simpa using hoff0, by rw [abs_nonpos_iff.1 this, h]; ring⟩
    · refine ⟨T / al ^ 2, ?_, by field_simp⟩
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < al ^ 2), div_le_iff₀ (by positivity)]
      exact boff
  refine ⟨t, ht, fun y1 y2 => ?_⟩
  set G : ℝ → ℝ := fun x => y1 * L0 x + y2 * L1 x
  have hGi : IntervalIntegrable G volume a b := (c0.const_mul y1).add (c1.const_mul y2)
  have eG2 : ∀ x, G x ^ 2 / rho x = y1 ^ 2 * (L0 x ^ 2 / rho x) + (2 * y1 * y2) * (L0 x * L1 x / rho x)
      + y2 ^ 2 * (L1 x ^ 2 / rho x) := fun x => by simp only [G]; ring
  have hG2 : IntervalIntegrable (fun x => G x ^ 2 / rho x) volume a b := by
    simp only [eG2]; exact ((i0.const_mul _).add (i01.const_mul _)).add (i1.const_mul _)
  have hs := sq_integral_le hab hw hGi hG2
  have eL : y1 * (∫ x in a..b, w x * L0 x) + y2 * ∫ x in a..b, w x * L1 x = ∫ x in a..b, w x * G x := by
    have iw0 : IntervalIntegrable (fun x => w x * L0 x) volume a b := by
      simpa [mul_comm] using c0.continuousOn_mul (by rwa [uIcc_of_le hab] : ContinuousOn w (uIcc a b))
    have iw1 : IntervalIntegrable (fun x => w x * L1 x) volume a b := by
      simpa [mul_comm] using c1.continuousOn_mul (by rwa [uIcc_of_le hab] : ContinuousOn w (uIcc a b))
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (iw0.const_mul _) (iw1.const_mul _)]
    congr 1; funext x; simp only [G]; ring
  have eI : ∫ x in a..b, G x ^ 2 / rho x = y1 ^ 2 * (∫ x in a..b, L0 x ^ 2 / rho x) + (2 * y1 * y2) * T
      + y2 ^ 2 * ∫ x in a..b, L1 x ^ 2 / rho x := by
    simp only [eG2]
    rw [intervalIntegral.integral_add ((i0.const_mul _).add (i01.const_mul _)) (i1.const_mul _),
      intervalIntegral.integral_add (i0.const_mul _) (i01.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hwA0 : 0 ≤ ∫ x in a..b, rho x * w x ^ 2 :=
    intervalIntegral.integral_nonneg hab fun x _ => mul_nonneg (rho_pos x).le (sq_nonneg _)
  have hGI : ∫ x in a..b, G x ^ 2 / rho x ≤ (m0 ^ 2 * y1 ^ 2 + 2 * t * (y1 * y2) + m1 ^ 2 * y2 ^ 2) * al ^ 2 := by
    rw [eI, hTt]
    have q0 := mul_le_mul_of_nonneg_left b0 (sq_nonneg y1)
    have q1 := mul_le_mul_of_nonneg_left b1 (sq_nonneg y2)
    nlinarith [q0, q1]
  have hGI0 : 0 ≤ ∫ x in a..b, G x ^ 2 / rho x :=
    intervalIntegral.integral_nonneg hab fun x _ => div_nonneg (sq_nonneg _) (rho_pos x).le
  rw [eL]
  calc (∫ x in a..b, w x * G x) ^ 2 ≤ (∫ x in a..b, rho x * w x ^ 2) * ∫ x in a..b, G x ^ 2 / rho x := hs
    _ ≤ A ^ 2 * ((m0 ^ 2 * y1 ^ 2 + 2 * t * (y1 * y2) + m1 ^ 2 * y2 ^ 2) * al ^ 2) :=
        mul_le_mul hwA hGI hGI0 (sq_nonneg A)
    _ = (m0 ^ 2 * y1 ^ 2 + 2 * t * (y1 * y2) + m1 ^ 2 * y2 ^ 2) * (|al| * A) ^ 2 := by
        rw [mul_pow, sq_abs]; ring

/-- **One component**: `|∫ wΛ| ≤ m|α|A`. -/
theorem lam_one {m : ℝ} (hm : 0 ≤ m) (hab : a ≤ b) (hw : ContinuousOn w (Icc a b)) (hA : 0 ≤ A)
    (hwA : ∫ x in a..b, rho x * w x ^ 2 ≤ A ^ 2)
    (h0 : IntervalIntegrable L0 volume a b ∧ IntervalIntegrable (fun x => L0 x ^ 2 / rho x) volume a b ∧
      ∫ x in a..b, L0 x ^ 2 / rho x ≤ (m * al) ^ 2) :
    |∫ x in a..b, w x * L0 x| ≤ m * (|al| * A) := by
  obtain ⟨c0, i0, b0⟩ := h0
  have hs := sq_integral_le hab hw c0 i0
  have hwA0 : 0 ≤ ∫ x in a..b, rho x * w x ^ 2 :=
    intervalIntegral.integral_nonneg hab fun x _ => mul_nonneg (rho_pos x).le (sq_nonneg _)
  have hL0 : 0 ≤ ∫ x in a..b, L0 x ^ 2 / rho x :=
    intervalIntegral.integral_nonneg hab fun x _ => div_nonneg (sq_nonneg _) (rho_pos x).le
  have h2 : (∫ x in a..b, w x * L0 x) ^ 2 ≤ (m * (|al| * A)) ^ 2 := by
    calc _ ≤ _ := hs
      _ ≤ A ^ 2 * (m * al) ^ 2 := mul_le_mul hwA b0 hL0 (sq_nonneg A)
      _ = (m * (|al| * A)) ^ 2 := by rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
  have h3 := sq_le_sq.1 h2
  rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ m * (|al| * A))] at h3

end lin

end CWFlow.Hairclip.ModM
