import CWFlow.Hairclip.ModM.NlPairLin

/-!
# Review RM2 R-4: `lam_gram2` = `lam_gram` without the unused hypothesis `0 ≤ A`

Records: `writeup/lean_wp/UNITM_M6/`. `NlPairLin.lean` is left unchanged (new file instead of an edit); the proof is
the proof of `lam_gram`, which never used `hA`.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Toolkit CWFlow.Hairclip.K6 CWFlow.Hairclip.Step3 CWFlow.Hairclip.E02S

section lin

variable {a b A al : ℝ} {w L0 L1 : ℝ → ℝ}

/-- **The (a, b) Gram clause.** -/
theorem lam_gram2 {m0 m1 off : ℝ} (hoff0 : 0 ≤ off) (hab : a ≤ b) (hw : ContinuousOn w (Icc a b))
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

end lin

/-- info: 'CWFlow.Hairclip.ModM.lam_gram2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lam_gram2

end CWFlow.Hairclip.ModM
