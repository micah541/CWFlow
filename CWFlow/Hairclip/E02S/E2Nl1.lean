import CWFlow.Hairclip.E02S.E2D000
import CWFlow.Hairclip.GraphOpAlgebra
import CWFlow.Hairclip.K6.CLink

/-!
# WP20R, E2_nl unit E4 (part 1): the pointwise bound of `N(w)` by the coefficient tables

`N = c w⁗ + d₀₁₀w‴ + d₁₀₀w″ + d₂₀₀w″² + d₁₁₀w″w‴ + d₃₀₀w″³ + d₀₀₀` (`GraphOpAlgebra.NAt_eq`), the coefficients
evaluated as in `NumE02T` (`EIS.atB` at `ω = (w, w′)`), and `|d₀₀₀| ≤ K_{A0}|w| + K_{A1}|w′|` (unit E3,
`E2D000.d000_bound`, along the segment `t·(w, w′)`). With `|w″| ≤ s₂`:

  `|N| ≤ K_c|w⁗| + K₀₁₀|w‴| + K₁₀₀|w″| + K₂₀₀s₂|w″| + K₁₁₀s₂|w‴| + K₃₀₀s₂²|w″| + K_{A0}|w| + K_{A1}|w′|`  (`nl_pt`).
-/

open Set

noncomputable section

namespace CWFlow.Hairclip.E02S.E2N

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS

variable {S : Shrinker} {D : SlowData} {α : ℝ} {w : ℝ → ℝ} {x : ℝ}

/-- The pointwise table bound (right side of `nl_pt`). -/
def nlB (Kc K010 K100 K200 K110 K300 KA0 KA1 s2 : ℝ) (w0 w1 w2 w3 w4 : ℝ) : ℝ :=
  Kc * |w4| + K010 * |w3| + K100 * |w2| + K200 * s2 * |w2| + K110 * s2 * |w3| + K300 * s2 ^ 2 * |w2|
    + KA0 * |w0| + KA1 * |w1|

theorem nl_pt {Kc K010 K100 K200 K110 K300 KA0 KA1 s2 : ℝ}
    (hc : |atB S D cC α x (w x) (deriv w x)| ≤ Kc) (h010 : |atB S D d010C α x (w x) (deriv w x)| ≤ K010)
    (h100 : |atB S D d100C α x (w x) (deriv w x)| ≤ K100) (h200 : |atB S D d200C α x (w x) (deriv w x)| ≤ K200)
    (h110 : |atB S D d110C α x (w x) (deriv w x)| ≤ K110) (h300 : |atB S D d300C α x (w x) (deriv w x)| ≤ K300)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, |atB S D A0C α x (t * w x) (t * deriv w x)| ≤ KA0 ∧
      |atB S D A1C α x (t * w x) (t * deriv w x)| ≤ KA1)
    (hal : ∀ t ∈ Icc (0 : ℝ) 1, 1 - S.k x * (u0 D α x + t * w x) ≠ 0)
    (hs2 : |iteratedDeriv 2 w x| ≤ s2) :
    |NAt S D α w x| ≤ nlB Kc K010 K100 K200 K110 K300 KA0 KA1 s2 (w x) (deriv w x) (iteratedDeriv 2 w x)
      (iteratedDeriv 3 w x) (iteratedDeriv 4 w x) := by
  simp only [atB, cC, d010C, d100C, d200C, d110C, d300C, u0d, iteratedDeriv_zero, iteratedDeriv_one] at hc h010 h100 h200 h110 h300 hA
  have hd := d000_bound (k := S.k x) (m := S.m x) (p := S.p x) (q := S.q x) (a2 := iteratedDeriv 2 (u0 D α) x)
    (a3 := iteratedDeriv 3 (u0 D α) x) (a4 := iteratedDeriv 4 (u0 D α) x) (u0 := u0 D α x)
    (a1 := deriv (u0 D α) x) (w0 := w x) (w1 := deriv w x) hal hA
  rw [NAt_eq]
  simp only [cAt, NlowAt, Nlow]
  set W2 := iteratedDeriv 2 w x
  set W3 := iteratedDeriv 3 w x
  set W4 := iteratedDeriv 4 w x
  set c := cq (S.k x) (u0 D α x + w x) (deriv (u0 D α) x + deriv w x)
  set e010 := d010 (S.k x) (S.m x) (S.p x) (S.q x) (u0 D α x + w x) (deriv (u0 D α) x + deriv w x)
    (iteratedDeriv 2 (u0 D α) x)
  set e100 := d100 (S.k x) (S.m x) (S.p x) (S.q x) (u0 D α x + w x) (deriv (u0 D α) x + deriv w x)
    (iteratedDeriv 2 (u0 D α) x) (iteratedDeriv 3 (u0 D α) x)
  set e200 := d200 (S.k x) (S.m x) (S.p x) (S.q x) (u0 D α x + w x) (deriv (u0 D α) x + deriv w x)
    (iteratedDeriv 2 (u0 D α) x)
  set e110 := d110 (S.k x) (S.m x) (S.p x) (S.q x) (u0 D α x + w x) (deriv (u0 D α) x + deriv w x)
  set e300 := d300 (S.k x) (S.m x) (S.p x) (S.q x) (u0 D α x + w x) (deriv (u0 D α) x + deriv w x)
  set e000 := d000 (S.k x) (S.m x) (S.p x) (S.q x) (u0 D α x) (deriv (u0 D α) x) (iteratedDeriv 2 (u0 D α) x)
    (iteratedDeriv 3 (u0 D α) x) (iteratedDeriv 4 (u0 D α) x) (w x) (deriv w x)
  have z2 := abs_nonneg W2
  have z3 := abs_nonneg W3
  have z4 := abs_nonneg W4
  have hs0 : 0 ≤ s2 := z2.trans hs2
  have hc' : |c| ≤ Kc := by simpa only [c, K6.cq_eq] using hc
  have t1 : |c * W4| ≤ Kc * |W4| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc' z4
  have t2 : |e010 * W3| ≤ K010 * |W3| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h010 z3
  have t3 : |e100 * W2| ≤ K100 * |W2| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h100 z2
  have t4 : |e200 * W2 ^ 2| ≤ K200 * s2 * |W2| := by
    rw [abs_mul, abs_pow, sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul h200 hs2 z2 ((abs_nonneg _).trans h200)) z2
  have t5 : |e110 * W2 * W3| ≤ K110 * s2 * |W3| := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul h110 hs2 z2 ((abs_nonneg _).trans h110)) z3
  have t6 : |e300 * W2 ^ 3| ≤ K300 * s2 ^ 2 * |W2| := by
    rw [abs_mul, abs_pow, show |W2| ^ 3 = |W2| ^ 2 * |W2| by ring, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul h300 (pow_le_pow_left₀ z2 hs2 2) (by positivity)
      ((abs_nonneg _).trans h300)) z2
  unfold nlB
  calc |c * W4 + (e010 * W3 + e100 * W2 + e200 * W2 ^ 2 + e110 * W2 * W3 + e300 * W2 ^ 3 + e000)|
      ≤ |c * W4| + |e010 * W3| + |e100 * W2| + |e200 * W2 ^ 2| + |e110 * W2 * W3| + |e300 * W2 ^ 3| + |e000| := by
        have a1 := abs_add_le (c * W4) (e010 * W3 + e100 * W2 + e200 * W2 ^ 2 + e110 * W2 * W3 + e300 * W2 ^ 3 + e000)
        have a2 := abs_add_le (e010 * W3 + e100 * W2 + e200 * W2 ^ 2 + e110 * W2 * W3 + e300 * W2 ^ 3) e000
        have a3 := abs_add_le (e010 * W3 + e100 * W2 + e200 * W2 ^ 2 + e110 * W2 * W3) (e300 * W2 ^ 3)
        have a4 := abs_add_le (e010 * W3 + e100 * W2 + e200 * W2 ^ 2) (e110 * W2 * W3)
        have a5 := abs_add_le (e010 * W3 + e100 * W2) (e200 * W2 ^ 2)
        have a6 := abs_add_le (e010 * W3) (e100 * W2)
        linarith
    _ ≤ _ := by linarith

/-- info: 'CWFlow.Hairclip.E02S.E2N.nl_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nl_pt

end CWFlow.Hairclip.E02S.E2N
