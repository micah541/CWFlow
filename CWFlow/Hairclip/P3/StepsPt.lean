import CWFlow.Hairclip.P3.Energy

/-!
# WP-27, Steps 4–6 of Proposition 1 (l.74–106): the pointwise estimates

Pure real inequalities, applied at each `(t, x)` in `Steps.lean`. `F n` stands for `φ_n(t, x)`, `e` for `η(x)`.
* `step4_pt` (`j = 0`, l.74–76), `step5_pt` (`j = 1`, l.78–84, all but the `φ_2²φ_1` term), `step6_pt` (`m ≥ 2`,
  l.86–105). In Step 6 every monomial `φ_iφ_kφ_l` of `Q_m` (`i + k + l = m + 2`) is bounded by the four cases of
  l.99–103 (`mono_sorted`), after sorting (`mono_any`), and summed over the list `Q_m` (`qsum_le`).
-/

open Set Real Finset

noncomputable section

namespace CWFlow.Hairclip.P3

theorem sq_le_of_abs_le {x K : ℝ} (h : |x| ≤ K) : x ^ 2 ≤ K ^ 2 := by
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2

theorem two_mul_le_sq_add (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (x - y)]

/-- Young with weight `θ > 0`: `2cXY ≤ θX² + c²Y²/θ`. -/
theorem young_w (c X Y : ℝ) {θ : ℝ} (hθ : 0 < θ) : 2 * c * X * Y ≤ θ * X ^ 2 + c ^ 2 / θ * Y ^ 2 := by
  have : 0 ≤ (θ * X - c * Y) ^ 2 / θ := div_nonneg (sq_nonneg _) hθ.le
  have e : (θ * X - c * Y) ^ 2 / θ = θ * X ^ 2 - 2 * c * X * Y + c ^ 2 / θ * Y ^ 2 := by field_simp; ring
  linarith

section
variable {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1)
include he0 he1

theorem e4_le_one : e ^ 4 ≤ 1 := pow_le_one₀ he0 he1
theorem e2_le_one : e ^ 2 ≤ 1 := pow_le_one₀ he0 he1

/-- **Step 4** (l.74–76), pointwise. -/
theorem step4_pt {F0 F1 F2 c1 c2 Sg Kb : ℝ} (hSg : 0 ≤ Sg) (h0 : |F0| ≤ Kb) :
    -(3 / 2) * e ^ 4 * F2 ^ 2 + 16 * c1 ^ 2 * F1 ^ 2 + 4 * c2 ^ 2 * F0 ^ 2 + 2 * Sg * e ^ 4 * |F1 * F0 * F2| +
        2 * Sg * e ^ 4 * |F2 * F0 * F1| + 2 * e ^ 4 * F0 * ((-1 : ℝ) * F0 * F0 * F2) ≤
      -(e ^ 4 * F2 ^ 2) + (16 * c1 ^ 2 + 16 * (Sg * Kb) ^ 2) * F1 ^ 2 + (4 * c2 ^ 2 * Kb ^ 2 + 4 * (Kb ^ 3) ^ 2) := by
  have hKb : 0 ≤ Kb := (abs_nonneg _).trans h0
  have e4 := e4_le_one he0 he1; have e2 := e2_le_one he0 he1
  have hF0 : F0 ^ 2 ≤ Kb ^ 2 := sq_le_of_abs_le h0
  -- the two cubic cutoff terms
  have a1 : 2 * Sg * e ^ 4 * |F1 * F0 * F2| + 2 * Sg * e ^ 4 * |F2 * F0 * F1| ≤
      4 * (Sg * Kb) * (e ^ 2 * |F2|) * |F1| := by
    have : |F2 * F0 * F1| = |F1 * F0 * F2| := by ring_nf
    rw [this, abs_mul, abs_mul]
    have q : e ^ 4 * (|F1| * |F0| * |F2|) ≤ Kb * (e ^ 2 * |F2|) * |F1| := by
      have := mul_le_mul_of_nonneg_left h0 (show 0 ≤ e ^ 4 * |F1| * |F2| by positivity)
      have h2 : e ^ 4 * |F1| * |F2| * Kb ≤ e ^ 2 * |F1| * |F2| * Kb := by
        have : e ^ 4 ≤ e ^ 2 := pow_le_pow_of_le_one he0 he1 (by norm_num)
        have := mul_le_mul_of_nonneg_right this (show 0 ≤ |F1| * |F2| * Kb by positivity)
        linarith
      nlinarith
    nlinarith
  have a2 := young4 (Sg * Kb) (e ^ 2 * |F2|) |F1|
  -- the `Q_0` term
  have b1 : 2 * e ^ 4 * F0 * ((-1 : ℝ) * F0 * F0 * F2) ≤ 2 * Kb ^ 3 * (e ^ 2 * |F2|) * 1 := by
    have : 2 * e ^ 4 * F0 * ((-1 : ℝ) * F0 * F0 * F2) ≤ 2 * e ^ 4 * (|F0| ^ 3 * |F2|) := by
      have := neg_abs_le (F0 ^ 3 * F2)
      rw [abs_mul, abs_pow] at this
      nlinarith [pow_nonneg he0 4]
    have h3 : |F0| ^ 3 ≤ Kb ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h0 3
    have : e ^ 4 * (|F0| ^ 3 * |F2|) ≤ e ^ 2 * (Kb ^ 3 * |F2|) := by
      have : e ^ 4 ≤ e ^ 2 := pow_le_pow_of_le_one he0 he1 (by norm_num)
      exact mul_le_mul this (mul_le_mul_of_nonneg_right h3 (abs_nonneg _)) (by positivity) (by positivity)
    nlinarith
  have b2 := young2 (Kb ^ 3) (e ^ 2 * |F2|) 1
  have s5 : (e ^ 2 * |F2|) ^ 2 = e ^ 4 * F2 ^ 2 := by rw [mul_pow, sq_abs]; ring
  have s6 : |F1| ^ 2 = F1 ^ 2 := sq_abs F1
  have hc2 : 4 * c2 ^ 2 * F0 ^ 2 ≤ 4 * c2 ^ 2 * Kb ^ 2 := by nlinarith [sq_nonneg c2]
  rw [s5] at a2 b2; rw [s6] at a2
  linarith

end

section
variable {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1)
include he0 he1

/-- **Step 5** (l.78–84), pointwise: everything except the term `2Σ η⁴ φ_2² |φ_1|`, which is integrated in
`Steps.lean` with `sob_cpt`. `Q_1 = −φ_1φ_0φ_2 − φ_0φ_1φ_2 − φ_0φ_0φ_3 − φ_0φ_2φ_1`. -/
theorem step5_pt {F0 F1 F2 F3 c1 c2 Sg Kb s1 : ℝ} (hSg : 0 ≤ Sg) (h0 : |F0| ≤ Kb) (h1 : F1 ^ 2 ≤ s1) :
    -(3 / 2) * e ^ 4 * F3 ^ 2 + 16 * c1 ^ 2 * F2 ^ 2 + 4 * c2 ^ 2 * F1 ^ 2 + 2 * Sg * e ^ 4 * |F1 * F1 * F3| +
        2 * Sg * e ^ 4 * |F2 * F1 * F2| + 2 * e ^ 4 * F1 * ((-1 : ℝ) * F1 * F0 * F2 + ((-1 : ℝ) * F0 * F1 * F2 +
          ((-1 : ℝ) * F0 * F0 * F3 + (-1 : ℝ) * F0 * F2 * F1))) ≤
      -(5 / 4) * (e ^ 4 * F3 ^ 2) + 2 * Sg * e ^ 4 * |F2 * F1 * F2| +
        (16 * c1 ^ 2 * F2 ^ 2 + 4 * c2 ^ 2 * F1 ^ 2 + 8 * Sg ^ 2 * s1 * F1 ^ 2 + 3 * Kb * (s1 * F1 ^ 2 + F2 ^ 2) +
          8 * Kb ^ 4 * F1 ^ 2) := by
  have hKb : 0 ≤ Kb := (abs_nonneg _).trans h0
  have e4 := e4_le_one he0 he1
  have e4le : e ^ 4 ≤ e ^ 2 := pow_le_pow_of_le_one he0 he1 (by norm_num)
  have hF14 : F1 ^ 2 * F1 ^ 2 ≤ s1 * F1 ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have s5 : (e ^ 2 * |F3|) ^ 2 = e ^ 4 * F3 ^ 2 := by rw [mul_pow, sq_abs]; ring
  -- term a
  have a1 : 2 * Sg * e ^ 4 * |F1 * F1 * F3| ≤ e ^ 4 * F3 ^ 2 / 8 + 8 * Sg ^ 2 * (s1 * F1 ^ 2) := by
    have y := young_w Sg (e ^ 2 * |F3|) (e ^ 2 * F1 ^ 2) (show (0 : ℝ) < 1 / 8 by norm_num)
    have : |F1 * F1 * F3| = F1 ^ 2 * |F3| := by rw [abs_mul, abs_mul_self, sq]
    rw [this, s5] at *
    have hY : (e ^ 2 * F1 ^ 2) ^ 2 ≤ s1 * F1 ^ 2 := by
      have : (e ^ 2 * F1 ^ 2) ^ 2 = e ^ 4 * (F1 ^ 2 * F1 ^ 2) := by ring
      rw [this]; nlinarith [mul_nonneg (pow_nonneg he0 4) (mul_nonneg (sq_nonneg F1) (sq_nonneg F1)),
        sq_nonneg F1, mul_le_mul_of_nonneg_right e4 (mul_nonneg (sq_nonneg F1) (sq_nonneg F1))]
    have : 2 * Sg * e ^ 4 * (F1 ^ 2 * |F3|) = 2 * Sg * (e ^ 2 * |F3|) * (e ^ 2 * F1 ^ 2) := by ring
    rw [this]
    have : Sg ^ 2 / (1 / 8) * (e ^ 2 * F1 ^ 2) ^ 2 ≤ 8 * Sg ^ 2 * (s1 * F1 ^ 2) := by
      rw [show Sg ^ 2 / (1 / 8) = 8 * Sg ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left hY (by positivity)
    linarith
  -- the `Q_1` terms
  have q1 : 2 * e ^ 4 * F1 * ((-1 : ℝ) * F1 * F0 * F2 + (-1 : ℝ) * F0 * F1 * F2 + (-1 : ℝ) * F0 * F2 * F1) ≤
      3 * Kb * (s1 * F1 ^ 2 + F2 ^ 2) := by
    have : 2 * e ^ 4 * F1 * ((-1 : ℝ) * F1 * F0 * F2 + (-1 : ℝ) * F0 * F1 * F2 + (-1 : ℝ) * F0 * F2 * F1) =
        -(6 * e ^ 4 * (F0 * (F1 ^ 2 * F2))) := by ring
    rw [this]
    have b : -(F0 * (F1 ^ 2 * F2)) ≤ Kb * (F1 ^ 2 * |F2|) := by
      have := neg_abs_le (F0 * (F1 ^ 2 * F2))
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg F1)] at this
      have := mul_le_mul_of_nonneg_right h0 (show 0 ≤ F1 ^ 2 * |F2| by positivity)
      linarith
    have c : 2 * (F1 ^ 2 * |F2|) ≤ F1 ^ 2 * F1 ^ 2 + F2 ^ 2 := by
      have := two_mul_le_sq_add (F1 ^ 2) |F2|; rw [sq_abs] at this; nlinarith
    have hpos : 0 ≤ Kb * (F1 ^ 2 * |F2|) := by positivity
    have : -(6 * e ^ 4 * (F0 * (F1 ^ 2 * F2))) ≤ 6 * (Kb * (F1 ^ 2 * |F2|)) := by
      have := mul_le_mul_of_nonneg_left b (show 0 ≤ 6 * e ^ 4 by positivity)
      have := mul_le_mul_of_nonneg_right e4 hpos
      nlinarith
    nlinarith
  have q2 : 2 * e ^ 4 * F1 * ((-1 : ℝ) * F0 * F0 * F3) ≤ e ^ 4 * F3 ^ 2 / 8 + 8 * Kb ^ 4 * F1 ^ 2 := by
    have y := young_w (Kb ^ 2) (e ^ 2 * |F3|) |F1| (show (0 : ℝ) < 1 / 8 by norm_num)
    rw [s5, sq_abs, show (Kb ^ 2) ^ 2 / (1 / 8) = 8 * Kb ^ 4 by ring] at y
    have : 2 * e ^ 4 * F1 * ((-1 : ℝ) * F0 * F0 * F3) ≤ 2 * Kb ^ 2 * (e ^ 2 * |F3|) * |F1| := by
      have hb := neg_abs_le (F0 ^ 2 * (F1 * F3))
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg F0)] at hb
      have hK2 : F0 ^ 2 ≤ Kb ^ 2 := sq_le_of_abs_le h0
      have : e ^ 4 * (F0 ^ 2 * (|F1| * |F3|)) ≤ e ^ 2 * (Kb ^ 2 * (|F1| * |F3|)) :=
        mul_le_mul e4le (mul_le_mul_of_nonneg_right hK2 (by positivity)) (by positivity) (by positivity)
      have : 2 * e ^ 4 * F1 * ((-1 : ℝ) * F0 * F0 * F3) = 2 * e ^ 4 * (-(F0 ^ 2 * (F1 * F3))) := by ring
      rw [this]
      nlinarith [pow_nonneg he0 4]
    linarith
  have e : 2 * e ^ 4 * F1 * ((-1 : ℝ) * F1 * F0 * F2 + ((-1 : ℝ) * F0 * F1 * F2 +
      ((-1 : ℝ) * F0 * F0 * F3 + (-1 : ℝ) * F0 * F2 * F1))) =
      2 * e ^ 4 * F1 * ((-1 : ℝ) * F1 * F0 * F2 + (-1 : ℝ) * F0 * F1 * F2 + (-1 : ℝ) * F0 * F2 * F1) +
        2 * e ^ 4 * F1 * ((-1 : ℝ) * F0 * F0 * F3) := by ring
  rw [e]
  linarith

end

/-! ## Step 6: the monomials of `Q_m` -/

section
variable {m : ℕ} {F : ℕ → ℝ} {e Kb s1 s2 Smax Sc δ : ℝ} (hm : 2 ≤ m) (he0 : 0 ≤ e) (he1 : e ≤ 1) (hδ : 0 < δ)
  (h0 : |F 0| ≤ Kb) (h1 : F 1 ^ 2 ≤ s1) (h2 : F 2 ^ 2 ≤ s2) (hmax : ∀ n, n ≤ m - 1 → F n ^ 2 ≤ Smax)
  (hsc : ∀ n, n ≤ m - 2 → F n ^ 2 ≤ Sc)
include hm he0 he1 hδ h0 h1 h2 hmax hsc

/-- The (uniform) coefficient of `η⁴φ_m²` in the monomial bound. -/
abbrev monoA (Kb s1 s2 δ : ℝ) : ℝ := Kb ^ 4 / δ + 2 * s1 + s2 + Kb ^ 2 + 1

/-- **The four cases of l.99–103**, sorted `i ≥ k ≥ l`, `i + k + l = m + 2`. -/
theorem mono_sorted {i k l : ℕ} (hs : i + k + l = m + 2) (hik : k ≤ i) (hkl : l ≤ k) :
    2 * e ^ 4 * |F m * F i * F k * F l| ≤ δ * e ^ 4 * F (m + 2) ^ 2 + monoA Kb s1 s2 δ * e ^ 4 * F m ^ 2 +
      (Kb ^ 2 * F (m + 1) ^ 2 + (∑ n ∈ range m, F n ^ 2) * Smax * Sc) := by
  have hKb : 0 ≤ Kb := (abs_nonneg _).trans h0
  have hs1 : 0 ≤ s1 := (sq_nonneg _).trans h1
  have hs2 : 0 ≤ s2 := (sq_nonneg _).trans h2
  have hSmax : 0 ≤ Smax := (sq_nonneg _).trans (hmax 0 (Nat.zero_le _))
  have hSc : 0 ≤ Sc := (sq_nonneg _).trans (hsc 0 (Nat.zero_le _))
  have e4 := e4_le_one he0 he1
  have hE4 : 0 ≤ e ^ 4 := by positivity
  have hsum : 0 ≤ ∑ n ∈ range m, F n ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hK2 : F 0 ^ 2 ≤ Kb ^ 2 := sq_le_of_abs_le h0
  have hFm : 0 ≤ e ^ 4 * F m ^ 2 := by positivity
  have hB0 : 0 ≤ Kb ^ 2 * F (m + 1) ^ 2 + (∑ n ∈ range m, F n ^ 2) * Smax * Sc := by positivity
  have hA0 : 0 ≤ Kb ^ 4 / δ := by positivity
  have hD0 : 0 ≤ δ * e ^ 4 * F (m + 2) ^ 2 := by positivity
  rcases (show i = m + 2 ∨ i = m + 1 ∨ i = m ∨ i ≤ m - 1 by omega) with hi | hi | hi | hi
  · -- i = m + 2, k = l = 0
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ l = 0 := by omega
    rw [hi]
    have y := young_w (F 0 ^ 2) (e ^ 2 * |F (m + 2)|) (e ^ 2 * |F m|) hδ
    have : 2 * e ^ 4 * |F m * F (m + 2) * F 0 * F 0| =
        2 * F 0 ^ 2 * (e ^ 2 * |F (m + 2)|) * (e ^ 2 * |F m|) := by
      rw [abs_mul, abs_mul, abs_mul, ← sq_abs (F 0)]; ring
    rw [this]
    have e1 : (e ^ 2 * |F (m + 2)|) ^ 2 = e ^ 4 * F (m + 2) ^ 2 := by rw [mul_pow, sq_abs]; ring
    have e2 : (e ^ 2 * |F m|) ^ 2 = e ^ 4 * F m ^ 2 := by rw [mul_pow, sq_abs]; ring
    rw [e1, e2] at y
    have h4 : (F 0 ^ 2) ^ 2 / δ ≤ Kb ^ 4 / δ := by
      apply div_le_div_of_nonneg_right _ hδ.le
      rw [show Kb ^ 4 = (Kb ^ 2) ^ 2 by ring]; exact pow_le_pow_left₀ (sq_nonneg _) hK2 2
    have h5 := mul_le_mul_of_nonneg_right h4 hFm
    have h6 : Kb ^ 4 / δ * (e ^ 4 * F m ^ 2) ≤ monoA Kb s1 s2 δ * e ^ 4 * F m ^ 2 := by
      have : Kb ^ 4 / δ ≤ monoA Kb s1 s2 δ := by simp only [monoA]; linarith [sq_nonneg Kb, hA0, hs1, hs2]
      have := mul_le_mul_of_nonneg_right this hFm; linarith
    linarith
  · -- i = m + 1, (k, l) = (1, 0)
    obtain ⟨rfl, rfl⟩ : k = 1 ∧ l = 0 := by omega
    rw [hi]
    have t := two_mul_le_sq_add (|F m| * |F 1|) (|F (m + 1)| * |F 0|)
    have e1 : (|F m| * |F 1|) ^ 2 = F m ^ 2 * F 1 ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
    have e2 : (|F (m + 1)| * |F 0|) ^ 2 = F (m + 1) ^ 2 * F 0 ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
    rw [e1, e2] at t
    have r : 2 * e ^ 4 * |F m * F (m + 1) * F 1 * F 0| =
        e ^ 4 * (2 * (|F m| * |F 1|) * (|F (m + 1)| * |F 0|)) := by
      rw [abs_mul, abs_mul, abs_mul]; ring
    rw [r]
    have t' := mul_le_mul_of_nonneg_left t hE4
    have b1 : e ^ 4 * (F m ^ 2 * F 1 ^ 2) ≤ s1 * (e ^ 4 * F m ^ 2) := by
      have := mul_le_mul_of_nonneg_left h1 hFm
      calc e ^ 4 * (F m ^ 2 * F 1 ^ 2) = e ^ 4 * F m ^ 2 * F 1 ^ 2 := by ring
        _ ≤ e ^ 4 * F m ^ 2 * s1 := this
        _ = _ := by ring
    have b2 : e ^ 4 * (F (m + 1) ^ 2 * F 0 ^ 2) ≤ Kb ^ 2 * F (m + 1) ^ 2 := by
      have q : F (m + 1) ^ 2 * F 0 ^ 2 ≤ F (m + 1) ^ 2 * Kb ^ 2 := mul_le_mul_of_nonneg_left hK2 (sq_nonneg _)
      have := mul_le_mul e4 q (by positivity) zero_le_one
      linarith
    have b3 : s1 * (e ^ 4 * F m ^ 2) ≤ monoA Kb s1 s2 δ * e ^ 4 * F m ^ 2 := by
      have : s1 ≤ monoA Kb s1 s2 δ := by simp only [monoA]; linarith [sq_nonneg Kb, hA0, hs1, hs2]
      have := mul_le_mul_of_nonneg_right this hFm; linarith
    have : 0 ≤ (∑ n ∈ range m, F n ^ 2) * Smax * Sc := by positivity
    have : e ^ 4 * (F m ^ 2 * F 1 ^ 2 + F (m + 1) ^ 2 * F 0 ^ 2) =
        e ^ 4 * (F m ^ 2 * F 1 ^ 2) + e ^ 4 * (F (m + 1) ^ 2 * F 0 ^ 2) := by ring
    linarith
  · -- i = m, k + l = 2
    rw [hi]
    rcases (show (k = 2 ∧ l = 0) ∨ (k = 1 ∧ l = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have t := two_mul_le_sq_add |F 2| |F 0|
      rw [sq_abs, sq_abs] at t
      have r : 2 * e ^ 4 * |F m * F m * F 2 * F 0| = e ^ 4 * |F m| ^ 2 * (2 * |F 2| * |F 0|) := by
        rw [abs_mul, abs_mul, abs_mul]; ring
      rw [r, sq_abs]
      have q := mul_le_mul_of_nonneg_left t hFm
      have q2 : F 2 ^ 2 + F 0 ^ 2 ≤ monoA Kb s1 s2 δ := by simp only [monoA]; linarith [sq_nonneg Kb, hA0, hs1, hs2]
      have q3 := mul_le_mul_of_nonneg_left q2 hFm
      calc e ^ 4 * F m ^ 2 * (2 * |F 2| * |F 0|) = e ^ 4 * F m ^ 2 * (2 * |F 2| * |F 0|) := rfl
        _ ≤ e ^ 4 * F m ^ 2 * (F 2 ^ 2 + F 0 ^ 2) := q
        _ ≤ e ^ 4 * F m ^ 2 * monoA Kb s1 s2 δ := q3
        _ ≤ _ := by
          have : e ^ 4 * F m ^ 2 * monoA Kb s1 s2 δ = monoA Kb s1 s2 δ * e ^ 4 * F m ^ 2 := by ring
          linarith
    · have r : 2 * e ^ 4 * |F m * F m * F 1 * F 1| = 2 * (e ^ 4 * |F m| ^ 2) * |F 1| ^ 2 := by
        rw [abs_mul, abs_mul, abs_mul]; ring
      rw [r, sq_abs, sq_abs]
      have q := mul_le_mul_of_nonneg_left h1 hFm
      have q2 : 2 * s1 ≤ monoA Kb s1 s2 δ := by simp only [monoA]; linarith [sq_nonneg Kb, hA0, hs1, hs2]
      have q3 := mul_le_mul_of_nonneg_left q2 hFm
      calc 2 * (e ^ 4 * F m ^ 2) * F 1 ^ 2 = 2 * (e ^ 4 * F m ^ 2 * F 1 ^ 2) := by ring
        _ ≤ 2 * (e ^ 4 * F m ^ 2 * s1) := by linarith
        _ = e ^ 4 * F m ^ 2 * (2 * s1) := by ring
        _ ≤ e ^ 4 * F m ^ 2 * monoA Kb s1 s2 δ := q3
        _ ≤ _ := by
          have : e ^ 4 * F m ^ 2 * monoA Kb s1 s2 δ = monoA Kb s1 s2 δ * e ^ 4 * F m ^ 2 := by ring
          linarith
  · -- i ≤ m − 1: then m ≥ 3, k ≤ m − 1, l ≤ m − 2
    have hk : k ≤ m - 1 := by omega
    have hl : l ≤ m - 2 := by omega
    have hiR : i ∈ range m := mem_range.2 (by omega)
    have hFi : F i ^ 2 ≤ ∑ n ∈ range m, F n ^ 2 :=
      single_le_sum (f := fun n => F n ^ 2) (fun _ _ => sq_nonneg _) hiR
    have hFk := hmax k hk
    have hFl := hsc l hl
    have t := two_mul_le_sq_add (e ^ 2 * |F m|) (e ^ 2 * (|F i| * |F k| * |F l|))
    have e1 : (e ^ 2 * |F m|) ^ 2 = e ^ 4 * F m ^ 2 := by rw [mul_pow, sq_abs]; ring
    have e2 : (e ^ 2 * (|F i| * |F k| * |F l|)) ^ 2 = e ^ 4 * (F i ^ 2 * F k ^ 2 * F l ^ 2) := by
      simp only [mul_pow, sq_abs]; ring
    rw [e1, e2] at t
    have r : 2 * e ^ 4 * |F m * F i * F k * F l| = 2 * (e ^ 2 * |F m|) * (e ^ 2 * (|F i| * |F k| * |F l|)) := by
      rw [abs_mul, abs_mul, abs_mul]; ring
    rw [r]
    have b : e ^ 4 * (F i ^ 2 * F k ^ 2 * F l ^ 2) ≤ (∑ n ∈ range m, F n ^ 2) * Smax * Sc := by
      have q := mul_le_mul (mul_le_mul hFi hFk (sq_nonneg _) hsum) hFl (sq_nonneg _) (by positivity)
      have := mul_le_mul e4 q (by positivity) zero_le_one
      linarith
    have b3 : e ^ 4 * F m ^ 2 ≤ monoA Kb s1 s2 δ * e ^ 4 * F m ^ 2 := by
      have : 1 ≤ monoA Kb s1 s2 δ := by simp only [monoA]; linarith [sq_nonneg Kb, hA0, hs1, hs2]
      have := mul_le_mul_of_nonneg_right this hFm; linarith
    have : 0 ≤ Kb ^ 2 * F (m + 1) ^ 2 := by positivity
    linarith

/-- The monomial bound for any order of `i, k, l`. -/
theorem mono_any {i k l : ℕ} (hs : i + k + l = m + 2) :
    2 * e ^ 4 * |F m * F i * F k * F l| ≤ δ * e ^ 4 * F (m + 2) ^ 2 + monoA Kb s1 s2 δ * e ^ 4 * F m ^ 2 +
      (Kb ^ 2 * F (m + 1) ^ 2 + (∑ n ∈ range m, F n ^ 2) * Smax * Sc) := by
  have ms := fun {i k l : ℕ} => @mono_sorted m F e Kb s1 s2 Smax Sc δ hm he0 he1 hδ h0 h1 h2 hmax hsc i k l
  rcases le_total k i with h1' | h1' <;> rcases le_total l k with h2' | h2' <;> rcases le_total l i with h3' | h3'
  all_goals first
    | exact ms hs h1' h2'
    | (rw [show F m * F i * F k * F l = F m * F i * F l * F k by ring]; exact ms (by omega) h3' h2')
    | (rw [show F m * F i * F k * F l = F m * F k * F i * F l by ring]; exact ms (by omega) h1' h3')
    | (rw [show F m * F i * F k * F l = F m * F k * F l * F i by ring]; exact ms (by omega) h2' h3')
    | (rw [show F m * F i * F k * F l = F m * F l * F i * F k by ring]; exact ms (by omega) h3' h1')
    | (rw [show F m * F i * F k * F l = F m * F l * F k * F i by ring]; exact ms (by omega) h2' h1')

end

/-- `Σ |c|` over a list of monomials. -/
def nabs (L : List Mono) : ℝ := (L.map fun mo => |(mo.1 : ℝ)|).sum

theorem nabs_nonneg (L : List Mono) : 0 ≤ nabs L := by
  induction L with
  | nil => simp [nabs]
  | cons m L ih => simp only [nabs, List.map_cons, List.sum_cons] at ih ⊢; positivity

/-- Summing the monomial bound over `Q_m` (any list of weight-`(m+2)` monomials). -/
theorem qsum_le {m : ℕ} {Φ : ℕ → ℝ × ℝ → ℝ} {q : ℝ × ℝ} {e R : ℝ} (L : List Mono)
    (hL : ∀ mo ∈ L, mo.2.1 + mo.2.2.1 + mo.2.2.2 = m + 2)
    (hR : ∀ i k l : ℕ, i + k + l = m + 2 → 2 * e ^ 4 * |Φ m q * Φ i q * Φ k q * Φ l q| ≤ R) :
    2 * e ^ 4 * Φ m q * qev Φ L q ≤ nabs L * R := by
  induction L with
  | nil => simp [qev, nabs]
  | cons mo L ih =>
    rw [qev_cons]
    have h1 := hR mo.2.1 mo.2.2.1 mo.2.2.2 (hL mo (List.mem_cons_self ..))
    have h2 := ih (fun mo' h => hL mo' (List.mem_cons_of_mem _ h))
    have hR0 : 0 ≤ R := (by positivity : (0:ℝ) ≤ 2 * e ^ 4 * |Φ m q * Φ 0 q * Φ 0 q * Φ (m + 2) q|).trans
      (hR 0 0 (m + 2) (by omega))
    have : 2 * e ^ 4 * Φ m q * ((mo.1 : ℝ) * Φ mo.2.1 q * Φ mo.2.2.1 q * Φ mo.2.2.2 q) ≤ |(mo.1 : ℝ)| * R := by
      have : 2 * e ^ 4 * Φ m q * ((mo.1 : ℝ) * Φ mo.2.1 q * Φ mo.2.2.1 q * Φ mo.2.2.2 q) =
          (mo.1 : ℝ) * (2 * e ^ 4 * (Φ m q * Φ mo.2.1 q * Φ mo.2.2.1 q * Φ mo.2.2.2 q)) := by ring
      rw [this]
      calc _ ≤ |(mo.1 : ℝ) * (2 * e ^ 4 * (Φ m q * Φ mo.2.1 q * Φ mo.2.2.1 q * Φ mo.2.2.2 q))| := le_abs_self _
        _ = |(mo.1 : ℝ)| * (2 * e ^ 4 * |Φ m q * Φ mo.2.1 q * Φ mo.2.2.1 q * Φ mo.2.2.2 q|) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * e ^ 4)]
        _ ≤ |(mo.1 : ℝ)| * R := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    simp only [nabs, List.map_cons, List.sum_cons] at h2 ⊢
    nlinarith

/-- **Step 6** (l.86–105), pointwise, given a bound `2η⁴φ_m Q_m ≤ N(δ η⁴φ_{m+2}² + A₀ η⁴φ_m² + B₀)` with
`Nδ ≤ 1/8` (from `qsum_le` and `mono_any`). -/
theorem step6_pt {e Fm Fm1 Fm2 F1 F2 c1 c2 Sg s1 s2 Q N δ A0 B0 : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (hSg : 0 ≤ Sg)
    (h1 : F1 ^ 2 ≤ s1) (h2 : F2 ^ 2 ≤ s2) (hN : 0 ≤ N) (hNδ : N * δ ≤ 1 / 8)
    (hQ : 2 * e ^ 4 * Fm * Q ≤ N * (δ * e ^ 4 * Fm2 ^ 2 + A0 * e ^ 4 * Fm ^ 2 + B0)) :
    -(3 / 2) * e ^ 4 * Fm2 ^ 2 + 16 * c1 ^ 2 * Fm1 ^ 2 + 4 * c2 ^ 2 * Fm ^ 2 + 2 * Sg * e ^ 4 * |F1 * Fm * Fm2| +
        2 * Sg * e ^ 4 * |F2 * Fm * Fm1| + 2 * e ^ 4 * Fm * Q ≤
      -(e ^ 4 * Fm2 ^ 2) + (N * A0 + 8 * Sg ^ 2 * s1 + Sg * s2) * (e ^ 4 * Fm ^ 2) +
        (16 * c1 ^ 2 * Fm1 ^ 2 + 4 * c2 ^ 2 * Fm ^ 2 + N * B0 + Sg * Fm1 ^ 2) := by
  have e4 := e4_le_one he0 he1
  have hE4 : 0 ≤ e ^ 4 := by positivity
  have hD : 0 ≤ e ^ 4 * Fm2 ^ 2 := by positivity
  -- term A
  have tA : 2 * Sg * e ^ 4 * |F1 * Fm * Fm2| ≤ e ^ 4 * Fm2 ^ 2 / 8 + 8 * Sg ^ 2 * s1 * (e ^ 4 * Fm ^ 2) := by
    have y := young_w Sg (e ^ 2 * |Fm2|) (e ^ 2 * (|F1| * |Fm|)) (show (0 : ℝ) < 1 / 8 by norm_num)
    have r : 2 * Sg * e ^ 4 * |F1 * Fm * Fm2| = 2 * Sg * (e ^ 2 * |Fm2|) * (e ^ 2 * (|F1| * |Fm|)) := by
      rw [abs_mul, abs_mul]; ring
    have e1 : (e ^ 2 * |Fm2|) ^ 2 = e ^ 4 * Fm2 ^ 2 := by rw [mul_pow, sq_abs]; ring
    have e2 : (e ^ 2 * (|F1| * |Fm|)) ^ 2 = F1 ^ 2 * (e ^ 4 * Fm ^ 2) := by simp only [mul_pow, sq_abs]; ring
    rw [r]; rw [e1, e2, show Sg ^ 2 / (1 / 8) = 8 * Sg ^ 2 by ring] at y
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ e ^ 4 * Fm ^ 2))
      (by positivity : 0 ≤ 8 * Sg ^ 2)
    nlinarith
  -- term B
  have tB : 2 * Sg * e ^ 4 * |F2 * Fm * Fm1| ≤ Sg * s2 * (e ^ 4 * Fm ^ 2) + Sg * Fm1 ^ 2 := by
    have t := two_mul_le_sq_add (|F2| * |Fm|) |Fm1|
    have e2 : (|F2| * |Fm|) ^ 2 = F2 ^ 2 * Fm ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
    rw [e2, sq_abs] at t
    have r : 2 * Sg * e ^ 4 * |F2 * Fm * Fm1| = Sg * e ^ 4 * (2 * (|F2| * |Fm|) * |Fm1|) := by
      rw [abs_mul, abs_mul]; ring
    rw [r]
    have q1 := mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ Sg * e ^ 4)
    have q2 : Sg * e ^ 4 * (F2 ^ 2 * Fm ^ 2) ≤ Sg * s2 * (e ^ 4 * Fm ^ 2) := by
      have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ Sg * e ^ 4 * Fm ^ 2)
      nlinarith
    have q3 : Sg * e ^ 4 * Fm1 ^ 2 ≤ Sg * Fm1 ^ 2 := by
      have := mul_le_mul_of_nonneg_right e4 (by positivity : 0 ≤ Sg * Fm1 ^ 2); nlinarith
    nlinarith
  have tQ : N * (δ * e ^ 4 * Fm2 ^ 2) ≤ e ^ 4 * Fm2 ^ 2 / 8 := by
    have := mul_le_mul_of_nonneg_right hNδ hD; nlinarith
  have : N * (δ * e ^ 4 * Fm2 ^ 2 + A0 * e ^ 4 * Fm ^ 2 + B0) =
      N * (δ * e ^ 4 * Fm2 ^ 2) + N * A0 * (e ^ 4 * Fm ^ 2) + N * B0 := by ring
  rw [this] at hQ
  nlinarith

end CWFlow.Hairclip.P3
