import CWFlow.Hairclip.SAD1.PW1L4Gen

/-!
# D1_L2 fork C1: the generic localised `L⁴` identity at level 2 (Lemma A:lem:L(iii) of `SA:`), split form

Records `writeup/lean_wp/D1_L2/` (`LOG_C1.md`). New file. Pure analysis on one interval `[a, b]`. Level 2 has two `L⁴`
groups sharing one identity `X² = ∫ φ z₂⁴ = −∫ φ′ z₁ z₂³ − 3∫ φ z₁ z₂² z₃`, so the level-1 `PW1.l4_gen` is split:

* `l4_X`: `√(∫ φ z₂⁴) ≤ 3‖m z₃‖_φ + ‖k₁ m z₂‖ + ‖k₂ m z₂‖` (same hypotheses as `PW1.l4_gen` without the class weight);
* `l4_cls`: `∫ φ W z₂² |y| ≤ ‖W y‖_φ · √(∫ φ z₂⁴)` (Cauchy–Schwarz; group `r = 2`: `y = z₂`, group `r = 3`: `y = z₃`);
* `alloc_am`: AM–GM with one constant per product (no Young against `z₄`: `n = 4` does not occur in the `L⁴` products)
  `√P(3√Q + √R₁ + √R₂) ≤ (3a/2 + b/2 + e/2)P + 3Q/(2a) + R₁/(2b) + R₂/(2e)`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW2.C1

/-- **The identity part of the localised `L⁴` bound.** -/
theorem l4_X {a b : ℝ} {φ φd z1 z2 z3 m k1 k2 : ℝ → ℝ} (hab : a ≤ b)
    (hφd : ∀ s ∈ Ioo a b, HasDerivAt φ (φd s) s) (hφc : ContinuousOn φ (Icc a b))
    (hφdc : ContinuousOn φd (Icc a b)) (hφ0 : ∀ s, 0 ≤ φ s) (hφa : φ a = 0) (hφb : φ b = 0)
    (hz1c : ContinuousOn z1 (Icc a b)) (hz2c : ContinuousOn z2 (Icc a b)) (hz3c : ContinuousOn z3 (Icc a b))
    (hz1d : ∀ s ∈ Ioo a b, HasDerivAt z1 (z2 s) s) (hz2d : ∀ s ∈ Ioo a b, HasDerivAt z2 (z3 s) s)
    (hm : ∀ s ∈ Ioo a b, |z1 s| ≤ m s) (hm0 : ∀ s, 0 ≤ m s)
    (hk : ∀ s ∈ Ioo a b, |φd s| ≤ √(φ s) * (k1 s + k2 s)) (hk1 : ∀ s, 0 ≤ k1 s) (hk2 : ∀ s, 0 ≤ k2 s)
    (i1 : IntervalIntegrable (fun s => φ s * m s ^ 2 * z3 s ^ 2) volume a b)
    (i2 : IntervalIntegrable (fun s => φ s * m s * z2 s ^ 2 * |z3 s|) volume a b)
    (i3 : IntervalIntegrable (fun s => k1 s ^ 2 * m s ^ 2 * z2 s ^ 2) volume a b)
    (i4 : IntervalIntegrable (fun s => √(φ s) * k1 s * m s * |z2 s| ^ 3) volume a b)
    (i5 : IntervalIntegrable (fun s => k2 s ^ 2 * m s ^ 2 * z2 s ^ 2) volume a b)
    (i6 : IntervalIntegrable (fun s => √(φ s) * k2 s * m s * |z2 s| ^ 3) volume a b) :
    √(∫ s in a..b, φ s * z2 s ^ 4)
      ≤ 3 * √(∫ s in a..b, φ s * m s ^ 2 * z3 s ^ 2)
        + √(∫ s in a..b, k1 s ^ 2 * m s ^ 2 * z2 s ^ 2) + √(∫ s in a..b, k2 s ^ 2 * m s ^ 2 * z2 s ^ 2) := by
  have sq : ∀ s, √(φ s) * √(φ s) = φ s := fun s => Real.mul_self_sqrt (hφ0 s)
  have sqp : ∀ s, √(φ s) ^ 2 = φ s := fun s => Real.sq_sqrt (hφ0 s)
  have cF' : ContinuousOn (fun s => φd s * z1 s * z2 s ^ 3 + φ s * z2 s ^ 4 + 3 * φ s * z1 s * z2 s ^ 2 * z3 s)
      (Icc a b) := by fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (f := fun s => φ s * z1 s * z2 s ^ 3) (by fun_prop) (fun s hs => by
      have := ((hφd s hs).mul (hz1d s hs)).mul ((hz2d s hs).pow 3)
      simp only [show (3 : ℕ) - 1 = 2 from rfl, Nat.cast_ofNat] at this
      exact this.congr_deriv (by simp only [Pi.pow_apply, Pi.mul_apply]; ring)) (cF'.intervalIntegrable_of_Icc hab)
  simp only [hφa, hφb, zero_mul, sub_zero] at hFTC
  have c4 : ContinuousOn (fun s => φ s * z2 s ^ 4) (Icc a b) := by fun_prop
  have cA : ContinuousOn (fun s => -(φd s * z1 s * z2 s ^ 3) - 3 * (φ s * z1 s * z2 s ^ 2 * z3 s)) (Icc a b) := by
    fun_prop
  have hid : (∫ s in a..b, φ s * z2 s ^ 4)
      = ∫ s in a..b, (-(φd s * z1 s * z2 s ^ 3) - 3 * (φ s * z1 s * z2 s ^ 2 * z3 s)) := by
    have e : (fun s => -(φd s * z1 s * z2 s ^ 3) - 3 * (φ s * z1 s * z2 s ^ 2 * z3 s))
        = fun s => φ s * z2 s ^ 4 - (φd s * z1 s * z2 s ^ 3 + φ s * z2 s ^ 4 + 3 * φ s * z1 s * z2 s ^ 2 * z3 s) := by
      funext s; ring
    rw [e, intervalIntegral.integral_sub (c4.intervalIntegrable_of_Icc hab) (cF'.intervalIntegrable_of_Icc hab), hFTC]
    ring
  have iR : IntervalIntegrable (fun s => (√(φ s) * k1 s * m s * |z2 s| ^ 3 + √(φ s) * k2 s * m s * |z2 s| ^ 3)
      + 3 * (φ s * m s * z2 s ^ 2 * |z3 s|)) volume a b := (i4.add i6).add (i2.const_mul 3)
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hab (cA.intervalIntegrable_of_Icc hab) iR
    (fun s hs => by
      have hp := Real.sqrt_nonneg (φ s); have hm' := hm s hs; have hk' := hk s hs
      have h1 : -(φd s * z1 s * z2 s ^ 3) ≤ |φd s| * |z1 s| * |z2 s| ^ 3 := by
        have := neg_abs_le (φd s * z1 s * z2 s ^ 3); rw [abs_mul, abs_mul, abs_pow] at this; linarith
      have h2 : |φd s| * |z1 s| * |z2 s| ^ 3 ≤ √(φ s) * (k1 s + k2 s) * m s * |z2 s| ^ 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hk' hm' (abs_nonneg _)
          (mul_nonneg hp (add_nonneg (hk1 s) (hk2 s)))) (by positivity)
      have h3 : -(φ s * z1 s * z2 s ^ 2 * z3 s) ≤ φ s * m s * z2 s ^ 2 * |z3 s| := by
        have := neg_abs_le (φ s * z1 s * z2 s ^ 2 * z3 s)
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hφ0 s), abs_of_nonneg (sq_nonneg (z2 s))] at this
        have : φ s * |z1 s| * z2 s ^ 2 * |z3 s| ≤ φ s * m s * z2 s ^ 2 * |z3 s| := by
          have := mul_le_mul_of_nonneg_left hm' (hφ0 s)
          have := mul_le_mul_of_nonneg_right this (mul_nonneg (sq_nonneg (z2 s)) (abs_nonneg (z3 s)))
          linarith
        linarith
      nlinarith)
  rw [← hid, intervalIntegral.integral_add (i4.add i6) (i2.const_mul 3),
    intervalIntegral.integral_add i4 i6, intervalIntegral.integral_const_mul] at hmono
  set X2 := ∫ s in a..b, φ s * z2 s ^ 4 with hX2
  have iX : IntervalIntegrable (fun s => (√(φ s) * z2 s ^ 2) ^ 2) volume a b := by
    have e : (fun s => (√(φ s) * z2 s ^ 2) ^ 2) = fun s => φ s * z2 s ^ 4 := by funext s; rw [mul_pow, sqp]; ring
    rw [e]; exact c4.intervalIntegrable_of_Icc hab
  have eX : (∫ s in a..b, (√(φ s) * z2 s ^ 2) ^ 2) = X2 := by
    congr 1; funext s; rw [mul_pow, sqp]; ring
  have CS : ∀ {g : ℝ → ℝ} {G GG : ℝ → ℝ}, (∀ s, |(√(φ s) * z2 s ^ 2) * g s| = G s) → (∀ s, g s ^ 2 = GG s) →
      IntervalIntegrable G volume a b → IntervalIntegrable GG volume a b →
      (∫ s in a..b, G s) ≤ √X2 * √(∫ s in a..b, GG s) := by
    intro g G GG hG hGG iG iGG
    have e1 : (fun s => |(√(φ s) * z2 s ^ 2) * g s|) = G := funext hG
    have e2 : (fun s => g s ^ 2) = GG := funext hGG
    have := PW1.cs_ii (f := fun s => √(φ s) * z2 s ^ 2) (g := g) hab iX (by rw [e2]; exact iGG) (by rw [e1]; exact iG)
    rw [e1, e2, eX] at this; exact this
  have cs1 := CS (g := fun s => √(φ s) * m s * |z3 s|) (G := fun s => φ s * m s * z2 s ^ 2 * |z3 s|)
    (GG := fun s => φ s * m s ^ 2 * z3 s ^ 2)
    (fun s => by
      have := hm0 s
      rw [abs_of_nonneg (by positivity)]
      calc √(φ s) * z2 s ^ 2 * (√(φ s) * m s * |z3 s|) = (√(φ s) * √(φ s)) * m s * z2 s ^ 2 * |z3 s| := by ring
        _ = _ := by rw [sq s])
    (fun s => by rw [mul_pow, mul_pow, sqp, sq_abs]) i2 i1
  have cs2 := CS (g := fun s => k1 s * m s * |z2 s|) (G := fun s => √(φ s) * k1 s * m s * |z2 s| ^ 3)
    (GG := fun s => k1 s ^ 2 * m s ^ 2 * z2 s ^ 2)
    (fun s => by
      have := hk1 s; have := hm0 s; rw [abs_of_nonneg (by positivity), ← sq_abs (z2 s)]; ring)
    (fun s => by rw [mul_pow, mul_pow, sq_abs]) i4 i3
  have cs3 := CS (g := fun s => k2 s * m s * |z2 s|) (G := fun s => √(φ s) * k2 s * m s * |z2 s| ^ 3)
    (GG := fun s => k2 s ^ 2 * m s ^ 2 * z2 s ^ 2)
    (fun s => by
      have := hk2 s; have := hm0 s; rw [abs_of_nonneg (by positivity), ← sq_abs (z2 s)]; ring)
    (fun s => by rw [mul_pow, mul_pow, sq_abs]) i6 i5
  set Q := √(∫ s in a..b, φ s * m s ^ 2 * z3 s ^ 2)
  set R1 := √(∫ s in a..b, k1 s ^ 2 * m s ^ 2 * z2 s ^ 2)
  set R2 := √(∫ s in a..b, k2 s ^ 2 * m s ^ 2 * z2 s ^ 2)
  have hX0 : 0 ≤ X2 := intervalIntegral.integral_nonneg hab fun s _ => mul_nonneg (hφ0 s) (by positivity)
  have hsX := Real.sq_sqrt hX0
  have hQ := Real.sqrt_nonneg (∫ s in a..b, φ s * m s ^ 2 * z3 s ^ 2)
  have hR1 := Real.sqrt_nonneg (∫ s in a..b, k1 s ^ 2 * m s ^ 2 * z2 s ^ 2)
  have hR2 := Real.sqrt_nonneg (∫ s in a..b, k2 s ^ 2 * m s ^ 2 * z2 s ^ 2)
  have hXX : √X2 * √X2 ≤ √X2 * (3 * Q + R1 + R2) := by nlinarith
  rcases (Real.sqrt_nonneg X2).lt_or_eq with hp | hz
  · exact le_of_mul_le_mul_left hXX hp
  · rw [← hz]; positivity

/-- **The class bound** (Cauchy–Schwarz): `∫ φ W z₂² |y| ≤ ‖W y‖_φ · √(∫ φ z₂⁴)`. -/
theorem l4_cls {a b : ℝ} {φ z2 y W : ℝ → ℝ} (hab : a ≤ b) (hφ0 : ∀ s, 0 ≤ φ s) (hW0 : ∀ s, 0 ≤ W s)
    (i4 : IntervalIntegrable (fun s => φ s * z2 s ^ 4) volume a b)
    (i7 : IntervalIntegrable (fun s => φ s * W s ^ 2 * y s ^ 2) volume a b)
    (i8 : IntervalIntegrable (fun s => φ s * W s * (z2 s ^ 2 * |y s|)) volume a b) :
    (∫ s in a..b, φ s * W s * (z2 s ^ 2 * |y s|))
      ≤ √(∫ s in a..b, φ s * W s ^ 2 * y s ^ 2) * √(∫ s in a..b, φ s * z2 s ^ 4) := by
  have sq : ∀ s, √(φ s) * √(φ s) = φ s := fun s => Real.mul_self_sqrt (hφ0 s)
  have sqp : ∀ s, √(φ s) ^ 2 = φ s := fun s => Real.sq_sqrt (hφ0 s)
  have e1 : (fun s => |(√(φ s) * W s * |y s|) * (√(φ s) * z2 s ^ 2)|) = fun s => φ s * W s * (z2 s ^ 2 * |y s|) := by
    funext s; have := hW0 s; rw [abs_of_nonneg (by positivity)]
    calc √(φ s) * W s * |y s| * (√(φ s) * z2 s ^ 2) = (√(φ s) * √(φ s)) * W s * (z2 s ^ 2 * |y s|) := by ring
      _ = _ := by rw [sq s]
  have e2 : (fun s => (√(φ s) * W s * |y s|) ^ 2) = fun s => φ s * W s ^ 2 * y s ^ 2 := by
    funext s; rw [mul_pow, mul_pow, sqp, sq_abs]
  have e3 : (fun s => (√(φ s) * z2 s ^ 2) ^ 2) = fun s => φ s * z2 s ^ 4 := by
    funext s; rw [mul_pow, sqp]; ring
  have := PW1.cs_ii (f := fun s => √(φ s) * W s * |y s|) (g := fun s => √(φ s) * z2 s ^ 2) hab
    (by rw [e2]; exact i7) (by rw [e3]; exact i4) (by rw [e1]; exact i8)
  rw [e1, e2, e3] at this; exact this

/-- **The AM–GM allocation** of one class (one constant per product, `SA:` Lemma A:lem:L(iii)). -/
theorem alloc_am {P Q R1 R2 a b e : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR1 : 0 ≤ R1) (hR2 : 0 ≤ R2)
    (ha : 0 < a) (hb : 0 < b) (he : 0 < e) :
    √P * (3 * √Q + √R1 + √R2) ≤ (3 * a / 2 + b / 2 + e / 2) * P + 3 / (2 * a) * Q + R1 / (2 * b) + R2 / (2 * e) := by
  have sP := Real.sq_sqrt hP; have sQ := Real.sq_sqrt hQ; have sR1 := Real.sq_sqrt hR1; have sR2 := Real.sq_sqrt hR2
  have y1 := Toolkit.mul_le_young (√P) (√Q) ha
  have y2 := Toolkit.mul_le_young (√P) (√R1) hb
  have y3 := Toolkit.mul_le_young (√P) (√R2) he
  rw [sP, sQ] at y1; rw [sP, sR1] at y2; rw [sP, sR2] at y3
  have e0 : √P * (3 * √Q + √R1 + √R2) = 3 * (√P * √Q) + √P * √R1 + √P * √R2 := by ring
  rw [e0]
  have : 3 / (2 * a) * Q = 3 * (1 / (2 * a) * Q) := by ring
  have : R1 / (2 * b) = 1 / (2 * b) * R1 := by ring
  have : R2 / (2 * e) = 1 / (2 * e) * R2 := by ring
  nlinarith

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.C1.l4_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms l4_X
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.C1.l4_cls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms l4_cls
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.C1.alloc_am' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms alloc_am

end CWFlow.Hairclip.Step3.SA.D1.PW2.C1
