import CWFlow.Hairclip.SAD1.PW1Spec

/-!
# D1_L1 unit C: the generic `L⁴` identity bound (Lemma A:lem:L(iii) of `SA:`)

Records `writeup/lean_wp/D1_L1/` (`LOG_C.md`). New file. Pure analysis on one interval `[a, b]`:

* `ii_sm`: `G·F` interval integrable for `F` continuous on `[a, b]` and `G` measurable and bounded (step functions);
* `cs_ii`: Cauchy–Schwarz `∫|fg| ≤ √∫f² √∫g²` under integrability;
* `l4_gen`: for a weight `φ ≥ 0`, `C¹` on `[a, b]`, vanishing at both ends, with `|φ′| ≤ √φ (k₁ + k₂)`, and jets
  `z₁′ = z₂`, `z₂′ = z₃`, `|z₁| ≤ m`: with `X² = ∫ φ z₂⁴ = −∫ φ′ z₁ z₂³ − 3∫ φ z₁ z₂² z₃` (integration by parts),
  `X ≤ 3‖m z₃‖_φ + ‖k₁ m z₂‖ + ‖k₂ m z₂‖`, hence `∫ φ W |z₂|³ ≤ ‖W z₂‖_φ · X`;
* `alloc3`: the AM–GM/Young allocation `√P(3√Q + √R₁ + √R₂) ≤ (9/(4d) + ε₁/2 + ε₂/2)P + dQ + R₁/(2ε₁) + R₂/(2ε₂)`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW1

theorem ii_sm {F G : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (hF : ContinuousOn F (Icc a b)) (hG : Measurable G)
    (hC : ∀ x, |G x| ≤ C) : IntervalIntegrable (fun x => G x * F x) volume a b := by
  have hi : IntervalIntegrable F volume a b := hF.intervalIntegrable_of_Icc hab
  have hb : ∀ μ : Measure ℝ, ∀ᵐ x ∂μ, ‖G x‖ ≤ C := fun μ => Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hC x
  exact ⟨hi.1.bdd_mul hG.aestronglyMeasurable (hb _), hi.2.bdd_mul hG.aestronglyMeasurable (hb _)⟩

theorem cs_ii {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable (fun x => f x ^ 2) volume a b) (hg : IntervalIntegrable (fun x => g x ^ 2) volume a b)
    (hfg : IntervalIntegrable (fun x => |f x * g x|) volume a b) :
    (∫ x in a..b, |f x * g x|) ≤ √(∫ x in a..b, f x ^ 2) * √(∫ x in a..b, g x ^ 2) := by
  have h := Toolkit.integral_W_abs_mul_le_of_ii (W := fun _ => (1 : ℝ)) hab (fun _ _ => zero_le_one)
    (by simpa using hf) (by simpa using hg) (by simpa using hfg)
  simpa [K6.wl2] using h

/-- **The generic localised `L⁴` bound.** -/
theorem l4_gen {a b : ℝ} {φ φd z1 z2 z3 m k1 k2 W : ℝ → ℝ} (hab : a ≤ b)
    (hφd : ∀ s ∈ Ioo a b, HasDerivAt φ (φd s) s) (hφc : ContinuousOn φ (Icc a b))
    (hφdc : ContinuousOn φd (Icc a b)) (hφ0 : ∀ s, 0 ≤ φ s) (hφa : φ a = 0) (hφb : φ b = 0)
    (hz1c : ContinuousOn z1 (Icc a b)) (hz2c : ContinuousOn z2 (Icc a b)) (hz3c : ContinuousOn z3 (Icc a b))
    (hz1d : ∀ s ∈ Ioo a b, HasDerivAt z1 (z2 s) s) (hz2d : ∀ s ∈ Ioo a b, HasDerivAt z2 (z3 s) s)
    (hm : ∀ s ∈ Ioo a b, |z1 s| ≤ m s) (hm0 : ∀ s, 0 ≤ m s)
    (hk : ∀ s ∈ Ioo a b, |φd s| ≤ √(φ s) * (k1 s + k2 s)) (hk1 : ∀ s, 0 ≤ k1 s) (hk2 : ∀ s, 0 ≤ k2 s)
    (hW0 : ∀ s, 0 ≤ W s)
    (i1 : IntervalIntegrable (fun s => φ s * m s ^ 2 * z3 s ^ 2) volume a b)
    (i2 : IntervalIntegrable (fun s => φ s * m s * z2 s ^ 2 * |z3 s|) volume a b)
    (i3 : IntervalIntegrable (fun s => k1 s ^ 2 * m s ^ 2 * z2 s ^ 2) volume a b)
    (i4 : IntervalIntegrable (fun s => √(φ s) * k1 s * m s * |z2 s| ^ 3) volume a b)
    (i5 : IntervalIntegrable (fun s => k2 s ^ 2 * m s ^ 2 * z2 s ^ 2) volume a b)
    (i6 : IntervalIntegrable (fun s => √(φ s) * k2 s * m s * |z2 s| ^ 3) volume a b)
    (i7 : IntervalIntegrable (fun s => φ s * W s ^ 2 * z2 s ^ 2) volume a b)
    (i8 : IntervalIntegrable (fun s => φ s * W s * |z2 s| ^ 3) volume a b) :
    (∫ s in a..b, φ s * W s * |z2 s| ^ 3)
      ≤ √(∫ s in a..b, φ s * W s ^ 2 * z2 s ^ 2) * (3 * √(∫ s in a..b, φ s * m s ^ 2 * z3 s ^ 2)
        + √(∫ s in a..b, k1 s ^ 2 * m s ^ 2 * z2 s ^ 2) + √(∫ s in a..b, k2 s ^ 2 * m s ^ 2 * z2 s ^ 2)) := by
  have sq : ∀ s, √(φ s) * √(φ s) = φ s := fun s => Real.mul_self_sqrt (hφ0 s)
  have sqp : ∀ s, √(φ s) ^ 2 = φ s := fun s => Real.sq_sqrt (hφ0 s)
  -- the identity `∫ φ z₂⁴ = ∫ (−φ′ z₁ z₂³ − 3 φ z₁ z₂² z₃)`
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
  -- pointwise bound and monotonicity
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
  -- Cauchy–Schwarz pieces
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
    have := cs_ii (f := fun s => √(φ s) * z2 s ^ 2) (g := g) hab iX (by rw [e2]; exact iGG) (by rw [e1]; exact iG)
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
  have hX : √X2 ≤ 3 * Q + R1 + R2 := by
    rcases (Real.sqrt_nonneg X2).lt_or_eq with hp | hz
    · exact le_of_mul_le_mul_left hXX hp
    · rw [← hz]; positivity
  -- the class
  have cs4 := CS (g := fun s => √(φ s) * W s * |z2 s|) (G := fun s => φ s * W s * |z2 s| ^ 3)
    (GG := fun s => φ s * W s ^ 2 * z2 s ^ 2)
    (fun s => by
      have := hW0 s; rw [abs_of_nonneg (by positivity)]
      calc √(φ s) * z2 s ^ 2 * (√(φ s) * W s * |z2 s|) = (√(φ s) * √(φ s)) * W s * (|z2 s| ^ 2 * |z2 s|) := by
            rw [sq_abs]; ring
        _ = _ := by rw [sq s]; ring)
    (fun s => by rw [mul_pow, mul_pow, sqp, sq_abs]) i8 i7
  calc _ ≤ √X2 * √(∫ s in a..b, φ s * W s ^ 2 * z2 s ^ 2) := cs4
    _ ≤ (3 * Q + R1 + R2) * √(∫ s in a..b, φ s * W s ^ 2 * z2 s ^ 2) :=
        mul_le_mul_of_nonneg_right hX (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- **The allocation** (one constant per product, `SA:` Lemma A:lem:L(iii)). -/
theorem alloc3 {P Q R1 R2 d e1 e2 : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR1 : 0 ≤ R1) (hR2 : 0 ≤ R2)
    (hd : 0 < d) (he1 : 0 < e1) (he2 : 0 < e2) :
    √P * (3 * √Q + √R1 + √R2) ≤ (9 / (4 * d) + e1 / 2 + e2 / 2) * P + d * Q + R1 / (2 * e1) + R2 / (2 * e2) := by
  have sP := Real.sq_sqrt hP; have sQ := Real.sq_sqrt hQ; have sR1 := Real.sq_sqrt hR1; have sR2 := Real.sq_sqrt hR2
  have y1 : 3 * (√P * √Q) ≤ d * √Q ^ 2 + 9 / (4 * d) * √P ^ 2 := by
    have h0 : 0 ≤ (2 * d * √Q - 3 * √P) ^ 2 / (4 * d) := by positivity
    have e : d * √Q ^ 2 + 9 / (4 * d) * √P ^ 2 - 3 * (√P * √Q) = (2 * d * √Q - 3 * √P) ^ 2 / (4 * d) := by
      field_simp; ring
    linarith
  have y2 := Toolkit.mul_le_young (√P) (√R1) he1
  have y3 := Toolkit.mul_le_young (√P) (√R2) he2
  rw [sP, sQ] at y1; rw [sP, sR1] at y2; rw [sP, sR2] at y3
  have e : √P * (3 * √Q + √R1 + √R2) = 3 * (√P * √Q) + √P * √R1 + √P * √R2 := by ring
  rw [e]
  have : R1 / (2 * e1) = 1 / (2 * e1) * R1 := by ring
  have : R2 / (2 * e2) = 1 / (2 * e2) * R2 := by ring
  nlinarith

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.l4_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms l4_gen
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.alloc3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms alloc3
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.ii_sm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ii_sm

end CWFlow.Hairclip.Step3.SA.D1.PW1
