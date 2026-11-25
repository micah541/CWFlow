import CWFlow.Hairclip.LemmaO.Defs

/-!
# Lemma O, Lemma 1 (coefficients) (WP-1)

Source `writeup/lemmaO/lemmaO.tex` l.44–61. For `|p| ≤ ¼`:
`a_min ≤ a ≤ 1`, `|a′| ≤ A₁ = r`, `|b| ≤ B₀ = ¾r`, `|b′| ≤ B₁ = 3`, `|c₁| ≤ 7/2 r`, `|c₂| ≤ 5/2 r`, `|c₃| ≤ 19`,
`|c₄| ≤ 27/2`, `r = (16/17)³`; the derivative formulas `a′, a″, b′, b″` and `c₁ = 2a′+2b`, `c₂ = a′+2b`,
`c₃ = a″+5b′`, `c₄ = b″`; and the identities (Gx), (Gxx) (l.54–55) in `HasDerivWithinAt` form, for any set `s`
(so they apply to derivatives on the closed cylinder).
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.LemmaO

private lemma s_pos (p : ℝ) : 0 < 1 + p ^ 2 := by positivity

private lemma hasDerivAt_s (p : ℝ) : HasDerivAt (fun p : ℝ => 1 + p ^ 2) (2 * p) p := by
  simpa using (hasDerivAt_pow 2 p).const_add 1

private lemma hasDerivAt_u (p : ℝ) : HasDerivAt (fun p : ℝ => (1 + p ^ 2)⁻¹) (-2 * p * (1 + p ^ 2)⁻¹ ^ 2) p := by
  have h := (hasDerivAt_s p).inv (s_pos p).ne'
  exact h.congr_deriv (by rw [div_eq_mul_inv, inv_pow]; ring)

/-- `d/dp (N(p) u^{k+1}) = N′ u^{k+1} − 2(k+1) p N u^{k+2}`, `u = s⁻¹`: the computation behind all coefficient
derivatives. -/
private lemma hasDerivAt_mul_upow {N : ℝ → ℝ} {N' : ℝ} (k : ℕ) (p : ℝ) (hN : HasDerivAt N N' p) :
    HasDerivAt (fun p => N p * (1 + p ^ 2)⁻¹ ^ (k + 1))
      (N' * (1 + p ^ 2)⁻¹ ^ (k + 1) - 2 * (k + 1) * p * N p * (1 + p ^ 2)⁻¹ ^ (k + 2)) p := by
  have := hN.mul ((hasDerivAt_u p).pow (k + 1))
  exact this.congr_deriv (by simp only [Pi.pow_apply]; push_cast; ring)

theorem hasDerivAt_coefA (p : ℝ) : HasDerivAt coefA (coefA1 p) p := by
  have h := hasDerivAt_mul_upow 1 p (hasDerivAt_const p (1 : ℝ))
  have e : coefA = fun p => (fun _ => (1 : ℝ)) p * (1 + p ^ 2)⁻¹ ^ (1 + 1) := by
    funext y; simp [coefA, inv_pow]
  rw [e]; exact h.congr_deriv (by simp only [coefA1, ← inv_pow]; push_cast; ring)

theorem hasDerivAt_coefB (p : ℝ) : HasDerivAt coefB (coefB1 p) p := by
  have h := hasDerivAt_mul_upow 2 p ((hasDerivAt_id' p).const_mul (-3 : ℝ))
  have e : coefB = fun p => -3 * p * (1 + p ^ 2)⁻¹ ^ (2 + 1) := by
    funext y; simp [coefB, inv_pow]
  rw [e]; refine h.congr_deriv ?_
  · have hs := (s_pos p).ne'
    simp only [coefB1, ← inv_pow]; push_cast
    have : (1 + p ^ 2)⁻¹ ^ 3 = (1 + p ^ 2)⁻¹ ^ 4 * (1 + p ^ 2) := by
      rw [pow_succ (1 + p ^ 2)⁻¹ 3, mul_assoc, inv_mul_cancel₀ hs, mul_one]
    rw [this]; ring

theorem hasDerivAt_coefA1 (p : ℝ) : HasDerivAt coefA1 (coefA2 p) p := by
  have h := hasDerivAt_mul_upow 2 p ((hasDerivAt_id' p).const_mul (-4 : ℝ))
  have e : coefA1 = fun p => -4 * p * (1 + p ^ 2)⁻¹ ^ (2 + 1) := by
    funext y; simp [coefA1, inv_pow]
  rw [e]; refine h.congr_deriv ?_
  · have hs := (s_pos p).ne'
    simp only [coefA2, ← inv_pow]; push_cast
    have : (1 + p ^ 2)⁻¹ ^ 3 = (1 + p ^ 2)⁻¹ ^ 4 * (1 + p ^ 2) := by
      rw [pow_succ (1 + p ^ 2)⁻¹ 3, mul_assoc, inv_mul_cancel₀ hs, mul_one]
    rw [this]; ring

theorem hasDerivAt_coefB1 (p : ℝ) : HasDerivAt coefB1 (coefC4 p) p := by
  have hN : HasDerivAt (fun p : ℝ => -3 * (1 - 5 * p ^ 2)) (30 * p) p := by
    have := (((hasDerivAt_pow 2 p).const_mul (5 : ℝ)).const_sub 1).const_mul (-3 : ℝ)
    exact this.congr_deriv (by push_cast; ring)
  have h := hasDerivAt_mul_upow 3 p hN
  have e : coefB1 = fun p => -3 * (1 - 5 * p ^ 2) * (1 + p ^ 2)⁻¹ ^ (3 + 1) := by
    funext y; simp [coefB1, inv_pow]
  rw [e]; refine h.congr_deriv ?_
  have hs := (s_pos p).ne'
  simp only [coefC4, ← inv_pow]; push_cast
  have : (1 + p ^ 2)⁻¹ ^ 4 = (1 + p ^ 2)⁻¹ ^ 5 * (1 + p ^ 2) := by
    rw [pow_succ (1 + p ^ 2)⁻¹ 4, mul_assoc, inv_mul_cancel₀ hs, mul_one]
  rw [this]; ring

theorem hasDerivAt_coefC2 (p : ℝ) : HasDerivAt coefC2 (coefA2 p + 2 * coefB1 p) p := by
  have h := hasDerivAt_mul_upow 2 p ((hasDerivAt_id' p).const_mul (-10 : ℝ))
  have e : coefC2 = fun p => -10 * p * (1 + p ^ 2)⁻¹ ^ (2 + 1) := by
    funext y; simp [coefC2, inv_pow]
  rw [e]; refine h.congr_deriv ?_
  · have hs := (s_pos p).ne'
    simp only [coefA2, coefB1, ← inv_pow]; push_cast
    have : (1 + p ^ 2)⁻¹ ^ 3 = (1 + p ^ 2)⁻¹ ^ 4 * (1 + p ^ 2) := by
      rw [pow_succ (1 + p ^ 2)⁻¹ 3, mul_assoc, inv_mul_cancel₀ hs, mul_one]
    rw [this]; ring

theorem coefC1_eq (p : ℝ) : coefC1 p = 2 * coefA1 p + 2 * coefB p := by
  unfold coefC1 coefA1 coefB; ring
theorem coefC2_eq (p : ℝ) : coefC2 p = coefA1 p + 2 * coefB p := by
  unfold coefC2 coefA1 coefB; ring
theorem coefC3_eq (p : ℝ) : coefC3 p = coefA2 p + 5 * coefB1 p := by
  unfold coefC3 coefA2 coefB1; ring

/-- (Gx) (l.54): `G_x = a p₃ + c₂ p₁ p₂ + b′ p₁³` for `G = a(p) p₂ + b(p) p₁²`, `p = h_x`, `p_{j+1} = p_j′`. -/
theorem hasDerivWithinAt_G {p p1 p2 : ℝ → ℝ} {p3 : ℝ} {s : Set ℝ} {x : ℝ}
    (h0 : HasDerivWithinAt p (p1 x) s x) (h1 : HasDerivWithinAt p1 (p2 x) s x)
    (h2 : HasDerivWithinAt p2 p3 s x) :
    HasDerivWithinAt (fun y => coefA (p y) * p2 y + coefB (p y) * p1 y ^ 2)
      (coefA (p x) * p3 + coefC2 (p x) * p1 x * p2 x + coefB1 (p x) * p1 x ^ 3) s x := by
  have hA := (hasDerivAt_coefA (p x)).comp_hasDerivWithinAt x h0
  have hB := (hasDerivAt_coefB (p x)).comp_hasDerivWithinAt x h0
  have := (hA.mul h2).add (hB.mul (h1.pow 2))
  exact this.congr_deriv (by simp only [Function.comp_apply, Pi.pow_apply]; rw [coefC2_eq]; push_cast; ring)

/-- (Gxx) (l.55): `G_xx = a p₄ + c₁ p₁ p₃ + c₂ p₂² + c₃ p₁² p₂ + c₄ p₁⁴`, as the derivative of the (Gx) expression. -/
theorem hasDerivWithinAt_Gx {p p1 p2 p3 : ℝ → ℝ} {p4 : ℝ} {s : Set ℝ} {x : ℝ}
    (h0 : HasDerivWithinAt p (p1 x) s x) (h1 : HasDerivWithinAt p1 (p2 x) s x)
    (h2 : HasDerivWithinAt p2 (p3 x) s x) (h3 : HasDerivWithinAt p3 p4 s x) :
    HasDerivWithinAt (fun y => coefA (p y) * p3 y + coefC2 (p y) * p1 y * p2 y + coefB1 (p y) * p1 y ^ 3)
      (coefA (p x) * p4 + coefC1 (p x) * p1 x * p3 x + coefC2 (p x) * p2 x ^ 2
        + coefC3 (p x) * p1 x ^ 2 * p2 x + coefC4 (p x) * p1 x ^ 4) s x := by
  have hA := (hasDerivAt_coefA (p x)).comp_hasDerivWithinAt x h0
  have hC := (hasDerivAt_coefC2 (p x)).comp_hasDerivWithinAt x h0
  have hB := (hasDerivAt_coefB1 (p x)).comp_hasDerivWithinAt x h0
  have := ((hA.mul h3).add ((hC.mul h1).mul h2)).add (hB.mul (h1.pow 3))
  exact this.congr_deriv (by
    simp only [Function.comp_apply, Pi.mul_apply, Pi.pow_apply]; rw [coefC1_eq, coefC2_eq, coefC3_eq]; push_cast; ring)

/-! ## The sups (l.51, proof l.60) -/

section Bounds

variable {p : ℝ}

private lemma sq_le (hp : |p| ≤ 1 / 4) : p ^ 2 ≤ 1 / 16 := by
  have h0 := abs_nonneg p
  have : p ^ 2 = |p| ^ 2 := (sq_abs p).symm
  rw [this]; nlinarith

private lemma inv_pow_le_one (k : ℕ) : ((1 + p ^ 2) ^ k)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith [sq_nonneg p]))

private lemma inv_pow_pos (k : ℕ) : 0 < ((1 + p ^ 2) ^ k)⁻¹ := by positivity

/-- Key estimate (l.60): `sup_{|p| ≤ 1/4} |p| s⁻³ = ¼ r`. -/
theorem abs_mul_inv_cube_le (hp : |p| ≤ 1 / 4) : |p| * ((1 + p ^ 2) ^ 3)⁻¹ ≤ 1 / 4 * rr := by
  set x := |p| with hx
  have hx0 : 0 ≤ x := abs_nonneg p
  have hpx : p ^ 2 = x ^ 2 := (sq_abs p).symm
  rw [hpx]
  have hs : 0 < (1 + x ^ 2) ^ 3 := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ hs]
  -- (1+x²)³ − 4(17/16)³x = (¼ − x) q(x), q ≥ 0 on [0, ¼]
  have hq : 0 ≤ 4 - 817 / 256 * x - 49 / 64 * x ^ 2 - 49 / 16 * x ^ 3 - 1 / 4 * x ^ 4 - x ^ 5 := by
    have h1 : x ^ 2 ≤ 1 / 16 := by nlinarith
    have h2 : x ^ 3 ≤ 1 / 64 := by nlinarith
    have h3 : x ^ 4 ≤ 1 / 256 := by nlinarith
    have h4 : x ^ 5 ≤ 1 / 1024 := by nlinarith
    nlinarith
  have hprod := mul_nonneg (sub_nonneg.2 hp) hq
  unfold rr
  nlinarith [hprod]

theorem aMin_le_coefA (hp : |p| ≤ 1 / 4) : aMin ≤ coefA p := by
  have h16 := sq_le hp
  unfold aMin coefA
  have : ((16 : ℝ) / 17) ^ 2 = (((17 : ℝ) / 16) ^ 2)⁻¹ := by norm_num
  rw [this]
  exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg p])

theorem coefA_le_one : coefA p ≤ 1 := inv_pow_le_one 2

theorem coefA_pos : 0 < coefA p := inv_pow_pos 2

theorem abs_coefA1_le (hp : |p| ≤ 1 / 4) : |coefA1 p| ≤ A1 := by
  have := abs_mul_inv_cube_le hp
  unfold coefA1 A1
  rw [abs_mul, abs_mul, abs_of_pos (inv_pow_pos 3)]; norm_num; linarith

theorem abs_coefB_le (hp : |p| ≤ 1 / 4) : |coefB p| ≤ B0 := by
  have := abs_mul_inv_cube_le hp
  unfold coefB B0
  rw [abs_mul, abs_mul, abs_of_pos (inv_pow_pos 3)]; norm_num; linarith

theorem abs_coefC1_le (hp : |p| ≤ 1 / 4) : |coefC1 p| ≤ CC1 := by
  have := abs_mul_inv_cube_le hp
  unfold coefC1 CC1
  rw [abs_mul, abs_mul, abs_of_pos (inv_pow_pos 3)]; norm_num; linarith

theorem abs_coefC2_le (hp : |p| ≤ 1 / 4) : |coefC2 p| ≤ CC2 := by
  have := abs_mul_inv_cube_le hp
  unfold coefC2 CC2
  rw [abs_mul, abs_mul, abs_of_pos (inv_pow_pos 3)]; norm_num; linarith

theorem abs_coefB1_le (hp : |p| ≤ 1 / 4) : |coefB1 p| ≤ B1 := by
  have h16 := sq_le hp
  have hi := inv_pow_le_one (p := p) 4
  have hi0 := inv_pow_pos (p := p) 4
  unfold coefB1 B1
  rw [abs_mul, abs_mul, abs_of_pos hi0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - 5 * p ^ 2)]
  norm_num
  have : 1 - 5 * p ^ 2 ≤ 1 := by nlinarith [sq_nonneg p]
  calc 3 * (1 - 5 * p ^ 2) * ((1 + p ^ 2) ^ 4)⁻¹ ≤ 3 * 1 * 1 := by gcongr
    _ = 3 := by norm_num

theorem abs_coefC3_le (hp : |p| ≤ 1 / 4) : |coefC3 p| ≤ CC3 := by
  have h16 := sq_le hp
  have hi := inv_pow_le_one (p := p) 4
  have hi0 := inv_pow_pos (p := p) 4
  unfold coefC3 CC3
  rw [abs_mul, abs_mul, abs_of_pos hi0, abs_of_nonpos (by linarith : 5 * p ^ 2 - 1 ≤ 0)]
  norm_num
  have : 1 - 5 * p ^ 2 ≤ 1 := by nlinarith [sq_nonneg p]
  calc 19 * (1 - 5 * p ^ 2) * ((1 + p ^ 2) ^ 4)⁻¹ ≤ 19 * 1 * 1 := by
        gcongr
    _ = 19 := by norm_num

theorem abs_coefC4_le (hp : |p| ≤ 1 / 4) : |coefC4 p| ≤ CC4 := by
  have h16 := sq_le hp
  have hi := inv_pow_le_one (p := p) 5
  have hi0 := inv_pow_pos (p := p) 5
  unfold coefC4 CC4
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos hi0, abs_of_nonpos (by linarith : 5 * p ^ 2 - 3 ≤ 0)]
  norm_num
  have h3 : -(5 * p ^ 2 - 3) ≤ 3 := by nlinarith [sq_nonneg p]
  calc 18 * |p| * (3 - 5 * p ^ 2) * ((1 + p ^ 2) ^ 5)⁻¹ ≤ 18 * (1 / 4) * 3 * 1 := by
        gcongr <;> nlinarith [sq_nonneg p]
    _ = 27 / 2 := by norm_num

end Bounds

/-- Lemma 1 (l.44–51), collected: all bounds at once for `|p| ≤ ¼`. -/
theorem coef_lemma {p : ℝ} (hp : |p| ≤ 1 / 4) :
    aMin ≤ coefA p ∧ coefA p ≤ 1 ∧ |coefA1 p| ≤ A1 ∧ |coefB p| ≤ B0 ∧ |coefB1 p| ≤ B1 ∧
      |coefC1 p| ≤ CC1 ∧ |coefC2 p| ≤ CC2 ∧ |coefC3 p| ≤ CC3 ∧ |coefC4 p| ≤ CC4 :=
  ⟨aMin_le_coefA hp, coefA_le_one, abs_coefA1_le hp, abs_coefB_le hp, abs_coefB1_le hp,
    abs_coefC1_le hp, abs_coefC2_le hp, abs_coefC3_le hp, abs_coefC4_le hp⟩

end CWFlow.Hairclip.LemmaO

/-! Axiom check (PLAN AT). -/
/-- info: 'CWFlow.Hairclip.LemmaO.coef_lemma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.coef_lemma
/-- info: 'CWFlow.Hairclip.LemmaO.hasDerivWithinAt_Gx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.hasDerivWithinAt_Gx
/-- info: 'CWFlow.Hairclip.LemmaO.hasDerivWithinAt_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.hasDerivWithinAt_G
