import CWFlow.Hairclip.LemmaO.Defs

/-!
# Lemma O, Lemma 3: one-dimensional inequalities (WP-1)

Source `writeup/lemmaO/lemmaO.tex` l.69–80 and `lemmaO_v2.tex` l.39 (S′). Stated on an interval `[α, β]` for
functions that are continuous on `[α, β]` with a continuous derivative that exists in the interior (`C1On`).
`l2 α β u = (∫_α^β u²)^{1/2}`.

* `integral_abs_mul_le_l2` (Cauchy–Schwarz, used throughout, I5);
* `sq_le_l2_mul_l2` (S): `u(α) = u(β) = 0 ⟹ u(x)² ≤ ‖u‖‖u′‖`;
* `integral_pow_four_le` (L4): `∫ u⁴ ≤ ‖u‖³‖u′‖`;
* `l2_mul_le_ibp` (Y): `ζ(α) = ζ(β) = 0`, `|ζ′| ≤ Z`, `u′ = v`, `v′ = w` ⟹
  `‖ζv‖ ≤ 2Z‖u‖ + √(‖u‖ ‖ζ²w‖)`; (Y₂) is the instance `(ζ_q, g₁, g₂, g₃)` on `[−r_E, r_E]` plus `l2_mul_le`;
* `sq_le_avg` (S′): `u(x)² ≤ ℓ⁻¹‖u‖² + 2‖u‖‖u′‖`, `ℓ = β − α`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.LemmaO

/-- `‖u‖_{L²(α,β)}`. -/
def l2 (α β : ℝ) (u : ℝ → ℝ) : ℝ := √(∫ x in α..β, u x ^ 2)

/-- `u` is continuous on `[α, β]`, has derivative `u′` in `(α, β)`, and `u′` is continuous on `[α, β]`. -/
structure C1On (α β : ℝ) (u u' : ℝ → ℝ) : Prop where
  cont : ContinuousOn u (Icc α β)
  hasDeriv : ∀ x ∈ Ioo α β, HasDerivAt u (u' x) x
  cont' : ContinuousOn u' (Icc α β)

variable {α β : ℝ}

theorem l2_nonneg (u : ℝ → ℝ) : 0 ≤ l2 α β u := Real.sqrt_nonneg _

theorem l2_sq (hab : α ≤ β) (u : ℝ → ℝ) : l2 α β u ^ 2 = ∫ x in α..β, u x ^ 2 :=
  Real.sq_sqrt (intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _)

private lemma ii (hab : α ≤ β) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc α β)) : IntervalIntegrable f volume α β :=
  hf.intervalIntegrable_of_Icc hab

/-- Cauchy–Schwarz: `∫ |fg| ≤ ‖f‖ ‖g‖`. -/
theorem integral_abs_mul_le_l2 (hab : α ≤ β) {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc α β))
    (hg : ContinuousOn g (Icc α β)) : ∫ x in α..β, |f x * g x| ≤ l2 α β f * l2 α β g := by
  set A := ∫ x in α..β, f x ^ 2
  set B := ∫ x in α..β, g x ^ 2
  set I := ∫ x in α..β, |f x * g x|
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ A * (t * t) + (-2 * I) * t + B := by
    intro t
    have h1 : 0 ≤ ∫ x in α..β, (t * |f x| - |g x|) ^ 2 := intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
    have e : ∀ x, (t * |f x| - |g x|) ^ 2 = (t * t) * f x ^ 2 - (2 * t) * |f x * g x| + g x ^ 2 := by
      intro x; rw [abs_mul, ← sq_abs (f x), ← sq_abs (g x)]; ring
    simp_rw [e] at h1
    have i1 : IntervalIntegrable (fun x => (t * t) * f x ^ 2) volume α β := ii hab (by fun_prop)
    have i2 : IntervalIntegrable (fun x => (2 * t) * |f x * g x|) volume α β := ii hab (by fun_prop)
    have i3 : IntervalIntegrable (fun x => g x ^ 2) volume α β := ii hab (by fun_prop)
    rw [intervalIntegral.integral_add (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
    linarith
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  have hI2 : I ^ 2 ≤ A * B := by linarith
  calc I ≤ |I| := le_abs_self I
    _ ≤ √(A * B) := Real.abs_le_sqrt hI2
    _ = l2 α β f * l2 α β g := by rw [Real.sqrt_mul hA]; rfl

/-- `‖c f‖ ≤ ‖f‖` when `|c| ≤ 1` on `[α, β]`. -/
theorem l2_mul_le (hab : α ≤ β) {c f : ℝ → ℝ} (hc : ContinuousOn c (Icc α β)) (hf : ContinuousOn f (Icc α β))
    (h1 : ∀ x ∈ Icc α β, |c x| ≤ 1) : l2 α β (fun x => c x * f x) ≤ l2 α β f := by
  unfold l2
  apply Real.sqrt_le_sqrt
  apply intervalIntegral.integral_mono_on hab (ii hab (by fun_prop)) (ii hab (by fun_prop))
  intro x hx
  have h2 : c x ^ 2 ≤ 1 := by
    have := h1 x hx; rw [← sq_abs]; nlinarith [abs_nonneg (c x)]
  calc (c x * f x) ^ 2 = c x ^ 2 * f x ^ 2 := by ring
    _ ≤ 1 * f x ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    _ = f x ^ 2 := one_mul _

/-- FTC for `u²`: `∫_a^b 2uu′ = u(b)² − u(a)²` on a subinterval. -/
private lemma integral_two_mul_deriv {u u' : ℝ → ℝ} (hu : C1On α β u u') {a b : ℝ} (hab : a ≤ b)
    (ha : α ≤ a) (hb : b ≤ β) : ∫ y in a..b, 2 * (u y * u' y) = u b ^ 2 - u a ^ 2 := by
  have hsub : Icc a b ⊆ Icc α β := Icc_subset_Icc ha hb
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab ((hu.cont.mono hsub).pow 2) (fun y hy => ?_)
    (((continuousOn_const.mul (hu.cont.mul hu.cont')).mono hsub).intervalIntegrable_of_Icc hab)
  have := (hu.hasDeriv y ⟨ha.trans_lt hy.1, hy.2.trans_le hb⟩).pow 2
  exact this.congr_deriv (by push_cast; ring)

/-- (S) (l.72): if `u(α) = u(β) = 0` then `u(x)² ≤ ∫|uu′| ≤ ‖u‖ ‖u′‖` on `[α, β]`. -/
theorem sq_le_l2_mul_l2 (hab : α ≤ β) {u u' : ℝ → ℝ} (hu : C1On α β u u') (hα : u α = 0) (hβ : u β = 0)
    {x : ℝ} (hx : x ∈ Icc α β) : u x ^ 2 ≤ l2 α β u * l2 α β u' := by
  have F1 := integral_two_mul_deriv hu hx.1 le_rfl hx.2
  have F2 := integral_two_mul_deriv hu hx.2 hx.1 le_rfl
  rw [hα] at F1; rw [hβ] at F2
  have hc : ContinuousOn (fun y => 2 * (u y * u' y)) (Icc α β) := continuousOn_const.mul (hu.cont.mul hu.cont')
  have i1 : IntervalIntegrable (fun y => |2 * (u y * u' y)|) volume α x :=
    ((hc.mono (Icc_subset_Icc_right hx.2)).abs).intervalIntegrable_of_Icc hx.1
  have i2 : IntervalIntegrable (fun y => |2 * (u y * u' y)|) volume x β :=
    ((hc.mono (Icc_subset_Icc_left hx.1)).abs).intervalIntegrable_of_Icc hx.2
  have A1 := intervalIntegral.abs_integral_le_integral_abs (f := fun y => 2 * (u y * u' y)) (μ := volume) hx.1
  have A2 := intervalIntegral.abs_integral_le_integral_abs (f := fun y => 2 * (u y * u' y)) (μ := volume) hx.2
  have hsum := intervalIntegral.integral_add_adjacent_intervals i1 i2
  have e : ∫ y in α..β, |2 * (u y * u' y)| = 2 * ∫ y in α..β, |u y * u' y| := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext y; rw [abs_mul, abs_two]
  have hCS := integral_abs_mul_le_l2 hab hu.cont hu.cont'
  rw [F1] at A1; rw [F2] at A2
  have h0 : 0 ≤ u x ^ 2 := sq_nonneg _
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ u x ^ 2 - 0 ^ 2)] at A1
  rw [abs_of_nonpos (by linarith : (0 : ℝ) ^ 2 - u x ^ 2 ≤ 0)] at A2
  linarith

/-- (L4) (l.73): `∫ u⁴ ≤ ‖u‖³ ‖u′‖` if `u(α) = u(β) = 0`. -/
theorem integral_pow_four_le (hab : α ≤ β) {u u' : ℝ → ℝ} (hu : C1On α β u u') (hα : u α = 0)
    (hβ : u β = 0) : ∫ x in α..β, u x ^ 4 ≤ l2 α β u ^ 3 * l2 α β u' := by
  calc ∫ x in α..β, u x ^ 4 = ∫ x in α..β, u x ^ 2 * u x ^ 2 := by congr 1; funext x; ring
    _ ≤ ∫ x in α..β, (l2 α β u * l2 α β u') * u x ^ 2 := by
        apply intervalIntegral.integral_mono_on hab (ii hab (by have := hu.cont; fun_prop))
          (ii hab (by have := hu.cont; fun_prop))
        intro x hx
        exact mul_le_mul_of_nonneg_right (sq_le_l2_mul_l2 hab hu hα hβ hx) (sq_nonneg _)
    _ = (l2 α β u * l2 α β u') * l2 α β u ^ 2 := by rw [intervalIntegral.integral_const_mul, l2_sq hab]
    _ = l2 α β u ^ 3 * l2 α β u' := by ring

/-- `Y² ≤ A s + 2ZA Y`, `Z, A ≥ 0` ⟹ `Y ≤ 2ZA + √(A s)` (the quadratic step of (Y), l.79). -/
theorem le_of_sq_le_quad {Y A s Z : ℝ} (hA : 0 ≤ A) (hZ : 0 ≤ Z)
    (h : Y ^ 2 ≤ A * s + 2 * Z * A * Y) : Y ≤ 2 * Z * A + √(A * s) := by
  rcases le_or_gt (Y - 2 * Z * A) 0 with hd | hd
  · linarith [Real.sqrt_nonneg (A * s)]
  · have hZA : 0 ≤ Z * A := mul_nonneg hZ hA
    have h2 : (Y - 2 * Z * A) ^ 2 ≤ A * s := by nlinarith [mul_nonneg hZA hd.le]
    have := Real.le_sqrt_of_sq_le h2
    linarith

/-- (Y) (l.74, proof l.79), on `[α, β]`: if `ζ(α) = ζ(β) = 0`, `|ζ′| ≤ Z`, `u′ = v`, `v′ = w`, then
`‖ζv‖ ≤ 2Z‖u‖ + √(‖u‖ ‖ζ²w‖)`. With `(u, v, w) = (g₃, g₄, g₅)` this is (Y); with `(ζ_q, g₁, g₂, g₃)` on
`[−r_E, r_E]` it is (Y₂) after `l2_mul_le` (`‖ζ_q² g₃‖ ≤ ‖g₃‖`). No bound `ζ ≤ 1` is needed. -/
theorem l2_mul_le_ibp (hab : α ≤ β) {ζ ζ' u v w : ℝ → ℝ} {Z : ℝ} (hζ : C1On α β ζ ζ') (hu : C1On α β u v)
    (hv : C1On α β v w) (hζα : ζ α = 0) (hζβ : ζ β = 0) (hZ : ∀ x ∈ Icc α β, |ζ' x| ≤ Z) :
    l2 α β (fun x => ζ x * v x) ≤
      2 * Z * l2 α β u + √(l2 α β u * l2 α β (fun x => ζ x ^ 2 * w x)) := by
  have hZ0 : 0 ≤ Z := (abs_nonneg _).trans (hZ α ⟨le_rfl, hab⟩)
  have cζ := hζ.cont; have cζ' := hζ.cont'; have cu := hu.cont; have cv := hu.cont'; have cw := hv.cont'
  -- integration by parts: `∫ (ζ²v)·v = −∫ (2ζζ′v + ζ²w)·u`
  have hU : ∀ x ∈ Ioo (min α β) (max α β),
      HasDerivAt (fun x => ζ x ^ 2 * v x) (2 * ζ x * ζ' x * v x + ζ x ^ 2 * w x) x := by
    intro x hx
    rw [min_eq_left hab, max_eq_right hab] at hx
    have := ((hζ.hasDeriv x hx).pow 2).mul (hv.hasDeriv x hx)
    exact this.congr_deriv (by simp only [Pi.pow_apply]; push_cast; ring)
  have hV : ∀ x ∈ Ioo (min α β) (max α β), HasDerivAt u (v x) x := by
    intro x hx; rw [min_eq_left hab, max_eq_right hab] at hx; exact hu.hasDeriv x hx
  rw [← uIcc_of_le hab] at cζ cζ' cu cv cw
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (by fun_prop) cu hU hV
    ((by fun_prop : ContinuousOn (fun x => 2 * ζ x * ζ' x * v x + ζ x ^ 2 * w x) (uIcc α β)).intervalIntegrable)
    cv.intervalIntegrable
  rw [hζα, hζβ] at ibp
  rw [uIcc_of_le hab] at cζ cζ' cu cv cw
  -- the two remaining terms
  have i1 : IntervalIntegrable (fun x => 2 * (ζ' x * u x * (ζ x * v x))) volume α β := ii hab (by fun_prop)
  have i2 : IntervalIntegrable (fun x => u x * (ζ x ^ 2 * w x)) volume α β := ii hab (by fun_prop)
  have hsplit : ∫ x in α..β, (2 * ζ x * ζ' x * v x + ζ x ^ 2 * w x) * u x =
      (∫ x in α..β, 2 * (ζ' x * u x * (ζ x * v x))) + ∫ x in α..β, u x * (ζ x ^ 2 * w x) := by
    have h := intervalIntegral.integral_add i1 i2
    rw [← h]; congr 1; funext x; ring
  have hY2 : l2 α β (fun x => ζ x * v x) ^ 2 =
      -(∫ x in α..β, 2 * (ζ' x * u x * (ζ x * v x))) - ∫ x in α..β, u x * (ζ x ^ 2 * w x) := by
    rw [l2_sq hab]
    have e : ∫ x in α..β, (ζ x * v x) ^ 2 = ∫ x in α..β, ζ x ^ 2 * v x * v x := by
      congr 1; funext x; ring
    rw [e, ibp, hsplit]; ring
  -- bounds
  have b1 : |∫ x in α..β, 2 * (ζ' x * u x * (ζ x * v x))| ≤ 2 * Z * (l2 α β u * l2 α β (fun x => ζ x * v x)) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
    have hCS := integral_abs_mul_le_l2 hab cu (by fun_prop : ContinuousOn (fun x => ζ x * v x) (Icc α β))
    calc ∫ x in α..β, |2 * (ζ' x * u x * (ζ x * v x))|
        ≤ ∫ x in α..β, 2 * Z * |u x * (ζ x * v x)| := by
          apply intervalIntegral.integral_mono_on hab (ii hab (by fun_prop)) (ii hab (by fun_prop))
          intro x hx
          rw [show 2 * (ζ' x * u x * (ζ x * v x)) = 2 * ζ' x * (u x * (ζ x * v x)) by ring, abs_mul, abs_mul,
            abs_two]
          have h3 := mul_le_mul_of_nonneg_right (hZ x hx) (abs_nonneg (u x * (ζ x * v x)))
          linarith
      _ = 2 * Z * ∫ x in α..β, |u x * (ζ x * v x)| := intervalIntegral.integral_const_mul _ _
      _ ≤ 2 * Z * (l2 α β u * l2 α β (fun x => ζ x * v x)) := by gcongr
  have b2 : |∫ x in α..β, u x * (ζ x ^ 2 * w x)| ≤ l2 α β u * l2 α β (fun x => ζ x ^ 2 * w x) :=
    (intervalIntegral.abs_integral_le_integral_abs hab).trans
      (integral_abs_mul_le_l2 hab cu (by fun_prop : ContinuousOn (fun x => ζ x ^ 2 * w x) (Icc α β)))
  have hq : l2 α β (fun x => ζ x * v x) ^ 2 ≤
      l2 α β u * l2 α β (fun x => ζ x ^ 2 * w x) + 2 * Z * l2 α β u * l2 α β (fun x => ζ x * v x) := by
    rw [hY2]
    have := neg_abs_le (∫ x in α..β, 2 * (ζ' x * u x * (ζ x * v x)))
    have := neg_abs_le (∫ x in α..β, u x * (ζ x ^ 2 * w x))
    linarith
  exact le_of_sq_le_quad (l2_nonneg _) hZ0 hq

/-- `|∫_y^x g| ≤ ∫_α^β |g|` for `x, y ∈ [α, β]`. -/
private lemma abs_integral_sub_le {g : ℝ → ℝ} (hg : ContinuousOn g (Icc α β)) {x y : ℝ} (hx : x ∈ Icc α β)
    (hy : y ∈ Icc α β) : |∫ z in y..x, g z| ≤ ∫ z in α..β, |g z| := by
  have hab : α ≤ β := hx.1.trans hx.2
  have key : ∀ a b, α ≤ a → a ≤ b → b ≤ β → |∫ z in a..b, g z| ≤ ∫ z in α..β, |g z| := by
    intro a b ha hab' hb
    refine (intervalIntegral.abs_integral_le_integral_abs hab').trans ?_
    exact intervalIntegral.integral_mono_interval ha hab' hb
      (Filter.Eventually.of_forall fun z => abs_nonneg (g z)) (ii hab hg.abs)
  rcases le_total y x with h | h
  · exact key y x hy.1 h hx.2
  · rw [intervalIntegral.integral_symm, abs_neg]; exact key x y hx.1 h hy.2

/-- (S′) (v2 l.39): for `u ∈ C¹[α, β]`, `u(x)² ≤ ℓ⁻¹ ‖u‖² + 2‖u‖‖u′‖`, `ℓ = β − α`. -/
theorem sq_le_avg (hab : α < β) {u u' : ℝ → ℝ} (hu : C1On α β u u') {x : ℝ} (hx : x ∈ Icc α β) :
    u x ^ 2 ≤ (β - α)⁻¹ * l2 α β u ^ 2 + 2 * l2 α β u * l2 α β u' := by
  have hab' := hab.le
  set J := ∫ z in α..β, |u z * u' z|
  have hc : ContinuousOn (fun y => 2 * (u y * u' y)) (Icc α β) := continuousOn_const.mul (hu.cont.mul hu.cont')
  have hpt : ∀ y ∈ Icc α β, u x ^ 2 ≤ u y ^ 2 + 2 * J := by
    intro y hy
    have hF : ∫ z in y..x, 2 * (u z * u' z) = u x ^ 2 - u y ^ 2 := by
      have e := intervalIntegral.integral_add_adjacent_intervals (ii hab' hc |>.mono_set (by
          rw [uIcc_of_le hab', uIcc_of_le hy.1]; exact Icc_subset_Icc_right hy.2) : IntervalIntegrable _ volume α y)
        (ii hab' hc |>.mono_set (by
          rw [uIcc_of_le hab']; exact uIcc_subset_Icc hy hx) : IntervalIntegrable _ volume y x)
      rw [integral_two_mul_deriv hu hy.1 le_rfl hy.2, integral_two_mul_deriv hu hx.1 le_rfl hx.2] at e
      linarith
    have hb := abs_integral_sub_le hc hx hy
    rw [hF] at hb
    have e : ∫ z in α..β, |2 * (u z * u' z)| = 2 * J := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; funext z; rw [abs_mul, abs_two]
    rw [e] at hb
    linarith [le_abs_self (u x ^ 2 - u y ^ 2)]
  have hint := intervalIntegral.integral_mono_on (f := fun _ => u x ^ 2) (g := fun y => u y ^ 2 + 2 * J) hab'
    intervalIntegrable_const (ii hab' (by have := hu.cont; fun_prop)) hpt
  have h := intervalIntegral.integral_add (f := fun y => u y ^ 2) (g := fun _ => 2 * J) (μ := volume) (a := α)
    (b := β) (ii hab' (hu.cont.pow 2)) intervalIntegrable_const
  rw [h, intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul,
    ← l2_sq hab'] at hint
  have hCS := integral_abs_mul_le_l2 hab' hu.cont hu.cont'
  have hl : 0 < β - α := sub_pos.2 hab
  have h2 : u x ^ 2 ≤ (β - α)⁻¹ * l2 α β u ^ 2 + 2 * J := by
    have := mul_le_mul_of_nonneg_left hint (inv_nonneg.2 hl.le)
    rw [mul_add, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hl.ne', one_mul, one_mul] at this
    exact this
  linarith

end CWFlow.Hairclip.LemmaO
