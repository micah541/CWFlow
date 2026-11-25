import CWFlow.Hairclip.LemmaO.OneD

/-!
# Lemma O, level 3 (WP-3): `L²` tools

Elementary facts about `l2 α β u = (∫_α^β u²)^{1/2}` for functions continuous on `[α, β]`, used in the proof of
Proposition 3 of `writeup/lemmaO/lemmaO.tex` (l.105–133): pointwise domination, constant bounds, the triangle
inequality, Cauchy–Schwarz with a pointwise weight, `C1On` for sums/products.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.LemmaO

variable {α β : ℝ}

private lemma ii' (hab : α ≤ β) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc α β)) :
    IntervalIntegrable f volume α β :=
  hf.intervalIntegrable_of_Icc hab

/-- `|f| ≤ C|g|` on `[α, β]`, `C ≥ 0` ⟹ `‖f‖ ≤ C‖g‖`. -/
theorem l2_le_of_abs_le (hab : α ≤ β) {f g : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ContinuousOn f (Icc α β))
    (hg : ContinuousOn g (Icc α β)) (h : ∀ x ∈ Icc α β, |f x| ≤ C * |g x|) : l2 α β f ≤ C * l2 α β g := by
  unfold l2
  rw [← Real.sqrt_sq hC, ← Real.sqrt_mul (sq_nonneg C)]
  apply Real.sqrt_le_sqrt
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab (ii' hab (hf.pow 2)) (ii' hab (continuousOn_const.mul (hg.pow 2)))
  intro x hx
  have h1 := h x hx
  calc f x ^ 2 = |f x| ^ 2 := (sq_abs _).symm
    _ ≤ (C * |g x|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = C ^ 2 * g x ^ 2 := by rw [mul_pow, sq_abs]

/-- `|f| ≤ C` on `[α, β]`, `C ≥ 0` ⟹ `‖f‖ ≤ C √(β − α)`. -/
theorem l2_le_const (hab : α ≤ β) {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ContinuousOn f (Icc α β))
    (h : ∀ x ∈ Icc α β, |f x| ≤ C) : l2 α β f ≤ C * √(β - α) := by
  unfold l2
  rw [← Real.sqrt_sq hC, ← Real.sqrt_mul (sq_nonneg C)]
  apply Real.sqrt_le_sqrt
  have e : ∫ _ in α..β, C ^ 2 = C ^ 2 * (β - α) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [← e]
  apply intervalIntegral.integral_mono_on hab (ii' hab (hf.pow 2)) intervalIntegrable_const
  intro x hx
  calc f x ^ 2 = |f x| ^ 2 := (sq_abs _).symm
    _ ≤ C ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h x hx) 2

/-- Triangle inequality: `‖f + g‖ ≤ ‖f‖ + ‖g‖`. -/
theorem l2_add_le (hab : α ≤ β) {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc α β)) (hg : ContinuousOn g (Icc α β)) :
    l2 α β (f + g) ≤ l2 α β f + l2 α β g := by
  have hCS := integral_abs_mul_le_l2 hab hf hg
  have i1 : IntervalIntegrable (fun x => f x ^ 2) volume α β := ii' hab (hf.pow 2)
  have i2 : IntervalIntegrable (fun x => 2 * (f x * g x)) volume α β := ii' hab (continuousOn_const.mul (hf.mul hg))
  have i3 : IntervalIntegrable (fun x => g x ^ 2) volume α β := ii' hab (hg.pow 2)
  have e : ∫ x in α..β, (f + g) x ^ 2 =
      (∫ x in α..β, f x ^ 2) + 2 * (∫ x in α..β, f x * g x) + ∫ x in α..β, g x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add i1 i2,
      ← intervalIntegral.integral_add (i1.add i2) i3]
    congr 1; funext x; simp only [Pi.add_apply]; ring
  have hfg : ∫ x in α..β, f x * g x ≤ ∫ x in α..β, |f x * g x| :=
    intervalIntegral.integral_mono_on hab (ii' hab (hf.mul hg)) (ii' hab (hf.mul hg).abs)
      (fun x _ => le_abs_self _)
  have h1 : ∫ x in α..β, (f + g) x ^ 2 ≤ (l2 α β f + l2 α β g) ^ 2 := by
    rw [e, add_sq, l2_sq hab f, l2_sq hab g]
    nlinarith [l2_nonneg (α := α) (β := β) f, l2_nonneg (α := α) (β := β) g]
  calc l2 α β (f + g) ≤ √((l2 α β f + l2 α β g) ^ 2) := Real.sqrt_le_sqrt h1
    _ = l2 α β f + l2 α β g := Real.sqrt_sq (add_nonneg (l2_nonneg _) (l2_nonneg _))

/-- Cauchy–Schwarz with a pointwise weight: `|F| ≤ C|fg|` ⟹ `|∫F| ≤ C‖f‖‖g‖`. -/
theorem abs_integral_le_of_abs_le (hab : α ≤ β) {F f g : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hF : ContinuousOn F (Icc α β)) (hf : ContinuousOn f (Icc α β)) (hg : ContinuousOn g (Icc α β))
    (h : ∀ x ∈ Icc α β, |F x| ≤ C * |f x * g x|) : |∫ x in α..β, F x| ≤ C * (l2 α β f * l2 α β g) := by
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  calc ∫ x in α..β, |F x| ≤ ∫ x in α..β, C * |f x * g x| :=
        intervalIntegral.integral_mono_on hab (ii' hab hF.abs)
          (ii' hab (continuousOn_const.mul (hf.mul hg).abs)) h
    _ = C * ∫ x in α..β, |f x * g x| := intervalIntegral.integral_const_mul _ _
    _ ≤ C * (l2 α β f * l2 α β g) := mul_le_mul_of_nonneg_left (integral_abs_mul_le_l2 hab hf hg) hC

/-- `∫ a f² ≥ a₀ ‖f‖²` when `a ≥ a₀` on `[α, β]`. -/
theorem integral_mul_sq_ge (hab : α ≤ β) {a f : ℝ → ℝ} {a₀ : ℝ} (ha : ContinuousOn a (Icc α β))
    (hf : ContinuousOn f (Icc α β)) (h : ∀ x ∈ Icc α β, a₀ ≤ a x) :
    a₀ * l2 α β f ^ 2 ≤ ∫ x in α..β, a x * f x ^ 2 := by
  rw [l2_sq hab, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hab (ii' hab (continuousOn_const.mul (hf.pow 2)))
    (ii' hab (ha.mul (hf.pow 2))) fun x hx => mul_le_mul_of_nonneg_right (h x hx) (sq_nonneg _)

/-- `l2` is monotone under the pointwise bound `|f| ≤ |g|`. -/
theorem l2_le_l2 (hab : α ≤ β) {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc α β)) (hg : ContinuousOn g (Icc α β))
    (h : ∀ x ∈ Icc α β, |f x| ≤ |g x|) : l2 α β f ≤ l2 α β g := by
  have := l2_le_of_abs_le hab zero_le_one hf hg (fun x hx => by rw [one_mul]; exact h x hx)
  linarith

/-! ## `C1On` algebra -/

theorem C1On.sub {u u' v v' : ℝ → ℝ} (hu : C1On α β u u') (hv : C1On α β v v') :
    C1On α β (fun x => u x - v x) (fun x => u' x - v' x) where
  cont := hu.cont.sub hv.cont
  hasDeriv x hx := (hu.hasDeriv x hx).sub (hv.hasDeriv x hx)
  cont' := hu.cont'.sub hv.cont'

theorem C1On.mul {u u' v v' : ℝ → ℝ} (hu : C1On α β u u') (hv : C1On α β v v') :
    C1On α β (fun x => u x * v x) (fun x => u' x * v x + u x * v' x) where
  cont := hu.cont.mul hv.cont
  hasDeriv x hx := (hu.hasDeriv x hx).mul (hv.hasDeriv x hx)
  cont' := (hu.cont'.mul hv.cont).add (hu.cont.mul hv.cont')

end CWFlow.Hairclip.LemmaO
