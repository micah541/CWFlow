import CWFlow.Hairclip.LemmaO.OneD

/-!
# Integrals over the cutoff annulus (WP-2)

`lemmaO.tex` l.95: `∫_{ζ′≠0} ζ|g₃| ≤ √m σ` with `|{ζ′ ≠ 0}| ≤ m = 2w_E`. Here, without indicator functions: if `k`
is continuous on `[-X, X]`, vanishes on `|x| ≤ r` and `|k| ≤ K`, then
`∫_{-X}^{X} |k| ≤ K·2(X−r)` and `∫_{-X}^{X} |k f| ≤ K √(2(X−r)) ‖f‖`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.LemmaO

variable {X r K : ℝ} {k f : ℝ → ℝ}

theorem l2_const_one {α β : ℝ} (_hab : α ≤ β) : l2 α β (fun _ => 1) = √(β - α) := by
  simp [l2, intervalIntegral.integral_const]

private lemma ii' {α β : ℝ} {F : ℝ → ℝ} (hF : ContinuousOn F (Icc (-X) X)) (h1 : -X ≤ α) (h2 : α ≤ β)
    (h3 : β ≤ X) : IntervalIntegrable F volume α β :=
  (hF.mono (Icc_subset_Icc h1 h3)).intervalIntegrable_of_Icc h2

/-- Three-piece split of `∫_{-X}^{X}`. -/
theorem integral_split3 (hr : 0 ≤ r) (hrX : r ≤ X) {F : ℝ → ℝ} (hF : ContinuousOn F (Icc (-X) X)) :
    ∫ x in (-X)..X, F x = (∫ x in (-X)..(-r), F x) + (∫ x in (-r)..r, F x) + ∫ x in r..X, F x := by
  have h1 : -X ≤ -r := neg_le_neg hrX
  have h2 : -r ≤ r := by linarith
  rw [intervalIntegral.integral_add_adjacent_intervals (ii' hF le_rfl h1 (by linarith))
      (ii' hF h1 h2 hrX),
    intervalIntegral.integral_add_adjacent_intervals (ii' hF le_rfl (by linarith) (by linarith))
      (ii' hF (by linarith) hrX le_rfl)]

private lemma mid_zero (hr : 0 ≤ r) (hk0 : ∀ x, |x| ≤ r → k x = 0) (g : ℝ → ℝ) :
    ∫ x in (-r)..r, |k x * g x| = 0 := by
  rw [← intervalIntegral.integral_zero (a := -r) (b := r) (μ := volume) (E := ℝ)]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le (by linarith)] at hx
  simp [hk0 x (abs_le.2 hx)]

/-- `∫_{-X}^{X} |k| ≤ K · 2(X − r)` for `k` vanishing on `|x| ≤ r`, `|k| ≤ K`. -/
theorem integral_abs_le_annulus (hr : 0 ≤ r) (hrX : r ≤ X) (hk : ContinuousOn k (Icc (-X) X))
    (hk0 : ∀ x, |x| ≤ r → k x = 0) (hK : ∀ x ∈ Icc (-X) X, |k x| ≤ K) :
    ∫ x in (-X)..X, |k x| ≤ K * (2 * (X - r)) := by
  have hkk : ContinuousOn (fun x => |k x * 1|) (Icc (-X) X) := by fun_prop
  have e : ∫ x in (-X)..X, |k x| = ∫ x in (-X)..X, |k x * 1| := by simp
  rw [e, integral_split3 hr hrX hkk, mid_zero hr hk0]
  have hL : ∫ x in (-X)..(-r), |k x * 1| ≤ ∫ x in (-X)..(-r), K :=
    intervalIntegral.integral_mono_on (by linarith) (ii' hkk le_rfl (by linarith) (by linarith))
      intervalIntegrable_const fun x hx => by simpa using hK x ⟨hx.1, by linarith [hx.2]⟩
  have hR : ∫ x in r..X, |k x * 1| ≤ ∫ x in r..X, K :=
    intervalIntegral.integral_mono_on hrX (ii' hkk (by linarith) hrX le_rfl)
      intervalIntegrable_const fun x hx => by simpa using hK x ⟨by linarith [hx.1], hx.2⟩
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hL hR
  nlinarith

/-- `∫_{-X}^{X} |k f| ≤ K √(2(X − r)) ‖f‖_{L²(-X,X)}` for `k` vanishing on `|x| ≤ r`, `|k| ≤ K`. -/
theorem integral_abs_mul_le_annulus (hr : 0 ≤ r) (hrX : r ≤ X) (hk : ContinuousOn k (Icc (-X) X))
    (hf : ContinuousOn f (Icc (-X) X)) (hk0 : ∀ x, |x| ≤ r → k x = 0) (hK : ∀ x ∈ Icc (-X) X, |k x| ≤ K) :
    ∫ x in (-X)..X, |k x * f x| ≤ K * √(2 * (X - r)) * l2 (-X) X f := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK X ⟨by linarith, le_rfl⟩)
  have h1 : -X ≤ -r := neg_le_neg hrX
  have hkf : ContinuousOn (fun x => |k x * f x|) (Icc (-X) X) := by fun_prop
  rw [integral_split3 hr hrX hkf, mid_zero hr hk0]
  set A := l2 (-X) (-r) f
  set B := l2 r X f
  have hfL : ContinuousOn f (Icc (-X) (-r)) := hf.mono (Icc_subset_Icc le_rfl (by linarith))
  have hfR : ContinuousOn f (Icc r X) := hf.mono (Icc_subset_Icc (by linarith) le_rfl)
  have piece : ∀ α β, -X ≤ α → α ≤ β → β ≤ X → ContinuousOn f (Icc α β) →
      ∫ x in α..β, |k x * f x| ≤ K * (√(β - α) * l2 α β f) := by
    intro α β hα hαβ hβ hfab
    calc ∫ x in α..β, |k x * f x| ≤ ∫ x in α..β, K * |1 * f x| :=
          intervalIntegral.integral_mono_on hαβ (ii' hkf hα hαβ hβ)
            ((continuousOn_const.mul (continuousOn_const.mul hfab).abs).intervalIntegrable_of_Icc hαβ)
            fun x hx => by
              rw [abs_mul, one_mul]
              exact mul_le_mul_of_nonneg_right (hK x ⟨hα.trans hx.1, hx.2.trans hβ⟩) (abs_nonneg _)
      _ = K * ∫ x in α..β, |1 * f x| := intervalIntegral.integral_const_mul _ _
      _ ≤ K * (l2 α β (fun _ => 1) * l2 α β f) := by
          gcongr; exact integral_abs_mul_le_l2 hαβ continuousOn_const hfab
      _ = K * (√(β - α) * l2 α β f) := by rw [l2_const_one hαβ]
  have hL := piece (-X) (-r) le_rfl h1 (by linarith) hfL
  have hR := piece r X (by linarith) hrX le_rfl hfR
  rw [show -r - -X = X - r by ring] at hL
  -- `A² + B² ≤ ‖f‖²`
  have hsq : A ^ 2 + B ^ 2 ≤ l2 (-X) X f ^ 2 := by
    have hf2 : ContinuousOn (fun x => f x ^ 2) (Icc (-X) X) := hf.pow 2
    rw [l2_sq h1 f, l2_sq hrX f, l2_sq (by linarith) f, integral_split3 hr hrX hf2]
    have : 0 ≤ ∫ x in (-r)..r, f x ^ 2 := intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
    linarith
  have hAB : A + B ≤ √2 * l2 (-X) X f := by
    have hA := l2_nonneg (α := -X) (β := -r) f
    have hB := l2_nonneg (α := r) (β := X) f
    have h2 : (A + B) ^ 2 ≤ 2 * l2 (-X) X f ^ 2 := by nlinarith [sq_nonneg (A - B)]
    calc A + B ≤ |A + B| := le_abs_self _
      _ ≤ √(2 * l2 (-X) X f ^ 2) := Real.abs_le_sqrt h2
      _ = √2 * l2 (-X) X f := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (l2_nonneg _)]
  have hs : √(2 * (X - r)) = √2 * √(X - r) := Real.sqrt_mul (by norm_num) _
  rw [hs]
  have hXr := Real.sqrt_nonneg (X - r)
  have : K * √(X - r) * (A + B) ≤ K * √(X - r) * (√2 * l2 (-X) X f) :=
    mul_le_mul_of_nonneg_left hAB (mul_nonneg hK0 hXr)
  nlinarith

/-- `∫_{-X}^{X} |ζ v| ≤ √(2X) ‖v‖` when `|ζ| ≤ 1` (here `λ = √(2X)`). -/
theorem integral_abs_mul_le_lam (hX : 0 ≤ X) {c v : ℝ → ℝ} (hc : ContinuousOn c (Icc (-X) X))
    (hv : ContinuousOn v (Icc (-X) X)) (h1 : ∀ x ∈ Icc (-X) X, |c x| ≤ 1) :
    ∫ x in (-X)..X, |c x * v x| ≤ √(2 * X) * l2 (-X) X v := by
  have hab : -X ≤ X := by linarith
  refine (integral_abs_mul_le_l2 hab hc hv).trans (mul_le_mul_of_nonneg_right ?_ (l2_nonneg _))
  have := l2_mul_le hab hc continuousOn_const h1 (f := fun _ => (1 : ℝ))
  simp only [mul_one] at this
  rw [l2_const_one hab, show X - -X = 2 * X by ring] at this
  exact this

/-- `∫_{-X}^{X} c ≤ 2X` when `c ≤ 1`. -/
theorem integral_le_two_mul (hX : 0 ≤ X) {c : ℝ → ℝ} (hc : ContinuousOn c (Icc (-X) X))
    (h1 : ∀ x ∈ Icc (-X) X, c x ≤ 1) : ∫ x in (-X)..X, c x ≤ 2 * X := by
  have hab : -X ≤ X := by linarith
  have := intervalIntegral.integral_mono_on hab (hc.intervalIntegrable_of_Icc hab)
    (intervalIntegrable_const (μ := volume) (c := (1 : ℝ))) h1
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
  linarith

end CWFlow.Hairclip.LemmaO
