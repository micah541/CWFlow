import CWFlow.Hairclip.ModM.NlPairStmt
import CWFlow.Hairclip.ModM.NlPairTaylor

/-!
# Unit M6a: the pointwise bound of `QR` on the jet box

From `QRAt` (M6c: shape, vanishing, smooth slices) and `RemBox` (the remainder families bounded by `M₁, M₂, M₃`):

  `|QR(z) − Σ_{k≤l} γ_kl z_k z_l| ≤ M₃(|z₀|+|z₁|)³/6 + |z₂|M₂(|z₀|+|z₁|)²/2 + z₂²M₁(|z₀|+|z₁|)`   (`qr_taylor`)

for `|z₀|, |z₁| ≤ 0.02` and any `z₂` (`ibp_final.forms_of`, before the factor `η`), and the linearised form
`|QR| ≤ Σ|γ_kl||z_k||z_l| + 0.02(M₃/3(|z₀|+|z₁|)² + M₂|z₂|(|z₀|+|z₁|) + 2M₁z₂²)` (`qr_abs_le`).
-/

open Set

noncomputable section

namespace CWFlow.Hairclip.ModM

open scoped Nat
open CWFlow.Hairclip.Step3

theorem pd2_eq_pd2' (f : ℝ → ℝ → ℝ) (i j : ℕ) (z0 z1 : ℝ) : pd2 f i j z0 z1 = pd2' f i j z0 z1 := rfl

theorem pd2'_zero (f : ℝ → ℝ → ℝ) (z0 z1 : ℝ) : pd2' f 0 0 z0 z1 = f z0 z1 := by simp [pd2']

/-- Order 3 with vanishing value and gradient. -/
theorem taylor3_van {f : ℝ → ℝ → ℝ} {r M z0 z1 : ℝ} (hs : Slices f r 3) (h0 : |z0| < r) (h1 : |z1| < r)
    (hM : ∀ y0 y1 : ℝ, |y0| ≤ |z0| → |y1| ≤ |z1| → ∀ j ≤ 3, |pd2' f (3 - j) j y0 y1| ≤ M)
    (v0 : f 0 0 = 0) (v1 : pd2' f 1 0 0 0 = 0) (v2 : pd2' f 0 1 0 0 = 0) :
    |f z0 z1 - (pd2' f 2 0 0 0 / 2 * z0 ^ 2 + pd2' f 1 1 0 0 * (z0 * z1) + pd2' f 0 2 0 0 / 2 * z1 ^ 2)|
      ≤ M * (|z0| + |z1|) ^ 3 / 6 := by
  have h := taylor2_gen (N := 3) (by norm_num) hs h0 h1 hM
  have e00 : pd2' f 0 0 0 0 = 0 := by rw [pd2'_zero]; exact v0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
    pow_zero, pow_one, Nat.sub_zero, zero_add] at h
  norm_num at h
  rw [e00, v1, v2] at h
  calc _ = |f z0 z1 - (0 + 0 * z0 + pd2' f 2 0 0 0 * z0 ^ 2 / 2 + (0 + pd2' f 1 1 0 0 * z0) * z1
        + pd2' f 0 2 0 0 * z1 ^ 2 / 2)| := by congr 1; ring
    _ ≤ _ := h
    _ = _ := by rw [show z0 ^ 2 = |z0| ^ 2 from (sq_abs z0).symm, show z1 ^ 2 = |z1| ^ 2 from (sq_abs z1).symm]; ring

/-- Order 2 with vanishing value. -/
theorem taylor2_van {f : ℝ → ℝ → ℝ} {r M z0 z1 : ℝ} (hs : Slices f r 2) (h0 : |z0| < r) (h1 : |z1| < r)
    (hM : ∀ y0 y1 : ℝ, |y0| ≤ |z0| → |y1| ≤ |z1| → ∀ j ≤ 2, |pd2' f (2 - j) j y0 y1| ≤ M) (v0 : f 0 0 = 0) :
    |f z0 z1 - (pd2' f 1 0 0 0 * z0 + pd2' f 0 1 0 0 * z1)| ≤ M * (|z0| + |z1|) ^ 2 / 2 := by
  have h := taylor2_gen (N := 2) (by norm_num) hs h0 h1 hM
  have e00 : pd2' f 0 0 0 0 = 0 := by rw [pd2'_zero]; exact v0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
    pow_zero, pow_one, Nat.sub_zero, zero_add] at h
  norm_num at h
  rw [e00] at h
  calc _ = |f z0 z1 - (0 + pd2' f 1 0 0 0 * z0 + pd2' f 0 1 0 0 * z1)| := by congr 1; ring
    _ ≤ _ := h
    _ = _ := by rw [show z0 ^ 2 = |z0| ^ 2 from (sq_abs z0).symm, show z1 ^ 2 = |z1| ^ 2 from (sq_abs z1).symm]; ring

/-- Order 1. -/
theorem taylor1_val {f : ℝ → ℝ → ℝ} {r M z0 z1 : ℝ} (hs : Slices f r 1) (h0 : |z0| < r) (h1 : |z1| < r)
    (hM : ∀ y0 y1 : ℝ, |y0| ≤ |z0| → |y1| ≤ |z1| → ∀ j ≤ 1, |pd2' f (1 - j) j y0 y1| ≤ M) :
    |f z0 z1 - f 0 0| ≤ M * (|z0| + |z1|) := by
  have h := taylor2_gen (N := 1) (by norm_num) hs h0 h1 hM
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, pow_zero, pow_one,
    Nat.sub_zero, zero_add] at h
  norm_num at h
  rw [pd2'_zero] at h
  exact h

/-! ### `QR` on the jet box -/

section qr

variable (S : Shrinker) (D : SlowData)

theorem remBox_nonneg {Ψ : ℝ → ℝ} {α x M1 M2 M3 : ℝ} (hR : RemBox S D Ψ α x M1 M2 M3) :
    0 ≤ M1 ∧ 0 ≤ M2 ∧ 0 ≤ M3 := by
  obtain ⟨h3, h2, h1⟩ := hR 0 0 (by norm_num) (by norm_num)
  exact ⟨(abs_nonneg _).trans (h1 0 (by norm_num)), (abs_nonneg _).trans (h2 0 (by norm_num)),
    (abs_nonneg _).trans (h3 0 (by norm_num))⟩

/-- **The Taylor form of `QR`** on the jet box (from `QRAt` and `RemBox`). -/
theorem qr_taylor {Ψ : ℝ → ℝ} {α x M1 M2 M3 : ℝ} (hq : QRAt S D Ψ α x) (hR : RemBox S D Ψ α x M1 M2 M3)
    {z0 z1 : ℝ} (h0 : |z0| ≤ 0.02) (h1 : |z1| ≤ 0.02) (z2 : ℝ) :
    |QR S D Ψ α x z0 z1 z2 - (gam00 S D Ψ α x * z0 ^ 2 + gam01 S D Ψ α x * (z0 * z1) + gam11 S D Ψ α x * z1 ^ 2
        + gam02 S D Ψ α x * (z0 * z2) + gam12 S D Ψ α x * (z1 * z2) + gam22 S D Ψ α x * z2 ^ 2)|
      ≤ M3 * (|z0| + |z1|) ^ 3 / 6 + |z2| * (M2 * (|z0| + |z1|) ^ 2 / 2) + z2 ^ 2 * (M1 * (|z0| + |z1|)) := by
  have r0 : |z0| < 1 / 40 := by linarith
  have r1 : |z1| < 1 / 40 := by linarith
  have bx : ∀ y0 y1 : ℝ, |y0| ≤ |z0| → |y1| ≤ |z1| → |y0| ≤ 0.02 ∧ |y1| ≤ 0.02 :=
    fun y0 y1 a b => ⟨a.trans h0, b.trans h1⟩
  have s0 : Slices (Q0 S D Ψ α x) (1 / 40) 3 :=
    ⟨fun z hz => by exact_mod_cast hq.s0 z hz, fun j hj => hq.s0j j hj⟩
  have s1 : Slices (Q1 S D Ψ α x) (1 / 40) 2 :=
    ⟨fun z hz => by exact_mod_cast hq.s1 z hz, fun j hj => hq.s1j j hj⟩
  have s2 : Slices (Q2 S D Ψ α x) (1 / 40) 1 :=
    ⟨fun z hz => by exact_mod_cast hq.s2 z hz, fun j hj => hq.s2j j hj⟩
  have t0 := taylor3_van (M := M3) s0 r0 r1
    (fun y0 y1 a b j hj => by
      obtain ⟨c0, c1⟩ := bx y0 y1 a b
      exact (hR y0 y1 c0 c1).1 j hj) hq.v0 hq.v1 hq.v2
  have t1 := taylor2_van (M := M2) s1 r0 r1
    (fun y0 y1 a b j hj => by
      obtain ⟨c0, c1⟩ := bx y0 y1 a b
      exact (hR y0 y1 c0 c1).2.1 j hj) hq.v3
  have t2 := taylor1_val (M := M1) s2 r0 r1
    (fun y0 y1 a b j hj => by
      obtain ⟨c0, c1⟩ := bx y0 y1 a b
      exact (hR y0 y1 c0 c1).2.2 j hj)
  rw [hq.shape z0 z1 z2 h0 h1]
  have e : Q0 S D Ψ α x z0 z1 + Q1 S D Ψ α x z0 z1 * z2 + Q2 S D Ψ α x z0 z1 * z2 ^ 2
      - (gam00 S D Ψ α x * z0 ^ 2 + gam01 S D Ψ α x * (z0 * z1) + gam11 S D Ψ α x * z1 ^ 2
        + gam02 S D Ψ α x * (z0 * z2) + gam12 S D Ψ α x * (z1 * z2) + gam22 S D Ψ α x * z2 ^ 2)
      = (Q0 S D Ψ α x z0 z1 - (pd2' (Q0 S D Ψ α x) 2 0 0 0 / 2 * z0 ^ 2 + pd2' (Q0 S D Ψ α x) 1 1 0 0 * (z0 * z1)
          + pd2' (Q0 S D Ψ α x) 0 2 0 0 / 2 * z1 ^ 2))
        + z2 * (Q1 S D Ψ α x z0 z1 - (pd2' (Q1 S D Ψ α x) 1 0 0 0 * z0 + pd2' (Q1 S D Ψ α x) 0 1 0 0 * z1))
        + z2 ^ 2 * (Q2 S D Ψ α x z0 z1 - Q2 S D Ψ α x 0 0) := by
    simp only [gam00, gam01, gam11, gam02, gam12, gam22, pd2_eq_pd2']; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t0 ?_)) ?_)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left t1 (abs_nonneg _)
  · rw [abs_mul, abs_of_nonneg (sq_nonneg z2)]; exact mul_le_mul_of_nonneg_left t2 (sq_nonneg _)

/-- **`|QR|` as a quadratic form** in `(|z₀|, |z₁|, |z₂|)` with the coefficients of `Core.Jq*` (`η = 0.02`). -/
theorem qr_abs_le {Ψ : ℝ → ℝ} {α x M1 M2 M3 : ℝ} (hq : QRAt S D Ψ α x) (hR : RemBox S D Ψ α x M1 M2 M3)
    {z0 z1 : ℝ} (h0 : |z0| ≤ 0.02) (h1 : |z1| ≤ 0.02) (z2 : ℝ) :
    |QR S D Ψ α x z0 z1 z2| ≤ (|gam00 S D Ψ α x| + 0.02 * (M3 / 3)) * z0 ^ 2
      + (|gam01 S D Ψ α x| + 0.02 * (2 * M3 / 3)) * (|z0| * |z1|) + (|gam11 S D Ψ α x| + 0.02 * (M3 / 3)) * z1 ^ 2
      + (|gam02 S D Ψ α x| + 0.02 * M2) * (|z0| * |z2|) + (|gam12 S D Ψ α x| + 0.02 * M2) * (|z1| * |z2|)
      + (|gam22 S D Ψ α x| + 0.02 * (2 * M1)) * z2 ^ 2 := by
  obtain ⟨m1, m2, m3⟩ := remBox_nonneg S D hR
  have ht := qr_taylor S D hq hR h0 h1 z2
  set a := |z0|; set b := |z1|; set c := |z2|
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := abs_nonneg _
  have hc : 0 ≤ c := abs_nonneg _
  have hab : a + b ≤ 0.04 := by linarith
  have q0 : z0 ^ 2 = a ^ 2 := (sq_abs z0).symm
  have q1 : z1 ^ 2 = b ^ 2 := (sq_abs z1).symm
  have q2 : z2 ^ 2 = c ^ 2 := (sq_abs z2).symm
  -- the polynomial part
  have hp : |gam00 S D Ψ α x * z0 ^ 2 + gam01 S D Ψ α x * (z0 * z1) + gam11 S D Ψ α x * z1 ^ 2
        + gam02 S D Ψ α x * (z0 * z2) + gam12 S D Ψ α x * (z1 * z2) + gam22 S D Ψ α x * z2 ^ 2|
      ≤ |gam00 S D Ψ α x| * a ^ 2 + |gam01 S D Ψ α x| * (a * b) + |gam11 S D Ψ α x| * b ^ 2
        + |gam02 S D Ψ α x| * (a * c) + |gam12 S D Ψ α x| * (b * c) + |gam22 S D Ψ α x| * c ^ 2 := by
    have e : ∀ (g u : ℝ), |g * u| = |g| * |u| := fun g u => abs_mul g u
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)) ?_)) ?_)
    all_goals rw [e]
    · rw [abs_pow]
    · rw [abs_mul]
    · rw [abs_pow]
    · rw [abs_mul]
    · rw [abs_mul]
    · rw [abs_pow]
  -- the remainder part
  have c3 : (a + b) ^ 3 ≤ 0.04 * (a + b) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hab (sq_nonneg (a + b)); nlinarith
  have c2 : (a + b) ^ 2 ≤ 0.04 * (a + b) := by
    have := mul_le_mul_of_nonneg_left hab (add_nonneg ha hb); nlinarith
  have hr : M3 * (a + b) ^ 3 / 6 + c * (M2 * (a + b) ^ 2 / 2) + z2 ^ 2 * (M1 * (a + b))
      ≤ 0.02 * (M3 / 3) * a ^ 2 + 0.02 * (2 * M3 / 3) * (a * b) + 0.02 * (M3 / 3) * b ^ 2
        + 0.02 * M2 * (a * c) + 0.02 * M2 * (b * c) + 0.02 * (2 * M1) * c ^ 2 := by
    rw [q2]
    have e3 := mul_le_mul_of_nonneg_left c3 m3
    have e2 := mul_le_mul_of_nonneg_left c2 (mul_nonneg hc m2)
    have e1 := mul_le_mul_of_nonneg_left hab (mul_nonneg (sq_nonneg c) m1)
    nlinarith
  have hQ := abs_sub_abs_le_abs_sub (QR S D Ψ α x z0 z1 z2) (gam00 S D Ψ α x * z0 ^ 2 + gam01 S D Ψ α x * (z0 * z1)
    + gam11 S D Ψ α x * z1 ^ 2 + gam02 S D Ψ α x * (z0 * z2) + gam12 S D Ψ α x * (z1 * z2) + gam22 S D Ψ α x * z2 ^ 2)
  rw [q0, q1, q2]
  nlinarith [hp, hr, ht, hQ]

end qr

end CWFlow.Hairclip.ModM
