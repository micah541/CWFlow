import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Unit M: interval membership and its arithmetic (real side of the generated chain)

`Mem x lo hi : lo ≤ x ∧ x ≤ hi`. Each lemma takes the closed side conditions on the interval ends as hypotheses
(fields of `ModArith`, proved by `norm_num` at the literals) and gives the box of the result. Products use the four
corner conditions (bilinearity), so no `min`/`max` appears in any closed fact. Also: the scalar tools used by the
hand-written parts of unit M (square-root bounds, `λ_max` of a symmetric `2 × 2` form, the `LDLᵀ` copositivity
certificate, 2-vector Minkowski).
-/

noncomputable section

namespace CWFlow.Hairclip.ModM

/-- `x ∈ [lo, hi]`. -/
def Mem (x lo hi : ℝ) : Prop := lo ≤ x ∧ x ≤ hi

theorem mem_add {x y a b c d L U : ℝ} (hx : Mem x a b) (hy : Mem y c d) (hl : L ≤ a + c) (hu : b + d ≤ U) :
    Mem (x + y) L U :=
  ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩

theorem mem_sub {x y a b c d L U : ℝ} (hx : Mem x a b) (hy : Mem y c d) (hl : L ≤ a - d) (hu : b - c ≤ U) :
    Mem (x - y) L U :=
  ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

theorem mem_neg {x a b L U : ℝ} (hx : Mem x a b) (hl : L ≤ -b) (hu : -a ≤ U) : Mem (-x) L U :=
  ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- Bilinearity: on a box, `xy` lies between the least and the greatest corner value. -/
theorem mul_ge_corner {x y a b c d L : ℝ} (hx : Mem x a b) (hy : Mem y c d) (h0 : L ≤ a * c) (h1 : L ≤ a * d)
    (h2 : L ≤ b * c) (h3 : L ≤ b * d) : L ≤ x * y := by
  obtain ⟨hxa, hxb⟩ := hx
  obtain ⟨hyc, hyd⟩ := hy
  -- `x y` is affine in `y` for fixed `x`, so it is at least its value at an end; that value is affine in `x`.
  have hc : L ≤ x * c := by
    rcases le_total 0 c with hc0 | hc0
    · nlinarith [mul_le_mul_of_nonneg_right hxa hc0]
    · nlinarith [mul_le_mul_of_nonpos_right hxb hc0]
  have hd : L ≤ x * d := by
    rcases le_total 0 d with hd0 | hd0
    · nlinarith [mul_le_mul_of_nonneg_right hxa hd0]
    · nlinarith [mul_le_mul_of_nonpos_right hxb hd0]
  rcases le_total 0 x with hx0 | hx0
  · nlinarith [mul_le_mul_of_nonneg_left hyc hx0]
  · nlinarith [mul_le_mul_of_nonpos_left hyd hx0]

theorem mul_le_corner {x y a b c d U : ℝ} (hx : Mem x a b) (hy : Mem y c d) (h0 : a * c ≤ U) (h1 : a * d ≤ U)
    (h2 : b * c ≤ U) (h3 : b * d ≤ U) : x * y ≤ U := by
  have hx' : Mem (-x) (-b) (-a) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have := mul_ge_corner (L := -U) hx' hy (by linarith) (by linarith) (by linarith) (by linarith)
  linarith [neg_mul x y]

theorem mem_mul {x y a b c d L U : ℝ} (hx : Mem x a b) (hy : Mem y c d) (l0 : L ≤ a * c) (l1 : L ≤ a * d)
    (l2 : L ≤ b * c) (l3 : L ≤ b * d) (u0 : a * c ≤ U) (u1 : a * d ≤ U) (u2 : b * c ≤ U) (u3 : b * d ≤ U) :
    Mem (x * y) L U :=
  ⟨mul_ge_corner hx hy l0 l1 l2 l3, mul_le_corner hx hy u0 u1 u2 u3⟩

theorem mem_sq_pos {x a b L U : ℝ} (hx : Mem x a b) (hs : 0 ≤ a) (hl : L ≤ a * a) (hu : b * b ≤ U) :
    Mem (x ^ 2) L U := by
  obtain ⟨h1, h2⟩ := hx
  exact ⟨by nlinarith, by nlinarith⟩

theorem mem_sq_neg {x a b L U : ℝ} (hx : Mem x a b) (hs : b ≤ 0) (hl : L ≤ b * b) (hu : a * a ≤ U) :
    Mem (x ^ 2) L U := by
  obtain ⟨h1, h2⟩ := hx
  exact ⟨by nlinarith, by nlinarith⟩

theorem mem_sq {x a b L U : ℝ} (hx : Mem x a b) (hl : L ≤ 0) (hu0 : a * a ≤ U) (hu1 : b * b ≤ U) :
    Mem (x ^ 2) L U := by
  obtain ⟨h1, h2⟩ := hx
  refine ⟨hl.trans (sq_nonneg x), ?_⟩
  rcases le_total 0 x with h0 | h0
  · nlinarith
  · nlinarith

theorem mem_inv {x a b L U : ℝ} (hx : Mem x a b) (hp : 0 < a) (hs : 0 ≤ L) (hl : L * b ≤ 1) (hu : 1 ≤ U * a) :
    Mem x⁻¹ L U := by
  obtain ⟨h1, h2⟩ := hx
  have hx0 : 0 < x := hp.trans_le h1
  have hxi : 0 < x⁻¹ := inv_pos.2 hx0
  have hxx : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0.ne'
  refine ⟨?_, ?_⟩
  · have hLx : L * x ≤ 1 := (mul_le_mul_of_nonneg_left h2 hs).trans hl
    calc L = (L * x) * x⁻¹ := by rw [mul_assoc, hxx, mul_one]
      _ ≤ 1 * x⁻¹ := mul_le_mul_of_nonneg_right hLx hxi.le
      _ = x⁻¹ := one_mul _
  · have hU0 : 0 ≤ U := by
      by_contra hneg
      have hneg' : U < 0 := lt_of_not_ge hneg
      nlinarith
    have hUx : 1 ≤ U * x := hu.trans (mul_le_mul_of_nonneg_left h1 hU0)
    calc x⁻¹ = x⁻¹ * 1 := (mul_one _).symm
      _ ≤ x⁻¹ * (U * x) := mul_le_mul_of_nonneg_left hUx hxi.le
      _ = U := by rw [mul_comm U x, ← mul_assoc, mul_comm x⁻¹ x, hxx, one_mul]

theorem abs_le_of_mem {x a b M : ℝ} (hx : Mem x a b) (hl : -M ≤ a) (hu : b ≤ M) : |x| ≤ M :=
  abs_le.2 ⟨hl.trans hx.1, hx.2.trans hu⟩

theorem mem_of_abs_le {x g lo : ℝ} (h : |x| ≤ g) (hlo : lo ≤ -g) : Mem x lo g :=
  ⟨hlo.trans (neg_le_of_abs_le h), le_of_abs_le h⟩

theorem Mem.mono {x a b a' b' : ℝ} (hx : Mem x a b) (ha : a' ≤ a) (hb : b ≤ b') : Mem x a' b' :=
  ⟨ha.trans hx.1, hx.2.trans hb⟩

/-! ### Scalar tools -/

/-- `√v ≤ s` from `v ≤ s²`, `s ≥ 0`. -/
theorem sqrt_le_of_sq {v s : ℝ} (hs : 0 ≤ s) (h : v ≤ s * s) : Real.sqrt v ≤ s :=
  Real.sqrt_le_iff.2 ⟨hs, by nlinarith⟩

/-- `|x| ≤ s` from `x² ≤ v ≤ s·s`, `s ≥ 0`. -/
theorem abs_le_of_sq_le {x v s : ℝ} (hs : 0 ≤ s) (hx : x ^ 2 ≤ v) (h : v ≤ s * s) : |x| ≤ s := by
  rw [← Real.sqrt_sq_eq_abs]
  exact sqrt_le_of_sq hs (hx.trans h)

/-- **`λ_max` of a symmetric `2 × 2` form**: if `p ≤ P`, `r ≤ R`, `|q| ≤ Q`, `Λ ≥ P`, `Λ ≥ R`,
`(Λ − P)(Λ − R) ≥ Q²`, then `p y₁² + 2q y₁y₂ + r y₂² ≤ Λ(y₁² + y₂²)`. -/
theorem quad2_le {p q r P Q R Λ y1 y2 : ℝ} (hp : p ≤ P) (hr : r ≤ R) (hq : |q| ≤ Q) (h1 : P ≤ Λ) (h2 : R ≤ Λ)
    (h3 : Q * Q ≤ (Λ - P) * (Λ - R)) :
    p * y1 ^ 2 + 2 * q * (y1 * y2) + r * y2 ^ 2 ≤ Λ * (y1 ^ 2 + y2 ^ 2) := by
  have hQ : 0 ≤ Q := (abs_nonneg q).trans hq
  have hP : 0 ≤ Λ - P := by linarith
  have hR : 0 ≤ Λ - R := by linarith
  -- (Λ−P)y₁² + (Λ−R)y₂² ≥ 2Q|y₁||y₂| ≥ 2q y₁y₂
  have hqy : q * (y1 * y2) ≤ Q * (|y1| * |y2|) := by
    calc q * (y1 * y2) ≤ |q * (y1 * y2)| := le_abs_self _
      _ = |q| * (|y1| * |y2|) := by rw [abs_mul, abs_mul]
      _ ≤ Q * (|y1| * |y2|) := mul_le_mul_of_nonneg_right hq (by positivity)
  have hamgm : 2 * Q * (|y1| * |y2|) ≤ (Λ - P) * y1 ^ 2 + (Λ - R) * y2 ^ 2 := by
    have e1 : y1 ^ 2 = |y1| ^ 2 := (sq_abs y1).symm
    have e2 : y2 ^ 2 = |y2| ^ 2 := (sq_abs y2).symm
    rw [e1, e2]
    set u := |y1|; set w := |y2|
    have hu : 0 ≤ u := abs_nonneg _
    have hw : 0 ≤ w := abs_nonneg _
    -- (√(Λ−P) u − √(Λ−R) w)² ≥ 0 and √(Λ−P)√(Λ−R) ≥ Q
    have hs : Q ≤ Real.sqrt (Λ - P) * Real.sqrt (Λ - R) := by
      rw [← Real.sqrt_mul hP]
      exact Real.le_sqrt_of_sq_le (by nlinarith)
    have hsP := Real.sq_sqrt hP
    have hsR := Real.sq_sqrt hR
    nlinarith [sq_nonneg (Real.sqrt (Λ - P) * u - Real.sqrt (Λ - R) * w), mul_nonneg hu hw,
      mul_le_mul_of_nonneg_right hs (mul_nonneg hu hw)]
  nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg y1), mul_le_mul_of_nonneg_right hr (sq_nonneg y2)]

/-- **Copositivity from an `LDLᵀ` certificate with an entrywise nonnegative residual** (Diananda form): if
`q(N₀ + N₁ + N₂)² − Σ_{k≤l} J_{kl}N_kN_l = Nᵀ(LDLᵀ + R)N` with `D ≥ 0` and `R ≥ 0` entrywise, then the form is
`≥ 0` on `N ≥ 0`. Stated entrywise: `A_{kl} = q − J_{kl}/2` (`k < l`), `A_{kk} = q − J_{kk}`, `LDLᵀ_{kl} ≤ A_{kl}`. -/
theorem copos_of_ldl {q j00 j01 j11 j02 j12 j22 d0 d1 d2 l0 l1 l2 N0 N1 N2 : ℝ}
    (hd0 : 0 ≤ d0) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2)
    (r00 : d0 ≤ q - j00) (r01 : d0 * l0 ≤ q - j01 / 2) (r02 : d0 * l1 ≤ q - j02 / 2)
    (r11 : d0 * l0 * l0 + d1 ≤ q - j11) (r12 : d0 * l0 * l1 + d1 * l2 ≤ q - j12 / 2)
    (r22 : d0 * l1 * l1 + d1 * l2 * l2 + d2 ≤ q - j22)
    (h0 : 0 ≤ N0) (h1 : 0 ≤ N1) (h2 : 0 ≤ N2) :
    j00 * N0 ^ 2 + j01 * (N0 * N1) + j11 * N1 ^ 2 + j02 * (N0 * N2) + j12 * (N1 * N2) + j22 * N2 ^ 2
      ≤ q * (N0 + N1 + N2) ^ 2 := by
  have key : 0 ≤ d0 * (N0 + l0 * N1 + l1 * N2) ^ 2 + d1 * (N1 + l2 * N2) ^ 2 + d2 * N2 ^ 2 := by positivity
  have e01 := mul_le_mul_of_nonneg_right r01 (mul_nonneg h0 h1)
  have e02 := mul_le_mul_of_nonneg_right r02 (mul_nonneg h0 h2)
  have e12 := mul_le_mul_of_nonneg_right r12 (mul_nonneg h1 h2)
  have e00 := mul_le_mul_of_nonneg_right r00 (sq_nonneg N0)
  have e11 := mul_le_mul_of_nonneg_right r11 (sq_nonneg N1)
  have e22 := mul_le_mul_of_nonneg_right r22 (sq_nonneg N2)
  nlinarith [key]

/-- 2-vector triangle inequality. -/
theorem sqrt_add_le (a b c d : ℝ) :
    Real.sqrt ((a + c) ^ 2 + (b + d) ^ 2) ≤ Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (c ^ 2 + d ^ 2) := by
  rw [Real.sqrt_le_left (by positivity)]
  · have h1 := Real.sq_sqrt (by positivity : (0:ℝ) ≤ a ^ 2 + b ^ 2)
    have h2 := Real.sq_sqrt (by positivity : (0:ℝ) ≤ c ^ 2 + d ^ 2)
    have hcs : a * c + b * d ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) := by
      rw [← Real.sqrt_mul (by positivity)]
      apply Real.le_sqrt_of_sq_le
      nlinarith [sq_nonneg (a * d - b * c)]
    nlinarith

/-- Monotonicity of the 2-norm in the absolute values. -/
theorem sqrt_sq_le_of_abs {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ Real.sqrt (A ^ 2 + B ^ 2) := by
  apply Real.sqrt_le_sqrt
  have := sq_le_sq' (neg_le_of_abs_le ha) (le_of_abs_le ha)
  have := sq_le_sq' (neg_le_of_abs_le hb) (le_of_abs_le hb)
  linarith

end CWFlow.Hairclip.ModM
