import CWFlow.Hairclip.E02S.NlIdent
import CWFlow.Hairclip.Toolkit.WL2

/-!
# WP20R, E0_nl unit N7 (generic): the cubic form and weighted quadratic forms on an interval

* `cfGen c h` is the 20-monomial sum `Σ C_abc|h₀|^a|h₁|^b|h₂|^c` of `NumE0T.cfSum r` (all seven regions have the
  same monomials), `cubGen c N s` the verifier's bound `cubReg r` (`Expr.lean`: two factors in `L²(ρ)`, the others by
  their sups; grouping of `rhs_iv.py:29–37`).
* `cfGen_le`: for `C_abc ≥ 0`, `|h₀| ≤ s₀`, `|h₁| ≤ s₁`: `½cfGen ≤ qf p (h)` with the six pair coefficients `pc`;
  `cubGen_eq`: `cubGen = Σ p_XY N_X N_Y`.
* `int_qf_le`: `∫ W·qf p (f) ≤ Σ p_XY ‖f_X‖‖f_Y‖` (Cauchy–Schwarz, `Toolkit.integral_W_abs_mul_le_of_ii`).
-/

open Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.E02S.NlJ

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.EIS CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit

/-- The 20 coefficients of a cubic table region. -/
structure CubC where
  c012 : ℝ
  c021 : ℝ
  c022 : ℝ
  c030 : ℝ
  c031 : ℝ
  c032 : ℝ
  c102 : ℝ
  c111 : ℝ
  c112 : ℝ
  c120 : ℝ
  c121 : ℝ
  c122 : ℝ
  c201 : ℝ
  c202 : ℝ
  c210 : ℝ
  c211 : ℝ
  c212 : ℝ
  c300 : ℝ
  c301 : ℝ
  c302 : ℝ

/-- All coefficients nonnegative. -/
def CubC.Nonneg (c : CubC) : Prop :=
  0 ≤ c.c012 ∧ 0 ≤ c.c021 ∧ 0 ≤ c.c022 ∧ 0 ≤ c.c030 ∧ 0 ≤ c.c031 ∧ 0 ≤ c.c032 ∧ 0 ≤ c.c102 ∧ 0 ≤ c.c111 ∧
    0 ≤ c.c112 ∧ 0 ≤ c.c120 ∧ 0 ≤ c.c121 ∧ 0 ≤ c.c122 ∧ 0 ≤ c.c201 ∧ 0 ≤ c.c202 ∧ 0 ≤ c.c210 ∧ 0 ≤ c.c211 ∧
    0 ≤ c.c212 ∧ 0 ≤ c.c300 ∧ 0 ≤ c.c301 ∧ 0 ≤ c.c302

/-- `Σ C_abc |h₀|^a|h₁|^b|h₂|^c` (the monomials of `cfSum0 … cfSum6`). -/
def cfGen (c : CubC) (h0 h1 h2 : ℝ) : ℝ :=
  c.c012 * |h1| * |h2| ^ 2 + c.c021 * |h1| ^ 2 * |h2| + c.c022 * |h1| ^ 2 * |h2| ^ 2 + c.c030 * |h1| ^ 3
    + c.c031 * |h1| ^ 3 * |h2| + c.c032 * |h1| ^ 3 * |h2| ^ 2 + c.c102 * |h0| * |h2| ^ 2 + c.c111 * |h0| * |h1| * |h2|
    + c.c112 * |h0| * |h1| * |h2| ^ 2 + c.c120 * |h0| * |h1| ^ 2 + c.c121 * |h0| * |h1| ^ 2 * |h2|
    + c.c122 * |h0| * |h1| ^ 2 * |h2| ^ 2 + c.c201 * |h0| ^ 2 * |h2| + c.c202 * |h0| ^ 2 * |h2| ^ 2
    + c.c210 * |h0| ^ 2 * |h1| + c.c211 * |h0| ^ 2 * |h1| * |h2| + c.c212 * |h0| ^ 2 * |h1| * |h2| ^ 2
    + c.c300 * |h0| ^ 3 + c.c301 * |h0| ^ 3 * |h2| + c.c302 * |h0| ^ 3 * |h2| ^ 2

/-- The verifier's bound (the monomials of `cubReg0 … cubReg6`, `A, W₁, B` the `L²(ρ)` norms, `s0, s1` sups). -/
def cubGen (c : CubC) (A W1 B s0 s1 : ℝ) : ℝ :=
    1 / 2 * c.c012 * B * B * s1 + 1 / 2 * c.c021 * B * W1 * s1 + 1 / 2 * c.c022 * B * B * s1 * s1
  + 1 / 2 * c.c030 * W1 * W1 * s1 + 1 / 2 * c.c031 * B * W1 * s1 * s1 + 1 / 2 * c.c032 * B * B * s1 * s1 * s1
  + 1 / 2 * c.c102 * B * B * s0 + 1 / 2 * c.c111 * B * W1 * s0 + 1 / 2 * c.c112 * B * B * s1 * s0
  + 1 / 2 * c.c120 * W1 * W1 * s0 + 1 / 2 * c.c121 * B * W1 * s1 * s0 + 1 / 2 * c.c122 * B * B * s1 * s1 * s0
  + 1 / 2 * c.c201 * B * A * s0 + 1 / 2 * c.c202 * B * B * s0 * s0 + 1 / 2 * c.c210 * W1 * A * s0
  + 1 / 2 * c.c211 * B * W1 * s0 * s0 + 1 / 2 * c.c212 * B * B * s1 * s0 * s0 + 1 / 2 * c.c300 * A * A * s0
  + 1 / 2 * c.c301 * B * A * s0 * s0 + 1 / 2 * c.c302 * B * B * s0 * s0 * s0

/-- The six pair coefficients `(AA, AW, WW, AB, WB, BB)`. -/
structure PC where
  aa : ℝ
  aw : ℝ
  ww : ℝ
  ab : ℝ
  wb : ℝ
  bb : ℝ

/-- The pair coefficients of the cubic form. -/
def pc (c : CubC) (s0 s1 : ℝ) : PC where
  aa := 1 / 2 * (c.c300 * s0)
  aw := 1 / 2 * (c.c210 * s0)
  ww := 1 / 2 * (c.c030 * s1 + c.c120 * s0)
  ab := 1 / 2 * (c.c201 * s0 + c.c301 * s0 ^ 2)
  wb := 1 / 2 * (c.c021 * s1 + c.c031 * s1 ^ 2 + c.c111 * s0 + c.c121 * s1 * s0 + c.c211 * s0 ^ 2)
  bb := 1 / 2 * (c.c012 * s1 + c.c022 * s1 ^ 2 + c.c032 * s1 ^ 3 + c.c102 * s0 + c.c112 * s1 * s0
    + c.c122 * s1 ^ 2 * s0 + c.c202 * s0 ^ 2 + c.c212 * s1 * s0 ^ 2 + c.c302 * s0 ^ 3)

/-- The quadratic form `Σ p_XY |f_X||f_Y|`. -/
def qf (p : PC) (h0 h1 h2 : ℝ) : ℝ :=
  p.aa * h0 ^ 2 + p.aw * (|h0| * |h1|) + p.ww * h1 ^ 2 + p.ab * (|h0| * |h2|) + p.wb * (|h1| * |h2|) + p.bb * h2 ^ 2

/-- Its bound by norms. -/
def qfN (p : PC) (N0 N1 N2 : ℝ) : ℝ :=
  p.aa * N0 ^ 2 + p.aw * (N0 * N1) + p.ww * N1 ^ 2 + p.ab * (N0 * N2) + p.wb * (N1 * N2) + p.bb * N2 ^ 2

def PC.Nonneg (p : PC) : Prop := 0 ≤ p.aa ∧ 0 ≤ p.aw ∧ 0 ≤ p.ww ∧ 0 ≤ p.ab ∧ 0 ≤ p.wb ∧ 0 ≤ p.bb

theorem pc_nonneg {c : CubC} (hc : c.Nonneg) {s0 s1 : ℝ} (h0 : 0 ≤ s0) (h1 : 0 ≤ s1) : (pc c s0 s1).Nonneg := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20⟩ := hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [pc] <;> refine mul_nonneg (by norm_num) ?_ <;>
    (repeat' (first | apply add_nonneg | apply mul_nonneg | apply pow_nonneg)) <;> assumption

theorem cubGen_eq (c : CubC) (A W1 B s0 s1 : ℝ) : cubGen c A W1 B s0 s1 = qfN (pc c s0 s1) A W1 B := by
  simp only [cubGen, qfN, pc]; ring

/-- `c·x·y ≤ c·s·y` (`c, x, y ≥ 0`, `x ≤ s`). -/
theorem m3 {c x s y : ℝ} (hc : 0 ≤ c) (hxs : x ≤ s) (hy : 0 ≤ y) : c * x * y ≤ c * s * y := by
  have := mul_le_mul_of_nonneg_left hxs hc
  exact mul_le_mul_of_nonneg_right this hy

/-- **Pointwise**: `½cfGen ≤ qf (pc)`. -/
theorem cfGen_le {c : CubC} (hc : c.Nonneg) {h0 h1 h2 s0 s1 : ℝ} (e0 : |h0| ≤ s0) (e1 : |h1| ≤ s1) :
    1 / 2 * cfGen c h0 h1 h2 ≤ qf (pc c s0 s1) h0 h1 h2 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20⟩ := hc
  have z0 := abs_nonneg h0
  have z1 := abs_nonneg h1
  have z2 := abs_nonneg h2
  have q0 : |h0| ^ 2 ≤ s0 ^ 2 := pow_le_pow_left₀ z0 e0 2
  have q1 : |h1| ^ 2 ≤ s1 ^ 2 := pow_le_pow_left₀ z1 e1 2
  have r0 : |h0| ^ 3 ≤ s0 ^ 3 := pow_le_pow_left₀ z0 e0 3
  have r1 : |h1| ^ 3 ≤ s1 ^ 3 := pow_le_pow_left₀ z1 e1 3
  have hs0 : 0 ≤ s0 := z0.trans e0
  have hs1 : 0 ≤ s1 := z1.trans e1
  have t012 : c.c012 * |h1| * |h2| ^ 2 ≤ c.c012 * s1 * |h2| ^ 2 := by
    exact m3 a1 e1 (by positivity)
  have t021 : c.c021 * |h1| ^ 2 * |h2| ≤ c.c021 * s1 * (|h1| * |h2|) := by
    calc c.c021 * |h1| ^ 2 * |h2| = c.c021 * |h1| * (|h1| * |h2|) := by ring
      _ ≤ _ := m3 a2 e1 (mul_nonneg z1 z2)
  have t022 : c.c022 * |h1| ^ 2 * |h2| ^ 2 ≤ c.c022 * s1 ^ 2 * |h2| ^ 2 := by
    exact m3 a3 q1 (by positivity)
  have t030 : c.c030 * |h1| ^ 3 ≤ c.c030 * s1 * |h1| ^ 2 := by
    calc c.c030 * |h1| ^ 3 = c.c030 * |h1| * |h1| ^ 2 := by ring
      _ ≤ _ := m3 a4 e1 (sq_nonneg _)
  have t031 : c.c031 * |h1| ^ 3 * |h2| ≤ c.c031 * s1 ^ 2 * (|h1| * |h2|) := by
    calc c.c031 * |h1| ^ 3 * |h2| = c.c031 * |h1| ^ 2 * (|h1| * |h2|) := by ring
      _ ≤ _ := m3 a5 q1 (mul_nonneg z1 z2)
  have t032 : c.c032 * |h1| ^ 3 * |h2| ^ 2 ≤ c.c032 * s1 ^ 3 * |h2| ^ 2 := by
    exact m3 a6 r1 (by positivity)
  have t102 : c.c102 * |h0| * |h2| ^ 2 ≤ c.c102 * s0 * |h2| ^ 2 := by
    exact m3 a7 e0 (by positivity)
  have t111 : c.c111 * |h0| * |h1| * |h2| ≤ c.c111 * s0 * (|h1| * |h2|) := by
    calc c.c111 * |h0| * |h1| * |h2| = c.c111 * |h0| * (|h1| * |h2|) := by ring
      _ ≤ _ := m3 a8 e0 (mul_nonneg z1 z2)
  have t112 : c.c112 * |h0| * |h1| * |h2| ^ 2 ≤ c.c112 * (s1 * s0) * |h2| ^ 2 := by
    calc c.c112 * |h0| * |h1| * |h2| ^ 2 = c.c112 * (|h1| * |h0|) * |h2| ^ 2 := by ring
      _ ≤ _ := m3 a9 (mul_le_mul e1 e0 z0 hs1) (sq_nonneg _)
  have t120 : c.c120 * |h0| * |h1| ^ 2 ≤ c.c120 * s0 * |h1| ^ 2 := by
    exact m3 a10 e0 (by positivity)
  have t121 : c.c121 * |h0| * |h1| ^ 2 * |h2| ≤ c.c121 * (s1 * s0) * (|h1| * |h2|) := by
    calc c.c121 * |h0| * |h1| ^ 2 * |h2| = c.c121 * (|h1| * |h0|) * (|h1| * |h2|) := by ring
      _ ≤ _ := m3 a11 (mul_le_mul e1 e0 z0 hs1) (mul_nonneg z1 z2)
  have t122 : c.c122 * |h0| * |h1| ^ 2 * |h2| ^ 2 ≤ c.c122 * (s1 ^ 2 * s0) * |h2| ^ 2 := by
    calc c.c122 * |h0| * |h1| ^ 2 * |h2| ^ 2 = c.c122 * (|h1| ^ 2 * |h0|) * |h2| ^ 2 := by ring
      _ ≤ _ := m3 a12 (mul_le_mul q1 e0 z0 (sq_nonneg s1)) (sq_nonneg _)
  have t201 : c.c201 * |h0| ^ 2 * |h2| ≤ c.c201 * s0 * (|h0| * |h2|) := by
    calc c.c201 * |h0| ^ 2 * |h2| = c.c201 * |h0| * (|h0| * |h2|) := by ring
      _ ≤ _ := m3 a13 e0 (mul_nonneg z0 z2)
  have t202 : c.c202 * |h0| ^ 2 * |h2| ^ 2 ≤ c.c202 * s0 ^ 2 * |h2| ^ 2 := by
    exact m3 a14 q0 (by positivity)
  have t210 : c.c210 * |h0| ^ 2 * |h1| ≤ c.c210 * s0 * (|h0| * |h1|) := by
    calc c.c210 * |h0| ^ 2 * |h1| = c.c210 * |h0| * (|h0| * |h1|) := by ring
      _ ≤ _ := m3 a15 e0 (mul_nonneg z0 z1)
  have t211 : c.c211 * |h0| ^ 2 * |h1| * |h2| ≤ c.c211 * s0 ^ 2 * (|h1| * |h2|) := by
    calc c.c211 * |h0| ^ 2 * |h1| * |h2| = c.c211 * |h0| ^ 2 * (|h1| * |h2|) := by ring
      _ ≤ _ := m3 a16 q0 (mul_nonneg z1 z2)
  have t212 : c.c212 * |h0| ^ 2 * |h1| * |h2| ^ 2 ≤ c.c212 * (s1 * s0 ^ 2) * |h2| ^ 2 := by
    calc c.c212 * |h0| ^ 2 * |h1| * |h2| ^ 2 = c.c212 * (|h1| * |h0| ^ 2) * |h2| ^ 2 := by ring
      _ ≤ _ := m3 a17 (mul_le_mul e1 q0 (sq_nonneg _) hs1) (sq_nonneg _)
  have t300 : c.c300 * |h0| ^ 3 ≤ c.c300 * s0 * |h0| ^ 2 := by
    calc c.c300 * |h0| ^ 3 = c.c300 * |h0| * |h0| ^ 2 := by ring
      _ ≤ _ := m3 a18 e0 (sq_nonneg _)
  have t301 : c.c301 * |h0| ^ 3 * |h2| ≤ c.c301 * s0 ^ 2 * (|h0| * |h2|) := by
    calc c.c301 * |h0| ^ 3 * |h2| = c.c301 * |h0| ^ 2 * (|h0| * |h2|) := by ring
      _ ≤ _ := m3 a19 q0 (mul_nonneg z0 z2)
  have t302 : c.c302 * |h0| ^ 3 * |h2| ^ 2 ≤ c.c302 * s0 ^ 3 * |h2| ^ 2 := by
    exact m3 a20 r0 (by positivity)
  calc 1 / 2 * cfGen c h0 h1 h2 = 1 / 2 * (c.c012 * |h1| * |h2| ^ 2 + c.c021 * |h1| ^ 2 * |h2| + c.c022 * |h1| ^ 2 * |h2| ^ 2 + c.c030 * |h1| ^ 3 + c.c031 * |h1| ^ 3 * |h2| + c.c032 * |h1| ^ 3 * |h2| ^ 2 + c.c102 * |h0| * |h2| ^ 2 + c.c111 * |h0| * |h1| * |h2| + c.c112 * |h0| * |h1| * |h2| ^ 2 + c.c120 * |h0| * |h1| ^ 2 + c.c121 * |h0| * |h1| ^ 2 * |h2| + c.c122 * |h0| * |h1| ^ 2 * |h2| ^ 2 + c.c201 * |h0| ^ 2 * |h2| + c.c202 * |h0| ^ 2 * |h2| ^ 2 + c.c210 * |h0| ^ 2 * |h1| + c.c211 * |h0| ^ 2 * |h1| * |h2| + c.c212 * |h0| ^ 2 * |h1| * |h2| ^ 2 + c.c300 * |h0| ^ 3 + c.c301 * |h0| ^ 3 * |h2| + c.c302 * |h0| ^ 3 * |h2| ^ 2) := by simp only [cfGen]
    _ ≤ 1 / 2 * (c.c012 * s1 * |h2| ^ 2 + c.c021 * s1 * (|h1| * |h2|) + c.c022 * s1 ^ 2 * |h2| ^ 2 + c.c030 * s1 * |h1| ^ 2 + c.c031 * s1 ^ 2 * (|h1| * |h2|) + c.c032 * s1 ^ 3 * |h2| ^ 2 + c.c102 * s0 * |h2| ^ 2 + c.c111 * s0 * (|h1| * |h2|) + c.c112 * (s1 * s0) * |h2| ^ 2 + c.c120 * s0 * |h1| ^ 2 + c.c121 * (s1 * s0) * (|h1| * |h2|) + c.c122 * (s1 ^ 2 * s0) * |h2| ^ 2 + c.c201 * s0 * (|h0| * |h2|) + c.c202 * s0 ^ 2 * |h2| ^ 2 + c.c210 * s0 * (|h0| * |h1|) + c.c211 * s0 ^ 2 * (|h1| * |h2|) + c.c212 * (s1 * s0 ^ 2) * |h2| ^ 2 + c.c300 * s0 * |h0| ^ 2 + c.c301 * s0 ^ 2 * (|h0| * |h2|) + c.c302 * s0 ^ 3 * |h2| ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      linarith [t012, t021, t022, t030, t031, t032, t102, t111, t112, t120, t121, t122, t201, t202, t210, t211,
        t212, t300, t301, t302]
    _ = qf (pc c s0 s1) h0 h1 h2 := by
      simp only [qf, pc]; rw [← sq_abs h0, ← sq_abs h1, ← sq_abs h2]; ring

/-! ### Integration of a quadratic form -/

section int

variable {W f0 f1 f2 : ℝ → ℝ} {a b : ℝ}

theorem int_qf_le (hab : a ≤ b) (hW : ∀ x ∈ Icc a b, 0 ≤ W x) (hWc : ContinuousOn W (Icc a b))
    (c0 : ContinuousOn f0 (Icc a b)) (c1 : ContinuousOn f1 (Icc a b)) (c2 : ContinuousOn f2 (Icc a b))
    {p : PC} (hp : p.Nonneg) {N0 N1 N2 : ℝ} (n0 : wl2 W a b f0 ≤ N0) (n1 : wl2 W a b f1 ≤ N1)
    (n2 : wl2 W a b f2 ≤ N2) :
    ∫ x in a..b, W x * qf p (f0 x) (f1 x) (f2 x) ≤ qfN p N0 N1 N2 := by
  obtain ⟨paa, paw, pww, pab, pwb, pbb⟩ := hp
  have ii : ∀ g : ℝ → ℝ, ContinuousOn g (Icc a b) → IntervalIntegrable (fun x => W x * g x) volume a b :=
    fun g hg => ContinuousOn.intervalIntegrable_of_Icc hab (hWc.mul hg)
  have i00 := ii (fun x => f0 x ^ 2) (c0.pow 2)
  have i11 := ii (fun x => f1 x ^ 2) (c1.pow 2)
  have i22 := ii (fun x => f2 x ^ 2) (c2.pow 2)
  have i01 := ii (fun x => |f0 x * f1 x|) (c0.mul c1).abs
  have i02 := ii (fun x => |f0 x * f2 x|) (c0.mul c2).abs
  have i12 := ii (fun x => |f1 x * f2 x|) (c1.mul c2).abs
  have z0 : 0 ≤ N0 := (wl2_nonneg _ _ _ _).trans n0
  have z1 : 0 ≤ N1 := (wl2_nonneg _ _ _ _).trans n1
  have z2 : 0 ≤ N2 := (wl2_nonneg _ _ _ _).trans n2
  have s00 : ∫ x in a..b, W x * f0 x ^ 2 ≤ N0 ^ 2 := by
    rw [← wl2_sq hab hW]; exact pow_le_pow_left₀ (wl2_nonneg _ _ _ _) n0 2
  have s11 : ∫ x in a..b, W x * f1 x ^ 2 ≤ N1 ^ 2 := by
    rw [← wl2_sq hab hW]; exact pow_le_pow_left₀ (wl2_nonneg _ _ _ _) n1 2
  have s22 : ∫ x in a..b, W x * f2 x ^ 2 ≤ N2 ^ 2 := by
    rw [← wl2_sq hab hW]; exact pow_le_pow_left₀ (wl2_nonneg _ _ _ _) n2 2
  have cs : ∀ {g h : ℝ → ℝ} {Ng Nh : ℝ}, IntervalIntegrable (fun x => W x * g x ^ 2) volume a b →
      IntervalIntegrable (fun x => W x * h x ^ 2) volume a b →
      IntervalIntegrable (fun x => W x * |g x * h x|) volume a b → wl2 W a b g ≤ Ng → wl2 W a b h ≤ Nh →
      ∫ x in a..b, W x * |g x * h x| ≤ Ng * Nh := by
    intro g h Ng Nh ig ih igh ng nh
    exact (integral_W_abs_mul_le_of_ii hab hW ig ih igh).trans
      (mul_le_mul ng nh (wl2_nonneg _ _ _ _) ((wl2_nonneg _ _ _ _).trans ng))
  have s01 := cs i00 i11 i01 n0 n1
  have s02 := cs i00 i22 i02 n0 n2
  have s12 := cs i11 i22 i12 n1 n2
  have e : ∫ x in a..b, W x * qf p (f0 x) (f1 x) (f2 x)
      = p.aa * (∫ x in a..b, W x * f0 x ^ 2) + p.aw * (∫ x in a..b, W x * |f0 x * f1 x|)
        + p.ww * (∫ x in a..b, W x * f1 x ^ 2) + p.ab * (∫ x in a..b, W x * |f0 x * f2 x|)
        + p.wb * (∫ x in a..b, W x * |f1 x * f2 x|) + p.bb * (∫ x in a..b, W x * f2 x ^ 2) := by
    simp only [← intervalIntegral.integral_const_mul]
    rw [← integral_add (i00.const_mul _) (i01.const_mul _), ← integral_add ((i00.const_mul _).add (i01.const_mul _))
      (i11.const_mul _), ← integral_add (((i00.const_mul _).add (i01.const_mul _)).add (i11.const_mul _))
      (i02.const_mul _), ← integral_add ((((i00.const_mul _).add (i01.const_mul _)).add (i11.const_mul _)).add
      (i02.const_mul _)) (i12.const_mul _), ← integral_add (((((i00.const_mul _).add (i01.const_mul _)).add
      (i11.const_mul _)).add (i02.const_mul _)).add (i12.const_mul _)) (i22.const_mul _)]
    refine integral_congr fun x _ => ?_
    simp only [qf, abs_mul]; ring
  rw [e]; unfold qfN
  have := mul_le_mul_of_nonneg_left s00 paa
  have := mul_le_mul_of_nonneg_left s01 paw
  have := mul_le_mul_of_nonneg_left s11 pww
  have := mul_le_mul_of_nonneg_left s02 pab
  have := mul_le_mul_of_nonneg_left s12 pwb
  have := mul_le_mul_of_nonneg_left s22 pbb
  linarith

end int

/-- info: 'CWFlow.Hairclip.E02S.NlJ.int_qf_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms int_qf_le

/-- info: 'CWFlow.Hairclip.E02S.NlJ.cfGen_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cfGen_le

end CWFlow.Hairclip.E02S.NlJ
