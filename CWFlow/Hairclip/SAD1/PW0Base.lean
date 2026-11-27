import CWFlow.Hairclip.SAD1.DivAlg

/-!
# D1_PW0 (U6): the level-0 base classification, pointwise (Step 2 of `SA:` §A:sec:proof)

Records `writeup/lean_wp/D1_PW0/`. New file. Pure algebra on jet values at one point.

* `CZ_split_i`: each `CZ_{0,i}` is linear in the cutoff jets `X`: `CZ(X) = CZ(X_b) + CZ(X − X_b)`.
* `CZ_base`: with the base jets `X_b m = (−1)^m Ξ` (the core form of `Ξ^{(m)}`),
  `Σ_i CZ_{0,i} = εΞ·baseQ`, `baseQ = c₀₀z₀² + c₀₁z₀z₁ + c₁₁z₁² − 2A₂z₂²` with the signed level-0 coefficients.
* `base_pt` (the chain's `YC_base` + `classify_x` + `Reg.level` at level 0, `weights_exact.py`, `weights_t2.py:51`):
  under `|A_i^{(r)}| ≤ Ab_{ir} (+ At_{ir}|z₂|)`, `A₂ ≥ a_min`, `|z₀| ≤ Z₀`, `|z₁| ≤ Z₁` and a Young parameter `d > 0`,
  `baseQ ≤ YC₀ z₀² + YC₁ z₁² − (2a_min − 2d) z₂²` with **exactly** the chain's
  `YC₀ = 12Ab₀₀ + 10Ab₀₁ + 2Ab₀₂ + g₀₁/2 + (2At₀₂Z₀)²/(4d)`, `YC₁ = g₀₁/2 + g₁₁ + (At₁₁Z₁)²/(4d)`,
  `g₀₁ = 4Ab₀₀ + 2Ab₀₁ + 12Ab₁₀ + 60Ab₂₀ + 12Ab₂₁` (`Σ|co|Ab` over the 13 monomials of pair (0,1)),
  `g₁₁ = 2Ab₀₀ + 5Ab₁₀ + Ab₁₁ + 37Ab₂₀ + 5Ab₂₁`.
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW0

open CWFlow.Hairclip.Step3.SA.D1.Div

theorem CZ_split_0 (e : ℝ) (X Xb a z : ℕ → ℝ) :
    CZ_0_0 e X a z = CZ_0_0 e Xb a z + CZ_0_0 e (fun m => X m - Xb m) a z := by unfold CZ_0_0; ring
theorem CZ_split_1 (e : ℝ) (X Xb a z : ℕ → ℝ) :
    CZ_0_1 e X a z = CZ_0_1 e Xb a z + CZ_0_1 e (fun m => X m - Xb m) a z := by unfold CZ_0_1; ring
theorem CZ_split_2 (e : ℝ) (X Xb a z : ℕ → ℝ) :
    CZ_0_2 e X a z = CZ_0_2 e Xb a z + CZ_0_2 e (fun m => X m - Xb m) a z := by unfold CZ_0_2; ring

/-- The base quadratic form at level 0 (coefficient of `εΞ`). -/
def baseQ (a00 a01 a02 a10 a11 a20 a21 z0 z1 z2 : ℝ) : ℝ :=
  (-12 * a00 + 10 * a01 - 2 * a02) * z0 ^ 2 + (-2 * a01 - 12 * a10 - 60 * a20 + 12 * a21) * (z0 * z1)
    + (2 * a00 + 5 * a10 + a11 + 37 * a20 - 5 * a21) * z1 ^ 2 - 2 * a20 * z2 ^ 2

/-- The base jets `X_b m = (−1)^m w`. -/
def Xb (w : ℝ) : ℕ → ℝ := fun m => (-1) ^ m * w

theorem CZ_base (e w : ℝ) (a0 a1 a2 z : ℕ → ℝ) :
    CZ_0_0 e (Xb w) a0 z + CZ_0_1 e (Xb w) a1 z + CZ_0_2 e (Xb w) a2 z
      = e * w * baseQ (a0 0) (a0 1) (a0 2) (a1 0) (a1 1) (a2 0) (a2 1) (z 0) (z 1) (z 2) := by
  unfold CZ_0_0 CZ_0_1 CZ_0_2 Xb baseQ; ring

/-- `g₀₁`: the chain's bound of the pair-(0,1) coefficient. -/
def g01 (Ab00 Ab01 Ab10 Ab20 Ab21 : ℝ) : ℝ := 4 * Ab00 + 2 * Ab01 + 12 * Ab10 + 60 * Ab20 + 12 * Ab21
/-- `g₁₁`. -/
def g11 (Ab00 Ab10 Ab11 Ab20 Ab21 : ℝ) : ℝ := 2 * Ab00 + 5 * Ab10 + Ab11 + 37 * Ab20 + 5 * Ab21
/-- `YC₀`. -/
def YC0f (Ab00 Ab01 Ab02 At02 Ab10 Ab20 Ab21 Z0 d : ℝ) : ℝ :=
  12 * Ab00 + 10 * Ab01 + 2 * Ab02 + g01 Ab00 Ab01 Ab10 Ab20 Ab21 / 2 + (2 * At02 * Z0) ^ 2 / (4 * d)
/-- `YC₁`. -/
def YC1f (Ab00 Ab01 Ab10 Ab11 At11 Ab20 Ab21 Z1 d : ℝ) : ℝ :=
  g01 Ab00 Ab01 Ab10 Ab20 Ab21 / 2 + g11 Ab00 Ab10 Ab11 Ab20 Ab21 + (At11 * Z1) ^ 2 / (4 * d)

/-- Young: `w|x||y| ≤ d y² + w²/(4d) x²`. -/
theorem young_abs {w x y d : ℝ} (hd : 0 < d) : w * (|x| * |y|) ≤ d * y ^ 2 + w ^ 2 / (4 * d) * x ^ 2 := by
  have h1 : 0 ≤ (2 * d * |y| - w * |x|) ^ 2 / (4 * d) := by positivity
  have e : d * y ^ 2 + w ^ 2 / (4 * d) * x ^ 2 - w * (|x| * |y|) = (2 * d * |y| - w * |x|) ^ 2 / (4 * d) := by
    rw [← sq_abs y, ← sq_abs x]; field_simp; ring
  linarith

/-- **The level-0 base classification, pointwise.** -/
theorem base_pt {a00 a01 a02 a10 a11 a20 a21 z0 z1 z2 : ℝ}
    {Ab00 Ab01 Ab02 At02 Ab10 Ab11 At11 Ab20 Ab21 am Z0 Z1 d : ℝ}
    (h00 : |a00| ≤ Ab00) (h01 : |a01| ≤ Ab01) (h02 : |a02| ≤ Ab02 + At02 * |z2|) (h10 : |a10| ≤ Ab10)
    (h11 : |a11| ≤ Ab11 + At11 * |z2|) (h20 : |a20| ≤ Ab20) (h21 : |a21| ≤ Ab21) (ham : am ≤ a20)
    (hz0 : |z0| ≤ Z0) (hz1 : |z1| ≤ Z1) (hAt02 : 0 ≤ At02) (hAt11 : 0 ≤ At11) (hd : 0 < d) :
    baseQ a00 a01 a02 a10 a11 a20 a21 z0 z1 z2
      ≤ YC0f Ab00 Ab01 Ab02 At02 Ab10 Ab20 Ab21 Z0 d * z0 ^ 2 + YC1f Ab00 Ab01 Ab10 Ab11 At11 Ab20 Ab21 Z1 d * z1 ^ 2
        - (2 * am - 2 * d) * z2 ^ 2 := by
  have q0 : 0 ≤ z0 ^ 2 := sq_nonneg _
  have q1 : 0 ≤ z1 ^ 2 := sq_nonneg _
  have hA00 : 0 ≤ Ab00 := (abs_nonneg _).trans h00
  -- pair (0,0)
  have k00 : (-12 * a00 + 10 * a01 - 2 * a02) * z0 ^ 2 ≤ (12 * Ab00 + 10 * Ab01 + 2 * |a02|) * z0 ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ q0
    have := neg_abs_le a00; have := le_abs_self a01; have := neg_abs_le a02
    linarith
  have k02 : 2 * |a02| * z0 ^ 2 ≤ 2 * Ab02 * z0 ^ 2 + 2 * At02 * Z0 * (|z0| * |z2|) := by
    have e : z0 ^ 2 = |z0| * |z0| := by rw [← sq_abs]; ring
    have h1 : |a02| * z0 ^ 2 ≤ (Ab02 + At02 * |z2|) * z0 ^ 2 := mul_le_mul_of_nonneg_right h02 q0
    have h2 : At02 * |z2| * z0 ^ 2 ≤ At02 * Z0 * (|z0| * |z2|) := by
      rw [e]
      have := mul_le_mul_of_nonneg_left hz0 (mul_nonneg (mul_nonneg hAt02 (abs_nonneg z2)) (abs_nonneg z0))
      calc At02 * |z2| * (|z0| * |z0|) = At02 * |z2| * |z0| * |z0| := by ring
        _ ≤ At02 * |z2| * |z0| * Z0 := this
        _ = At02 * Z0 * (|z0| * |z2|) := by ring
    have e2 : (Ab02 + At02 * |z2|) * z0 ^ 2 = Ab02 * z0 ^ 2 + At02 * |z2| * z0 ^ 2 := by ring
    linarith
  have y02 := young_abs (w := 2 * At02 * Z0) (x := z0) (y := z2) hd
  -- pair (0,1)
  have k01 : (-2 * a01 - 12 * a10 - 60 * a20 + 12 * a21) * (z0 * z1)
      ≤ g01 Ab00 Ab01 Ab10 Ab20 Ab21 / 2 * z0 ^ 2 + g01 Ab00 Ab01 Ab10 Ab20 Ab21 / 2 * z1 ^ 2 := by
    have hc : |-2 * a01 - 12 * a10 - 60 * a20 + 12 * a21| ≤ g01 Ab00 Ab01 Ab10 Ab20 Ab21 := by
      unfold g01
      have := abs_le.1 h01; have := abs_le.1 h10; have := abs_le.1 h20; have := abs_le.1 h21
      rw [abs_le]; constructor <;> linarith
    have hz : |z0 * z1| ≤ (z0 ^ 2 + z1 ^ 2) / 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|z0| - |z1|), sq_abs z0, sq_abs z1]
    have := (le_abs_self _).trans (abs_mul (-2 * a01 - 12 * a10 - 60 * a20 + 12 * a21) (z0 * z1)).le
    have hg : 0 ≤ g01 Ab00 Ab01 Ab10 Ab20 Ab21 := (abs_nonneg _).trans hc
    calc _ ≤ |-2 * a01 - 12 * a10 - 60 * a20 + 12 * a21| * |z0 * z1| := this
      _ ≤ g01 Ab00 Ab01 Ab10 Ab20 Ab21 * ((z0 ^ 2 + z1 ^ 2) / 2) :=
          mul_le_mul hc hz (abs_nonneg _) hg
      _ = _ := by ring
  -- pair (1,1)
  have k11 : (2 * a00 + 5 * a10 + a11 + 37 * a20 - 5 * a21) * z1 ^ 2
      ≤ (2 * Ab00 + 5 * Ab10 + |a11| + 37 * Ab20 + 5 * Ab21) * z1 ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ q1
    have := le_abs_self a00; have := le_abs_self a10; have := le_abs_self a11; have := le_abs_self a20
    have := neg_abs_le a21
    linarith
  have k11' : |a11| * z1 ^ 2 ≤ Ab11 * z1 ^ 2 + At11 * Z1 * (|z1| * |z2|) := by
    have e : z1 ^ 2 = |z1| * |z1| := by rw [← sq_abs]; ring
    have h1 : |a11| * z1 ^ 2 ≤ (Ab11 + At11 * |z2|) * z1 ^ 2 := mul_le_mul_of_nonneg_right h11 q1
    have h2 : At11 * |z2| * z1 ^ 2 ≤ At11 * Z1 * (|z1| * |z2|) := by
      rw [e]
      have := mul_le_mul_of_nonneg_left hz1 (mul_nonneg (mul_nonneg hAt11 (abs_nonneg z2)) (abs_nonneg z1))
      calc At11 * |z2| * (|z1| * |z1|) = At11 * |z2| * |z1| * |z1| := by ring
        _ ≤ At11 * |z2| * |z1| * Z1 := this
        _ = At11 * Z1 * (|z1| * |z2|) := by ring
    have e2 : (Ab11 + At11 * |z2|) * z1 ^ 2 = Ab11 * z1 ^ 2 + At11 * |z2| * z1 ^ 2 := by ring
    linarith
  have y12 := young_abs (w := At11 * Z1) (x := z1) (y := z2) hd
  -- pair (2,2)
  have k22 : -2 * a20 * z2 ^ 2 ≤ -2 * am * z2 ^ 2 := by
    have := mul_le_mul_of_nonneg_right ham (sq_nonneg z2); linarith
  unfold baseQ YC0f YC1f g11
  linarith

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW0.CZ_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CZ_base
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW0.base_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms base_pt

end CWFlow.Hairclip.Step3.SA.D1.PW0
