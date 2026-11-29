import CWFlow.Hairclip.SAD1.PW1Coef
import CWFlow.Hairclip.SAD1.PW1Spec

/-!
# D1_L1 (unit B): the level-1 base/cutoff decomposition and the base classification (Step 2 of `SA:` at `j = 1`)

Records `writeup/lean_wp/D1_L1/` (`LOG_B.md`). New file.

* `CZ1_decomp`: `Σ_i CZ_{1,i}(Ξ-jets) = Θ·baseQ1 + εω·cutQ1(rem₁, rem₂, R₃)` (every `s`).
* `base_pt1`: the chain's level-1 classification (`weights_exact.YC_base` + `classify_x` + `weights_t2.Reg.level`,
  `j = 1`, `n = 3`), pointwise and exact: pair sums `g01 = g02 = 12Ab00 + 10Ab01 + 2Ab02`,
  `g11 = 10Ab00 + 4Ab01 + 12Ab10 + 10Ab11 + 2Ab12`, `g12 = 12Ab00 + 4Ab01 + 16Ab10 + 12Ab11 + 2Ab12 + 12Ab20`,
  `g22 = 2Ab00 + 9Ab10 + 3Ab11 + 17Ab20 + 6Ab21 + Ab22` (`Σ|co|·Ab` over the `T₁` monomials), jet items (grouped per
  pair and jet as the chain): P(1,2) `2At02·Z₀`, P(2,2) `2At02·Z₀`, P(1,2) `(10At11 + 2At12z2)Z₁`, P(1,3) `2At12z3·Z₁`,
  P(2,2) `(12At11 + 2At12z2)Z₁`, P(2,3) `2At12z3·Z₁`, `L⁴` `At22 + 3At11`; Young with `d` for the two `z₃` items.
* `YC?b?`, `Ub?` (`? = 0,1,2`; core `C`, segment `S`, outer `O`): the constants; `baseSpec_C/S/O`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW1

open Cut (epsF om rem1 rem2 tin tout XiJ)
open CWFlow.Hairclip.Step3.SA.D1.Div
open PW0 (Th K0 FaC FbC FaS FbS FaO FbO aS aO Ab00 Ab01 Ab02 At02 Ab10 Ab11 At11 Ab20 Ab21 Ab22 At22
  young_abs box_mono U_le zbox)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700

/-- **The base/cutoff decomposition of the level-1 divergence form** (everywhere). -/
theorem CZ1_decomp (s : ℝ) (a0 a1 a2 z : ℕ → ℝ) :
    CZ_1_0 (epsF s) (fun m => XiJ m s) a0 z + CZ_1_1 (epsF s) (fun m => XiJ m s) a1 z
        + CZ_1_2 (epsF s) (fun m => XiJ m s) a2 z
      = Th s * baseQ1 (a0 0) (a0 1) (a0 2) (a1 0) (a1 1) (a1 2) (a2 0) (a2 1) (a2 2) (z 0) (z 1) (z 2) (z 3)
        + K0 s * cutQ1 (rem1 s) (rem2 s) (PW0.R3 s) (a0 0) (a0 1) (a0 2) (a1 0) (a1 1) (a1 2) (a2 0) (a2 1)
          (z 0) (z 1) (z 2) := by
  simp only [CZ_1_0, CZ_1_1, CZ_1_2, XiJ, Cut.Xi1, Cut.Xi2, Cut.Xi3, Th, K0, baseQ1, cutQ1, PW0.R3, rem1, rem2,
    Cut.wA_eq]
  ring

/-! ### The chain's level-1 coefficients -/

def g01₁ (A00 A01 A02 : ℝ) : ℝ := 12 * A00 + 10 * A01 + 2 * A02
def g11₁ (A00 A01 A10 A11 A12 : ℝ) : ℝ := 10 * A00 + 4 * A01 + 12 * A10 + 10 * A11 + 2 * A12
def g12₁ (A00 A01 A10 A11 A12 A20 : ℝ) : ℝ := 12 * A00 + 4 * A01 + 16 * A10 + 12 * A11 + 2 * A12 + 12 * A20
def g22₁ (A00 A10 A11 A20 A21 A22 : ℝ) : ℝ := 2 * A00 + 9 * A10 + 3 * A11 + 17 * A20 + 6 * A21 + A22

/-- `YC[0]` at level 1. -/
def YC0f1 (A00 A01 A02 : ℝ) : ℝ := g01₁ A00 A01 A02 / 2 + g01₁ A00 A01 A02 / 2
/-- `YC[1]` at level 1. -/
def YC1f1 (A00 A01 A02 A10 A11 A12 A20 T02 T11 T12b T12c Z0 Z1 d : ℝ) : ℝ :=
  g01₁ A00 A01 A02 / 2 + g11₁ A00 A01 A10 A11 A12 + g12₁ A00 A01 A10 A11 A12 A20 / 2 + 2 * T02 * Z0 / 2
    + (10 * T11 + 2 * T12b) * Z1 / 2 + (2 * T12c * Z1) ^ 2 / (4 * d)
/-- `YC[2]` at level 1 (before the `L⁴` allocation). -/
def YC2f1 (A00 A01 A02 A10 A11 A12 A20 A21 A22 T02 T11 T12b T12c Z0 Z1 d : ℝ) : ℝ :=
  g01₁ A00 A01 A02 / 2 + g12₁ A00 A01 A10 A11 A12 A20 / 2 + g22₁ A00 A10 A11 A20 A21 A22 + 2 * T02 * Z0 / 2
    + (10 * T11 + 2 * T12b) * Z1 / 2 + 2 * T02 * Z0 + (12 * T11 + 2 * T12b) * Z1 + (2 * T12c * Z1) ^ 2 / (4 * d)

theorem mulbd {c x y G P Q u v : ℝ} (hc : |c| ≤ G + P * |u| + Q * |v|) :
    c * (x * y) ≤ G * (|x| * |y|) + P * (|u| * (|x| * |y|)) + Q * (|v| * (|x| * |y|)) := by
  have h0 : 0 ≤ |x| * |y| := by positivity
  calc c * (x * y) ≤ |c * (x * y)| := le_abs_self _
    _ = |c| * (|x| * |y|) := by rw [abs_mul, abs_mul]
    _ ≤ (G + P * |u| + Q * |v|) * (|x| * |y|) := mul_le_mul_of_nonneg_right hc h0
    _ = _ := by ring

theorem amgm_abs (x y : ℝ) : |x| * |y| ≤ (x ^ 2 + y ^ 2) / 2 := by
  nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]

theorem sq_eq_abs (x : ℝ) : x ^ 2 = |x| * |x| := by rw [← sq_abs]; ring

/-- **The level-1 base classification, pointwise** (exactly the chain's formulas). -/
theorem base_pt1 {a00 a01 a02 a10 a11 a12 a20 a21 a22 z0 z1 z2 z3 : ℝ}
    {A00 A01 A02 A10 A11 A12 A20 A21 A22 T02 T11 T12b T12c T22 Z0 Z1 d : ℝ}
    (h00 : |a00| ≤ A00) (h01 : |a01| ≤ A01) (h02 : |a02| ≤ A02 + T02 * |z2|) (h10 : |a10| ≤ A10)
    (h11 : |a11| ≤ A11 + T11 * |z2|) (h12 : |a12| ≤ A12 + T12b * |z2| + T12c * |z3|) (h20 : |a20| ≤ A20)
    (h21 : |a21| ≤ A21) (h22 : |a22| ≤ A22 + T22 * |z2|)
    (hA02 : 0 ≤ A02) (hA11 : 0 ≤ A11) (hA12 : 0 ≤ A12)
    (hz0 : |z0| ≤ Z0) (hz1 : |z1| ≤ Z1) (hT02 : 0 ≤ T02) (hT11 : 0 ≤ T11) (hT12b : 0 ≤ T12b) (hT12c : 0 ≤ T12c)
    (hd : 0 < d) :
    baseQ1 a00 a01 a02 a10 a11 a12 a20 a21 a22 z0 z1 z2 z3
      ≤ YC0f1 A00 A01 A02 * z0 ^ 2 + YC1f1 A00 A01 A02 A10 A11 A12 A20 T02 T11 T12b T12c Z0 Z1 d * z1 ^ 2
        + YC2f1 A00 A01 A02 A10 A11 A12 A20 A21 A22 T02 T11 T12b T12c Z0 Z1 d * z2 ^ 2
        - (2 * a20 - 2 * d) * z3 ^ 2 + (T22 + 3 * T11) * |z2| ^ 3 := by
  have a00l := abs_le.1 h00; have a01l := abs_le.1 h01; have a10l := abs_le.1 h10; have a20l := abs_le.1 h20
  have a21l := abs_le.1 h21
  have a02l := abs_le.1 h02; have a11l := abs_le.1 h11; have a12l := abs_le.1 h12; have a22l := abs_le.1 h22
  have p2 := abs_nonneg z2; have p3 := abs_nonneg z3; have p0 := abs_nonneg z0; have p1 := abs_nonneg z1
  have hT02' : 0 ≤ T02 * |z2| := mul_nonneg hT02 p2
  have hT11' : 0 ≤ T11 * |z2| := mul_nonneg hT11 p2
  have hT12' : 0 ≤ T12b * |z2| := mul_nonneg hT12b p2
  have hT12c' : 0 ≤ T12c * |z3| := mul_nonneg hT12c p3
  -- coefficient bounds
  have c01 : |-12 * a00 + 10 * a01 - 2 * a02| ≤ g01₁ A00 A01 A02 + 2 * T02 * |z2| + 0 * |z3| := by
    unfold g01₁; rw [abs_le]; constructor <;> linarith
  have c02 : |12 * a00 - 10 * a01 + 2 * a02| ≤ g01₁ A00 A01 A02 + 2 * T02 * |z2| + 0 * |z3| := by
    unfold g01₁; rw [abs_le]; constructor <;> linarith
  have c11 : |10 * a00 - 4 * a01 - 12 * a10 + 10 * a11 - 2 * a12|
      ≤ g11₁ A00 A01 A10 A11 A12 + (10 * T11 + 2 * T12b) * |z2| + 2 * T12c * |z3| := by
    unfold g11₁; rw [abs_le]; constructor <;> linarith
  have c12 : |-12 * a00 + 4 * a01 + 12 * a10 - 12 * a11 + 2 * a12 - 12 * a20|
      ≤ g12₁ A00 A01 A10 A11 A12 A20 + (12 * T11 + 2 * T12b) * |z2| + 2 * T12c * |z3| := by
    unfold g12₁; rw [abs_le]; constructor <;> linarith
  have c22 : |2 * a00 - 3 * a10 + 3 * a11 + 17 * a20 - 4 * a21 + a22|
      ≤ g22₁ A00 A10 A11 A20 A21 A22 + (T22 + 3 * T11) * |z2| + 0 * |z3| := by
    unfold g22₁; rw [abs_le]; constructor <;> linarith
  have m01 := mulbd (x := z0) (y := z1) c01
  have m02 := mulbd (x := z0) (y := z2) c02
  have m11 := mulbd (x := z1) (y := z1) c11
  have m12 := mulbd (x := z1) (y := z2) c12
  have m22 := mulbd (x := z2) (y := z2) c22
  have hZ0 : 0 ≤ Z0 := p0.trans hz0
  have hZ1 : 0 ≤ Z1 := p1.trans hz1
  have hA00 : 0 ≤ A00 := (abs_nonneg _).trans h00
  have hA01 : 0 ≤ A01 := (abs_nonneg _).trans h01
  have hA10 : 0 ≤ A10 := (abs_nonneg _).trans h10
  have hA20 : 0 ≤ A20 := (abs_nonneg _).trans h20
  have g01n : 0 ≤ g01₁ A00 A01 A02 := by unfold g01₁; positivity
  have g11n : 0 ≤ g11₁ A00 A01 A10 A11 A12 := by unfold g11₁; positivity
  have g12n : 0 ≤ g12₁ A00 A01 A10 A11 A12 A20 := by
    unfold g12₁; positivity
  -- AM-GM, folds, Young
  have q01 := mul_le_mul_of_nonneg_left (amgm_abs z0 z1) g01n
  have q02 := mul_le_mul_of_nonneg_left (amgm_abs z0 z2) g01n
  have q12 := mul_le_mul_of_nonneg_left (amgm_abs z1 z2) g12n
  have e11 : |z1| * |z1| = z1 ^ 2 := (sq_eq_abs z1).symm
  have e22 : |z2| * |z2| = z2 ^ 2 := (sq_eq_abs z2).symm
  have e3 : |z2| * (|z2| * |z2|) = |z2| ^ 3 := by ring
  have f01 : |z2| * (|z0| * |z1|) ≤ Z0 * (|z1| * |z2|) :=
    calc |z2| * (|z0| * |z1|) = |z0| * (|z1| * |z2|) := by ring
      _ ≤ Z0 * (|z1| * |z2|) := mul_le_mul_of_nonneg_right hz0 (by positivity)
  have f02 : |z2| * (|z0| * |z2|) ≤ Z0 * z2 ^ 2 :=
    calc |z2| * (|z0| * |z2|) = |z0| * z2 ^ 2 := by rw [sq_eq_abs z2]; ring
      _ ≤ Z0 * z2 ^ 2 := mul_le_mul_of_nonneg_right hz0 (by positivity)
  have f11 : |z2| * (|z1| * |z1|) ≤ Z1 * (|z1| * |z2|) :=
    calc |z2| * (|z1| * |z1|) = |z1| * (|z1| * |z2|) := by ring
      _ ≤ Z1 * (|z1| * |z2|) := mul_le_mul_of_nonneg_right hz1 (by positivity)
  have f11c : |z3| * (|z1| * |z1|) ≤ Z1 * (|z1| * |z3|) :=
    calc |z3| * (|z1| * |z1|) = |z1| * (|z1| * |z3|) := by ring
      _ ≤ Z1 * (|z1| * |z3|) := mul_le_mul_of_nonneg_right hz1 (by positivity)
  have f12 : |z2| * (|z1| * |z2|) ≤ Z1 * z2 ^ 2 :=
    calc |z2| * (|z1| * |z2|) = |z1| * z2 ^ 2 := by rw [sq_eq_abs z2]; ring
      _ ≤ Z1 * z2 ^ 2 := mul_le_mul_of_nonneg_right hz1 (by positivity)
  have f12c : |z3| * (|z1| * |z2|) ≤ Z1 * (|z2| * |z3|) :=
    calc |z3| * (|z1| * |z2|) = |z1| * (|z2| * |z3|) := by ring
      _ ≤ Z1 * (|z2| * |z3|) := mul_le_mul_of_nonneg_right hz1 (by positivity)
  have k01 := mul_le_mul_of_nonneg_left f01 (by positivity : (0 : ℝ) ≤ 2 * T02)
  have k01' := mul_le_mul_of_nonneg_left (amgm_abs z1 z2) (by positivity : (0 : ℝ) ≤ 2 * T02 * Z0)
  have k02 := mul_le_mul_of_nonneg_left f02 (by positivity : (0 : ℝ) ≤ 2 * T02)
  have k11 := mul_le_mul_of_nonneg_left f11 (by positivity : (0 : ℝ) ≤ 10 * T11 + 2 * T12b)
  have k11' := mul_le_mul_of_nonneg_left (amgm_abs z1 z2) (by positivity : (0 : ℝ) ≤ (10 * T11 + 2 * T12b) * Z1)
  have k11c := mul_le_mul_of_nonneg_left f11c (by positivity : (0 : ℝ) ≤ 2 * T12c)
  have y13 := young_abs (w := 2 * T12c * Z1) (x := z1) (y := z3) hd
  have k12 := mul_le_mul_of_nonneg_left f12 (by positivity : (0 : ℝ) ≤ 12 * T11 + 2 * T12b)
  have k12c := mul_le_mul_of_nonneg_left f12c (by positivity : (0 : ℝ) ≤ 2 * T12c)
  have y23 := young_abs (w := 2 * T12c * Z1) (x := z2) (y := z3) hd
  have P01 : (-12 * a00 + 10 * a01 - 2 * a02) * (z0 * z1)
      ≤ g01₁ A00 A01 A02 / 2 * z0 ^ 2 + g01₁ A00 A01 A02 / 2 * z1 ^ 2 + 2 * T02 * Z0 / 2 * z1 ^ 2
        + 2 * T02 * Z0 / 2 * z2 ^ 2 := by linarith only [m01, q01, k01, k01']
  have P02 : (12 * a00 - 10 * a01 + 2 * a02) * (z0 * z2)
      ≤ g01₁ A00 A01 A02 / 2 * z0 ^ 2 + g01₁ A00 A01 A02 / 2 * z2 ^ 2 + 2 * T02 * Z0 * z2 ^ 2 := by linarith only [m02, q02, k02]
  have u11 : g11₁ A00 A01 A10 A11 A12 * (|z1| * |z1|) = g11₁ A00 A01 A10 A11 A12 * z1 ^ 2 := by
    rw [abs_mul_abs_self]; ring
  have P11 : (10 * a00 - 4 * a01 - 12 * a10 + 10 * a11 - 2 * a12) * (z1 * z1)
      ≤ g11₁ A00 A01 A10 A11 A12 * z1 ^ 2 + (10 * T11 + 2 * T12b) * Z1 / 2 * z1 ^ 2
        + (10 * T11 + 2 * T12b) * Z1 / 2 * z2 ^ 2 + d * z3 ^ 2 + (2 * T12c * Z1) ^ 2 / (4 * d) * z1 ^ 2 := by
    linarith only [m11, u11, k11, k11', k11c, y13]
  have P12 : (-12 * a00 + 4 * a01 + 12 * a10 - 12 * a11 + 2 * a12 - 12 * a20) * (z1 * z2)
      ≤ g12₁ A00 A01 A10 A11 A12 A20 / 2 * z1 ^ 2 + g12₁ A00 A01 A10 A11 A12 A20 / 2 * z2 ^ 2
        + (12 * T11 + 2 * T12b) * Z1 * z2 ^ 2 + d * z3 ^ 2 + (2 * T12c * Z1) ^ 2 / (4 * d) * z2 ^ 2 := by
    linarith only [m12, q12, k12, k12c, y23]
  have u22 : g22₁ A00 A10 A11 A20 A21 A22 * (|z2| * |z2|) = g22₁ A00 A10 A11 A20 A21 A22 * z2 ^ 2 := by
    rw [abs_mul_abs_self]; ring
  have u3 : (T22 + 3 * T11) * (|z2| * (|z2| * |z2|)) = (T22 + 3 * T11) * |z2| ^ 3 := by ring
  have P22 : (2 * a00 - 3 * a10 + 3 * a11 + 17 * a20 - 4 * a21 + a22) * (z2 * z2)
      ≤ g22₁ A00 A10 A11 A20 A21 A22 * z2 ^ 2 + (T22 + 3 * T11) * |z2| ^ 3 := by linarith only [m22, u22, u3]
  have eQ : baseQ1 a00 a01 a02 a10 a11 a12 a20 a21 a22 z0 z1 z2 z3
      = -2 * a20 * z3 ^ 2 + (-12 * a00 + 10 * a01 - 2 * a02) * (z0 * z1) + (12 * a00 - 10 * a01 + 2 * a02) * (z0 * z2)
        + (10 * a00 - 4 * a01 - 12 * a10 + 10 * a11 - 2 * a12) * (z1 * z1)
        + (-12 * a00 + 4 * a01 + 12 * a10 - 12 * a11 + 2 * a12 - 12 * a20) * (z1 * z2)
        + (2 * a00 - 3 * a10 + 3 * a11 + 17 * a20 - 4 * a21 + a22) * (z2 * z2) := by unfold baseQ1; ring
  rw [eQ]
  unfold YC0f1 YC1f1 YC2f1
  linarith only [P01, P02, P11, P12, P22]

/-! ### The region constants (chain `Reg.level` at `j = 1`) -/

/-- Core box `(11/100, 13/25)`, `U ≤ 1/20`, `|z₀| ≤ 1/50`, `|z₁| ≤ 13/25`, `d = a_c/10`. -/
def YC0bC : ℝ := YC0f1 (Ab00 FaC FbC (1 / 20)) (Ab01 FaC FbC (13 / 25) (1 / 20)) (Ab02 FaC FbC (13 / 25) (1 / 20))
def YC1bC : ℝ := YC1f1 (Ab00 FaC FbC (1 / 20)) (Ab01 FaC FbC (13 / 25) (1 / 20)) (Ab02 FaC FbC (13 / 25) (1 / 20))
  (Ab10 FaC FbC (13 / 25) (1 / 20)) (Ab11 FaC FbC (13 / 25) (1 / 20)) (Ab12 FaC FbC (13 / 25) (1 / 20)) (Ab20 FaC)
  (At02 FaC FbC (1 / 20)) (At11 FbC) (At12z2 FaC FbC (13 / 25) (1 / 20)) (At12z3 FbC) (1 / 50) (13 / 25) (ac / 10)
def YC2bC : ℝ := YC2f1 (Ab00 FaC FbC (1 / 20)) (Ab01 FaC FbC (13 / 25) (1 / 20)) (Ab02 FaC FbC (13 / 25) (1 / 20))
  (Ab10 FaC FbC (13 / 25) (1 / 20)) (Ab11 FaC FbC (13 / 25) (1 / 20)) (Ab12 FaC FbC (13 / 25) (1 / 20)) (Ab20 FaC)
  (Ab21 FaC (13 / 25)) (Ab22 FaC (13 / 25) (1 / 20))
  (At02 FaC FbC (1 / 20)) (At11 FbC) (At12z2 FaC FbC (13 / 25) (1 / 20)) (At12z3 FbC) (1 / 50) (13 / 25) (ac / 10)
def UbC : ℝ := 2 * (ac / 10)

/-- Segment box `(3/20, 13/25)`, `U ≤ 2/25`, `|z₀| ≤ 161/1000`, `|z₁| ≤ 61/100`, `d = a_S/10`. -/
def YC0bS : ℝ := YC0f1 (Ab00 FaS FbS (2 / 25)) (Ab01 FaS FbS (13 / 25) (2 / 25)) (Ab02 FaS FbS (13 / 25) (2 / 25))
def YC1bS : ℝ := YC1f1 (Ab00 FaS FbS (2 / 25)) (Ab01 FaS FbS (13 / 25) (2 / 25)) (Ab02 FaS FbS (13 / 25) (2 / 25))
  (Ab10 FaS FbS (13 / 25) (2 / 25)) (Ab11 FaS FbS (13 / 25) (2 / 25)) (Ab12 FaS FbS (13 / 25) (2 / 25)) (Ab20 FaS)
  (At02 FaS FbS (2 / 25)) (At11 FbS) (At12z2 FaS FbS (13 / 25) (2 / 25)) (At12z3 FbS) (161 / 1000) (61 / 100) (aS / 10)
def YC2bS : ℝ := YC2f1 (Ab00 FaS FbS (2 / 25)) (Ab01 FaS FbS (13 / 25) (2 / 25)) (Ab02 FaS FbS (13 / 25) (2 / 25))
  (Ab10 FaS FbS (13 / 25) (2 / 25)) (Ab11 FaS FbS (13 / 25) (2 / 25)) (Ab12 FaS FbS (13 / 25) (2 / 25)) (Ab20 FaS)
  (Ab21 FaS (13 / 25)) (Ab22 FaS (13 / 25) (2 / 25))
  (At02 FaS FbS (2 / 25)) (At11 FbS) (At12z2 FaS FbS (13 / 25) (2 / 25)) (At12z3 FbS) (161 / 1000) (61 / 100) (aS / 10)
def UbS : ℝ := 2 * (aS / 10)

/-- Outer box `(1/2, 1)`, `U ≤ 81/500`, `|z₀| ≤ 331/500`, `|z₁| ≤ 583/500`, `d = a_O/10`. -/
def YC0bO : ℝ := YC0f1 (Ab00 FaO FbO (81 / 500)) (Ab01 FaO FbO 1 (81 / 500)) (Ab02 FaO FbO 1 (81 / 500))
def YC1bO : ℝ := YC1f1 (Ab00 FaO FbO (81 / 500)) (Ab01 FaO FbO 1 (81 / 500)) (Ab02 FaO FbO 1 (81 / 500))
  (Ab10 FaO FbO 1 (81 / 500)) (Ab11 FaO FbO 1 (81 / 500)) (Ab12 FaO FbO 1 (81 / 500)) (Ab20 FaO)
  (At02 FaO FbO (81 / 500)) (At11 FbO) (At12z2 FaO FbO 1 (81 / 500)) (At12z3 FbO) (331 / 500) (583 / 500) (aO / 10)
def YC2bO : ℝ := YC2f1 (Ab00 FaO FbO (81 / 500)) (Ab01 FaO FbO 1 (81 / 500)) (Ab02 FaO FbO 1 (81 / 500))
  (Ab10 FaO FbO 1 (81 / 500)) (Ab11 FaO FbO 1 (81 / 500)) (Ab12 FaO FbO 1 (81 / 500)) (Ab20 FaO)
  (Ab21 FaO 1) (Ab22 FaO 1 (81 / 500))
  (At02 FaO FbO (81 / 500)) (At11 FbO) (At12z2 FaO FbO 1 (81 / 500)) (At12z3 FbO) (331 / 500) (583 / 500) (aO / 10)
def UbO : ℝ := 2 * (aO / 10)

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

/-- From the pointwise classification to the `BaseSpec` form at one point. -/
theorem base_at {τ s : ℝ} {YC0 YC1 YC2 d W : ℝ}
    (hp : baseQ1 (aJ B τ 0 0 s) (aJ B τ 0 1 s) (aJ B τ 0 2 s) (aJ B τ 1 0 s) (aJ B τ 1 1 s) (aJ B τ 1 2 s)
        (aJ B τ 2 0 s) (aJ B τ 2 1 s) (aJ B τ 2 2 s) (zJ B τ' τ 0 s) (zJ B τ' τ 1 s) (zJ B τ' τ 2 s) (zJ B τ' τ 3 s)
      ≤ YC0 * zJ B τ' τ 0 s ^ 2 + YC1 * zJ B τ' τ 1 s ^ 2 + YC2 * zJ B τ' τ 2 s ^ 2
        - (2 * aJ B τ 2 0 s - 2 * d) * zJ B τ' τ 3 s ^ 2 + W * |zJ B τ' τ 2 s| ^ 3) :
    bQ1 B τ' τ s ≤ Th s * (YC0 * zJ B τ' τ 0 s ^ 2 + YC1 * zJ B τ' τ 1 s ^ 2 + YC2 * zJ B τ' τ 2 s ^ 2
          - (2 * aJ B τ 2 0 s - 2 * d) * zJ B τ' τ 3 s ^ 2)
        + Th s * W * |zJ B τ' τ 2 s| ^ 3 := by
  unfold bQ1
  refine (mul_le_mul_of_nonneg_left hp (PW0.Th_nonneg s)).trans (le_of_eq (by ring))

/-- **Unit B, core data** (`[14, 60]`). -/
theorem baseSpec_C : BaseSpec 14 60 YC0bC YC1bC YC2bC UbC WC1 := by
  intro S D B τ' N2 h hN hlt τ hτ s hs hy
  have hR := h.toReg
  have hb : BoxAt B (11 / 100) (13 / 25) (1 / 50) (13 / 25) τ (Real.exp s) := by
    rcases le_or_gt (Real.exp s) 28 with h28 | h28
    · exact box_mono (h.box_ramp τ hτ _ ⟨hy.1, h28⟩) (by norm_num) (by norm_num) le_rfl (by norm_num)
    · exact box_mono (h.box_core τ hτ _ ⟨h28.le, hy.2⟩) le_rfl (by norm_num) le_rfl (by norm_num)
  have hU : |Usl B τ s| ≤ 1 / 20 := U_le h hτ hy.2 hN.uprof.U_60 (by norm_num)
  obtain ⟨⟨c00, c01, c02, c10, c11, c20, c21, c22, -⟩, c12⟩ :=
    coef_bounds1 (τ' := τ') hR hlt hτ hs hb hU (by norm_num) (by unfold pExp; norm_num) (by norm_num)
      (PW0.supsA_C hN.fab) (PW0.supsB_C hN.fab)
  obtain ⟨z0b, z1b⟩ := zbox hR hlt hτ hs hb
  have := base_pt1 c00 c01 c02 c10 c11 c12 c20 c21 c22
    (by unfold Ab02; norm_num [FaC, FbC, pExp]) (by unfold Ab11; norm_num [FaC, FbC, pExp])
    (by unfold Ab12; norm_num [FaC, FbC, pExp]) z0b z1b
    (by unfold At02; norm_num [FaC, FbC, pExp]) (by unfold At11; norm_num [FbC])
    (by unfold At12z2; norm_num [FaC, FbC, pExp]) (by unfold At12z3; norm_num [FbC])
    (by unfold ac; norm_num : (0 : ℝ) < ac / 10)
  exact base_at this

/-- **Unit B, segment data** (`[60, 350]`). -/
theorem baseSpec_S : BaseSpec 60 350 YC0bS YC1bS YC2bS UbS WS1 := by
  intro S D B τ' N2 h hN hlt τ hτ s hs hy
  have hR := h.toReg
  have hb := h.box_seg τ hτ _ hy
  have hU : |Usl B τ s| ≤ 2 / 25 := U_le h hτ hy.2 hN.uprof.U_350 (by norm_num)
  obtain ⟨⟨c00, c01, c02, c10, c11, c20, c21, c22, -⟩, c12⟩ :=
    coef_bounds1 (τ' := τ') hR hlt hτ hs hb hU (by norm_num) (by unfold pExp; norm_num) (by norm_num)
      (PW0.supsA_S hN.fab) (PW0.supsB_S hN.fab)
  obtain ⟨z0b, z1b⟩ := zbox hR hlt hτ hs hb
  have := base_pt1 c00 c01 c02 c10 c11 c12 c20 c21 c22
    (by unfold Ab02; norm_num [FaS, FbS, pExp]) (by unfold Ab11; norm_num [FaS, FbS, pExp])
    (by unfold Ab12; norm_num [FaS, FbS, pExp]) z0b z1b
    (by unfold At02; norm_num [FaS, FbS, pExp]) (by unfold At11; norm_num [FbS])
    (by unfold At12z2; norm_num [FaS, FbS, pExp]) (by unfold At12z3; norm_num [FbS])
    (by unfold aS; norm_num : (0 : ℝ) < aS / 10)
  exact base_at this

/-- **Unit B, outer data** (`[350, 700]`). -/
theorem baseSpec_O : BaseSpec 350 700 YC0bO YC1bO YC2bO UbO WO1 := by
  intro S D B τ' N2 h hN hlt τ hτ s hs hy
  have hR := h.toReg
  have hb : BoxAt B (1 / 2) 1 (331 / 500) (583 / 500) τ (Real.exp s) :=
    box_mono (h.box_out τ hτ _ hy) le_rfl le_rfl le_rfl (by norm_num)
  have hU : |Usl B τ s| ≤ 81 / 500 := U_le h hτ hy.2 hN.uprof.U_700 (by norm_num)
  obtain ⟨⟨c00, c01, c02, c10, c11, c20, c21, c22, -⟩, c12⟩ :=
    coef_bounds1 (τ' := τ') hR hlt hτ hs hb hU (by norm_num) (by unfold pExp; norm_num) (by norm_num)
      (PW0.supsA_O hN.fab) (PW0.supsB_O hN.fab)
  obtain ⟨z0b, z1b⟩ := zbox hR hlt hτ hs hb
  have := base_pt1 c00 c01 c02 c10 c11 c12 c20 c21 c22
    (by unfold Ab02; norm_num [FaO, FbO, pExp]) (by unfold Ab11; norm_num [FaO, FbO, pExp])
    (by unfold Ab12; norm_num [FaO, FbO, pExp]) z0b z1b
    (by unfold At02; norm_num [FaO, FbO, pExp]) (by unfold At11; norm_num [FbO])
    (by unfold At12z2; norm_num [FaO, FbO, pExp]) (by unfold At12z3; norm_num [FbO])
    (by unfold aO; norm_num : (0 : ℝ) < aO / 10)
  exact base_at this

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.CZ1_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CZ1_decomp
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.base_pt1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms base_pt1

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.baseSpec_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms baseSpec_C
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.baseSpec_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms baseSpec_S
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.baseSpec_O' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms baseSpec_O

end CWFlow.Hairclip.Step3.SA.D1.PW1
