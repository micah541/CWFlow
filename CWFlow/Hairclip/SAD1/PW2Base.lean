import CWFlow.Hairclip.SAD1.PW2Coef
import CWFlow.Hairclip.SAD1.PW2Spec
import CWFlow.Hairclip.SAD1.PW1Base

/-!
# D1_L2 (fork B): the level-2 base/cutoff decomposition and the base classification (Step 2 of `SA:` at `j = 2`)

Records `writeup/lean_wp/D1_L2/` (`LOG_B.md`; pre-check `tools/b_base.py` → `out/b_consts.json`, exact). New file.

* `CZ2_decomp`: `Σ_i CZ_{2,i}(Ξ-jets) = Θ·baseQ2 + εω·cutQ2(rem₁, rem₂, R₃)` (every `s`).
* `base_pt2`: the chain's level-2 classification (`weights_exact.YC_base` + `classify_x` + `weights_t2.Reg.level`, `j = 2`,
  `n = 4`), pointwise: pair sums `g_ab = Σ_{(m,i,r)} |co|·Ab_{ir}` (chain table `T[2]`, the merged Lean coefficients are
  bounded by them), jet items per pair and jet key: `P` items folded with `|z₀| ≤ Z₀`, `|z₁| ≤ Z₁` and AM–GM, the one `z₄`
  item `P(3,4)` by Young with `d`, the `L⁴` classes `|z₂|³`, `z₂²|z₃|` and the `S33` class `|z₂|z₃²`.
* the region constants `YC?C, YC?S, YC?O`, `U? = a_min/10`; `baseSpec2_C/S/O` (class weights `PW2.W2X, W3X, WsX`).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW2.B

open Cut (epsF om rem1 rem2 tin tout XiJ)
open CWFlow.Hairclip.Step3.SA.D1.Div
open PW0 (Th K0 FaC FbC FaS FbS FaO FbO aS aO Ab00 Ab01 Ab02 At02 Ab10 Ab11 At11 Ab20 Ab21 Ab22 At22
  young_abs box_mono U_le zbox)
open PW1 (Ab12 At12z2 At12z3 amgm_abs sq_eq_abs)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700

/-- **The base/cutoff decomposition of the level-2 divergence form** (everywhere). -/
theorem CZ2_decomp (s : ℝ) (a0 a1 a2 z : ℕ → ℝ) :
    CZ_2_0 (epsF s) (fun m => XiJ m s) a0 z + CZ_2_1 (epsF s) (fun m => XiJ m s) a1 z
        + CZ_2_2 (epsF s) (fun m => XiJ m s) a2 z
      = Th s * baseQ2 (a0 0) (a0 1) (a0 2) (a0 3) (a1 0) (a1 1) (a1 2) (a1 3) (a2 0) (a2 1) (a2 2) (a2 3)
          (z 0) (z 1) (z 2) (z 3) (z 4)
        + K0 s * cutQ2 (rem1 s) (rem2 s) (PW0.R3 s) (a0 0) (a0 1) (a0 2) (a0 3) (a1 0) (a1 1) (a1 2) (a1 3)
          (a2 0) (a2 1) (a2 2) (a2 3) (z 0) (z 1) (z 2) (z 3) (z 4) := by
  simp only [CZ_2_0, CZ_2_1, CZ_2_2, XiJ, Cut.Xi1, Cut.Xi2, Cut.Xi3, Th, K0, baseQ2, cutQ2, PW0.R3, rem1, rem2,
    Cut.wA_eq]
  ring

/-! ### The chain's level-2 pair sums and coefficients -/

def g02 (A00 A01 A02 : ℝ) : ℝ := 12 * A00 + 10 * A01 + 2 * A02
def g03 (A00 A01 A02 A03 : ℝ) : ℝ := 60 * A00 + 62 * A01 + 20 * A02 + 2 * A03
def g12 (A00 A01 A10 A11 A12 : ℝ) : ℝ := 10 * A00 + 4 * A01 + 12 * A10 + 10 * A11 + 2 * A12
def g13 (A00 A01 A02 A10 A11 A12 A13 : ℝ) : ℝ :=
  62 * A00 + 40 * A01 + 6 * A02 + 60 * A10 + 62 * A11 + 20 * A12 + 2 * A13
def g22 (A00 A10 A11 A20 A21 A22 : ℝ) : ℝ := 2 * A00 + 10 * A10 + 4 * A11 + 12 * A20 + 10 * A21 + 2 * A22
def g23 (A00 A01 A10 A11 A12 A20 A21 A22 A23 : ℝ) : ℝ :=
  20 * A00 + 6 * A01 + 64 * A10 + 40 * A11 + 6 * A12 + 64 * A20 + 64 * A21 + 20 * A22 + 2 * A23
def g33 (A00 A10 A11 A20 A21 A22 : ℝ) : ℝ := 2 * A00 + 17 * A10 + 5 * A11 + 43 * A20 + 27 * A21 + 4 * A22

/-- The jet-free bounds and jet coefficients of one box, bundled. -/
structure Jt where
  (A00 A01 A02 A03 A10 A11 A12 A13 A20 A21 A22 A23 : ℝ)
  (T02 T03b T03c T11 T12b T12c T13b T13c T13d T13e T22 T23b T23c : ℝ)

namespace Jt
variable (J : Jt)
def w02 : ℝ := 2 * J.T02
def w03b : ℝ := 20 * J.T02 + 2 * J.T03b
def w03c : ℝ := 2 * J.T03c
def w12b : ℝ := 10 * J.T11 + 2 * J.T12b
def w12c : ℝ := 2 * J.T12c
def w13b : ℝ := 6 * J.T02 + 62 * J.T11 + 20 * J.T12b + 2 * J.T13b
def w13c : ℝ := 20 * J.T12c + 2 * J.T13c
def w13d : ℝ := 2 * J.T13d
def w13e : ℝ := 2 * J.T13e
def w22 : ℝ := 4 * J.T11 + 2 * J.T22
def w23b : ℝ := 40 * J.T11 + 6 * J.T12b + 20 * J.T22 + 2 * J.T23b
def w23c : ℝ := 6 * J.T12c + 2 * J.T23c
def w33 : ℝ := 5 * J.T11 + 4 * J.T22
def G02 : ℝ := g02 J.A00 J.A01 J.A02
def G03 : ℝ := g03 J.A00 J.A01 J.A02 J.A03
def G12 : ℝ := g12 J.A00 J.A01 J.A10 J.A11 J.A12
def G13 : ℝ := g13 J.A00 J.A01 J.A02 J.A10 J.A11 J.A12 J.A13
def G22 : ℝ := g22 J.A00 J.A10 J.A11 J.A20 J.A21 J.A22
def G23 : ℝ := g23 J.A00 J.A01 J.A10 J.A11 J.A12 J.A20 J.A21 J.A22 J.A23
def G33 : ℝ := g33 J.A00 J.A10 J.A11 J.A20 J.A21 J.A22
/-- `YC[0..3]` at level 2 (chain `Reg.level`, `j = 2`). -/
def YC0 : ℝ := J.G02 / 2 + J.G03 / 2
def YC1 : ℝ := J.G12 / 2 + J.G13 / 2
def YC2 (Z0 Z1 : ℝ) : ℝ :=
  J.G02 / 2 + J.G12 / 2 + J.G22 + J.G23 / 2 + J.w02 * Z0 + J.w12b * Z1 + (J.w03b * Z0 + J.w12c * Z1 + J.w13b * Z1) / 2
def YC3 (Z0 Z1 d : ℝ) : ℝ :=
  J.G03 / 2 + J.G13 / 2 + J.G23 / 2 + J.G33 + (J.w03b * Z0 + J.w12c * Z1 + J.w13b * Z1) / 2 + J.w03c * Z0
    + J.w13c * Z1 + (J.w13d * Z1) ^ 2 / (4 * d)
/-- The class weights. -/
def W2 : ℝ := J.w22
def W3 (Z1 : ℝ) : ℝ := J.w23b + J.w13e * Z1
def Ws : ℝ := J.w23c + J.w33
end Jt

/-- Nonnegativity of the jet bounds that carry no sign by construction. -/
def JtNN (J : Jt) : Prop :=
  (0 ≤ J.A02 ∧ 0 ≤ J.A03 ∧ 0 ≤ J.A11 ∧ 0 ≤ J.A12 ∧ 0 ≤ J.A13 ∧ 0 ≤ J.A22 ∧ 0 ≤ J.A23) ∧
    (0 ≤ J.T02 ∧ 0 ≤ J.T03b ∧ 0 ≤ J.T03c ∧ 0 ≤ J.T11 ∧ 0 ≤ J.T12b ∧ 0 ≤ J.T12c ∧ 0 ≤ J.T13b ∧ 0 ≤ J.T13c ∧
      0 ≤ J.T13d ∧ 0 ≤ J.T13e ∧ 0 ≤ J.T22 ∧ 0 ≤ J.T23b ∧ 0 ≤ J.T23c)

/-- The jet hypotheses at one point (as `coef_bounds2` gives them). -/
structure JtOK (J : Jt) (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 z2 z3 z4 : ℝ) : Prop where
  h00 : |a00| ≤ J.A00
  h01 : |a01| ≤ J.A01
  h02 : |a02| ≤ J.A02 + J.T02 * |z2|
  h03 : |a03| ≤ J.A03 + J.T03b * |z2| + J.T03c * |z3|
  h10 : |a10| ≤ J.A10
  h11 : |a11| ≤ J.A11 + J.T11 * |z2|
  h12 : |a12| ≤ J.A12 + J.T12b * |z2| + J.T12c * |z3|
  h13 : |a13| ≤ J.A13 + J.T13b * |z2| + J.T13c * |z3| + J.T13d * |z4| + J.T13e * |z2| ^ 2
  h20 : |a20| ≤ J.A20
  h21 : |a21| ≤ J.A21
  h22 : |a22| ≤ J.A22 + J.T22 * |z2|
  h23 : |a23| ≤ J.A23 + J.T23b * |z2| + J.T23c * |z3|
  nn : JtNN J

theorem mulbd4 {c x y G P1 P2 P3 P4 u1 u2 u3 u4 : ℝ} (hc : |c| ≤ G + P1 * u1 + P2 * u2 + P3 * u3 + P4 * u4) :
    c * (x * y) ≤ G * (|x| * |y|) + P1 * (u1 * (|x| * |y|)) + P2 * (u2 * (|x| * |y|)) + P3 * (u3 * (|x| * |y|))
      + P4 * (u4 * (|x| * |y|)) := by
  have h0 : 0 ≤ |x| * |y| := by positivity
  calc c * (x * y) ≤ |c * (x * y)| := le_abs_self _
    _ = |c| * (|x| * |y|) := by rw [abs_mul, abs_mul]
    _ ≤ (G + P1 * u1 + P2 * u2 + P3 * u3 + P4 * u4) * (|x| * |y|) := mul_le_mul_of_nonneg_right hc h0
    _ = _ := by ring

theorem fold {w z Z m : ℝ} (hw : 0 ≤ w) (hm : 0 ≤ m) (hz : |z| ≤ Z) : w * (|z| * m) ≤ w * (Z * m) :=
  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz hm) hw

/-- **The level-2 base classification, pointwise** (exactly the chain's formulas). -/
theorem base_pt2 {J : Jt} {a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 z0 z1 z2 z3 z4 Z0 Z1 d : ℝ}
    (hJ : JtOK J a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 z2 z3 z4)
    (hz0 : |z0| ≤ Z0) (hz1 : |z1| ≤ Z1) (hd : 0 < d) :
    baseQ2 a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 z0 z1 z2 z3 z4
      ≤ J.YC0 * z0 ^ 2 + J.YC1 * z1 ^ 2 + J.YC2 Z0 Z1 * z2 ^ 2 + J.YC3 Z0 Z1 d * z3 ^ 2 - (2 * a20 - d) * z4 ^ 2
        + (J.W2 * |z2| ^ 3 + J.W3 Z1 * (z2 ^ 2 * |z3|) + J.Ws * (|z2| * z3 ^ 2)) := by
  obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, ⟨⟨nA02, nA03, nA11, nA12, nA13, nA22, nA23⟩,
    ⟨nT02, nT03b, nT03c, nT11, nT12b, nT12c, nT13b, nT13c, nT13d, nT13e, nT22, nT23b, nT23c⟩⟩⟩ := hJ
  have l00 := abs_le.1 h00; have l01 := abs_le.1 h01; have l02 := abs_le.1 h02; have l03 := abs_le.1 h03
  have l10 := abs_le.1 h10; have l11 := abs_le.1 h11; have l12 := abs_le.1 h12; have l13 := abs_le.1 h13
  have l20 := abs_le.1 h20; have l21 := abs_le.1 h21; have l22 := abs_le.1 h22; have l23 := abs_le.1 h23
  have p0 := abs_nonneg z0; have p1 := abs_nonneg z1; have p2 := abs_nonneg z2; have p3 := abs_nonneg z3
  have p4 := abs_nonneg z4
  have hA00 : 0 ≤ J.A00 := (abs_nonneg _).trans h00
  have hA01 : 0 ≤ J.A01 := (abs_nonneg _).trans h01
  have hA10 : 0 ≤ J.A10 := (abs_nonneg _).trans h10
  have hA20 : 0 ≤ J.A20 := (abs_nonneg _).trans h20
  have hA21 : 0 ≤ J.A21 := (abs_nonneg _).trans h21
  have hZ0 : 0 ≤ Z0 := p0.trans hz0
  have hZ1 : 0 ≤ Z1 := p1.trans hz1
  have q02 : 0 ≤ J.T02 * |z2| := mul_nonneg nT02 p2
  have q03b : 0 ≤ J.T03b * |z2| := mul_nonneg nT03b p2
  have q03c : 0 ≤ J.T03c * |z3| := mul_nonneg nT03c p3
  have q11 : 0 ≤ J.T11 * |z2| := mul_nonneg nT11 p2
  have q12b : 0 ≤ J.T12b * |z2| := mul_nonneg nT12b p2
  have q12c : 0 ≤ J.T12c * |z3| := mul_nonneg nT12c p3
  have q13b : 0 ≤ J.T13b * |z2| := mul_nonneg nT13b p2
  have q13c : 0 ≤ J.T13c * |z3| := mul_nonneg nT13c p3
  have q13d : 0 ≤ J.T13d * |z4| := mul_nonneg nT13d p4
  have q13e : 0 ≤ J.T13e * |z2| ^ 2 := mul_nonneg nT13e (by positivity)
  have q22 : 0 ≤ J.T22 * |z2| := mul_nonneg nT22 p2
  have q23b : 0 ≤ J.T23b * |z2| := mul_nonneg nT23b p2
  have q23c : 0 ≤ J.T23c * |z3| := mul_nonneg nT23c p3
  -- coefficient bounds of the merged pairs
  have c02 : |-12 * a00 + 10 * a01 - 2 * a02| ≤ J.G02 + J.w02 * |z2| + 0 * 0 + 0 * 0 + 0 * 0 := by
    unfold Jt.G02 Jt.w02 g02; rw [abs_le]; constructor <;> linarith
  have c03 : |-36 * a00 + 42 * a01 - 16 * a02 + 2 * a03|
      ≤ J.G03 + J.w03b * |z2| + J.w03c * |z3| + 0 * 0 + 0 * 0 := by
    unfold Jt.G03 Jt.w03b Jt.w03c g03; rw [abs_le]; constructor <;> linarith
  have c12 : |10 * a00 - 4 * a01 - 12 * a10 + 10 * a11 - 2 * a12|
      ≤ J.G12 + J.w12b * |z2| + J.w12c * |z3| + 0 * 0 + 0 * 0 := by
    unfold Jt.G12 Jt.w12b Jt.w12c g12; rw [abs_le]; constructor <;> linarith
  have c13 : |42 * a00 - 32 * a01 + 6 * a02 - 36 * a10 + 42 * a11 - 16 * a12 + 2 * a13|
      ≤ J.G13 + J.w13b * |z2| + J.w13c * |z3| + J.w13d * |z4| + J.w13e * |z2| ^ 2 := by
    unfold Jt.G13 Jt.w13b Jt.w13c Jt.w13d Jt.w13e g13; rw [abs_le]; constructor <;> linarith
  have c22 : |-2 * a00 + 10 * a10 - 4 * a11 - 12 * a20 + 10 * a21 - 2 * a22|
      ≤ J.G22 + J.w22 * |z2| + 0 * 0 + 0 * 0 + 0 * 0 := by
    unfold Jt.G22 Jt.w22 g22; rw [abs_le]; constructor <;> linarith
  have c23 : |-16 * a00 + 6 * a01 + 40 * a10 - 32 * a11 + 6 * a12 - 36 * a20 + 40 * a21 - 16 * a22 + 2 * a23|
      ≤ J.G23 + J.w23b * |z2| + J.w23c * |z3| + 0 * 0 + 0 * 0 := by
    unfold Jt.G23 Jt.w23b Jt.w23c g23; rw [abs_le]; constructor <;> linarith
  have c33 : |2 * a00 - 11 * a10 + 5 * a11 + 29 * a20 - 19 * a21 + 4 * a22|
      ≤ J.G33 + J.w33 * |z2| + 0 * 0 + 0 * 0 + 0 * 0 := by
    unfold Jt.G33 Jt.w33 g33; rw [abs_le]; constructor <;> linarith
  have m02 := mulbd4 (x := z0) (y := z2) c02
  have m03 := mulbd4 (x := z0) (y := z3) c03
  have m12 := mulbd4 (x := z1) (y := z2) c12
  have m13 := mulbd4 (x := z1) (y := z3) c13
  have m22 := mulbd4 (x := z2) (y := z2) c22
  have m23 := mulbd4 (x := z2) (y := z3) c23
  have m33 := mulbd4 (x := z3) (y := z3) c33
  -- nonnegativity of the sums and weights
  have nG02 : 0 ≤ J.G02 := by unfold Jt.G02 g02; linarith
  have nG03 : 0 ≤ J.G03 := by unfold Jt.G03 g03; linarith
  have nG12 : 0 ≤ J.G12 := by unfold Jt.G12 g12; linarith
  have nG13 : 0 ≤ J.G13 := by unfold Jt.G13 g13; linarith
  have nG23 : 0 ≤ J.G23 := by unfold Jt.G23 g23; linarith
  have nw02 : 0 ≤ J.w02 := by unfold Jt.w02; linarith
  have nw03b : 0 ≤ J.w03b := by unfold Jt.w03b; linarith
  have nw03c : 0 ≤ J.w03c := by unfold Jt.w03c; linarith
  have nw12b : 0 ≤ J.w12b := by unfold Jt.w12b; linarith
  have nw12c : 0 ≤ J.w12c := by unfold Jt.w12c; linarith
  have nw13b : 0 ≤ J.w13b := by unfold Jt.w13b; linarith
  have nw13c : 0 ≤ J.w13c := by unfold Jt.w13c; linarith
  have nw13d : 0 ≤ J.w13d := by unfold Jt.w13d; linarith
  have nw13e : 0 ≤ J.w13e := by unfold Jt.w13e; linarith
  -- AM-GM of the jet-free parts
  have e00 : |z0| * |z0| = z0 ^ 2 := (sq_eq_abs z0).symm
  have e11 : |z1| * |z1| = z1 ^ 2 := (sq_eq_abs z1).symm
  have e22 : |z2| * |z2| = z2 ^ 2 := (sq_eq_abs z2).symm
  have e33 : |z3| * |z3| = z3 ^ 2 := (sq_eq_abs z3).symm
  have g02_am := mul_le_mul_of_nonneg_left (amgm_abs z0 z2) nG02
  have g03_am := mul_le_mul_of_nonneg_left (amgm_abs z0 z3) nG03
  have g12_am := mul_le_mul_of_nonneg_left (amgm_abs z1 z2) nG12
  have g13_am := mul_le_mul_of_nonneg_left (amgm_abs z1 z3) nG13
  have g23_am := mul_le_mul_of_nonneg_left (amgm_abs z2 z3) nG23
  have g23_am' := amgm_abs z2 z3
  -- jet items
  have k02 : J.w02 * (|z2| * (|z0| * |z2|)) ≤ J.w02 * Z0 * z2 ^ 2 := by
    have := fold (z := z0) (m := |z2| * |z2|) nw02 (by positivity) hz0
    calc J.w02 * (|z2| * (|z0| * |z2|)) = J.w02 * (|z0| * (|z2| * |z2|)) := by ring
      _ ≤ J.w02 * (Z0 * (|z2| * |z2|)) := this
      _ = J.w02 * Z0 * z2 ^ 2 := by rw [e22]; ring
  have k03b : J.w03b * (|z2| * (|z0| * |z3|)) ≤ J.w03b * Z0 * ((z2 ^ 2 + z3 ^ 2) / 2) := by
    have := fold (z := z0) (m := |z2| * |z3|) nw03b (by positivity) hz0
    have h2 := mul_le_mul_of_nonneg_left g23_am' (mul_nonneg nw03b hZ0)
    calc J.w03b * (|z2| * (|z0| * |z3|)) = J.w03b * (|z0| * (|z2| * |z3|)) := by ring
      _ ≤ J.w03b * (Z0 * (|z2| * |z3|)) := this
      _ = J.w03b * Z0 * (|z2| * |z3|) := by ring
      _ ≤ _ := h2
  have k03c : J.w03c * (|z3| * (|z0| * |z3|)) ≤ J.w03c * Z0 * z3 ^ 2 := by
    have := fold (z := z0) (m := |z3| * |z3|) nw03c (by positivity) hz0
    calc J.w03c * (|z3| * (|z0| * |z3|)) = J.w03c * (|z0| * (|z3| * |z3|)) := by ring
      _ ≤ J.w03c * (Z0 * (|z3| * |z3|)) := this
      _ = J.w03c * Z0 * z3 ^ 2 := by rw [e33]; ring
  have k12b : J.w12b * (|z2| * (|z1| * |z2|)) ≤ J.w12b * Z1 * z2 ^ 2 := by
    have := fold (z := z1) (m := |z2| * |z2|) nw12b (by positivity) hz1
    calc J.w12b * (|z2| * (|z1| * |z2|)) = J.w12b * (|z1| * (|z2| * |z2|)) := by ring
      _ ≤ J.w12b * (Z1 * (|z2| * |z2|)) := this
      _ = J.w12b * Z1 * z2 ^ 2 := by rw [e22]; ring
  have k12c : J.w12c * (|z3| * (|z1| * |z2|)) ≤ J.w12c * Z1 * ((z2 ^ 2 + z3 ^ 2) / 2) := by
    have := fold (z := z1) (m := |z2| * |z3|) nw12c (by positivity) hz1
    have h2 := mul_le_mul_of_nonneg_left g23_am' (mul_nonneg nw12c hZ1)
    calc J.w12c * (|z3| * (|z1| * |z2|)) = J.w12c * (|z1| * (|z2| * |z3|)) := by ring
      _ ≤ J.w12c * (Z1 * (|z2| * |z3|)) := this
      _ = J.w12c * Z1 * (|z2| * |z3|) := by ring
      _ ≤ _ := h2
  have k13b : J.w13b * (|z2| * (|z1| * |z3|)) ≤ J.w13b * Z1 * ((z2 ^ 2 + z3 ^ 2) / 2) := by
    have := fold (z := z1) (m := |z2| * |z3|) nw13b (by positivity) hz1
    have h2 := mul_le_mul_of_nonneg_left g23_am' (mul_nonneg nw13b hZ1)
    calc J.w13b * (|z2| * (|z1| * |z3|)) = J.w13b * (|z1| * (|z2| * |z3|)) := by ring
      _ ≤ J.w13b * (Z1 * (|z2| * |z3|)) := this
      _ = J.w13b * Z1 * (|z2| * |z3|) := by ring
      _ ≤ _ := h2
  have k13c : J.w13c * (|z3| * (|z1| * |z3|)) ≤ J.w13c * Z1 * z3 ^ 2 := by
    have := fold (z := z1) (m := |z3| * |z3|) nw13c (by positivity) hz1
    calc J.w13c * (|z3| * (|z1| * |z3|)) = J.w13c * (|z1| * (|z3| * |z3|)) := by ring
      _ ≤ J.w13c * (Z1 * (|z3| * |z3|)) := this
      _ = J.w13c * Z1 * z3 ^ 2 := by rw [e33]; ring
  have k13d : J.w13d * (|z4| * (|z1| * |z3|)) ≤ d * z4 ^ 2 + (J.w13d * Z1) ^ 2 / (4 * d) * z3 ^ 2 := by
    have := fold (z := z1) (m := |z3| * |z4|) nw13d (by positivity) hz1
    have hy := young_abs (w := J.w13d * Z1) (x := z3) (y := z4) hd
    calc J.w13d * (|z4| * (|z1| * |z3|)) = J.w13d * (|z1| * (|z3| * |z4|)) := by ring
      _ ≤ J.w13d * (Z1 * (|z3| * |z4|)) := this
      _ = J.w13d * Z1 * (|z3| * |z4|) := by ring
      _ ≤ _ := hy
  have k13e : J.w13e * (|z2| ^ 2 * (|z1| * |z3|)) ≤ J.w13e * Z1 * (z2 ^ 2 * |z3|) := by
    have := fold (z := z1) (m := |z2| ^ 2 * |z3|) nw13e (by positivity) hz1
    calc J.w13e * (|z2| ^ 2 * (|z1| * |z3|)) = J.w13e * (|z1| * (|z2| ^ 2 * |z3|)) := by ring
      _ ≤ J.w13e * (Z1 * (|z2| ^ 2 * |z3|)) := this
      _ = J.w13e * Z1 * (z2 ^ 2 * |z3|) := by rw [sq_abs]; ring
  have k22 : J.w22 * (|z2| * (|z2| * |z2|)) = J.w22 * |z2| ^ 3 := by ring
  have k23b : J.w23b * (|z2| * (|z2| * |z3|)) = J.w23b * (z2 ^ 2 * |z3|) := by rw [← e22]; ring
  have k23c : J.w23c * (|z3| * (|z2| * |z3|)) = J.w23c * (|z2| * z3 ^ 2) := by rw [← e33]; ring
  have k33 : J.w33 * (|z2| * (|z3| * |z3|)) = J.w33 * (|z2| * z3 ^ 2) := by rw [e33]
  have u22 : J.G22 * (|z2| * |z2|) = J.G22 * z2 ^ 2 := by rw [e22]
  have u33 : J.G33 * (|z3| * |z3|) = J.G33 * z3 ^ 2 := by rw [e33]
  have eQ : baseQ2 a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 z0 z1 z2 z3 z4
      = (-12 * a00 + 10 * a01 - 2 * a02) * (z0 * z2) + (-36 * a00 + 42 * a01 - 16 * a02 + 2 * a03) * (z0 * z3)
        + (10 * a00 - 4 * a01 - 12 * a10 + 10 * a11 - 2 * a12) * (z1 * z2)
        + (42 * a00 - 32 * a01 + 6 * a02 - 36 * a10 + 42 * a11 - 16 * a12 + 2 * a13) * (z1 * z3)
        + (-2 * a00 + 10 * a10 - 4 * a11 - 12 * a20 + 10 * a21 - 2 * a22) * (z2 * z2)
        + (-16 * a00 + 6 * a01 + 40 * a10 - 32 * a11 + 6 * a12 - 36 * a20 + 40 * a21 - 16 * a22 + 2 * a23) * (z2 * z3)
        + (2 * a00 - 11 * a10 + 5 * a11 + 29 * a20 - 19 * a21 + 4 * a22) * (z3 * z3) + (-2 * a20) * z4 ^ 2 := by
    unfold baseQ2; ring
  rw [eQ]
  unfold Jt.YC0 Jt.YC1 Jt.YC2 Jt.YC3 Jt.W2 Jt.W3 Jt.Ws
  simp only [zero_mul, mul_zero, add_zero] at m02 m03 m12 m22 m23 m33
  linarith only [m02, m03, m12, m13, m22, m23, m33, g02_am, g03_am, g12_am, g13_am, g23_am, k02, k03b, k03c, k12b, k12c, k13b, k13c,
    k13d, k13e, k22, k23b, k23c, k33, u22, u33]

/-! ### The boxes -/

/-- The level-2 jet table of a box: `a, b` (orders ≤ 3), `a4, b4`, `M₁`, `U_m`. -/
def jt (a b : ℕ → ℝ) (a4 b4 M1 Um : ℝ) : Jt where
  A00 := Ab00 a b Um
  A01 := Ab01 a b M1 Um
  A02 := Ab02 a b M1 Um
  A03 := Ab03 a b a4 b4 M1 Um
  A10 := Ab10 a b M1 Um
  A11 := Ab11 a b M1 Um
  A12 := Ab12 a b M1 Um
  A13 := Ab13 a b M1 Um
  A20 := Ab20 a
  A21 := Ab21 a M1
  A22 := Ab22 a M1 Um
  A23 := Ab23 a M1 Um
  T02 := At02 a b Um
  T03b := At03z2 a b M1 Um
  T03c := At03z3 a b Um
  T11 := At11 b
  T12b := At12z2 a b M1 Um
  T12c := At12z3 b
  T13b := At13z2 a b M1 Um
  T13c := At13z3 a b M1 Um
  T13d := At13z4 b
  T13e := At13z22 b
  T22 := At22 a
  T23b := At23z2 a M1
  T23c := At23z3 a

def JC : Jt := jt FaC FbC Fa4C Fb4C (13 / 25) (1 / 20)
def JS : Jt := jt FaS FbS Fa4S Fb4S (13 / 25) (2 / 25)
def JO : Jt := jt FaO FbO Fa4O Fb4O 1 (81 / 500)

/-- **Core constants** (`[14, 60]`; core box `(11/100, 13/25)`, `U ≤ 1/20`, `|z₀| ≤ 1/50`, `|z₁| ≤ 13/25`, `d = a_c/10`). -/
def YC0C : ℝ := JC.YC0
def YC1C : ℝ := JC.YC1
def YC2C : ℝ := JC.YC2 (1 / 50) (13 / 25)
def YC3C : ℝ := JC.YC3 (1 / 50) (13 / 25) (ac / 10)
def UC : ℝ := ac / 10
/-- **Segment constants** (`[60, 350]`; `(3/20, 13/25)`, `U ≤ 2/25`, `|z₀| ≤ 161/1000`, `|z₁| ≤ 61/100`, `d = a_S/10`). -/
def YC0S : ℝ := JS.YC0
def YC1S : ℝ := JS.YC1
def YC2S : ℝ := JS.YC2 (161 / 1000) (61 / 100)
def YC3S : ℝ := JS.YC3 (161 / 1000) (61 / 100) (aS / 10)
def US : ℝ := aS / 10
/-- **Outer constants** (`[350, 700]`; `(1/2, 1)`, `U ≤ 81/500`, `|z₀| ≤ 331/500`, `|z₁| ≤ 583/500`, `d = a_O/10`). -/
def YC0O : ℝ := JO.YC0
def YC1O : ℝ := JO.YC1
def YC2O : ℝ := JO.YC2 (331 / 500) (583 / 500)
def YC3O : ℝ := JO.YC3 (331 / 500) (583 / 500) (aO / 10)
def UO : ℝ := aO / 10

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

/-- The jet hypotheses from `coef_bounds2`. -/
theorem jtOK_of {τ s M0 M1 Z0 Z1 Um a4 b4 : ℝ} {a b : ℕ → ℝ} (h : SAReg B τ') (hlt : B.τ₁ < τ')
    (hτ : τ ∈ Icc B.τ₁ τ') (hs : s ∈ Ioo lo hi) (hb : BoxAt B M0 M1 Z0 Z1 τ (Real.exp s))
    (hU : |Usl B τ s| ≤ Um) (hUM0 : Um ≤ M0) (hUM1 : pExp * Um ≤ M1) (hM1 : 0 ≤ M1)
    (ha : PW0.SupsA M0 a) (hbb : PW0.SupsB M0 b) (h4 : Sups4 M0 a4 b4)
    (hn : JtNN (jt a b a4 b4 M1 Um)) :
    JtOK (jt a b a4 b4 M1 Um) (aJ B τ 0 0 s) (aJ B τ 0 1 s) (aJ B τ 0 2 s) (aJ B τ 0 3 s) (aJ B τ 1 0 s)
      (aJ B τ 1 1 s) (aJ B τ 1 2 s) (aJ B τ 1 3 s) (aJ B τ 2 0 s) (aJ B τ 2 1 s) (aJ B τ 2 2 s) (aJ B τ 2 3 s)
      (zJ B τ' τ 2 s) (zJ B τ' τ 3 s) (zJ B τ' τ 4 s) := by
  obtain ⟨⟨⟨c00, c01, c02, c10, c11, c20, c21, c22, -⟩, c12⟩, c03, c13, c23⟩ :=
    coef_bounds2 (τ' := τ') h hlt hτ hs hb hU hUM0 hUM1 hM1 ha hbb h4
  exact ⟨c00, c01, c02, c03, c10, c11, c12, c13, c20, c21, c22, c23, hn⟩

/-- From the pointwise classification to the `BaseSpec2` form at one point. -/
theorem base_at2 {τ s : ℝ} {J : Jt} {Z0 Z1 d W2 W3 Ws : ℝ}
    (hp : baseQ2 (aJ B τ 0 0 s) (aJ B τ 0 1 s) (aJ B τ 0 2 s) (aJ B τ 0 3 s) (aJ B τ 1 0 s) (aJ B τ 1 1 s)
        (aJ B τ 1 2 s) (aJ B τ 1 3 s) (aJ B τ 2 0 s) (aJ B τ 2 1 s) (aJ B τ 2 2 s) (aJ B τ 2 3 s)
        (zJ B τ' τ 0 s) (zJ B τ' τ 1 s) (zJ B τ' τ 2 s) (zJ B τ' τ 3 s) (zJ B τ' τ 4 s)
      ≤ J.YC0 * zJ B τ' τ 0 s ^ 2 + J.YC1 * zJ B τ' τ 1 s ^ 2 + J.YC2 Z0 Z1 * zJ B τ' τ 2 s ^ 2
        + J.YC3 Z0 Z1 d * zJ B τ' τ 3 s ^ 2 - (2 * aJ B τ 2 0 s - d) * zJ B τ' τ 4 s ^ 2
        + (J.W2 * |zJ B τ' τ 2 s| ^ 3 + J.W3 Z1 * (zJ B τ' τ 2 s ^ 2 * |zJ B τ' τ 3 s|)
          + J.Ws * (|zJ B τ' τ 2 s| * zJ B τ' τ 3 s ^ 2)))
    (h2 : J.W2 ≤ W2) (h3 : J.W3 Z1 ≤ W3) (hs : J.Ws ≤ Ws) :
    bQ2 B τ' τ s ≤ Th s * (J.YC0 * zJ B τ' τ 0 s ^ 2 + J.YC1 * zJ B τ' τ 1 s ^ 2 + J.YC2 Z0 Z1 * zJ B τ' τ 2 s ^ 2
          + J.YC3 Z0 Z1 d * zJ B τ' τ 3 s ^ 2 - (2 * aJ B τ 2 0 s - d) * zJ B τ' τ 4 s ^ 2)
        + Th s * (W2 * |zJ B τ' τ 2 s| ^ 3 + W3 * (zJ B τ' τ 2 s ^ 2 * |zJ B τ' τ 3 s|)
          + Ws * (|zJ B τ' τ 2 s| * zJ B τ' τ 3 s ^ 2)) := by
  have hT := PW0.Th_nonneg s
  have c1 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ |zJ B τ' τ 2 s| ^ 3)
  have c2 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ zJ B τ' τ 2 s ^ 2 * |zJ B τ' τ 3 s|)
  have c3 := mul_le_mul_of_nonneg_right hs (by positivity : (0 : ℝ) ≤ |zJ B τ' τ 2 s| * zJ B τ' τ 3 s ^ 2)
  unfold bQ2
  have := mul_le_mul_of_nonneg_left hp hT
  have hW := mul_le_mul_of_nonneg_left (add_le_add (add_le_add c1 c2) c3) hT
  linarith [this, hW]

/-! ### Numeric side conditions (exact, `norm_num`) -/

theorem nC : JtNN JC := by
  simp only [JtNN, JC, jt, Ab02, Ab03, Ab11, Ab12, Ab13, Ab22, Ab23, At02, At03z2, At03z3, At11, At12z2, At12z3,
    At13z2, At13z3, At13z4, At13z22, At22, At23z2, At23z3, FaC, FbC, Fa4C, Fb4C, pExp]
  norm_num

theorem nS : JtNN JS := by
  simp only [JtNN, JS, jt, Ab02, Ab03, Ab11, Ab12, Ab13, Ab22, Ab23, At02, At03z2, At03z3, At11, At12z2, At12z3,
    At13z2, At13z3, At13z4, At13z22, At22, At23z2, At23z3, FaS, FbS, Fa4S, Fb4S, pExp]
  norm_num

theorem nO : JtNN JO := by
  simp only [JtNN, JO, jt, Ab02, Ab03, Ab11, Ab12, Ab13, Ab22, Ab23, At02, At03z2, At03z3, At11, At12z2, At12z3,
    At13z2, At13z3, At13z4, At13z22, At22, At23z2, At23z3, FaO, FbO, Fa4O, Fb4O, pExp]
  norm_num

/-- The class weights equal `PW2W`'s (exact). -/
theorem wC : JC.W2 = W2C ∧ JC.W3 (13 / 25) = W3C ∧ JC.Ws = WsC := by
  simp only [JC, jt, Jt.W2, Jt.W3, Jt.Ws, Jt.w22, Jt.w23b, Jt.w13e, Jt.w23c, Jt.w33, At11, At12z2, At12z3,
    At13z22, At22, At23z2, At23z3, W2C, W3C, WsC, pExp]
  refine ⟨by linarith, by linarith, by linarith⟩
theorem wS : JS.W2 = W2S ∧ JS.W3 (61 / 100) = W3S ∧ JS.Ws = WsS := by
  simp only [JS, jt, Jt.W2, Jt.W3, Jt.Ws, Jt.w22, Jt.w23b, Jt.w13e, Jt.w23c, Jt.w33, At11, At12z2, At12z3,
    At13z22, At22, At23z2, At23z3, W2S, W3S, WsS, pExp]
  refine ⟨by linarith, by linarith, by linarith⟩
theorem wO : JO.W2 = W2O ∧ JO.W3 (583 / 500) = W3O ∧ JO.Ws = WsO := by
  simp only [JO, jt, Jt.W2, Jt.W3, Jt.Ws, Jt.w22, Jt.w23b, Jt.w13e, Jt.w23c, Jt.w33, At11, At12z2, At12z3,
    At13z22, At22, At23z2, At23z3, W2O, W3O, WsO, pExp]
  refine ⟨by linarith, by linarith, by linarith⟩

/-! ### The three regions -/

/-- **Unit B, core data** (`[14, 60]`). -/
theorem baseSpec2_C : BaseSpec2 14 60 YC0C YC1C YC2C YC3C UC W2C W3C WsC := by
  intro S D B τ' N2 h hN hN2 hlt τ hτ s hs hy
  have hR := h.toReg
  have hb : BoxAt B (11 / 100) (13 / 25) (1 / 50) (13 / 25) τ (Real.exp s) := by
    rcases le_or_gt (Real.exp s) 28 with h28 | h28
    · exact box_mono (h.box_ramp τ hτ _ ⟨hy.1, h28⟩) (by norm_num) (by norm_num) le_rfl (by norm_num)
    · exact box_mono (h.box_core τ hτ _ ⟨h28.le, hy.2⟩) le_rfl (by norm_num) le_rfl (by norm_num)
  have hU : |Usl B τ s| ≤ 1 / 20 := U_le h hτ hy.2 hN.uprof.U_60 (by norm_num)
  have hJ := jtOK_of (τ' := τ') hR hlt hτ hs hb hU (by norm_num) (by unfold pExp; norm_num) (by norm_num)
    (PW0.supsA_C hN.fab) (PW0.supsB_C hN.fab) (sups4_C hN2.fab) nC
  obtain ⟨z0b, z1b⟩ := zbox hR hlt hτ hs hb
  have := base_pt2 hJ z0b z1b (by unfold ac; norm_num : (0 : ℝ) < ac / 10)
  exact base_at2 (J := JC) this wC.1.le wC.2.1.le wC.2.2.le

/-- **Unit B, segment data** (`[60, 350]`). -/
theorem baseSpec2_S : BaseSpec2 60 350 YC0S YC1S YC2S YC3S US W2S W3S WsS := by
  intro S D B τ' N2 h hN hN2 hlt τ hτ s hs hy
  have hR := h.toReg
  have hb := h.box_seg τ hτ _ hy
  have hU : |Usl B τ s| ≤ 2 / 25 := U_le h hτ hy.2 hN.uprof.U_350 (by norm_num)
  have hJ := jtOK_of (τ' := τ') hR hlt hτ hs hb hU (by norm_num) (by unfold pExp; norm_num) (by norm_num)
    (PW0.supsA_S hN.fab) (PW0.supsB_S hN.fab) (sups4_S hN2.fab) nS
  obtain ⟨z0b, z1b⟩ := zbox hR hlt hτ hs hb
  have := base_pt2 hJ z0b z1b (by unfold aS; norm_num : (0 : ℝ) < aS / 10)
  exact base_at2 (J := JS) this wS.1.le wS.2.1.le wS.2.2.le

/-- **Unit B, outer data** (`[350, 700]`). -/
theorem baseSpec2_O : BaseSpec2 350 700 YC0O YC1O YC2O YC3O UO W2O W3O WsO := by
  intro S D B τ' N2 h hN hN2 hlt τ hτ s hs hy
  have hR := h.toReg
  have hb : BoxAt B (1 / 2) 1 (331 / 500) (583 / 500) τ (Real.exp s) :=
    box_mono (h.box_out τ hτ _ hy) le_rfl le_rfl le_rfl (by norm_num)
  have hU : |Usl B τ s| ≤ 81 / 500 := U_le h hτ hy.2 hN.uprof.U_700 (by norm_num)
  have hJ := jtOK_of (τ' := τ') hR hlt hτ hs hb hU (by norm_num) (by unfold pExp; norm_num) (by norm_num)
    (PW0.supsA_O hN.fab) (PW0.supsB_O hN.fab) (sups4_O hN2.fab) nO
  obtain ⟨z0b, z1b⟩ := zbox hR hlt hτ hs hb
  have := base_pt2 hJ z0b z1b (by unfold aO; norm_num : (0 : ℝ) < aO / 10)
  exact base_at2 (J := JO) this wO.1.le wO.2.1.le wO.2.2.le

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.B.CZ2_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CZ2_decomp
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.B.base_pt2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms base_pt2
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.B.baseSpec2_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms baseSpec2_C
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.B.baseSpec2_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms baseSpec2_S
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.B.baseSpec2_O' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms baseSpec2_O

end CWFlow.Hairclip.Step3.SA.D1.PW2.B
