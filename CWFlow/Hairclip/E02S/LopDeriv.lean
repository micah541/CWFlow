import CWFlow.Hairclip.GraphOpAlgebra

/-!
# WP-20-S (1): `L` is the linearisation of the graph operator at the zero jet (`R_WP15_16` F1)

GENERATED (coefficient lemmas) by `writeup/lean_wp/WP20S/tools/gen_lop.py` from the definitions `c000 … c300` of
`GraphOpDefs.lean` (sha256 `d42375187dd9d0de…`, read verbatim; nothing there changes). Each coefficient lemma is a
`HasDerivAt` term that mirrors the expression tree of the definition; its value was computed by sympy and is re-checked
here by `ring`. The three theorems at the end are the statements proposed in `R_WP15_16/REVIEW.md` §3:

* `Lop_eq_deriv_Fgr_zero`: `d/dε F(k, m, p, q; εW₀, …, εW₄)|_{ε=0} = Lop(k, m, p, q; W₀, …, W₄)`;
* `LAt_eq_deriv_FAt_zero`: the function-level form `d/dε F(εw)(x)|_{ε=0} = (Lw)(x)` (no regularity of `w` needed);
* `Nop_zero_hasDerivAt`: `N` at the base point `0` vanishes to second order.

No side condition: at `ε = 0`, `al = 1` and `J = 1`.
-/

open Set Filter Topology

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

noncomputable section

namespace CWFlow.Hairclip

namespace GraphOp

namespace LopLin

variable {J A U0 U1 : ℝ → ℝ} {j' a' v0 v1 : ℝ} (k m p q : ℝ)

/-- `c000` along a curve through `(Ji, al, u0, u1) = (1, 1, 0, 0)` (generated). -/
theorem c000_hasDerivAt (hJ : HasDerivAt J j' 0) (hA : HasDerivAt A a' 0) (hU0 : HasDerivAt U0 v0 0)
    (hU1 : HasDerivAt U1 v1 0) (hJ0 : J 0 = 1) (hA0 : A 0 = 1) (hU00 : U0 0 = 0) (hU10 : U1 0 = 0) :
    HasDerivAt (fun e => c000 (J e) (A e) k m p q (U0 e) (U1 e)) (-a'*p/4 - v0*k*p/4 - 3*v0*m^2 - 5*v1*k*m - j'*p) 0 := by
  unfold c000
  refine ((((((((hJ).pow 4)).neg).mul (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((hasDerivAt_const (0 : ℝ) (72 : ℝ))).mul ((hJ).pow 4))).mul ((hA).pow 4))).mul (hasDerivAt_const (0 : ℝ) (k ^ 3)))).mul ((hU1).pow 2))).add (((((((((((((hasDerivAt_const (0 : ℝ) (144 : ℝ))).mul ((hJ).pow 4))).mul ((hA).pow 4))).mul (hasDerivAt_const (0 : ℝ) (k ^ 2)))).mul (hasDerivAt_const (0 : ℝ) m))).mul hU0)).mul hU1))).add (((((((((((hasDerivAt_const (0 : ℝ) (72 : ℝ))).mul ((hJ).pow 4))).mul ((hA).pow 4))).mul (hasDerivAt_const (0 : ℝ) k))).mul (hasDerivAt_const (0 : ℝ) (m ^ 2)))).mul ((hU0).pow 2)))).add (((((((((hasDerivAt_const (0 : ℝ) (144 : ℝ))).mul ((hJ).pow 4))).mul ((hA).pow 2))).mul (hasDerivAt_const (0 : ℝ) (k ^ 3)))).mul ((hU1).pow 4)))).add (((((((((((((hasDerivAt_const (0 : ℝ) (360 : ℝ))).mul ((hJ).pow 4))).mul ((hA).pow 2))).mul (hasDerivAt_const (0 : ℝ) (k ^ 2)))).mul (hasDerivAt_const (0 : ℝ) m))).mul hU0)).mul ((hU1).pow 3)))).add (((((((((((((hasDerivAt_const (0 : ℝ) (288 : ℝ))).mul ((hJ).pow 4))).mul ((hA).pow 2))).mul (hasDerivAt_const (0 : ℝ) k))).mul (hasDerivAt_const (0 : ℝ) (m ^ 2)))).mul ((hU0).pow 2))).mul ((hU1).pow 2)))).add (((((((((((hasDerivAt_const (0 : ℝ) (72 : ℝ))).mul ((hJ).pow 4))).mul ((hA).pow 2))).mul (hasDerivAt_const (0 : ℝ) (m ^ 3)))).mul ((hU0).pow 3))).mul hU1))).add (((((((((((hasDerivAt_const (0 : ℝ) (52 : ℝ))).mul ((hJ).pow 2))).mul ((hA).pow 3))).mul (hasDerivAt_const (0 : ℝ) k))).mul (hasDerivAt_const (0 : ℝ) m))).mul hU1))).add (((((((((((hasDerivAt_const (0 : ℝ) (3 : ℝ))).mul ((hJ).pow 2))).mul ((hA).pow 3))).mul (hasDerivAt_const (0 : ℝ) k))).mul (hasDerivAt_const (0 : ℝ) p))).mul hU0))).add (((((((((hasDerivAt_const (0 : ℝ) (28 : ℝ))).mul ((hJ).pow 2))).mul ((hA).pow 3))).mul (hasDerivAt_const (0 : ℝ) (m ^ 2)))).mul hU0))).sub (((((((((hasDerivAt_const (0 : ℝ) (68 : ℝ))).mul ((hJ).pow 2))).mul ((hA).pow 2))).mul (hasDerivAt_const (0 : ℝ) (k ^ 3)))).mul ((hU1).pow 2)))).sub (((((((((((((hasDerivAt_const (0 : ℝ) (136 : ℝ))).mul ((hJ).pow 2))).mul ((hA).pow 2))).mul (hasDerivAt_const (0 : ℝ) (k ^ 2)))).mul (hasDerivAt_const (0 : ℝ) m))).mul hU0)).mul hU1))).sub (((((((((((hasDerivAt_const (0 : ℝ) (68 : ℝ))).mul ((hJ).pow 2))).mul ((hA).pow 2))).mul (hasDerivAt_const (0 : ℝ) k))).mul (hasDerivAt_const (0 : ℝ) (m ^ 2)))).mul ((hU0).pow 2)))).add (((((((((((hasDerivAt_const (0 : ℝ) (132 : ℝ))).mul ((hJ).pow 2))).mul hA)).mul (hasDerivAt_const (0 : ℝ) k))).mul (hasDerivAt_const (0 : ℝ) m))).mul ((hU1).pow 3)))).add (((((((((((((hasDerivAt_const (0 : ℝ) (13 : ℝ))).mul ((hJ).pow 2))).mul hA)).mul (hasDerivAt_const (0 : ℝ) k))).mul (hasDerivAt_const (0 : ℝ) p))).mul hU0)).mul ((hU1).pow 2)))).add (((((((((((hasDerivAt_const (0 : ℝ) (108 : ℝ))).mul ((hJ).pow 2))).mul hA)).mul (hasDerivAt_const (0 : ℝ) (m ^ 2)))).mul hU0)).mul ((hU1).pow 2)))).add (((((((((((((hasDerivAt_const (0 : ℝ) (10 : ℝ))).mul ((hJ).pow 2))).mul hA)).mul (hasDerivAt_const (0 : ℝ) m))).mul (hasDerivAt_const (0 : ℝ) p))).mul ((hU0).pow 2))).mul hU1))).sub (((((((hasDerivAt_const (0 : ℝ) (24 : ℝ))).mul ((hJ).pow 2))).mul (hasDerivAt_const (0 : ℝ) (k ^ 3)))).mul ((hU1).pow 4)))).sub (((((((((((hasDerivAt_const (0 : ℝ) (60 : ℝ))).mul ((hJ).pow 2))).mul (hasDerivAt_const (0 : ℝ) (k ^ 2)))).mul (hasDerivAt_const (0 : ℝ) m))).mul hU0)).mul ((hU1).pow 3)))).sub (((((((((((hasDerivAt_const (0 : ℝ) (48 : ℝ))).mul ((hJ).pow 2))).mul (hasDerivAt_const (0 : ℝ) k))).mul (hasDerivAt_const (0 : ℝ) (m ^ 2)))).mul ((hU0).pow 2))).mul ((hU1).pow 2)))).sub (((((((((hasDerivAt_const (0 : ℝ) (12 : ℝ))).mul ((hJ).pow 2))).mul (hasDerivAt_const (0 : ℝ) (m ^ 3)))).mul ((hU0).pow 3))).mul hU1))).add ((((hA).pow 2)).mul (hasDerivAt_const (0 : ℝ) p)))).sub (((((((((hasDerivAt_const (0 : ℝ) (32 : ℝ))).mul hA)).mul (hasDerivAt_const (0 : ℝ) k))).mul (hasDerivAt_const (0 : ℝ) m))).mul hU1))).sub (((((((((hasDerivAt_const (0 : ℝ) (2 : ℝ))).mul hA)).mul (hasDerivAt_const (0 : ℝ) k))).mul (hasDerivAt_const (0 : ℝ) p))).mul hU0))).sub (((((((hasDerivAt_const (0 : ℝ) (16 : ℝ))).mul hA)).mul (hasDerivAt_const (0 : ℝ) (m ^ 2)))).mul hU0))).add (((hasDerivAt_const (0 : ℝ) ((8 : ℝ) * (k ^ 3)))).mul ((hU1).pow 2)))).add (((((hasDerivAt_const (0 : ℝ) (((16 : ℝ) * (k ^ 2)) * m))).mul hU0)).mul hU1))).add (((hasDerivAt_const (0 : ℝ) (((8 : ℝ) * k) * (m ^ 2)))).mul ((hU0).pow 2)))).sub (((((hasDerivAt_const (0 : ℝ) (k * q))).mul hU0)).mul hU1))).add (((hasDerivAt_const (0 : ℝ) ((4 : ℝ) * p))).mul ((hU1).pow 2))))).div (((hasDerivAt_const (0 : ℝ) (4 : ℝ))).mul hA) (by simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, hA0]; norm_num))).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, hJ0, hA0, hU00, hU10]
  norm_num
  try ring

theorem c000_zero : c000 1 1 k m p q 0 0 = (-p/4) := by
  unfold c000; ring


/-- `c001` along a curve through `(Ji, al, u0, u1) = (1, 1, 0, 0)` (generated). -/
theorem c001_hasDerivAt (hJ : HasDerivAt J j' 0) (hA : HasDerivAt A a' 0) (hU0 : HasDerivAt U0 v0 0)
    (hU1 : HasDerivAt U1 v1 0) (hJ0 : J 0 = 1) (hA0 : A 0 = 1) (hU00 : U0 0 = 0) (hU10 : U1 0 = 0) :
    HasDerivAt (fun e => c001 (J e) (A e) k m p q (U0 e) (U1 e)) (-4*j') 0 := by
  unfold c001
  refine ((((hJ).pow 4)).neg).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, hJ0, hA0, hU00, hU10]
  norm_num
  try ring

theorem c001_zero : c001 1 1 k m p q 0 0 = (-1) := by
  unfold c001; ring


/-- `c010` along a curve through `(Ji, al, u0, u1) = (1, 1, 0, 0)` (generated). -/
theorem c010_hasDerivAt (hJ : HasDerivAt J j' 0) (hA : HasDerivAt A a' 0) (hU0 : HasDerivAt U0 v0 0)
    (hU1 : HasDerivAt U1 v1 0) (hJ0 : J 0 = 1) (hA0 : A 0 = 1) (hU00 : U0 0 = 0) (hU10 : U1 0 = 0) :
    HasDerivAt (fun e => c010 (J e) (A e) k m p q (U0 e) (U1 e)) (-6*v0*m - 6*v1*k) 0 := by
  unfold c010
  refine (((((((hJ).pow 4)).mul (((((((((((((((((((hasDerivAt_const (0 : ℝ) (-(4 : ℝ)))).mul ((hJ).pow 2))).mul ((hA).pow 2))).mul (hasDerivAt_const (0 : ℝ) k))).mul hU1)).sub (((((((((hasDerivAt_const (0 : ℝ) (7 : ℝ))).mul ((hJ).pow 2))).mul ((hA).pow 2))).mul (hasDerivAt_const (0 : ℝ) m))).mul hU0))).add (((((((hasDerivAt_const (0 : ℝ) (6 : ℝ))).mul ((hJ).pow 2))).mul (hasDerivAt_const (0 : ℝ) k))).mul ((hU1).pow 3)))).add (((((((((hasDerivAt_const (0 : ℝ) (3 : ℝ))).mul ((hJ).pow 2))).mul (hasDerivAt_const (0 : ℝ) m))).mul hU0)).mul ((hU1).pow 2)))).sub (((hasDerivAt_const (0 : ℝ) ((2 : ℝ) * k))).mul hU1))).add (((hasDerivAt_const (0 : ℝ) m)).mul hU0)))).div hA (by simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, hA0]; norm_num))).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, hJ0, hA0, hU00, hU10]
  norm_num
  try ring

theorem c010_zero : c010 1 1 k m p q 0 0 = (0) := by
  unfold c010; ring


/-- `c100` along a curve through `(Ji, al, u0, u1) = (1, 1, 0, 0)` (generated). -/
theorem c100_hasDerivAt (hJ : HasDerivAt J j' 0) (hA : HasDerivAt A a' 0) (hU0 : HasDerivAt U0 v0 0)
    (hU1 : HasDerivAt U1 v1 0) (hJ0 : J 0 = 1) (hA0 : A 0 = 1) (hU00 : U0 0 = 0) (hU10 : U1 0 = 0) :
    HasDerivAt (fun e => c100 (J e) (A e) k m p q (U0 e) (U1 e)) (-6*a'*k^2 - v0*p - 8*v1*m - 10*j'*k^2) 0 := by
  unfold c100
  refine (((((((hJ).pow 4)).mul (((((((((((((((((((((((((((((((((((((((hasDerivAt_const (0 : ℝ) (72 : ℝ))).mul ((hJ).pow 4))).mul ((hA).pow 3))).mul (hasDerivAt_const (0 : ℝ) (k ^ 2)))).mul ((hU1).pow 2))).sub (((((((((hasDerivAt_const (0 : ℝ) (72 : ℝ))).mul ((hJ).pow 4))).mul ((hA).pow 3))).mul (hasDerivAt_const (0 : ℝ) (m ^ 2)))).mul ((hU0).pow 2)))).add (((((((((hasDerivAt_const (0 : ℝ) (288 : ℝ))).mul ((hJ).pow 4))).mul hA)).mul (hasDerivAt_const (0 : ℝ) (k ^ 2)))).mul ((hU1).pow 4)))).add (((((((((((((hasDerivAt_const (0 : ℝ) (432 : ℝ))).mul ((hJ).pow 4))).mul hA)).mul (hasDerivAt_const (0 : ℝ) k))).mul (hasDerivAt_const (0 : ℝ) m))).mul hU0)).mul ((hU1).pow 3)))).add (((((((((((hasDerivAt_const (0 : ℝ) (144 : ℝ))).mul ((hJ).pow 4))).mul hA)).mul (hasDerivAt_const (0 : ℝ) (m ^ 2)))).mul ((hU0).pow 2))).mul ((hU1).pow 2)))).sub (((((((hasDerivAt_const (0 : ℝ) (12 : ℝ))).mul ((hJ).pow 2))).mul ((hA).pow 3))).mul (hasDerivAt_const (0 : ℝ) (k ^ 2))))).add (((((((((hasDerivAt_const (0 : ℝ) (4 : ℝ))).mul ((hJ).pow 2))).mul ((hA).pow 2))).mul (hasDerivAt_const (0 : ℝ) m))).mul hU1))).sub (((((((((hasDerivAt_const (0 : ℝ) (3 : ℝ))).mul ((hJ).pow 2))).mul ((hA).pow 2))).mul (hasDerivAt_const (0 : ℝ) p))).mul hU0))).sub (((((((((hasDerivAt_const (0 : ℝ) (152 : ℝ))).mul ((hJ).pow 2))).mul hA)).mul (hasDerivAt_const (0 : ℝ) (k ^ 2)))).mul ((hU1).pow 2)))).sub (((((((((((((hasDerivAt_const (0 : ℝ) (128 : ℝ))).mul ((hJ).pow 2))).mul hA)).mul (hasDerivAt_const (0 : ℝ) k))).mul (hasDerivAt_const (0 : ℝ) m))).mul hU0)).mul hU1))).add (((((((((hasDerivAt_const (0 : ℝ) (12 : ℝ))).mul ((hJ).pow 2))).mul hA)).mul (hasDerivAt_const (0 : ℝ) (m ^ 2)))).mul ((hU0).pow 2)))).add (((((((hasDerivAt_const (0 : ℝ) (84 : ℝ))).mul ((hJ).pow 2))).mul (hasDerivAt_const (0 : ℝ) m))).mul ((hU1).pow 3)))).add (((((((((hasDerivAt_const (0 : ℝ) (7 : ℝ))).mul ((hJ).pow 2))).mul (hasDerivAt_const (0 : ℝ) p))).mul hU0)).mul ((hU1).pow 2)))).add (((((hasDerivAt_const (0 : ℝ) (8 : ℝ))).mul hA)).mul (hasDerivAt_const (0 : ℝ) (k ^ 2))))).sub (((hasDerivAt_const (0 : ℝ) ((36 : ℝ) * m))).mul hU1))).sub (((hasDerivAt_const (0 : ℝ) p)).mul hU0)))).div (((hasDerivAt_const (0 : ℝ) (4 : ℝ))).mul hA) (by simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, hA0]; norm_num))).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, hJ0, hA0, hU00, hU10]
  norm_num
  try ring

theorem c100_zero : c100 1 1 k m p q 0 0 = (-k^2) := by
  unfold c100; ring


/-- `c110` along a curve through `(Ji, al, u0, u1) = (1, 1, 0, 0)` (generated). -/
theorem c110_hasDerivAt (hJ : HasDerivAt J j' 0) (hA : HasDerivAt A a' 0) (hU0 : HasDerivAt U0 v0 0)
    (hU1 : HasDerivAt U1 v1 0) (hJ0 : J 0 = 1) (hA0 : A 0 = 1) (hU00 : U0 0 = 0) (hU10 : U1 0 = 0) :
    HasDerivAt (fun e => c110 (J e) (A e) k m p q (U0 e) (U1 e)) (10*v1) 0 := by
  unfold c110
  refine ((((((hasDerivAt_const (0 : ℝ) (10 : ℝ))).mul ((hJ).pow 6))).mul hU1)).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, hJ0, hA0, hU00, hU10]
  norm_num
  try ring

theorem c110_zero : c110 1 1 k m p q 0 0 = (0) := by
  unfold c110; ring


/-- `c200` along a curve through `(Ji, al, u0, u1) = (1, 1, 0, 0)` (generated). -/
theorem c200_hasDerivAt (hJ : HasDerivAt J j' 0) (hA : HasDerivAt A a' 0) (hU0 : HasDerivAt U0 v0 0)
    (hU1 : HasDerivAt U1 v1 0) (hJ0 : J 0 = 1) (hA0 : A 0 = 1) (hU00 : U0 0 = 0) (hU10 : U1 0 = 0) :
    HasDerivAt (fun e => c200 (J e) (A e) k m p q (U0 e) (U1 e)) (3*a'*k - 12*j'*k) 0 := by
  unfold c200
  refine ((((((((hasDerivAt_const (0 : ℝ) (-(3 : ℝ)))).mul ((hJ).pow 4))).mul (((((((((((((((((((((hasDerivAt_const (0 : ℝ) (-(6 : ℝ)))).mul ((hJ).pow 4))).mul ((hA).pow 2))).mul (hasDerivAt_const (0 : ℝ) k))).mul ((hU1).pow 2))).sub (((((((((((hasDerivAt_const (0 : ℝ) (12 : ℝ))).mul ((hJ).pow 4))).mul ((hA).pow 2))).mul (hasDerivAt_const (0 : ℝ) m))).mul hU0)).mul hU1))).add (((((((hasDerivAt_const (0 : ℝ) (12 : ℝ))).mul ((hJ).pow 4))).mul (hasDerivAt_const (0 : ℝ) k))).mul ((hU1).pow 4)))).add (((((((((hasDerivAt_const (0 : ℝ) (6 : ℝ))).mul ((hJ).pow 4))).mul (hasDerivAt_const (0 : ℝ) m))).mul hU0)).mul ((hU1).pow 3)))).sub (((((((hasDerivAt_const (0 : ℝ) (9 : ℝ))).mul ((hJ).pow 2))).mul (hasDerivAt_const (0 : ℝ) k))).mul ((hU1).pow 2)))).sub ((((((((hJ).pow 2)).mul (hasDerivAt_const (0 : ℝ) m))).mul hU0)).mul hU1))).add (hasDerivAt_const (0 : ℝ) k)))).div hA (by simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, hA0]; norm_num))).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, hJ0, hA0, hU00, hU10]
  norm_num
  try ring

theorem c200_zero : c200 1 1 k m p q 0 0 = (-3*k) := by
  unfold c200; ring


/-- `c300` along a curve through `(Ji, al, u0, u1) = (1, 1, 0, 0)` (generated). -/
theorem c300_hasDerivAt (hJ : HasDerivAt J j' 0) (hA : HasDerivAt A a' 0) (hU0 : HasDerivAt U0 v0 0)
    (hU1 : HasDerivAt U1 v1 0) (hJ0 : J 0 = 1) (hA0 : A 0 = 1) (hU00 : U0 0 = 0) (hU10 : U1 0 = 0) :
    HasDerivAt (fun e => c300 (J e) (A e) k m p q (U0 e) (U1 e)) (18*j') 0 := by
  unfold c300
  refine ((((((hasDerivAt_const (0 : ℝ) (-(3 : ℝ)))).mul ((hJ).pow 6))).mul (((((((hasDerivAt_const (0 : ℝ) (6 : ℝ))).mul ((hJ).pow 2))).mul ((hU1).pow 2))).sub (hasDerivAt_const (0 : ℝ) (1 : ℝ))))).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, hJ0, hA0, hU00, hU10]
  norm_num
  try ring

theorem c300_zero : c300 1 1 k m p q 0 0 = (3) := by
  unfold c300; ring

end LopLin

open LopLin

/-! ### The curve `ε ↦ (J, al)` at the jet `ε W` -/

theorem hasDerivAt_alG_line (k w0 : ℝ) : HasDerivAt (fun e : ℝ => alG k (e * w0)) (-(k * w0)) 0 := by
  unfold alG
  exact ((((hasDerivAt_id' (0 : ℝ)).mul_const w0).const_mul k).const_sub 1).congr_deriv (by ring)

theorem hasDerivAt_line (w : ℝ) : HasDerivAt (fun e : ℝ => e * w) w 0 :=
  ((hasDerivAt_id' (0 : ℝ)).mul_const w).congr_deriv (one_mul w)

theorem alG_zero (k : ℝ) : alG k 0 = 1 := by simp [alG]

theorem hasDerivAt_Jinv_line (k w0 w1 : ℝ) :
    HasDerivAt (fun e : ℝ => Jinv k (e * w0) (e * w1)) (k * w0) 0 := by
  have hg : HasDerivAt (fun e : ℝ => alG k (e * w0) ^ 2 + (e * w1) ^ 2) (-(2 * k * w0)) 0 :=
    (((hasDerivAt_alG_line k w0).pow 2).add ((hasDerivAt_line w1).pow 2)).congr_deriv (by
      simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, zero_mul, alG_zero]; norm_num <;> ring)
  have hg0 : alG k (0 * w0) ^ 2 + (0 * w1) ^ 2 = 1 := by simp [alG_zero]
  have hs := hg.sqrt (by simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, hg0]; norm_num)
  have hs0 : Real.sqrt (alG k (0 * w0) ^ 2 + (0 * w1) ^ 2) = 1 := by rw [hg0, Real.sqrt_one]
  have hi := hs.inv (by simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, hs0]; norm_num)
  unfold Jinv Jg
  exact hi.congr_deriv (by simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, hs0, hg0, Real.sqrt_one]; ring)

theorem Jinv_line_zero (k w0 w1 : ℝ) : Jinv k (0 * w0) (0 * w1) = 1 := by
  simp only [zero_mul, Jinv_zero]

/-- **`L` is the linearisation of the graph operator at the zero jet** (`R_WP15_16/REVIEW.md` §3 and F1;
`graph_eq.py`, check (ii)): `d/dε F(k, m, p, q; εW₀, …, εW₄)|_{ε=0} = L(k, m, p, q; W₀, …, W₄)`. -/
theorem Lop_eq_deriv_Fgr_zero (k m p q w0 w1 w2 w3 w4 : ℝ) :
    HasDerivAt (fun ε : ℝ => Fgr k m p q (ε * w0) (ε * w1) (ε * w2) (ε * w3) (ε * w4))
      (Lop k m p q w0 w1 w2 w3 w4) 0 := by
  have hJ := hasDerivAt_Jinv_line k w0 w1
  have hA := hasDerivAt_alG_line k w0
  have J0 : Jinv k (0 * w0) (0 * w1) = 1 := Jinv_line_zero k w0 w1
  have A0 : alG k (0 * w0) = 1 := by simp [alG_zero]
  have z0 : (0 : ℝ) * w0 = 0 := zero_mul w0
  have z1 : (0 : ℝ) * w1 = 0 := zero_mul w1
  have h000 := c000_hasDerivAt k m p q hJ hA (hasDerivAt_line w0) (hasDerivAt_line w1) J0 A0 z0 z1
  have h001 := c001_hasDerivAt k m p q hJ hA (hasDerivAt_line w0) (hasDerivAt_line w1) J0 A0 z0 z1
  have h010 := c010_hasDerivAt k m p q hJ hA (hasDerivAt_line w0) (hasDerivAt_line w1) J0 A0 z0 z1
  have h100 := c100_hasDerivAt k m p q hJ hA (hasDerivAt_line w0) (hasDerivAt_line w1) J0 A0 z0 z1
  have h110 := c110_hasDerivAt k m p q hJ hA (hasDerivAt_line w0) (hasDerivAt_line w1) J0 A0 z0 z1
  have h200 := c200_hasDerivAt k m p q hJ hA (hasDerivAt_line w0) (hasDerivAt_line w1) J0 A0 z0 z1
  have h300 := c300_hasDerivAt k m p q hJ hA (hasDerivAt_line w0) (hasDerivAt_line w1) J0 A0 z0 z1
  have hq : HasDerivAt (fun e : ℝ => (p + e * w0 - e * w1 * q / alG k (e * w0)) / 4)
      ((w0 - (w1 * q * 1 - 0 * w1 * q * (-(k * w0))) / 1 ^ 2) / 4) 0 :=
    ((((hasDerivAt_const (0 : ℝ) p).add (hasDerivAt_line w0)).sub
      (((hasDerivAt_line w1).mul (hasDerivAt_const (0 : ℝ) q)).div hA (by simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, A0]; norm_num))).div_const 4).congr_deriv
      (by simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, A0]; ring)
  have hF := ((((((((h000.add (h100.mul (hasDerivAt_line w2))).add (h010.mul (hasDerivAt_line w3))).add
    (h001.mul (hasDerivAt_line w4))).add ((h110.mul (hasDerivAt_line w2)).mul (hasDerivAt_line w3))).add
    (h200.mul ((hasDerivAt_line w2).pow 2))).add (h300.mul ((hasDerivAt_line w2).pow 3)))).add hq)
  unfold Fgr Fcurv Fcore Fquar
  refine hF.congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, J0, A0, z0, z1, zero_mul, Jinv_zero, alG_zero, c000_zero, c001_zero, c010_zero, c100_zero, c110_zero, c200_zero, c300_zero]
  unfold Lop l1 c0
  norm_num
  ring

/-- `iteratedDeriv` commutes with multiplication by a constant (no regularity needed). -/
theorem iteratedDeriv_const_mul_fun (c : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    iteratedDeriv n (fun y => c * f y) = fun y => c * iteratedDeriv n f y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, ih]
    exact deriv_const_mul_field' c

/-- **Function level** (`R_WP15_16/REVIEW.md` §3): `d/dε F(εw)(x)|_{ε=0} = (Lw)(x)`. -/
theorem LAt_eq_deriv_FAt_zero (S : Shrinker) (w : ℝ → ℝ) (x : ℝ) :
    HasDerivAt (fun ε : ℝ => FAt S (fun y => ε * w y) x) (LAt S w x) 0 := by
  have e : (fun ε : ℝ => FAt S (fun y => ε * w y) x) = fun ε : ℝ =>
      Fgr (S.k x) (S.m x) (S.p x) (S.q x) (ε * w x) (ε * deriv w x) (ε * iteratedDeriv 2 w x)
        (ε * iteratedDeriv 3 w x) (ε * iteratedDeriv 4 w x) := by
    funext ε
    simp only [FAt, iteratedDeriv_const_mul_fun]
    rw [show deriv (fun y => ε * w y) x = ε * deriv w x from by
      rw [deriv_const_mul_field' ε]]
  rw [e]
  exact Lop_eq_deriv_Fgr_zero _ _ _ _ _ _ _ _ _

/-- **`N` at the base point `0` vanishes to second order** (`R_WP15_16/REVIEW.md` §3). -/
theorem Nop_zero_hasDerivAt (k m p q w0 w1 w2 w3 w4 : ℝ) :
    HasDerivAt (fun ε : ℝ => Nop k m p q 0 0 0 0 0 (ε * w0) (ε * w1) (ε * w2) (ε * w3) (ε * w4)) 0 0 := by
  have hL : HasDerivAt (fun ε : ℝ => Lop k m p q (ε * w0) (ε * w1) (ε * w2) (ε * w3) (ε * w4))
      (Lop k m p q w0 w1 w2 w3 w4) 0 := by
    have h := (hasDerivAt_line (Lop k m p q w0 w1 w2 w3 w4))
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε => ?_)
    simp only [Lop]; ring
  have hF := Lop_eq_deriv_Fgr_zero k m p q w0 w1 w2 w3 w4
  have h := (hF.sub (hasDerivAt_const (0 : ℝ) (Fgr k m p q 0 0 0 0 0))).sub hL
  unfold Nop
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε => ?_)).congr_deriv (by ring)
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, zero_add]

/-! ### Axiom guards -/

/-- info: 'CWFlow.Hairclip.GraphOp.Lop_eq_deriv_Fgr_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lop_eq_deriv_Fgr_zero

/-- info: 'CWFlow.Hairclip.GraphOp.LAt_eq_deriv_FAt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LAt_eq_deriv_FAt_zero

/-- info: 'CWFlow.Hairclip.GraphOp.Nop_zero_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Nop_zero_hasDerivAt

end GraphOp

end CWFlow.Hairclip
