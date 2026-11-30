import CWFlow.Hairclip.E02S.E0TDefs
import CWFlow.Hairclip.E02S.Spectral

/-!
# WP-20-S2b: `Num.E0T`, the meaning fields of the E0 tables (review §5, rows 1–6; §6 item 3)

Every field is a statement about Lean-defined functions of the `S₁` profile (`E0TDefs.lean`, generated from the
pickled forms of the verifier), backed by one certificate key (`Const.lean` tag). Not proved in Lean.

* `cf r` (`CFr_abc`, `cubic_E0fine.py:1–6`): one generic **Taylor-remainder** field per region: the second-order
  remainder in the `u`-direction of the core density `T_c/ρ` at `W = h`, at the base `u₀`, is
  `≤ ½ Σ_abc C_abc|h₀|^a|h₁|^b|h₂|^c` on the jet box `|h₀|, |h₁| ≤ 0.01`, `|α| ≤ 10⁻³` (the certificate bounds
  `T₂(u₀ + th)[h, h; h]` for `t ∈ [0, 1]`; the remainder form follows by Taylor's formula with integral remainder).
* `alin` (`ALIN_*`, `alin_E0_spec.py`): the `α`-linear coefficients `a_ij = ∂_{U_i}C_j(u₀) − ∂_{U_i}C_j(0)` on the
  core, as the certificate groups them (spectral bound of the `(w, w′)` block as a quadratic-form bound, `|a₀₂ + a₂₀|`,
  `|a₁₂ + a₂₁|`, `|a₂₂|`).
* `cdr` (`C_DR_CORE`), `mstrip` (`M_STRIP_*`), `c3s` (`C3S_*`) (`e0_strip_drift.py`, `strip_cubic_v4c.py`), with the
  weight `X = χ²` on the strip `σ ∈ [29, 32]`.
* `drift` (`AG_MIN`, `CD*`, `CA*`, `CB0`): the explicit sups of `e0_strip_drift.py:16–20` on `[0, x_χ₁]`
  (WP20P, review R_WP20S2 F-1: certified for `σ ≤ 32` only, `strip_x_hi = 34.24907765`; was `[0, 34.25]`).
* `strip` (`IR`, `IRW`, `RW`, `SRW`, `χ′`): strip integrals and sups of `ρ`, `W`, `χ` only (profile-free; provable in
  principle, kept as fields for now).
* `comm` (`SB`, `SA`, `IA`, `DS0–3`): the strip commutator data of `agent_coup/run_coup.py:33–51`
  (`coupling_constants.json` `P/2/rigorous`).
* `NumE0N` (honest norm hypotheses, review §5 row 5): `GABN`, `NH2R`, `RA2`, `RB2`.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.E02S

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS

variable (S : Shrinker) (D : SlowData)

/-! ### Evaluation along `x` -/

/-- `T_c^X/ρ` at the profile point `x`, jets `U`, test jets `W`, weight jets `(X, X′, X″)`. -/
def TcXat (X X1 X2 x U0 U1 U2 W0 W1 W2 : ℝ) : ℝ :=
  TcC0 (dphi x) (dphi2 x) (S.k x) (S.m x) (S.p x) X X1 X2 U0 U1 U2 * W0
    + TcC1 (dphi x) (dphi2 x) (S.k x) (S.m x) (S.p x) X X1 X2 U0 U1 U2 * W1
    + TcC2 (dphi x) (dphi2 x) (S.k x) (S.m x) (S.p x) X X1 X2 U0 U1 U2 * W2

/-- The coefficient `C_j` of `T_c^X/ρ` at `x`. -/
def TcCat (X X1 X2 x U0 U1 U2 : ℝ) (j : Fin 3) : ℝ :=
  TcXat S X X1 X2 x U0 U1 U2 (if j = 0 then 1 else 0) (if j = 1 then 1 else 0) (if j = 2 then 1 else 0)

/-- `∂_{U_i} C_j` at the jets `U`. -/
def tco (X X1 X2 x U0 U1 U2 : ℝ) (i j : Fin 3) : ℝ :=
  deriv (fun e => TcCat S X X1 X2 x (U0 + if i = 0 then e else 0) (U1 + if i = 1 then e else 0)
    (U2 + if i = 2 then e else 0) j) 0

/-- The `α`-linear coefficient `a_ij(x; α) = ∂_{U_i}C_j(u₀) − ∂_{U_i}C_j(0)` (`alin_E0_spec.py:1–4`). -/
def acoef (X X1 X2 α x : ℝ) (i j : Fin 3) : ℝ :=
  tco S X X1 X2 x (u0d D α x 0) (u0d D α x 1) (u0d D α x 2) i j - tco S X X1 X2 x 0 0 0 i j

/-- The second-order Taylor remainder in the `u`-direction at the base `u₀`, `W = h`
(`cubic_E0fine.py:2`: `R₃ = ∫₀¹(1 − t)T₂(u₀ + th)[h, h; h]dt`). -/
def R3 (X X1 X2 α x h0 h1 h2 : ℝ) : ℝ :=
  TcXat S X X1 X2 x (u0d D α x 0 + h0) (u0d D α x 1 + h1) (u0d D α x 2 + h2) h0 h1 h2
    - TcXat S X X1 X2 x (u0d D α x 0) (u0d D α x 1) (u0d D α x 2) h0 h1 h2
    - deriv (fun e => TcXat S X X1 X2 x (u0d D α x 0 + e * h0) (u0d D α x 1 + e * h1) (u0d D α x 2 + e * h2)
        h0 h1 h2) 0

/-- `χ²` and its derivatives (the strip weight `X`). -/
def chiSq (j : ℕ) (x : ℝ) : ℝ := iteratedDeriv j (fun y => S.chi y ^ 2) x

/-- `c_dr` at `x` with weight jets `(X, X′)`. -/
def cdrAt (X X1 α x : ℝ) : ℝ :=
  cdrF (dphi x) (S.k x) (S.m x) (S.p x) (S.q x) X X1 (u0d D α x 0) (u0d D α x 1)

/-- The commutator data at `x` (`c_j = χ^{(j)}`, `P_j = φ^{(j)}`). -/
def comAt (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  f (S.chi x) (iteratedDeriv 1 S.chi x) (iteratedDeriv 2 S.chi x) (iteratedDeriv 3 S.chi x) (iteratedDeriv 4 S.chi x)
    (dphi x) (iteratedDeriv 1 dphi x) (iteratedDeriv 2 dphi x) (iteratedDeriv 3 dphi x) (S.k x) (S.m x) (S.p x) (S.q x)

/-- Region ends of the `cubic_E0fine` table (`constants.py:17`; the last region is the core end `σ = 29`). -/
def cfLo : Fin 7 → ℝ := ![0, 1, 2, 4, 8, 12, 16.25]
/-- Right ends (`x_χ₀ = 29 − σ_tip` for the last). -/
def cfHi : Fin 7 → ℝ := ![1, 2, 4, 8, 12, 16.25, S.xChi0]

/-- `Σ_abc C_abc |h₀|^a|h₁|^b|h₂|^c`, region 0 (`0<x<=1`; generated). -/
def cfSum0 (C : E02C) (h0 h1 h2 : ℝ) : ℝ :=
  C.CF0_012 * |h1| * |h2| ^ 2
    + C.CF0_021 * |h1| ^ 2 * |h2|
    + C.CF0_022 * |h1| ^ 2 * |h2| ^ 2
    + C.CF0_030 * |h1| ^ 3
    + C.CF0_031 * |h1| ^ 3 * |h2|
    + C.CF0_032 * |h1| ^ 3 * |h2| ^ 2
    + C.CF0_102 * |h0| * |h2| ^ 2
    + C.CF0_111 * |h0| * |h1| * |h2|
    + C.CF0_112 * |h0| * |h1| * |h2| ^ 2
    + C.CF0_120 * |h0| * |h1| ^ 2
    + C.CF0_121 * |h0| * |h1| ^ 2 * |h2|
    + C.CF0_122 * |h0| * |h1| ^ 2 * |h2| ^ 2
    + C.CF0_201 * |h0| ^ 2 * |h2|
    + C.CF0_202 * |h0| ^ 2 * |h2| ^ 2
    + C.CF0_210 * |h0| ^ 2 * |h1|
    + C.CF0_211 * |h0| ^ 2 * |h1| * |h2|
    + C.CF0_212 * |h0| ^ 2 * |h1| * |h2| ^ 2
    + C.CF0_300 * |h0| ^ 3
    + C.CF0_301 * |h0| ^ 3 * |h2|
    + C.CF0_302 * |h0| ^ 3 * |h2| ^ 2

/-- `Σ_abc C_abc |h₀|^a|h₁|^b|h₂|^c`, region 1 (`1<x<=2`; generated). -/
def cfSum1 (C : E02C) (h0 h1 h2 : ℝ) : ℝ :=
  C.CF1_012 * |h1| * |h2| ^ 2
    + C.CF1_021 * |h1| ^ 2 * |h2|
    + C.CF1_022 * |h1| ^ 2 * |h2| ^ 2
    + C.CF1_030 * |h1| ^ 3
    + C.CF1_031 * |h1| ^ 3 * |h2|
    + C.CF1_032 * |h1| ^ 3 * |h2| ^ 2
    + C.CF1_102 * |h0| * |h2| ^ 2
    + C.CF1_111 * |h0| * |h1| * |h2|
    + C.CF1_112 * |h0| * |h1| * |h2| ^ 2
    + C.CF1_120 * |h0| * |h1| ^ 2
    + C.CF1_121 * |h0| * |h1| ^ 2 * |h2|
    + C.CF1_122 * |h0| * |h1| ^ 2 * |h2| ^ 2
    + C.CF1_201 * |h0| ^ 2 * |h2|
    + C.CF1_202 * |h0| ^ 2 * |h2| ^ 2
    + C.CF1_210 * |h0| ^ 2 * |h1|
    + C.CF1_211 * |h0| ^ 2 * |h1| * |h2|
    + C.CF1_212 * |h0| ^ 2 * |h1| * |h2| ^ 2
    + C.CF1_300 * |h0| ^ 3
    + C.CF1_301 * |h0| ^ 3 * |h2|
    + C.CF1_302 * |h0| ^ 3 * |h2| ^ 2

/-- `Σ_abc C_abc |h₀|^a|h₁|^b|h₂|^c`, region 2 (`2<x<=4`; generated). -/
def cfSum2 (C : E02C) (h0 h1 h2 : ℝ) : ℝ :=
  C.CF2_012 * |h1| * |h2| ^ 2
    + C.CF2_021 * |h1| ^ 2 * |h2|
    + C.CF2_022 * |h1| ^ 2 * |h2| ^ 2
    + C.CF2_030 * |h1| ^ 3
    + C.CF2_031 * |h1| ^ 3 * |h2|
    + C.CF2_032 * |h1| ^ 3 * |h2| ^ 2
    + C.CF2_102 * |h0| * |h2| ^ 2
    + C.CF2_111 * |h0| * |h1| * |h2|
    + C.CF2_112 * |h0| * |h1| * |h2| ^ 2
    + C.CF2_120 * |h0| * |h1| ^ 2
    + C.CF2_121 * |h0| * |h1| ^ 2 * |h2|
    + C.CF2_122 * |h0| * |h1| ^ 2 * |h2| ^ 2
    + C.CF2_201 * |h0| ^ 2 * |h2|
    + C.CF2_202 * |h0| ^ 2 * |h2| ^ 2
    + C.CF2_210 * |h0| ^ 2 * |h1|
    + C.CF2_211 * |h0| ^ 2 * |h1| * |h2|
    + C.CF2_212 * |h0| ^ 2 * |h1| * |h2| ^ 2
    + C.CF2_300 * |h0| ^ 3
    + C.CF2_301 * |h0| ^ 3 * |h2|
    + C.CF2_302 * |h0| ^ 3 * |h2| ^ 2

/-- `Σ_abc C_abc |h₀|^a|h₁|^b|h₂|^c`, region 3 (`4<x<=8`; generated). -/
def cfSum3 (C : E02C) (h0 h1 h2 : ℝ) : ℝ :=
  C.CF3_012 * |h1| * |h2| ^ 2
    + C.CF3_021 * |h1| ^ 2 * |h2|
    + C.CF3_022 * |h1| ^ 2 * |h2| ^ 2
    + C.CF3_030 * |h1| ^ 3
    + C.CF3_031 * |h1| ^ 3 * |h2|
    + C.CF3_032 * |h1| ^ 3 * |h2| ^ 2
    + C.CF3_102 * |h0| * |h2| ^ 2
    + C.CF3_111 * |h0| * |h1| * |h2|
    + C.CF3_112 * |h0| * |h1| * |h2| ^ 2
    + C.CF3_120 * |h0| * |h1| ^ 2
    + C.CF3_121 * |h0| * |h1| ^ 2 * |h2|
    + C.CF3_122 * |h0| * |h1| ^ 2 * |h2| ^ 2
    + C.CF3_201 * |h0| ^ 2 * |h2|
    + C.CF3_202 * |h0| ^ 2 * |h2| ^ 2
    + C.CF3_210 * |h0| ^ 2 * |h1|
    + C.CF3_211 * |h0| ^ 2 * |h1| * |h2|
    + C.CF3_212 * |h0| ^ 2 * |h1| * |h2| ^ 2
    + C.CF3_300 * |h0| ^ 3
    + C.CF3_301 * |h0| ^ 3 * |h2|
    + C.CF3_302 * |h0| ^ 3 * |h2| ^ 2

/-- `Σ_abc C_abc |h₀|^a|h₁|^b|h₂|^c`, region 4 (`8<x<=12`; generated). -/
def cfSum4 (C : E02C) (h0 h1 h2 : ℝ) : ℝ :=
  C.CF4_012 * |h1| * |h2| ^ 2
    + C.CF4_021 * |h1| ^ 2 * |h2|
    + C.CF4_022 * |h1| ^ 2 * |h2| ^ 2
    + C.CF4_030 * |h1| ^ 3
    + C.CF4_031 * |h1| ^ 3 * |h2|
    + C.CF4_032 * |h1| ^ 3 * |h2| ^ 2
    + C.CF4_102 * |h0| * |h2| ^ 2
    + C.CF4_111 * |h0| * |h1| * |h2|
    + C.CF4_112 * |h0| * |h1| * |h2| ^ 2
    + C.CF4_120 * |h0| * |h1| ^ 2
    + C.CF4_121 * |h0| * |h1| ^ 2 * |h2|
    + C.CF4_122 * |h0| * |h1| ^ 2 * |h2| ^ 2
    + C.CF4_201 * |h0| ^ 2 * |h2|
    + C.CF4_202 * |h0| ^ 2 * |h2| ^ 2
    + C.CF4_210 * |h0| ^ 2 * |h1|
    + C.CF4_211 * |h0| ^ 2 * |h1| * |h2|
    + C.CF4_212 * |h0| ^ 2 * |h1| * |h2| ^ 2
    + C.CF4_300 * |h0| ^ 3
    + C.CF4_301 * |h0| ^ 3 * |h2|
    + C.CF4_302 * |h0| ^ 3 * |h2| ^ 2

/-- `Σ_abc C_abc |h₀|^a|h₁|^b|h₂|^c`, region 5 (`12<x<=16.25`; generated). -/
def cfSum5 (C : E02C) (h0 h1 h2 : ℝ) : ℝ :=
  C.CF5_012 * |h1| * |h2| ^ 2
    + C.CF5_021 * |h1| ^ 2 * |h2|
    + C.CF5_022 * |h1| ^ 2 * |h2| ^ 2
    + C.CF5_030 * |h1| ^ 3
    + C.CF5_031 * |h1| ^ 3 * |h2|
    + C.CF5_032 * |h1| ^ 3 * |h2| ^ 2
    + C.CF5_102 * |h0| * |h2| ^ 2
    + C.CF5_111 * |h0| * |h1| * |h2|
    + C.CF5_112 * |h0| * |h1| * |h2| ^ 2
    + C.CF5_120 * |h0| * |h1| ^ 2
    + C.CF5_121 * |h0| * |h1| ^ 2 * |h2|
    + C.CF5_122 * |h0| * |h1| ^ 2 * |h2| ^ 2
    + C.CF5_201 * |h0| ^ 2 * |h2|
    + C.CF5_202 * |h0| ^ 2 * |h2| ^ 2
    + C.CF5_210 * |h0| ^ 2 * |h1|
    + C.CF5_211 * |h0| ^ 2 * |h1| * |h2|
    + C.CF5_212 * |h0| ^ 2 * |h1| * |h2| ^ 2
    + C.CF5_300 * |h0| ^ 3
    + C.CF5_301 * |h0| ^ 3 * |h2|
    + C.CF5_302 * |h0| ^ 3 * |h2| ^ 2

/-- `Σ_abc C_abc |h₀|^a|h₁|^b|h₂|^c`, region 6 (`16.25<x<=31.25`; generated). -/
def cfSum6 (C : E02C) (h0 h1 h2 : ℝ) : ℝ :=
  C.CF6_012 * |h1| * |h2| ^ 2
    + C.CF6_021 * |h1| ^ 2 * |h2|
    + C.CF6_022 * |h1| ^ 2 * |h2| ^ 2
    + C.CF6_030 * |h1| ^ 3
    + C.CF6_031 * |h1| ^ 3 * |h2|
    + C.CF6_032 * |h1| ^ 3 * |h2| ^ 2
    + C.CF6_102 * |h0| * |h2| ^ 2
    + C.CF6_111 * |h0| * |h1| * |h2|
    + C.CF6_112 * |h0| * |h1| * |h2| ^ 2
    + C.CF6_120 * |h0| * |h1| ^ 2
    + C.CF6_121 * |h0| * |h1| ^ 2 * |h2|
    + C.CF6_122 * |h0| * |h1| ^ 2 * |h2| ^ 2
    + C.CF6_201 * |h0| ^ 2 * |h2|
    + C.CF6_202 * |h0| ^ 2 * |h2| ^ 2
    + C.CF6_210 * |h0| ^ 2 * |h1|
    + C.CF6_211 * |h0| ^ 2 * |h1| * |h2|
    + C.CF6_212 * |h0| ^ 2 * |h1| * |h2| ^ 2
    + C.CF6_300 * |h0| ^ 3
    + C.CF6_301 * |h0| ^ 3 * |h2|
    + C.CF6_302 * |h0| ^ 3 * |h2| ^ 2

/-- The region sums (`cubic_E0fine…json sup`). -/
def cfSum (C : E02C) : Fin 7 → ℝ → ℝ → ℝ → ℝ := ![cfSum0 C, cfSum1 C, cfSum2 C, cfSum3 C, cfSum4 C, cfSum5 C, cfSum6 C]

/-! ### The fields -/

/-- **`Num.E0T`**: the meaning of the E0 table constants (`C : E02C`). -/
structure NumE0T (C : E02C) : Prop where
  /-- `CFr_abc` (`cubic_E0fine_0.001_0.01_0.01.json`): core Taylor remainder, per region. -/
  cf : ∀ r : Fin 7, ∀ x ∈ Icc (cfLo r) (cfHi S r), ∀ α h0 h1 h2 : ℝ, |α| ≤ 1e-3 → |h0| ≤ 0.01 → |h1| ≤ 0.01 →
    |R3 S D 1 0 0 α x h0 h1 h2| ≤ 1 / 2 * cfSum C r h0 h1 h2
  /-- `ALIN_*` (`alin_E0_spec_0.001.json`, max over regions; core `σ ≤ 29`). -/
  alin : ∀ x ∈ Icc (0 : ℝ) S.xChi0, ∀ α : ℝ, |α| ≤ 1e-3 →
    (∀ h0 h1 : ℝ, |acoef S D 1 0 0 α x 0 0 * h0 ^ 2 + (acoef S D 1 0 0 α x 0 1 + acoef S D 1 0 0 α x 1 0) * (h0 * h1)
        + acoef S D 1 0 0 α x 1 1 * h1 ^ 2| ≤ C.ALIN_sq * |α| * (h0 ^ 2 + h1 ^ 2)) ∧
    |acoef S D 1 0 0 α x 0 2 + acoef S D 1 0 0 α x 2 0| ≤ C.ALIN_AB * |α| ∧
    |acoef S D 1 0 0 α x 1 2 + acoef S D 1 0 0 α x 2 1| ≤ C.ALIN_W1B * |α| ∧
    |acoef S D 1 0 0 α x 2 2| ≤ C.ALIN_BB * |α|
  /-- `C_DR_CORE` (core drift `α`-form). -/
  cdr : ∀ x ∈ Icc (0 : ℝ) S.xChi0, ∀ α : ℝ, |α| ≤ 2.5e-4 → |cdrAt S D 1 0 α x| ≤ C.C_DR_CORE * |α|
  /-- `M_STRIP_*` (weight `X = χ²`; `m₀₀ = |b₀₀| + |c_dr|`). -/
  mstrip : ∀ x ∈ Icc S.xChi0 S.xChi1, ∀ α : ℝ, |α| ≤ 2.5e-4 →
    |acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 0 0| + |cdrAt S D (chiSq S 0 x) (chiSq S 1 x) α x|
        ≤ C.M_STRIP_00 * |α| ∧
    |acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 0 1 + acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 1 0|
        ≤ C.M_STRIP_01 * |α| ∧
    |acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 0 2 + acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 2 0|
        ≤ C.M_STRIP_02 * |α| ∧
    |acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 1 1| ≤ C.M_STRIP_11 * |α| ∧
    |acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 1 2 + acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 2 1|
        ≤ C.M_STRIP_12 * |α| ∧
    |acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 2 2| ≤ C.M_STRIP_22 * |α|
  /-- `C3S_*` (strip cubic, weight `χ²`, all three jets in the box `0.02`). -/
  c3s : ∀ x ∈ Icc S.xChi0 S.xChi1, ∀ α h0 h1 h2 : ℝ, |α| ≤ 2.5e-4 → |h0| ≤ 0.02 → |h1| ≤ 0.02 → |h2| ≤ 0.02 →
    |R3 S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x h0 h1 h2|
      ≤ C.C3S_012 * |h1| * h2 ^ 2 + C.C3S_021 * h1 ^ 2 * |h2| + C.C3S_030 * |h1| ^ 3 + C.C3S_102 * |h0| * h2 ^ 2
        + C.C3S_111 * |h0| * |h1| * |h2| + C.C3S_120 * |h0| * h1 ^ 2 + C.C3S_201 * h0 ^ 2 * |h2|
        + C.C3S_210 * h0 ^ 2 * |h1| + C.C3S_300 * |h0| ^ 3
  /-- `AG_MIN`, `CD1`, `CD0`, `CA1`, `CA0`, `CB0` (`e0_strip_drift.py:16–20`; `ag = 1 − |k|(|u₀| + 0.02)`). -/
  drift : ∀ x ∈ Icc (0 : ℝ) S.xChi1, ∀ α : ℝ, |α| ≤ 2.5e-4 →
    C.AG_MIN ≤ 1 - |S.k x| * (|u0d D α x 0| + 0.02) ∧
    |S.q x| * |S.k x| / (4 * (1 - |S.k x| * (|u0d D α x 0| + 0.02)) ^ 2) ≤ C.CD1 ∧
    |S.q x| * |u0d D α x 1| * S.k x ^ 2 / (4 * (1 - |S.k x| * (|u0d D α x 0| + 0.02)) ^ 3) ≤ C.CD0 ∧
    |S.q x| / (1 - |S.k x| * (|u0d D α x 0| + 0.02)) ≤ C.CA1 ∧
    |S.q x| * |u0d D α x 1| * |S.k x| / (1 - |S.k x| * (|u0d D α x 0| + 0.02)) ^ 2 ≤ C.CA0 ∧
    |u0d D α x 1| * |S.k x| / (1 - |S.k x| * (|u0d D α x 0| + 0.02)) ^ 2 ≤ C.CB0
  /-- strip integrals and sups (`IR`, `IRW`, `RW`, `SRW`; `sup|χ′| = 35/48`). -/
  strip : (∫ x in S.xChi0..S.xChi1, rho x) ≤ C.IR ∧ (∫ x in S.xChi0..S.xChi1, rho x ^ 2 / wW x) ≤ C.IRW ^ 2 ∧
    (∀ x ∈ Icc S.xChi0 S.xChi1, rho x / wW x ≤ C.RW ∧ Real.sqrt (rho x / wW x) ≤ C.SRW) ∧
    ∀ x, |deriv S.chi x| ≤ 35 / 48
  /-- strip commutator (`SB`, `IA`, `SA`, `DS0 … DS3` = `sB`, `IA`, `sA`, `d3 … d0` of `run_coup.py`). -/
  comm : (∀ x ∈ Icc S.xChi0 S.xChi1, max (comAt S comB x) 0 * (rho x / wW x) ≤ C.SB) ∧
    (∫ x in S.xChi0..S.xChi1, max (comAt S comA x) 0 * rho x) ≤ C.IA ∧
    2 * (∫ x in S.xChi0..S.xChi1, max (comAt S comA x) 0 * rho x * PhiH x) ≤ C.SA ∧
    ∀ x ∈ Icc S.xChi0 S.xChi1,
      |comAt S comCoef3 x| * Real.sqrt (rho x / wW x) ≤ C.DS0 ∧ |comAt S comCoef2 x| * Real.sqrt (rho x / wW x) ≤ C.DS1 ∧
      |comAt S comCoef1 x| * Real.sqrt (rho x / wW x) ≤ C.DS2 ∧ |comAt S comCoef0 x| * Real.sqrt (rho x / wW x) ≤ C.DS3

/-- `g_A = χ(ψ̂₃ − qψ̂₃′)`, `g_B = χψ̂₃′cos θ` (`e0_strip_drift.py:21–24`). -/
def gA (x : ℝ) : ℝ := S.chi x * (D.psi3 x - S.q x * deriv D.psi3 x)
/-- See `gA`. -/
def gB (x : ℝ) : ℝ := S.chi x * deriv D.psi3 x * cosTh S x

/-- **`Num.E0N`**: honest norm hypotheses (review §5 row 5). -/
structure NumE0N (C : E02C) : Prop where
  /-- `‖y₁g_A + y₂g_B‖_ρ ≤ GABN|y|` (operator norm, `gram7_g3.json`). -/
  gabn : ∀ y1 y2 : ℝ, nrm S (fun x => y1 * gA S D x + y2 * gB S D x) ≤ C.GABN * Real.sqrt (y1 ^ 2 + y2 ^ 2)
  /-- `‖χĥ₂‖_ρ ≤ NH2R` (`e2_consts.json`). -/
  nh2r : nrm S (fun x => S.chi x * D.h2 x) ≤ C.NH2R
  /-- `‖χ(A₁(u₀) + αg_A)‖_ρ ≤ RA2·α²` (`e0_strip_drift.py:21`). -/
  ra2 : ∀ α : ℝ, |α| ≤ 2.5e-4 →
    nrm S (fun x => S.chi x * A1 (S.k x) (S.q x) (u0 D α x) (deriv (u0 D α) x) + α * gA S D x) ≤ C.RA2 * α ^ 2
  /-- `‖χ(B₁(u₀) − αg_B)‖_ρ ≤ RB2·α²` (`e0_strip_drift.py:22`; `|cos θ| ≤ 1` there). -/
  rb2 : ∀ α : ℝ, |α| ≤ 2.5e-4 →
    nrm S (fun x => S.chi x * B1 (S.k x) (cosTh S x) (u0 D α x) (deriv (u0 D α) x) - α * gB S D x) ≤ C.RB2 * α ^ 2

end CWFlow.Hairclip.E02S
