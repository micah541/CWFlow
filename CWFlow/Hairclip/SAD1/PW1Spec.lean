import CWFlow.Hairclip.SAD1.PW0Final
import CWFlow.Hairclip.SAD1.Asm1Stmt

/-!
# D1_L1: the interface statements of the `PW1` proof (level 1 of (D1))

Records `writeup/lean_wp/D1_L1/`. New file; nothing existing is edited. Definitions and `Prop`s only (no proofs of
the specs here): the units of the `PW1` proof prove these statements in their own files, and the assembly
(`PW1Final.lean`) consumes them. Constants that the units define are **parameters** of the specs here.

* `baseQ1`, `cutQ1`: the base/cutoff quadratic forms of `Σ_i CZ_{1,i}` (`D1_L1/tools/gen_q1.py`, sympy from
  `DivAlg.lean`): with `X_b m = (−1)^m Ξ` the sum is `εΞ·baseQ1` (`Θ = εΞ = Th`), the rest is `εω·cutQ1(rem₁, rem₂, R₃)`
  (`K0 = εω`, `R₃` of `PW0Ramp`).
* `bQ1 = Th·baseQ1`, `cQ1 = K0·cutQ1`, `Qs1 = bQ1 + cQ1` along the jets `aJ`, `zJ`.
* `WC1, WS1, WO1`: the level-1 `L⁴` class weights `𝔞′ + 3𝔟` (`weights_exact.classify_x`: monomials `(0,2,2)` and
  `(0,1,1)·3` of pair `(2,2)`, jet `(2,)`), from the `NumFab` literals of the core, segment, outer boxes.
* `SumSpec`, `BaseSpec`, `L4Spec`, `CutRampSpec`, `CutOutSpec`: the unit statements (see each docstring).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW1

open Cut (epsF om rem1 rem2 tin tout XiJ)
open CWFlow.Hairclip.Step3.SA.D1.Div
open PW0 (Th K0 FaC FbC FaS FbS FaO FbO)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700
local notation "l28" => Real.log 28
local notation "l350" => Real.log 350

/-- The base quadratic form at level 1 (coefficient of `εΞ`; `aij` = `A_i^{(j)}`). -/
def baseQ1 (a00 a01 a02 a10 a11 a12 a20 a21 a22 z0 z1 z2 z3 : ℝ) : ℝ :=
  -2 * a20 * z3 ^ 2 + (-12 * a00 + 10 * a01 - 2 * a02) * (z0 * z1) + (12 * a00 - 10 * a01 + 2 * a02) * (z0 * z2)
    + (10 * a00 - 4 * a01 - 12 * a10 + 10 * a11 - 2 * a12) * z1 ^ 2
    + (-12 * a00 + 4 * a01 + 12 * a10 - 12 * a11 + 2 * a12 - 12 * a20) * (z1 * z2)
    + (2 * a00 - 3 * a10 + 3 * a11 + 17 * a20 - 4 * a21 + a22) * z2 ^ 2

/-- The cutoff quadratic form at level 1 (coefficient of `εω`). -/
def cutQ1 (r1 r2 r3 a00 a01 a02 a10 a11 a12 a20 a21 z0 z1 z2 : ℝ) : ℝ :=
  r1 * (12 * a00 - 10 * a01 + 2 * a02) * (z0 * z1)
    + r1 * (-10 * a00 + 4 * a01 + 12 * a10 - 10 * a11 + 2 * a12) * z1 ^ 2
    + (2 * a00 * r1 - 2 * a10 * r1 - 2 * a10 * r2 + 2 * a11 * r1 + 4 * a20 * r1 - 6 * a20 * r2 + 2 * a20 * r3) * (z1 * z2)
    + (-3 * a10 * r1 - 5 * a20 * r1 + 4 * a20 * r2 - a21 * r1) * z2 ^ 2

/-- `Θ·baseQ1` along the jets. -/
def bQ1 (B : BSData) (τ' τ s : ℝ) : ℝ :=
  Th s * baseQ1 (aJ B τ 0 0 s) (aJ B τ 0 1 s) (aJ B τ 0 2 s) (aJ B τ 1 0 s) (aJ B τ 1 1 s) (aJ B τ 1 2 s)
    (aJ B τ 2 0 s) (aJ B τ 2 1 s) (aJ B τ 2 2 s) (zJ B τ' τ 0 s) (zJ B τ' τ 1 s) (zJ B τ' τ 2 s) (zJ B τ' τ 3 s)

/-- `εω·cutQ1` along the jets. -/
def cQ1 (B : BSData) (τ' τ s : ℝ) : ℝ :=
  K0 s * cutQ1 (rem1 s) (rem2 s) (PW0.R3 s) (aJ B τ 0 0 s) (aJ B τ 0 1 s) (aJ B τ 0 2 s) (aJ B τ 1 0 s)
    (aJ B τ 1 1 s) (aJ B τ 1 2 s) (aJ B τ 2 0 s) (aJ B τ 2 1 s) (zJ B τ' τ 0 s) (zJ B τ' τ 1 s) (zJ B τ' τ 2 s)

/-- The level-1 divergence-form integrand. -/
def Qs1 (B : BSData) (τ' τ s : ℝ) : ℝ := bQ1 B τ' τ s + cQ1 B τ' τ s

/-- `L⁴` class weights `W = 𝔞′ + 3𝔟` (core, segment, outer box). -/
def WC1 : ℝ := FaC 1 + 3 * FbC 0
def WS1 : ℝ := FaS 1 + 3 * FbS 0
def WO1 : ℝ := FaO 1 + 3 * FbO 0

/-- The piecewise `L⁴` weight on `[ln 14, ln 700]`: core box on `s < ln 60`, segment box on `[ln 60, ln 350)`, outer box
on `[ln 350, ∞)`. -/
def W1f (s : ℝ) : ℝ := if s < Real.log 60 then WC1 else if s < l350 then WS1 else WO1

/-- **Unit B, sum**: the three integrals of `PW1` equal `∫ Qs1`, and `Qs1` is interval integrable on `[lo, hi]`. -/
def SumSpec : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHypT S D B τ' N2 → B.τ₁ < τ' →
    ∀ τ ∈ Icc B.τ₁ τ',
      ((∫ s in lo..hi, CZ_1_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s) (fun k => zJ B τ' τ k s))
        + (∫ s in lo..hi, CZ_1_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s) (fun k => zJ B τ' τ k s))
        + (∫ s in lo..hi, CZ_1_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s)))
        = ∫ s in lo..hi, Qs1 B τ' τ s ∧
      IntervalIntegrable (Qs1 B τ' τ) volume lo hi ∧
      ContinuousOn (bQ1 B τ' τ) (Icc lo hi)

/-- **Unit B, base classification** on the region `exp s ∈ [ylo, yhi]` with the chain's level-1 coefficients
`YC0, YC1, YC2` (`Reg.level` at `j = 1`: `YC_base` + pair items), the Young usage `U` (absolute, units `Θ z₃²`) and the
`L⁴` weight `W`. -/
def BaseSpec (ylo yhi YC0 YC1 YC2 U W : ℝ) : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHypT S D B τ' N2 → NumD1.NumD1 →
    B.τ₁ < τ' → ∀ τ ∈ Icc B.τ₁ τ', ∀ s ∈ Ioo lo hi, Real.exp s ∈ Icc ylo yhi →
      bQ1 B τ' τ s ≤ Th s * (YC0 * zJ B τ' τ 0 s ^ 2 + YC1 * zJ B τ' τ 1 s ^ 2 + YC2 * zJ B τ' τ 2 s ^ 2
          - (2 * aJ B τ 2 0 s - U) * zJ B τ' τ 3 s ^ 2)
        + Th s * W * |zJ B τ' τ 2 s| ^ 3

/-- **Unit C, the localised `L⁴` identity with its allocation** (`SA:` Lemma A:lem:L(iii), Step 2 `L⁴`, Step 4 foot,
Step 5 outer foot; pieces `P₁ = [14, 350]` (core constants), `P₂ = [250, 700]` (outer constants), partition
`χ = cos²/sin²(π/2·S(t))`, `t = ln(y/250)/ln(7/5)`, on `[250, 350]`): the cubic class `∫ Θ W |z₂|³` is bounded by
`Θ`-weighted `z₂²`, `z₃²` densities (`LY`, `LU`), the ramp foot datum `footw₁ ∫_ramp εω z₂²` and the outer foot datum
`of·N̄₂²`. -/
def L4Spec (LY LU : ℝ → ℝ) (of : ℝ) : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHypT S D B τ' N2 → NumD1.NumD1 →
    B.τ₁ < τ' → ∀ τ ∈ Icc B.τ₁ τ',
      (∫ s in lo..hi, Th s * W1f s * |zJ B τ' τ 2 s| ^ 3)
        ≤ (∫ s in lo..hi, Th s * (LY s * zJ B τ' τ 2 s ^ 2 + LU s * zJ B τ' τ 3 s ^ 2))
          + Asm1.footw1 * (∫ s in lo..l28, NumD1.epsOmY (Real.exp s) * zJ B τ' τ 2 s ^ 2) + of * N2 2

/-- **Unit D, ramp cutoff terms** (`SA:` Step 3 at `j = 1`: jet-free pairs into `q₀`, `q₁` (one IBP of pair (1,2),
`m ≤ 2`), the `m = 3` monomial and the jet class (1,2) by data, class (1,3) by Young with `δ₁₃ a_min(0.05)`, top pair by
route J). -/
def CutRampSpec : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHypT S D B τ' N2 → NumD1.NumD1 →
    B.τ₁ < τ' → ∀ τ ∈ Icc B.τ₁ τ',
      (∫ s in lo..l28, cQ1 B τ' τ s)
        ≤ (∫ s in lo..l28, K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_q_0_0 (tin s) * zJ B τ' τ 0 s ^ 2)
          + (∫ s in lo..l28, K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_q_1_1 (tin s) * zJ B τ' τ 1 s ^ 2)
          + (∫ s in lo..l28, Asm1.Ftop1 (Real.exp s) * zJ B τ' τ 2 s ^ 2)
          + (∫ s in lo..l28, Asm1.F12 (Real.exp s) * |zJ B τ' τ 1 s * zJ B τ' τ 2 s|)
          + Asm1.Ky13 * (∫ s in lo..l28, Asm1.Fy13 (Real.exp s) * zJ B τ' τ 1 s ^ 2)
          + Asm1.delta13 * Asm0.aminR * (∫ s in lo..l28, Th s * zJ B τ' τ 3 s ^ 2)

/-- **Unit D, outer cutoff terms** (`SA:` Step 5 at `j = 1`, no integration by parts, Lemma P case (iii)): classes
(0,1), (1,1), (1,2), (2,2) by T2 with the `NumOuter1` sups, class (1,3) by T3 against the reserve `δ a_o Θ z₃²`,
`δ = 0.24975` (`outer_L2.json` `res.1` class (1,3) `delta`). -/
def CutOutSpec : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHypT S D B τ' N2 → NumD1.NumD1 →
    B.τ₁ < τ' → ∀ τ ∈ Icc B.τ₁ τ',
      (∫ s in l350..hi, cQ1 B τ' τ s)
        ≤ 7.0470436154686e-11 * (∫ s in l350..hi, |zJ B τ' τ 0 s * zJ B τ' τ 1 s|)
          + 6.7151082527503e-10 * (∫ s in l350..hi, zJ B τ' τ 1 s ^ 2)
          + 3.8528625322374e-9 * (∫ s in l350..hi, |zJ B τ' τ 1 s * zJ B τ' τ 2 s|)
          + 2.9212808881278e-10 * (∫ s in l350..hi, zJ B τ' τ 2 s ^ 2)
          + 1.1022700354831e-10 / (4 * (249750000 / 10 ^ 9) * PW0.aO) * (∫ s in l350..hi, zJ B τ' τ 1 s ^ 2)
          + 249750000 / 10 ^ 9 * PW0.aO * (∫ s in l350..hi, Th s * zJ B τ' τ 3 s ^ 2)

end CWFlow.Hairclip.Step3.SA.D1.PW1
