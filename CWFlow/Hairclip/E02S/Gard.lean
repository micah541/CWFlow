import CWFlow.Hairclip.E02S.Spectral

/-!
# WP-20-S2: level-2 Gårding and the `D_q` bound as theorems from pointwise data (review F-4)

`garding_cert.py:1–26` (weight `ρ`, `x ∈ [0, 34.25]`): `(Lw)″ = M̃w″ + e₁w′ + e₀w`,
`M̃ = −∂⁴ − k²∂² − (9km + q/4)∂ + c̃₀`, `Re⟨M̃v, v⟩_ρ ≤ −½‖v″‖² − ∫ρμ₂v²`, `μ₂ = forms(a₂, c̃₁, c̃₀)`; with
`a₂ = −k²`, `a₁ = −(5km + q/4)`, `a₀ = ¼ − 3m² − kp` (the operator `L` on `w`, not the `L₁` of the `E_I` block):
`c̃₁ = 2a₂′ + a₁ = −9km − q/4`, `c̃₁′ = −9m² − (5/2)kp − ¼`, `c̃₀ = a₂″ + 2a₁′ + a₀ = −15m² − (9/2)kp − ¼`,
`e₁ = a₁″ + 2a₀′ = (7/2)k²q − 9mp`, `e₀ = a₀″ = k³p + k² + (9/2)kmq − (5/8)p²` (exact; sympy, `WP20S2/LOG.md`).
`μ₂` uses `K6.mu1Form` (the same `forms` of `garding_cert.py:19–23`) with the `ρ`-weight derivatives `P_j = φ^{(j)}`.

* `NumGard`: the three pointwise sups (`garding_cert.json`, max over its four regions covering `[0, x_χ₁]`;
  WP20P, review R_WP20S2 F-1: `garding_cert.py:61` loops `σ < 32`, so the field is stated on `[0, x_χ₁]`, not `[0, 34.25]`).
* `garding2_statement`: the level-2 Gårding inequality, **owed theorem** (proof route: `EI2.t1_level2` with `W = ρ` on
  the symmetric interval `[−x_χ₁, x_χ₁]` for even `v`, or a half-line version with parity boundary terms; plus the
  density step for `v ∈ H⁴`, fix15 D-4).
* `drho_statement`: `‖D_ρv‖_ρ ≤ ‖v⁗‖ + t₂₂‖v‴‖ + t₁₂‖v″‖`, no profile data (pointwise `2|φ′| ≤ 2.2`,
  `|φ′² − φ″| ≤ 1.2` on `[0, 34.25]`, then Minkowski) — target of this round.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.E02S

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.K6

variable (S : Shrinker)

/-- `c̃₁ = −9km − q/4` (weight `ρ`, operator `L`). -/
def c1tR (x : ℝ) : ℝ := -(9 * S.k x * S.m x) - S.q x / 4
/-- `c̃₁′ = −9m² − (5/2)kp − ¼`. -/
def c1tR' (x : ℝ) : ℝ := -(9 * S.m x ^ 2) - 5 / 2 * S.k x * S.p x - 1 / 4
/-- `c̃₀ = −15m² − (9/2)kp − ¼`. -/
def c0tR (x : ℝ) : ℝ := -(15 * S.m x ^ 2) - 9 / 2 * S.k x * S.p x - 1 / 4
/-- `e₁ = (7/2)k²q − 9mp`. -/
def e1R (x : ℝ) : ℝ := 7 / 2 * S.k x ^ 2 * S.q x - 9 * S.m x * S.p x
/-- `e₀ = k³p + k² + (9/2)kmq − (5/8)p²`. -/
def e0R (x : ℝ) : ℝ := S.k x ^ 3 * S.p x + S.k x ^ 2 + 9 / 2 * S.k x * S.m x * S.q x - 5 / 8 * S.p x ^ 2
/-- `μ₂` for the weight `ρ` (`garding_cert.py:23`). -/
def mu2R (x : ℝ) : ℝ :=
  mu1Form (dphi x) (deriv dphi x) (iteratedDeriv 2 dphi x) (iteratedDeriv 3 dphi x) (a2H S x) (a2H' S x)
    (a2H'' S x) (c1tR S x) (c1tR' S x) (c0tR S x)

/-- **`Num.Gard`**: the pointwise sups behind level-2 Gårding (`garding_cert.json`, max over regions of `−μ₂`, `|e₁|`, `|e₀|`;
literals `R143` (`e2v4b`), `R163 = 16.3`, `R107 = 10.7`). -/
structure NumGard (C : E02C) : Prop where
  gard : ∀ x ∈ Icc (0 : ℝ) S.xChi1, -mu2R S x ≤ C.R143 ∧ |e1R S x| ≤ C.R163 ∧ |e0R S x| ≤ C.R107

/-- **Level-2 Gårding** (owed theorem; `E2_AUDIT.md` §1 T1). -/
def garding2_statement : Prop :=
  ∀ (S : Shrinker) (C : E02C), NumGard S C → -2.25 ≤ S.sigmaTip → S.sigmaTip ≤ -2.249 →
    ∀ v, SpecClass S v →
      ipRho S (LAt S v) (Drho v) ≤
        -(1 / 2 * normRhoSq S (iteratedDeriv 4 v)) + C.R143 * normRhoSq S (iteratedDeriv 2 v)
          + C.R163 * (nrm S (iteratedDeriv 1 v) * nrm S (iteratedDeriv 2 v))
          + C.R107 * (nrm S v * nrm S (iteratedDeriv 2 v))

/-- **The `D_q` bound** (`E0_LEMMA_v4c_v44.tex:115`; `e2_consts.json` `b_Drho`): no profile data; `t₂₂ ≥ 2.2`,
`t₁₂ ≥ 1.2` cover `sup 2|φ′| = 2.16445`, `sup|φ′² − φ″| = 1.16066` on `[0, 34.25]`. -/
def drho_statement : Prop :=
  ∀ (S : Shrinker) (t22 t12 : ℝ), 2.2 ≤ t22 → 1.2 ≤ t12 → -2.25 ≤ S.sigmaTip → S.sigmaTip ≤ -2.249 →
    ∀ v, SpecClass S v →
      nrm S (Drho v) ≤ nrm S (iteratedDeriv 4 v) + t22 * nrm S (iteratedDeriv 3 v) + t12 * nrm S (iteratedDeriv 2 v)

end CWFlow.Hairclip.E02S
