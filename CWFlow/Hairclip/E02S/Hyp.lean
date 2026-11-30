import CWFlow.Hairclip.E02S.Spectral

/-!
# WP-20-S: hypotheses of the E0 and E2 blocks beyond `EIS/Hyp.lean`

* `E02Tip`: the tip evenness the spectral class needs (`w` even near `x = 0`; `EIReg` records only
  `w′(0) = w‴(0) = 0`; `C⁴` near `0` is `EIReg.w4`; S2, review N-1).
* `JetBox16` (S2, review B-1/T-3; replaces `E2Box8`): `max(|w|, |w′|) ≤ 10⁻³` on `[0, 16.25]`. Used by the E2 tables
  (`[8, 16.25]`) and by the cubic table `cubic_E0fine` (`|w|, |w′| ≤ 0.01` on `[0, 16.25]`). The verifier certifies it
  through `closure.sramp_sup` (`closure.py:34–49`: the `K_ρ` pointwise bound with `K₁₂ = K_ρ(12)` and `K_ρ(16.25)`,
  `ρ` decreasing, so the bound holds on `[0, 16.25]`), asserted as `Bb_IR_jet` (`closure.py:87`, whose label
  `[10.25, 16.25]` understates it).
* `NumE02T`: the E2 nonlinear coefficient tables `ND1 … ND8`, `NF1 … NF7` (`e2v4b_constants.json`, from
  `v4bcert/out/nl_regions_a2.5e-4.json`) as pointwise sups of the coefficients of
  `N = c w⁗ + d₀₁₀w‴ + d₁₀₀w″ + d₂₀₀w″² + d₁₁₀w″w‴ + d₃₀₀w″³ + d₀₀₀`, `|d₀₀₀| ≤ A₀|w| + A₁|w′|`, on the jet boxes of
  `E2_AUDIT.md` §3 (tip: `[0, 8]` box `10⁻⁴`, `[8, 12]` box `10⁻³`; far: `[12, 16.25]` box `10⁻³`, `[16.25, 34.25]`
  box `0.02`), with the coefficient functions of `EIS/Defs.lean` (`atB`, `cC`, `d010C`, …, `A0C`, `A1C`).
* `E02Arith`: the closed arithmetic of the coded E0 constants (kind a; the budgets of `E0_LEMMA_v4c_v44.tex`
  (iii), (iv)).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.E02S

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS

/-- Tip evenness of the state (even class, `ei:36`; U-1). -/
def E02Tip (w : ℝ → ℝ) : Prop := ∀ x ∈ Ioo (-1 : ℝ) 1, w (-x) = w x

/-- **The jet box on `[0, 16.25]`** (S2, review B-1, T-3): `max(|w|, |w′|) ≤ 10⁻³`. -/
def JetBox16 (w : ℝ → ℝ) : Prop := ∀ x ∈ Icc (0 : ℝ) 16.25, |w x| ≤ 1e-3 ∧ |deriv w x| ≤ 1e-3

/-- Jet-box radius of the E2 coefficient tables at `x` (`E2_AUDIT.md` §3). -/
def etaE2 (x : ℝ) : ℝ := if x ≤ 8 then 1e-4 else if x ≤ 16.25 then 1e-3 else 0.02

/-- **The E2 nonlinear coefficient tables** (`e2v4b_constants.json` `ND*`, `NF*`; certified by
`v4bcert/e2_nlin_regions.py`, `nl_regions_a2.5e-4.json`): tip = `[0, 12]`, far = `[12, x_χ₁]` (WP20P, review R_WP20S2 F-1: `e2_nlin_regions.py:93` loops `σ < 32`;
was `[12, 34.25]`), at
`|α| ≤ 2.5·10⁻⁴`, `|ω₀|, |ω₁| ≤ etaE2 x`. -/
structure NumE02T (S : Shrinker) (D : SlowData) (C : E02C) : Prop where
  tip : ∀ x ∈ Icc (0 : ℝ) 12, ∀ α ω0 ω1 : ℝ, |α| ≤ 2.5e-4 → |ω0| ≤ etaE2 x → |ω1| ≤ etaE2 x →
    |atB S D cC α x ω0 ω1| ≤ C.ND1 ∧ |atB S D d010C α x ω0 ω1| ≤ C.ND2 ∧ |atB S D d100C α x ω0 ω1| ≤ C.ND3 ∧
    |atB S D A0C α x ω0 ω1| ≤ C.ND4 ∧ |atB S D A1C α x ω0 ω1| ≤ C.ND5 ∧ |atB S D d200C α x ω0 ω1| ≤ C.ND6 ∧
    |atB S D d110C α x ω0 ω1| ≤ C.ND7 ∧ |atB S D d300C α x ω0 ω1| ≤ C.ND8
  far : ∀ x ∈ Icc (12 : ℝ) S.xChi1, ∀ α ω0 ω1 : ℝ, |α| ≤ 2.5e-4 → |ω0| ≤ etaE2 x → |ω1| ≤ etaE2 x →
    |atB S D cC α x ω0 ω1| ≤ C.NF1 ∧ |atB S D d010C α x ω0 ω1| ≤ C.NF2 ∧ |atB S D d100C α x ω0 ω1| ≤ C.NF3 ∧
    |atB S D d200C α x ω0 ω1| ≤ C.NF4 ∧ |atB S D d110C α x ω0 ω1| ≤ C.NF5 ∧ |atB S D d300C α x ω0 ω1| ≤ C.NF6 ∧
    |atB S D A0C α x ω0 ω1| ≤ C.NF7 ∧ |atB S D A1C α x ω0 ω1| ≤ C.NF7

/-- **Signs of the cubic-table constants** (WP20P, review R_WP20S2 F-2(b)): `0 ≤ CFr_abc` (140) and `0 ≤ C3S_abc` (9).
`E0_nl` replaces a factor by its sup inside `Σ C_abc|h₀|^a|h₁|^b|h₂|^c`; the fields `NumE0T.cf`, `.c3s` (of the form
`|R₃| ≤ ½ΣC…`) do not give the sign of single coefficients. Each constant is a certified sup of an absolute value
(`cubic_E0fine`, `strip_cubic_v4c`), so the signs hold for `e02C` (`norm_num`, `e02Arith_hair`). Generated. -/
def E02Signs (C : E02C) : Prop :=
    0 ≤ C.C3S_012 ∧
    0 ≤ C.C3S_021 ∧
    0 ≤ C.C3S_030 ∧
    0 ≤ C.C3S_102 ∧
    0 ≤ C.C3S_111 ∧
    0 ≤ C.C3S_120 ∧
    0 ≤ C.C3S_201 ∧
    0 ≤ C.C3S_210 ∧
    0 ≤ C.C3S_300 ∧
    0 ≤ C.CF0_012 ∧
    0 ≤ C.CF0_021 ∧
    0 ≤ C.CF0_022 ∧
    0 ≤ C.CF0_030 ∧
    0 ≤ C.CF0_031 ∧
    0 ≤ C.CF0_032 ∧
    0 ≤ C.CF0_102 ∧
    0 ≤ C.CF0_111 ∧
    0 ≤ C.CF0_112 ∧
    0 ≤ C.CF0_120 ∧
    0 ≤ C.CF0_121 ∧
    0 ≤ C.CF0_122 ∧
    0 ≤ C.CF0_201 ∧
    0 ≤ C.CF0_202 ∧
    0 ≤ C.CF0_210 ∧
    0 ≤ C.CF0_211 ∧
    0 ≤ C.CF0_212 ∧
    0 ≤ C.CF0_300 ∧
    0 ≤ C.CF0_301 ∧
    0 ≤ C.CF0_302 ∧
    0 ≤ C.CF1_012 ∧
    0 ≤ C.CF1_021 ∧
    0 ≤ C.CF1_022 ∧
    0 ≤ C.CF1_030 ∧
    0 ≤ C.CF1_031 ∧
    0 ≤ C.CF1_032 ∧
    0 ≤ C.CF1_102 ∧
    0 ≤ C.CF1_111 ∧
    0 ≤ C.CF1_112 ∧
    0 ≤ C.CF1_120 ∧
    0 ≤ C.CF1_121 ∧
    0 ≤ C.CF1_122 ∧
    0 ≤ C.CF1_201 ∧
    0 ≤ C.CF1_202 ∧
    0 ≤ C.CF1_210 ∧
    0 ≤ C.CF1_211 ∧
    0 ≤ C.CF1_212 ∧
    0 ≤ C.CF1_300 ∧
    0 ≤ C.CF1_301 ∧
    0 ≤ C.CF1_302 ∧
    0 ≤ C.CF2_012 ∧
    0 ≤ C.CF2_021 ∧
    0 ≤ C.CF2_022 ∧
    0 ≤ C.CF2_030 ∧
    0 ≤ C.CF2_031 ∧
    0 ≤ C.CF2_032 ∧
    0 ≤ C.CF2_102 ∧
    0 ≤ C.CF2_111 ∧
    0 ≤ C.CF2_112 ∧
    0 ≤ C.CF2_120 ∧
    0 ≤ C.CF2_121 ∧
    0 ≤ C.CF2_122 ∧
    0 ≤ C.CF2_201 ∧
    0 ≤ C.CF2_202 ∧
    0 ≤ C.CF2_210 ∧
    0 ≤ C.CF2_211 ∧
    0 ≤ C.CF2_212 ∧
    0 ≤ C.CF2_300 ∧
    0 ≤ C.CF2_301 ∧
    0 ≤ C.CF2_302 ∧
    0 ≤ C.CF3_012 ∧
    0 ≤ C.CF3_021 ∧
    0 ≤ C.CF3_022 ∧
    0 ≤ C.CF3_030 ∧
    0 ≤ C.CF3_031 ∧
    0 ≤ C.CF3_032 ∧
    0 ≤ C.CF3_102 ∧
    0 ≤ C.CF3_111 ∧
    0 ≤ C.CF3_112 ∧
    0 ≤ C.CF3_120 ∧
    0 ≤ C.CF3_121 ∧
    0 ≤ C.CF3_122 ∧
    0 ≤ C.CF3_201 ∧
    0 ≤ C.CF3_202 ∧
    0 ≤ C.CF3_210 ∧
    0 ≤ C.CF3_211 ∧
    0 ≤ C.CF3_212 ∧
    0 ≤ C.CF3_300 ∧
    0 ≤ C.CF3_301 ∧
    0 ≤ C.CF3_302 ∧
    0 ≤ C.CF4_012 ∧
    0 ≤ C.CF4_021 ∧
    0 ≤ C.CF4_022 ∧
    0 ≤ C.CF4_030 ∧
    0 ≤ C.CF4_031 ∧
    0 ≤ C.CF4_032 ∧
    0 ≤ C.CF4_102 ∧
    0 ≤ C.CF4_111 ∧
    0 ≤ C.CF4_112 ∧
    0 ≤ C.CF4_120 ∧
    0 ≤ C.CF4_121 ∧
    0 ≤ C.CF4_122 ∧
    0 ≤ C.CF4_201 ∧
    0 ≤ C.CF4_202 ∧
    0 ≤ C.CF4_210 ∧
    0 ≤ C.CF4_211 ∧
    0 ≤ C.CF4_212 ∧
    0 ≤ C.CF4_300 ∧
    0 ≤ C.CF4_301 ∧
    0 ≤ C.CF4_302 ∧
    0 ≤ C.CF5_012 ∧
    0 ≤ C.CF5_021 ∧
    0 ≤ C.CF5_022 ∧
    0 ≤ C.CF5_030 ∧
    0 ≤ C.CF5_031 ∧
    0 ≤ C.CF5_032 ∧
    0 ≤ C.CF5_102 ∧
    0 ≤ C.CF5_111 ∧
    0 ≤ C.CF5_112 ∧
    0 ≤ C.CF5_120 ∧
    0 ≤ C.CF5_121 ∧
    0 ≤ C.CF5_122 ∧
    0 ≤ C.CF5_201 ∧
    0 ≤ C.CF5_202 ∧
    0 ≤ C.CF5_210 ∧
    0 ≤ C.CF5_211 ∧
    0 ≤ C.CF5_212 ∧
    0 ≤ C.CF5_300 ∧
    0 ≤ C.CF5_301 ∧
    0 ≤ C.CF5_302 ∧
    0 ≤ C.CF6_012 ∧
    0 ≤ C.CF6_021 ∧
    0 ≤ C.CF6_022 ∧
    0 ≤ C.CF6_030 ∧
    0 ≤ C.CF6_031 ∧
    0 ≤ C.CF6_032 ∧
    0 ≤ C.CF6_102 ∧
    0 ≤ C.CF6_111 ∧
    0 ≤ C.CF6_112 ∧
    0 ≤ C.CF6_120 ∧
    0 ≤ C.CF6_121 ∧
    0 ≤ C.CF6_122 ∧
    0 ≤ C.CF6_201 ∧
    0 ≤ C.CF6_202 ∧
    0 ≤ C.CF6_210 ∧
    0 ≤ C.CF6_211 ∧
    0 ≤ C.CF6_212 ∧
    0 ≤ C.CF6_300 ∧
    0 ≤ C.CF6_301 ∧
    0 ≤ C.CF6_302

/-- **Closed arithmetic of the coded E0 constants** (kind a; S2, review F-2: over the ingredient fields).

* `Π₃`: `n₁₂₃(β₁₂ + d_lead) + ½H₃₃(ε₁n₃ + X) + (N(α_E) − M_α)α_E ≤ Π₃` (`E0_LEMMA_v4c_v44.tex:59, 75–76`;
  `d_lead = CE.BETA0_dlead`), with `C_dr ≤ M_α ≤ N(α_E)` (the split of S2 carries `C_dr|α|A²` in `E0_nl`, so `E0_mod`
  needs `M_α − C_dr`);
* forcing `5.34395 ≤ f`; `n₃,₁₂₃ ≤ 7.52`; `Π₃ < ω`;
* `0 < AG_MIN`, `1/AG_MIN ≤ CB1`, `XW_COEF² ≥ (35/48)²·IR` (the `e0_strip_drift.py` composites from their fields).

**Not closed arithmetic yet (pending `Num.Mod`, S2c):** `NEEDE` (= `N(α_E)`) and `FNEED` are composites of the
modulation-system data (`Q_full`, `m_new`, the E0-4 pieces, the forcing parts); the step
`(N(α) − M_α)|α| ≤ (N(α_E) − M_α)α_E` needs `N(α) = c₀ + c₁|α|`, `c₁ ≥ 0` (E0 lemma (iv), l.75), a property of those
data. Both are obligations of unit M (review §6 item 5).

WP20P (review R_WP20S2 F-2(b)): conjunct `E02Signs C` (the 149 table signs); WP20P: `2.2 ≤ t22`, `1.2 ≤ t12` (the
hypotheses of `drho_statement`, so the `D_q` factor of the E2 statements has its meaning for a generic `C`).
WP20R (coordinator-approved, 29 Nov): conjunct `0 ≤ C.IRW`. `NumE0T.strip` states only `∫_strip ρ²/W ≤ IRW²`; the strip
bounds `∫ρ|f| ≤ IRW‖f‖_W` of `h8E0`/`R0nlAdd` need the sign (the certificate value is a square root, `2.127e-8`). -/
def E02Arith (CE : EIC) (C : E02C) : Prop :=
  C.N3P * (C.OFFD + CE.BETA0_dlead) + 1 / 2 * C.H33 * (C.EPS1 * C.N3E2 + C.XU3) + (C.NEEDE - C.MODA) * 2.5e-4
      ≤ C.PI3 ∧
    C.C_DR_CORE ≤ C.MODA ∧ C.MODA ≤ C.NEEDE ∧ C.FNEED ≤ C.f572 ∧ C.N3P ≤ C.b752 ∧ C.PI3 < C.thOmega ∧
    0 < C.AG_MIN ∧ 1 / C.AG_MIN ≤ C.CB1 ∧ (35 / 48) ^ 2 * C.IR ≤ C.XW_COEF ^ 2 ∧ 0 ≤ C.XW_COEF ∧ E02Signs C ∧ 2.2 ≤ C.t22 ∧ 1.2 ≤ C.t12 ∧
    0 ≤ C.IRW

end CWFlow.Hairclip.E02S
