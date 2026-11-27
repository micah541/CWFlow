import CWFlow.Hairclip.EIS.Hyp
import CWFlow.Hairclip.EIS.NumW

/-!
# WP-21-S: the derived sups as functions of the verifier's free variables (tier 2), and the WP-21d targets

The `E_I` lemma (`EIStatement.lean`) is stated with the base sups `P : EISup` as parameters whose meaning is
`SupHyp`. The verifier computes them from the norms by weighted Sobolev inequalities (`rhs_iv.py:241–252`, `sset`,
`sI1`, `sI2`, `sI0`; `:130–141` in `_ei_v4`); this file writes those formulas (`supsV`) and the interpolation bounds
for `W₁, W₃, V₁, V₃` (`rhs_iv.py:241–242`), and states, as `Prop`s, what WP-21d must prove:

* `interp_statement`: `W₁ ≤ (A(B + c₁A))^{1/2}`, `W₃ ≤ (B(D₄ + c₁B))^{1/2}` (`ρ`, `SOB_NOTES.md` (I1)),
  `V₁ ≤ (V₀(V₂ + c_{1W}V₀))^{1/2}`, `V₃ ≤ (V₂(V₄ + c_{1W}V₂))^{1/2}` (`W`, (I1_W));
* `derivedSups_statement`: `SupHyp w (supsV C N)` for the true norms `N` (`SOB_NOTES.md` (I2), (I2_W); Hardy
  `|w(x)| ≤ |w(16.25)| + Φ(x)^{1/2}V₀` on Z1, `ei:133`).

Monotonicity (every state quantity enters `I₀, I₂, L₀, L₂, AB, BT` with a nonnegative coefficient, `ei:148`,
`rhs_iv.py:3–6`) then gives the verifier's form; that step belongs to WP-22.

Region constants: `K_ρ` regions `[0,1], [1,2], [2,4], [4,8], [8,12]` (`KREG*`), `[0,12]` (`K12`, the code's `mid`),
`[12, 16.25]` and the point `16.25` (`KR16 = e^{φ(16.25)}`, exact; the code's `sr`); `[16.25, 31.25]` covered by
`sI0 = s_{w16} + Φ(34.25)^{1/2}V₀` (`constants.py:101–102`, `KREG["16.25<x<=31.25"] = None`). `Φ(34.25)` enters through
`min(PHI34, PHI34_c4)` (`constants.py:99`).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EIS

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6

variable (C : EIC) (N : EINorms)

/-- `ρ`-Sobolev sups on a region with constant `K` (`rhs_iv.py:244`, `sset`): `(|w̃|, |w̃′|, |w̃″|)` bounds
`(A·K(Φ₁A + 2W₁))^{1/2}`, `(W₁·K(Φ₁W₁ + 2B))^{1/2}`, `(B·K(Φ₁B + 2W₃))^{1/2}`. -/
def sset0 (K : ℝ) : ℝ := Real.sqrt (N.A * (K * (C.PHX * N.A + 2 * N.W1)))
/-- See `sset0`. -/
def sset1 (K : ℝ) : ℝ := Real.sqrt (N.W1 * (K * (C.PHX * N.W1 + 2 * N.B)))
/-- See `sset0`. -/
def sset2 (K : ℝ) : ℝ := Real.sqrt (N.B * (K * (C.PHX * N.B + 2 * N.W3)))

/-- `sup_{[16.25,34.25]}|v| ≤ (V₀K_W(Ψ_{1W}V₀ + 2V₁))^{1/2}` (`rhs_iv.py:248`, `sI1`). -/
def sI1V : ℝ := Real.sqrt (N.V0 * (C.KW * (C.PSI1W * N.V0 + 2 * N.V1)))
/-- `sup_{[16.25,34.25]}|v′|` (`sI2`). -/
def sI2V : ℝ := Real.sqrt (N.V1 * (C.KW * (C.PSI1W * N.V1 + 2 * N.V2)))
/-- `sup_{[16.25,34.25]}|v″|` (`supv2`, `rhs_iv.py:139`). -/
def supv2V : ℝ := Real.sqrt (N.V2 * (C.KW * (C.PSI1W * N.V2 + 2 * N.V3)))
/-- `sup_{[16.25,34.25]}|w| ≤ s_{w16} + Φ(34.25)^{1/2}V₀` (`sI0`, `S0s`; `rhs_iv.py:138, 252`). -/
def S0sV : ℝ := sset0 C N KR16 + Real.sqrt (min C.PHI34 C.PHI34_c4) * N.V0

/-- **The verifier's base sups** (tier 2) as functions of the norms. -/
def supsV : EISup where
  S0r := max (sset0 C N C.K12) (sset0 C N KR16)
  S1r := max (sset1 C N C.K12) (sset1 C N KR16)
  S2r := max (sset2 C N C.K12) (sset2 C N KR16)
  sI1r := sI1V C N
  sI2r := sI2V C N
  sw16 := sset0 C N KR16
  S0s := S0sV C N
  supv2 := supv2V C N
  Sall34 := max (max (max (max (max (max (sset0 C N C.KREG01) (sset0 C N C.KREG12)) (sset0 C N C.KREG24))
    (sset0 C N C.KREG48)) (sset0 C N C.KREG812)) (sset0 C N KR16)) (S0sV C N)

/-- **WP-21d target, interpolation** (`rhs_iv.py:241–242`; `SOB_NOTES.md` (I1), (I1_W)). For `w` of the regularity
class with the even boundary conditions and the tip enclosure, and the Sobolev fields of `Num.EI`. -/
def interp_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (C : EIC) (w : ℝ → ℝ),
    NumEIW S C → EIReg D B w → -2.25 ≤ S.sigmaTip → S.sigmaTip ≤ -2.249 →
      (normsOf S w).W1 ≤ Real.sqrt ((normsOf S w).A * ((normsOf S w).B + C.c1 * (normsOf S w).A)) ∧
      (normsOf S w).W3 ≤ Real.sqrt ((normsOf S w).B * ((normsOf S w).D4 + C.c1 * (normsOf S w).B)) ∧
      (normsOf S w).V1 ≤ Real.sqrt ((normsOf S w).V0 * ((normsOf S w).V2 + C.C1W * (normsOf S w).V0)) ∧
      (normsOf S w).V3 ≤ Real.sqrt ((normsOf S w).V2 * ((normsOf S w).V4 + C.C1W * (normsOf S w).V2))

/-- **WP-21d target, derived sups** (`ei:42`; `EI_SPEC.md` §1.2): the verifier's formulas bound the true sups. -/
def derivedSups_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (C : EIC) (w : ℝ → ℝ),
    NumEIW S C → EIReg D B w → -2.25 ≤ S.sigmaTip → S.sigmaTip ≤ -2.249 →
      SupHyp w (supsV C (normsOf S w))

end CWFlow.Hairclip.EIS
