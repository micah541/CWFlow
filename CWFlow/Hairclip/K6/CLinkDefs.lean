import CWFlow.Hairclip.K6.HairDefs
import CWFlow.Hairclip.GraphOpDefs

/-!
# K6: the quasilinear coefficient `c = 1 − J⁻⁴` of `T₃` and its certified sups (definitions and fields)

`ei_lemma_v4c_v44.tex:44` ("Coefficient sups … `c̄ := c^G`, `C₁ := c_a^G + c_b^G s_{g1}` (`≥ sup|c′|`)"), `:131`
(`|c′| ≤ c_a + c_b|g′| ≤ C₁`), hypotheses (B-a)–(B-d) `:49–52`; tables `step3nl_v4c/v4cert/c2_t3d.py`
(`out/c2_t3d.json`, zones IR = [10.25,16.25] with box `|w|, |w′| ≤ 10⁻³`, ZA = [16.25,34.25] and ZB = [34.25,60] with
`|w′| ≤ 0.02`, `|w| ≤ 0.02` for `x < 26` and `≤ 0.5` beyond; `α`-level `2.5·10⁻⁴`), read by the verifier as
`TG('c')`, `TG('c_a')`, `TG('c_b')` (`rhs_iv.py:144`).

With `Q = (1 − kU₀)² + U₁²`, `c = 1 − Q⁻²`, `c_x = 2Q⁻³ Q_x`:
`c′ = c_k·m + c_{U₀}·U₁ + c_{U₁}·(a₂ + g′)` with `U₀ = u₀ + w`, `U₁ = u₀′ + w′`, `a₂ = u₀″`, `g′ = w″`
(`c2_t3d.py:32`, rules `U0' = U1`, `U1' = a2 + g1`, `k' = m`); `c^a := c_k m + c_{U₀}U₁ + c_{U₁}a₂` and
`c^b := c_{U₁}` (`c2_t3d.py:9`, "`X^a := D X|_{g′=0}`, `X^b := ∂X/∂U1`").
-/

open Set

noncomputable section

namespace CWFlow.Hairclip.K6

open CWFlow.Hairclip.Step3

/-- `Q = (1 − kU₀)² + U₁²` (`= J²`). -/
def Qc (k U0 U1 : ℝ) : ℝ := (1 - k * U0) ^ 2 + U1 ^ 2

/-- `c = 1 − Q⁻²` (equal to `GraphOp.cq`, `cq_eq`). -/
def cQ (k U0 U1 : ℝ) : ℝ := 1 - (Qc k U0 U1 ^ 2)⁻¹

/-- `∂c/∂k = 2Q⁻³·(−2U₀(1 − kU₀))`. -/
def cK (k U0 U1 : ℝ) : ℝ := 2 * (Qc k U0 U1 ^ 3)⁻¹ * (-(2 * U0 * (1 - k * U0)))
/-- `∂c/∂U₀ = 2Q⁻³·(−2k(1 − kU₀))`. -/
def cU0 (k U0 U1 : ℝ) : ℝ := 2 * (Qc k U0 U1 ^ 3)⁻¹ * (-(2 * k * (1 - k * U0)))
/-- `∂c/∂U₁ = 2Q⁻³·2U₁` (this is `c^b`). -/
def cU1 (k U0 U1 : ℝ) : ℝ := 2 * (Qc k U0 U1 ^ 3)⁻¹ * (2 * U1)

/-- `c^a = c_k m + c_{U₀}U₁ + c_{U₁}a₂` at `(k, m, U₀, U₁, a₂)`. -/
def cA (k m U0 U1 a2 : ℝ) : ℝ := cK k U0 U1 * m + cU0 k U0 U1 * U1 + cU1 k U0 U1 * a2

theorem cq_eq (k U0 U1 : ℝ) : GraphOp.cq k U0 U1 = cQ k U0 U1 := by
  unfold GraphOp.cq GraphOp.Jinv GraphOp.Jg GraphOp.alG cQ Qc
  have h : (0 : ℝ) ≤ (1 - k * U0) ^ 2 + U1 ^ 2 := by positivity
  rw [inv_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt h]

/-- The jet box of a zone: `|w| ≤ η₀`, `|w′| ≤ η₁`. -/
def InBox (η0 η1 ω0 ω1 : ℝ) : Prop := |ω0| ≤ η0 ∧ |ω1| ≤ η1

/-- The `w`-box of `c2_t3d.py` at `x` (IR: `10⁻³, 10⁻³`; ZA/ZB: `|w′| ≤ 0.02`, `|w| ≤ 0.02` below `26`,
`≤ 0.5` from `26`). -/
def BoxC (x ω0 ω1 : ℝ) : Prop :=
  (x ∈ Icc xIR0 xIR1 → InBox 1e-3 1e-3 ω0 ω1) ∧ (x ∈ Icc xIR1 26 → InBox 0.02 0.02 ω0 ω1) ∧
    (x ∈ Icc 26 xOR1 → InBox 0.5 0.02 ω0 ω1)

end CWFlow.Hairclip.K6
