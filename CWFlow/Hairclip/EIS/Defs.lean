import CWFlow.Hairclip.K6.CLinkDefs
import CWFlow.Hairclip.BSMembers

/-!
# WP-21-S, definitions: the pointwise objects of the `E_I` lemma and of its certified constants

`writeup/lean_plan/PLAN_CORE_v2.md`, WP-21-S. Design record: `writeup/lean_wp/WP21S/WP21S_DESIGN.md`.
Statement layer only: definitions, no theorems.

Sources (`v44/` = `writeup/lemmaU/bulk/fix27_texts_v44/`, `ei` = `v44/ei_lemma_v4c_v44.tex`, `V/` = `s1spec/step3nl_v4c/`):

* `ei:36–44` (setting, derived sups, coefficient sups), `ei:62–82` (the `v`-equation, `K₀^OR`, `K₂^OR`);
* `V/v4cert/c2_t3d.py:9–14, 61–66, 108–126` (the zone-table expressions: `X^a := D X|_{g′=0}`, `X^b := ∂X/∂U₁`,
  `B₀`, `B₁`, `kU`, `DQ0`, `DQ1`, `EA0`, `EA1`); `V/agent_int/planB/pb_nlin.py:20–21` (`A₀`, `A₁`);
* `V/v4cert/c1_cut_sups.py` (weight, cutoff, transport), `V/v4cert/c3_modx.py`, `V/v4cert/c4_hardy.py`;
* `V/agent_int/v2/int_garding.py:1–30` (`μ₂`, `e₁`, `e₀`); `s1spec/step3nl_v4/agent_coup/coup_common.py:82–84`
  (`coef_poly`, the coefficients of `[L₁, ζ]g`).

Conventions. The profile `S : Shrinker` with `k, m, p, q` (WP-8), `cos θ = cosTh`, `sin θ = sinTh` (WP-16).
The slow part `u₀ = αψ̂₃ + α²ĥ₂` with jets `u0d D α x j` (K6). A "coefficient" is a function of the nine jet variables
`(k, m, p, q, U₀, U₁, a₂, a₃, a₄)`; its total `x`-derivative along the profile ODE `k′ = m, m′ = p/4, p′ = −kq,
q′ = 1 + kp` with `U₀′ = U₁`, `U₁′ = a₂ (+ g′)`, `aⱼ′ = aⱼ₊₁` is `Dtot` (the `RULES` of `c2_t3d.py:43` with `g′ = 0`).
Partial derivatives are written as `deriv` of the explicit function in one slot.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EIS

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp

/-! ### Cutoff, weight -/

/-- `ζ^{(j)}`. (`ζ ∈ C³`; `ζ⁗` jumps at `10.25, 16.25, 57, 60`, where `iteratedDeriv 4 zeta` is a junk value; the
fields that use `j = 4` are pointwise bounds, true at those points for any value `0`.) -/
def zj (j : ℕ) (x : ℝ) : ℝ := iteratedDeriv j zeta x

/-- `(W/ρ)^{1/2}`. -/
def sqWR (x : ℝ) : ℝ := Real.sqrt (wW x / rho x)

/-- `Φ(x) = ∫_{16.25}^x W⁻¹` (`c4_hardy.py:3`). -/
def PhiH (x : ℝ) : ℝ := ∫ t in xIR1..x, (wW t)⁻¹

/-- `φ″`. -/
def dphi2 (x : ℝ) : ℝ := deriv dphi x

/-- `K_ρ(16.25) = 1/ρ(16.25) = e^{φ(16.25)}`, exact (`constants.py:96`, `KR16_arb`; the verifier uses the arb
value, not the JSON literal). -/
def KR16 : ℝ := Real.exp (phi 16.25)

/-! ### Coefficients as functions of the jet variables -/

/-- A coefficient of the nonlinearity as a function of `(k, m, p, q, U₀, U₁, a₂, a₃, a₄)`. -/
abbrev Coef9 := ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ

/-- **Total `x`-derivative at `g′ = 0`** (`c2_t3d.py:43–44`, `RULES` with `g1 = 0`): `X^a = Σ_v ∂_v X · r_v`,
`r = (m, p/4, −kq, 1 + kp, U₁, a₂, a₃, a₄, a₅)` for `v = (k, m, p, q, U₀, U₁, a₂, a₃, a₄)`. -/
def Dtot (F : Coef9) (k m p q U0 U1 a2 a3 a4 a5 : ℝ) : ℝ :=
  deriv (fun t => F t m p q U0 U1 a2 a3 a4) k * m
    + deriv (fun t => F k t p q U0 U1 a2 a3 a4) m * (p / 4)
    + deriv (fun t => F k m t q U0 U1 a2 a3 a4) p * (-(k * q))
    + deriv (fun t => F k m p t U0 U1 a2 a3 a4) q * (1 + k * p)
    + deriv (fun t => F k m p q t U1 a2 a3 a4) U0 * U1
    + deriv (fun t => F k m p q U0 t a2 a3 a4) U1 * a2
    + deriv (fun t => F k m p q U0 U1 t a3 a4) a2 * a3
    + deriv (fun t => F k m p q U0 U1 a2 t a4) a3 * a4
    + deriv (fun t => F k m p q U0 U1 a2 a3 t) a4 * a5

/-- `X^b := ∂X/∂U₁` (`c2_t3d.py:9`). -/
def dU1 (F : Coef9) (k m p q U0 U1 a2 a3 a4 : ℝ) : ℝ := deriv (fun t => F k m p q U0 t a2 a3 a4) U1

/-- `c = 1 − J⁻⁴` (the `w⁗` coefficient of `N`, `pb_nlin` monomial `(0,0,1)`; K6 `cQ`). -/
def cC : Coef9 := fun k _ _ _ U0 U1 _ _ _ => cQ k U0 U1
/-- `d₀₁₀` (WP-16). -/
def d010C : Coef9 := fun k m p q U0 U1 a2 _ _ => d010 k m p q U0 U1 a2
/-- `d₁₀₀` (WP-16). -/
def d100C : Coef9 := fun k m p q U0 U1 a2 a3 _ => d100 k m p q U0 U1 a2 a3
/-- `d₂₀₀` (WP-16). -/
def d200C : Coef9 := fun k m p q U0 U1 a2 _ _ => d200 k m p q U0 U1 a2
/-- `d₁₁₀ = 10J⁻⁶U₁` (WP-16). -/
def d110C : Coef9 := fun k m p q U0 U1 _ _ _ => d110 k m p q U0 U1
/-- `d₃₀₀ = 3J⁻⁶(1 − 6J⁻²U₁²)` (WP-16). -/
def d300C : Coef9 := fun k m p q U0 U1 _ _ _ => d300 k m p q U0 U1

/-- The graph operator at `w″ = w‴ = w⁗ = 0`: `Flow = F(U₀, U₁, a₂, a₃, a₄)` (`pb_nlin.py:20`). -/
def FlowC : Coef9 := fun k m p q U0 U1 a2 a3 a4 => Fgr k m p q U0 U1 a2 a3 a4

/-- `A₀`-expression: `∂_{U₀}Flow − c₀` (`pb_nlin.py:20`); `|d₀₀₀| ≤ A₀|w| + A₁|w′|` by the mean value theorem. -/
def A0C : Coef9 := fun k m p q U0 U1 a2 a3 a4 =>
  deriv (fun t => Fgr k m p q t U1 a2 a3 a4) U0 - c0 k m p
/-- `A₁`-expression: `∂_{U₁}Flow + (5km + q/4)` (`pb_nlin.py:21`). -/
def A1C : Coef9 := fun k m p q U0 U1 a2 a3 a4 =>
  deriv (fun t => Fgr k m p q U0 t a2 a3 a4) U1 + l1 k m q

/-- `c₀′ = −(5/2)mp + k²q` (`c2_t3d.py:56`). -/
def c0p (k m p q : ℝ) : ℝ := -(5 / 2) * m * p + k ^ 2 * q
/-- `(5km + q/4)′ = 5(m² + kp/4) + (1 + kp)/4` (`c2_t3d.py:57`). -/
def l1p (k m p : ℝ) : ℝ := 5 * (m ^ 2 + k * p / 4) + (1 + k * p) / 4

/-- `B₀`-expression `∂_{U₀}H − c₀′`, `H = Dtot Flow` (`c2_t3d.py:52–60`). -/
def B0C (k m p q U0 U1 a2 a3 a4 a5 : ℝ) : ℝ :=
  deriv (fun t => Dtot FlowC k m p q t U1 a2 a3 a4 a5) U0 - c0p k m p q
/-- `B₁`-expression `∂_{U₁}H − c₀ + (5km + q/4)′` (`c2_t3d.py:52–60`). -/
def B1C (k m p q U0 U1 a2 a3 a4 a5 : ℝ) : ℝ :=
  deriv (fun t => Dtot FlowC k m p q U0 t a2 a3 a4 a5) U1 - c0 k m p + l1p k m p

/-! #### `T₁₂` objects (`c2_t3d.py:62–66`) -/

/-- `δQ = qkU₀/(1 − kU₀)`. -/
def dQf (k q U0 : ℝ) : ℝ := q * k * U0 / (1 - k * U0)
/-- `δC = cos θ · kU₀/(1 − kU₀)`. -/
def dCf (k ct U0 : ℝ) : ℝ := ct * k * U0 / (1 - k * U0)
/-- `(δQ)′` (rules `k′ = m`, `q′ = 1 + kp`, `U₀′ = U₁`). -/
def DdQ (k m p q U0 U1 : ℝ) : ℝ :=
  deriv (fun t => dQf t q U0) k * m + deriv (fun t => dQf k t U0) q * (1 + k * p)
    + deriv (fun t => dQf k q t) U0 * U1
/-- `(δC)′` (rules `k′ = m`, `(cos θ)′ = −k sin θ`, `U₀′ = U₁`). -/
def DdC (k m ct st U0 U1 : ℝ) : ℝ :=
  deriv (fun t => dCf t ct U0) k * m + deriv (fun t => dCf k t U0) ct * (-(k * st))
    + deriv (fun t => dCf k ct t) U0 * U1
/-- `E_A = u₀′qk/((1 − kU₀)(1 − ku₀))` (`a1 = u₀′`, `us = u₀`). -/
def EAf (a1 q k U0 us : ℝ) : ℝ := a1 * q * k / ((1 - k * U0) * (1 - k * us))
/-- `E_B = u₀′k cos θ/((1 − kU₀)(1 − ku₀))`. -/
def EBf (a1 ct k U0 us : ℝ) : ℝ := a1 * k * ct / ((1 - k * U0) * (1 - k * us))
/-- `E_A′` (rules `a₁′ = a₂`, `q′ = 1 + kp`, `k′ = m`, `U₀′ = U₁`, `u₀′ = a₁`). -/
def DEA (a1 a2 k m p q U0 U1 us : ℝ) : ℝ :=
  deriv (fun t => EAf t q k U0 us) a1 * a2 + deriv (fun t => EAf a1 t k U0 us) q * (1 + k * p)
    + deriv (fun t => EAf a1 q t U0 us) k * m + deriv (fun t => EAf a1 q k t us) U0 * U1
    + deriv (fun t => EAf a1 q k U0 t) us * a1
/-- `E_B′` (rules `a₁′ = a₂`, `(cos θ)′ = −k sin θ`, `k′ = m`, `U₀′ = U₁`, `u₀′ = a₁`). -/
def DEB (a1 a2 k m ct st U0 U1 us : ℝ) : ℝ :=
  deriv (fun t => EBf t ct k U0 us) a1 * a2 + deriv (fun t => EBf a1 t k U0 us) ct * (-(k * st))
    + deriv (fun t => EBf a1 ct t U0 us) k * m + deriv (fun t => EBf a1 ct k t us) U0 * U1
    + deriv (fun t => EBf a1 ct k U0 t) us * a1

/-! ### Evaluation on a zone box -/

/-- `u₀^{(j)}(x)`, `u₀ = αψ̂₃ + α²ĥ₂` (as K6 `NumK6.u0j`). -/
def u0d (D : SlowData) (α x : ℝ) (j : ℕ) : ℝ := iteratedDeriv j (u0 D α) x

section box

variable (S : Shrinker) (D : SlowData)

/-- A `Coef9` at the box point `(x; α, ω₀, ω₁)`: `U₀ = u₀ + ω₀`, `U₁ = u₀′ + ω₁`, `aⱼ = u₀^{(j)}`
(`c2_t3d.py:92–95`, `box_new`). -/
def atB (F : Coef9) (α x ω0 ω1 : ℝ) : ℝ :=
  F (S.k x) (S.m x) (S.p x) (S.q x) (u0d D α x 0 + ω0) (u0d D α x 1 + ω1) (u0d D α x 2) (u0d D α x 3)
    (u0d D α x 4)

/-- `X^a` at the box point (`a₅ = u₀^{(5)}`). -/
def atBa (F : Coef9) (α x ω0 ω1 : ℝ) : ℝ :=
  Dtot F (S.k x) (S.m x) (S.p x) (S.q x) (u0d D α x 0 + ω0) (u0d D α x 1 + ω1) (u0d D α x 2) (u0d D α x 3)
    (u0d D α x 4) (u0d D α x 5)

/-- `X^b` at the box point. -/
def atBb (F : Coef9) (α x ω0 ω1 : ℝ) : ℝ :=
  dU1 F (S.k x) (S.m x) (S.p x) (S.q x) (u0d D α x 0 + ω0) (u0d D α x 1 + ω1) (u0d D α x 2) (u0d D α x 3)
    (u0d D α x 4)

/-- `B₀` at the box point. -/
def atB0 (α x ω0 ω1 : ℝ) : ℝ :=
  B0C (S.k x) (S.m x) (S.p x) (S.q x) (u0d D α x 0 + ω0) (u0d D α x 1 + ω1) (u0d D α x 2) (u0d D α x 3)
    (u0d D α x 4) (u0d D α x 5)

/-- `B₁` at the box point. -/
def atB1 (α x ω0 ω1 : ℝ) : ℝ :=
  B1C (S.k x) (S.m x) (S.p x) (S.q x) (u0d D α x 0 + ω0) (u0d D α x 1 + ω1) (u0d D α x 2) (u0d D α x 3)
    (u0d D α x 4) (u0d D α x 5)

/-- `|kU₀|` at the box point. -/
def atKU (α x ω0 : ℝ) : ℝ := |S.k x * (u0d D α x 0 + ω0)|

/-- `|(δQ, δC)|` at the box point (`DQ0`). -/
def atDQ0 (α x ω0 : ℝ) : ℝ :=
  Real.sqrt (dQf (S.k x) (S.q x) (u0d D α x 0 + ω0) ^ 2 + dCf (S.k x) (GraphOp.cosTh S x) (u0d D α x 0 + ω0) ^ 2)

/-- `|((δQ)′, (δC)′)|` at the box point (`DQ1`). -/
def atDQ1 (α x ω0 ω1 : ℝ) : ℝ :=
  Real.sqrt (DdQ (S.k x) (S.m x) (S.p x) (S.q x) (u0d D α x 0 + ω0) (u0d D α x 1 + ω1) ^ 2
    + DdC (S.k x) (S.m x) (GraphOp.cosTh S x) (GraphOp.sinTh S x) (u0d D α x 0 + ω0) (u0d D α x 1 + ω1) ^ 2)

/-- `|(E_A, E_B)|` at the box point (`EA0`). -/
def atEA0 (α x ω0 : ℝ) : ℝ :=
  Real.sqrt (EAf (u0d D α x 1) (S.q x) (S.k x) (u0d D α x 0 + ω0) (u0d D α x 0) ^ 2
    + EBf (u0d D α x 1) (GraphOp.cosTh S x) (S.k x) (u0d D α x 0 + ω0) (u0d D α x 0) ^ 2)

/-- `|(E_A′, E_B′)|` at the box point (`EA1`). -/
def atEA1 (α x ω0 ω1 : ℝ) : ℝ :=
  Real.sqrt (DEA (u0d D α x 1) (u0d D α x 2) (S.k x) (S.m x) (S.p x) (S.q x) (u0d D α x 0 + ω0)
      (u0d D α x 1 + ω1) (u0d D α x 0) ^ 2
    + DEB (u0d D α x 1) (u0d D α x 2) (S.k x) (S.m x) (GraphOp.cosTh S x) (GraphOp.sinTh S x)
      (u0d D α x 0 + ω0) (u0d D α x 1 + ω1) (u0d D α x 0) ^ 2)

end box

/-- The IR box of the stage-C2 tables: `|α| ≤ 2.5·10⁻⁴`, `|ω₀|, |ω₁| ≤ 10⁻³` (`c2_t3d.py:144`). -/
def BoxIR (α ω0 ω1 : ℝ) : Prop := |α| ≤ 2.5e-4 ∧ |ω0| ≤ 1e-3 ∧ |ω1| ≤ 1e-3

/-- The far box (ZA, ZB) at `x`: `|α| ≤ 2.5·10⁻⁴`, `|ω₁| ≤ 0.02`, `|ω₀| ≤ 0.02` for `x < 26`, `≤ ½` from `26`
(`c2_t3d.py:145–148`, `e0` read at the box's left end, boxes split at `26`). -/
def BoxF (x α ω0 ω1 : ℝ) : Prop := |α| ≤ 2.5e-4 ∧ |ω0| ≤ (if x < 26 then 0.02 else 0.5) ∧ |ω1| ≤ 0.02

/-! ### Garding level 2 (`int_garding.py:24–27`) -/

/-- `c̃₁ = 2D(a₂) + a₁ = −11km − q/4`. -/
def c1t (S : Shrinker) (x : ℝ) : ℝ := -(11 * S.k x * S.m x) - S.q x / 4
/-- `D(c̃₁) = −11m² − 3kp − 1/4`. -/
def c1t' (S : Shrinker) (x : ℝ) : ℝ := -(11 * S.m x ^ 2) - 3 * S.k x * S.p x - 1 / 4
/-- `c̃₀ = D²(a₂) + 2D(a₁) + a₀ = −24m² − 7kp − 1/2`. -/
def c0t (S : Shrinker) (x : ℝ) : ℝ := -(24 * S.m x ^ 2) - 7 * S.k x * S.p x - 1 / 2
/-- `μ₂ = forms(a₂, c̃₁, c̃₀)`. -/
def mu2Hair (S : Shrinker) (x : ℝ) : ℝ :=
  mu1Form (dpsi x) (psiP2 x) (psiP3 x) (psiP4 x) (a2H S x) (a2H' S x) (a2H'' S x) (c1t S x) (c1t' S x) (c0t S x)
/-- `e₁ = D²(a₁) + 2D(a₀) = −(37/2)mp + 7k²q`. -/
def e1Hair (S : Shrinker) (x : ℝ) : ℝ := -(37 / 2) * S.m x * S.p x + 7 * S.k x ^ 2 * S.q x
/-- `e₀ = D²(a₀) = −(13/8)p² + (23/2)kmq + (5/2)k² + (5/2)k³p`. -/
def e0Hair2 (S : Shrinker) (x : ℝ) : ℝ :=
  -(13 / 8) * S.p x ^ 2 + 23 / 2 * S.k x * S.m x * S.q x + 5 / 2 * S.k x ^ 2 + 5 / 2 * S.k x ^ 3 * S.p x

/-! ### The commutator coefficients on IR (`coup_common.py:84`, `coef_0..coef_3`) -/

/-- `coef₃ = 4ζ′`, `coef₂ = 6ζ″`, `coef₁ = 4ζ‴ + 2k²ζ′`, `coef₀ = ζ⁗ + k²ζ″ + (7km + q/4)ζ′`
(so `[L₁, ζ]g = −Σ coefⱼ g^{(j)}`, `K6.commL1`). -/
def commCoef (S : Shrinker) (j : ℕ) (x : ℝ) : ℝ :=
  match j with
  | 3 => 4 * zj 1 x
  | 2 => 6 * zj 2 x
  | 1 => 4 * zj 3 x + 2 * S.k x ^ 2 * zj 1 x
  | _ => zj 4 x + S.k x ^ 2 * zj 2 x + ccH S x * zj 1 x

/-! ### The state at one time -/

section state

variable (S : Shrinker) (D : SlowData)

/-- `u = u₀ + w`. -/
def uOf (α : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ := u0 D α x + w x

/-- The right side `Lw + Φ_F + N(w) + M` of the `w`-equation at one time (`ei:63`; WP-16; as `K5.wRHS`).
`b` is the graph-equation parameter. -/
def wRHS1 (α a b β : ℝ) (w : ℝ → ℝ) (y : ℝ) : ℝ :=
  LAt S w y + PhiF S D α y + NAt S D α w y + MAt S D α a b β (uOf D α w) y

/-- `v_τ = ζ g_τ = ζ ∂ₓ(Lw + Φ_F + N(w) + M)` (`ei:63, 77`). -/
def vtau (α a b β : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ := zeta x * deriv (wRHS1 S D α a b β w) x

/-- `D₂v = v⁗ − 2ψ′v‴ + (ψ′² − ψ″)v″` (`ei:73`). -/
def D2v (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDeriv 4 (vOf w) x - 2 * dpsi x * iteratedDeriv 3 (vOf w) x
    + (dpsi x ^ 2 - psiP2 x) * iteratedDeriv 2 (vOf w) x

/-- `⟨v, v_τ⟩_W` on `[10.25, 60]` (`ei:75`; the right side of `K5.pairRHS` at one time). -/
def pair0 (α a b β : ℝ) (w : ℝ → ℝ) : ℝ :=
  ∫ x in xIR0..xOR1, wW x * vOf w x * vtau S D α a b β w x

/-- `⟨D₂v, v_τ⟩_W` on `[10.25, 60]` (`ei:75`). -/
def pair2 (α a b β : ℝ) (w : ℝ → ℝ) : ℝ :=
  ∫ x in xIR0..xOR1, wW x * D2v w x * vtau S D α a b β w x

/-- `g⁽ʲ⁾ = w^{(j+1)}`. -/
def gj (w : ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ := iteratedDeriv (j + 1) w x

/-- `K₃ = [∂³, ζ]g = 3ζ′g″ + 3ζ″g′ + ζ‴g` (`ei:70`). -/
def K3 (w : ℝ → ℝ) (x : ℝ) : ℝ := 3 * zj 1 x * gj w 2 x + 3 * zj 2 x * gj w 1 x + zj 3 x * gj w 0 x

/-- `K₄ = [∂⁴, ζ]g = 4ζ′g‴ + 6ζ″g″ + 4ζ‴g′ + ζ⁗g` (`ei:70`). -/
def K4 (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  4 * zj 1 x * gj w 3 x + 6 * zj 2 x * gj w 2 x + 4 * zj 3 x * gj w 1 x + zj 4 x * gj w 0 x

/-- `[L₁, ζ]g` (K6 `commL1`). -/
def commG (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  commL1 (zj 1 x) (zj 2 x) (zj 3 x) (zj 4 x) (S.k x) (ccH S x) (gj w 0 x) (gj w 1 x) (gj w 2 x) (gj w 3 x)

/-- `Q_u = q/(1 − ku)`. -/
def Qu (α : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ := S.q x / (1 - S.k x * uOf D α w x)
/-- `C_u = cos θ/(1 − ku)`. -/
def Cu (α : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ := GraphOp.cosTh S x / (1 - S.k x * uOf D α w x)
/-- `E_A = u₀′qk/((1 − ku)(1 − ku₀))` along `x`. -/
def EAx (α : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  EAf (deriv (u0 D α) x) (S.q x) (S.k x) (uOf D α w x) (u0 D α x)
/-- `E_B = u₀′k cos θ/((1 − ku)(1 − ku₀))` along `x`. -/
def EBx (α : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  EBf (deriv (u0 D α) x) (GraphOp.cosTh S x) (S.k x) (uOf D α w x) (u0 D α x)
/-- `c₀′` along `x`. -/
def c0x' (x : ℝ) : ℝ := deriv (fun y => c0 (S.k y) (S.m y) (S.p y)) x

/-- The integrand of `K^OR` that is not expressed through `v` (`ei:79–80`):
`−[L₁,ζ]g − cK₄ − c′K₃ − ζ′(aQ_u + bC_u)g + ζc₀′w + ζ(aE_A′ + bE_B′)w`. -/
def orRest (α a b : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  -commG S w x - cAt S D α w x * K4 w x - deriv (cAt S D α w) x * K3 w x
    - zj 1 x * (a * Qu S D α w x + b * Cu S D α w x) * gj w 0 x + zeta x * c0x' S x * w x
    + zeta x * (a * deriv (EAx S D α w) x + b * deriv (EBx S D α w) x) * w x

/-- **`K₀^OR`** (`ei:79`): `∫_{57}^{60} W v (orRest) − ∫_{57}^{60} (Wζv)′ N_low`. -/
def K0OR (α a b : ℝ) (w : ℝ → ℝ) : ℝ :=
  (∫ x in xOR0..xOR1, wW x * vOf w x * orRest S D α a b w x)
    - (∫ x in xOR0..xOR1, deriv (fun y => wW y * zeta y * vOf w y) x * NlowAt S D α w x)

/-- **`K₂^OR`** (`ei:80`): `∫_{57}^{60} W D₂v (orRest + ζN_low′)`. -/
def K2OR (α a b : ℝ) (w : ℝ → ℝ) : ℝ :=
  ∫ x in xOR0..xOR1, wW x * D2v w x * (orRest S D α a b w x + zeta x * deriv (NlowAt S D α w) x)

end state

/-! ### Norms -/

/-- The verifier's state norms (`ei:40`): `A, W₁, B, W₃, D₄ = ‖w̃^{(j)}‖_ρ`, `V_j = ‖v^{(j)}‖_W`. -/
structure EINorms where
  A : ℝ
  W1 : ℝ
  B : ℝ
  W3 : ℝ
  D4 : ℝ
  V0 : ℝ
  V1 : ℝ
  V2 : ℝ
  V3 : ℝ
  V4 : ℝ

/-- The true norms of the state `w` (WP-8 `shapeRhoSq`, `VSq`). -/
def normsOf (S : Shrinker) (w : ℝ → ℝ) : EINorms where
  A := Real.sqrt (shapeRhoSq S w 0)
  W1 := Real.sqrt (shapeRhoSq S w 1)
  B := Real.sqrt (shapeRhoSq S w 2)
  W3 := Real.sqrt (shapeRhoSq S w 3)
  D4 := Real.sqrt (shapeRhoSq S w 4)
  V0 := Real.sqrt (VSq w 0)
  V1 := Real.sqrt (VSq w 1)
  V2 := Real.sqrt (VSq w 2)
  V3 := Real.sqrt (VSq w 3)
  V4 := Real.sqrt (VSq w 4)

end CWFlow.Hairclip.EIS
