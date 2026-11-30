import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# WP20Q, E0_nl unit N1: the two integrations by parts behind the divergence form `T_c^X` (generic)

`step3nl_v4c/v4bcert/tc_weighted.py` (1): with `Ψ = ρX`, `Φ = Ψ/al`, `F_curv(u) = −al⁻¹(κ_x/J)_x`
(Lean `GraphOp.Fcore` equals this structured form exactly: `WP20Q/tools/route_check.py`, residual 0),
`∫Ψ w F_curv(u) = −∫ F·G′` with `F = Φw`, `G = κ_x/J`, and two integrations by parts give
`−∫F G′ = −∫ H′ κ`, `H = F′/J`, i.e. `∫Ψ w F_curv(u) = ∫ T_c^X`, `T_c^X = −((Φw)′/J)′ κ`, provided the four boundary
terms `F G`, `H κ` vanish at both ends (tip: parity; right end: `X = X′ = 0`).

Generic statement (functions of one variable with derivatives on `[a, b]`); the hair instance is a later unit.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.E02S

/-- **Two integrations by parts**: `∫ F G₁ = ∫ H₁ κ` when `F′ = F₁`, `G′ = G₁`, `κ′ = κ₁`, `H′ = H₁` on `[a, b]`,
`F₁ G = H κ₁` pointwise (in the application `G = κ₁/J`, `H = F₁/J`), all four boundary products vanish, and the
derivatives are interval integrable. -/
theorem ibp_two {a b : ℝ} {F F1 G G1 H H1 κ κ1 : ℝ → ℝ}
    (hF : ∀ x ∈ uIcc a b, HasDerivAt F (F1 x) x) (hG : ∀ x ∈ uIcc a b, HasDerivAt G (G1 x) x)
    (hH : ∀ x ∈ uIcc a b, HasDerivAt H (H1 x) x) (hk : ∀ x ∈ uIcc a b, HasDerivAt κ (κ1 x) x)
    (iF1 : IntervalIntegrable F1 volume a b) (iG1 : IntervalIntegrable G1 volume a b)
    (iH1 : IntervalIntegrable H1 volume a b) (iκ1 : IntervalIntegrable κ1 volume a b)
    (hmid : ∀ x ∈ uIcc a b, F1 x * G x = H x * κ1 x)
    (hFGa : F a * G a = 0) (hFGb : F b * G b = 0) (hHka : H a * κ a = 0) (hHkb : H b * κ b = 0) :
    ∫ x in a..b, F x * G1 x = ∫ x in a..b, H1 x * κ x := by
  have e1 := integral_mul_deriv_eq_deriv_mul hF hG iF1 iG1
  have e2 := integral_mul_deriv_eq_deriv_mul hH hk iH1 iκ1
  have e3 : ∫ x in a..b, F1 x * G x = ∫ x in a..b, H x * κ1 x :=
    integral_congr fun x hx => hmid x hx
  rw [e1, hFGa, hFGb, e3, e2, hHka, hHkb]
  ring

/-- info: 'CWFlow.Hairclip.E02S.ibp_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ibp_two

end CWFlow.Hairclip.E02S
