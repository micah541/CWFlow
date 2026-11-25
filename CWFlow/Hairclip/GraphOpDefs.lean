import CWFlow.Hairclip.DefsEnergy

/-!
# WP-16, definitions: the graph operator over `S₁` and the pieces of the `w`-equation

`writeup/lean_plan/PLAN.md`, WP-16 (K5). Records: `writeup/lean_wp/WP16/`.
Text paths are relative to `/home/claude/s1spec/writeup/`; `v44/` abbreviates `lemmaU/bulk/fix27_texts_v44/`.

Sources.

* `v44/ei_lemma_v4c_v44.tex:62–64` (§"The `v`-equation"): `w_τ = Lw + Φ_F + N(w) + M`,
  `L = −∂⁴ − k²∂² − (5km + q/4)∂ + c₀`, `c₀ = ¼ − 3m² − kp`, `Φ_F = F(u₀) − λ̃(αψ̂₃ + 2α²ĥ₂)`,
  `N = c w⁗ + N_low`, `c = 1 − J⁻⁴`,
  `N_low = d₀₁₀w‴ + d₁₀₀w″ + d₂₀₀w″² + d₁₁₀w″w‴ + d₃₀₀w″³ + d₀₀₀`,
  `M = −βψ̂₃ − 2αβĥ₂ − aψ₁ − bψ₂ + aA₁(u) + bB₁(u)`.
* `lemmaU/bulk/fix5/ei_spec/EI_SPEC.md` §2.1 (the graph equation
  `u_τ = F(u) − a(p + u − u′q/al_g) + b(sin θ + u′cos θ/al_g)`, `al_g = 1 − ku`; `ψ₁ = p`, `ψ₂ = −sin θ`,
  `A₁(u) = −u + u′q/al_g`, `B₁(u) = u′cos θ/al_g`; `N(w) = F(u₀+w) − F(u₀) − Lw`) and §2.2 (`F` is a polynomial in
  `(u″, u‴, u⁗)` with the seven monomials below; `J² = (1 − kU₀)² + U₁²`; `d₁₁₀ = 10J⁻⁶U₁`,
  `d₃₀₀ = 3J⁻⁶(1 − 6J⁻²U₁²)`; `d₀₀₀ = G(U₀,U₁) − G(u₀,a₁) − c₀w + (5km + q/4)w′`).
* `step3nl_v4c/graph_struct.py` / `graph_struct.pkl` (sha256 `646b4444…`): the curvature part
  `F_curv = (J/al)(−κ_ss)` of `F` as a polynomial in `u2, u3, u4` with coefficients in `Ji = 1/J`, `al`, `k, m, p, q`,
  `u0, u1`. The coefficients below are printed from the pickle by `WP16/tools/gen_coeffs.py` (no hand transcription).
* `step3nl_v4c/agent_int/planB/pb_nlin.py:13–19` (verifier): `F = Σ cf·U2^i U3^j U4^l + (p + U0 − U1 q/(1−kU0))/4`,
  `N = F(U) − F(U)|_{w2=w3=w4=0} + w4 + k² w2 + [d₀₀₀ part]`; the `d`'s below are the coefficients of that expansion
  (cross-check: `WP16/tools/check_d.py`).

Conventions. The profile `S` is parametrised by arclength `x` from the tip (WP-8, `Shrinker`), tangent `T`, normal
`ν = iT`, `k = curv`, `m = k′`, `p = ⟪Γ, ν⟫`, `q = ⟪Γ, T⟫`. The tangent angle enters only through
`cos θ = ⟪1, T⟫ = Re T`, `sin θ = Im T` (`T = e^{iθ}`), so `ψ₂ = −sin θ = ⟪1, ν⟫` is WP-8's `psi2`.
The modulation parameters `a, b` here are those of the texts' graph equation (`EI_SPEC.md` §2.1). The `b` of the frame
ODE of WP-14 (`ξ′ = −λ b`) is the negative of this `b`; see `GraphOpStatement.lean` and `WP16_REPORT.md`.
-/

open Set Filter Topology

set_option linter.unusedVariables false

noncomputable section

namespace CWFlow.Hairclip

namespace GraphOp

/-! ### Jet-level objects -/

/-- `al_g = 1 − k u` (`EI_SPEC.md` §2.1; `graph_eq.py`: `alpha = 1 − k₁u`). -/
def alG (k u0 : ℝ) : ℝ := 1 - k * u0

/-- `J = |Γ_x| = ((1 − k u)² + u′²)^{1/2}` (`EI_SPEC.md` §2.2; `graph_eq.py`: `J = sqrt(alpha² + u′²)`). -/
def Jg (k u0 u1 : ℝ) : ℝ := Real.sqrt (alG k u0 ^ 2 + u1 ^ 2)

/-- `J⁻¹` (`graph_struct.py`: the symbol `Ji`). -/
def Jinv (k u0 u1 : ℝ) : ℝ := (Jg k u0 u1)⁻¹

/-! #### The seven coefficients of `F_curv` (`graph_struct.pkl`), in the variables `Ji al k m p q u0 u1` -/

/-- coefficient of u2^0 u3^0 u4^0 (graph_struct.pkl key (0, 0, 0)) -/
def c000 (Ji al k m p q u0 u1 : ℝ) : ℝ :=
  -Ji ^ 4*(72*Ji ^ 4*al ^ 4*k ^ 3*u1 ^ 2 + 144*Ji ^ 4*al ^ 4*k ^ 2*m*u0*u1 + 72*Ji ^ 4*al ^ 4*k*m ^ 2*u0 ^ 2 + 144*Ji ^ 4*al ^ 2*k ^ 3*u1 ^ 4 + 360*Ji ^ 4*al ^ 2*k ^ 2*m*u0*u1 ^ 3 + 288*Ji ^ 4*al ^ 2*k*m ^ 2*u0 ^ 2*u1 ^ 2 + 72*Ji ^ 4*al ^ 2*m ^ 3*u0 ^ 3*u1 + 52*Ji ^ 2*al ^ 3*k*m*u1 + 3*Ji ^ 2*al ^ 3*k*p*u0 + 28*Ji ^ 2*al ^ 3*m ^ 2*u0 - 68*Ji ^ 2*al ^ 2*k ^ 3*u1 ^ 2 - 136*Ji ^ 2*al ^ 2*k ^ 2*m*u0*u1 - 68*Ji ^ 2*al ^ 2*k*m ^ 2*u0 ^ 2 + 132*Ji ^ 2*al*k*m*u1 ^ 3 + 13*Ji ^ 2*al*k*p*u0*u1 ^ 2 + 108*Ji ^ 2*al*m ^ 2*u0*u1 ^ 2 + 10*Ji ^ 2*al*m*p*u0 ^ 2*u1 - 24*Ji ^ 2*k ^ 3*u1 ^ 4 - 60*Ji ^ 2*k ^ 2*m*u0*u1 ^ 3 - 48*Ji ^ 2*k*m ^ 2*u0 ^ 2*u1 ^ 2 - 12*Ji ^ 2*m ^ 3*u0 ^ 3*u1 + al ^ 2*p - 32*al*k*m*u1 - 2*al*k*p*u0 - 16*al*m ^ 2*u0 + 8*k ^ 3*u1 ^ 2 + 16*k ^ 2*m*u0*u1 + 8*k*m ^ 2*u0 ^ 2 - k*q*u0*u1 + 4*p*u1 ^ 2)/(4*al)

/-- coefficient of u2^0 u3^0 u4^1 (graph_struct.pkl key (0, 0, 1)) -/
def c001 (Ji al k m p q u0 u1 : ℝ) : ℝ :=
  -Ji ^ 4

/-- coefficient of u2^0 u3^1 u4^0 (graph_struct.pkl key (0, 1, 0)) -/
def c010 (Ji al k m p q u0 u1 : ℝ) : ℝ :=
  Ji ^ 4*(-4*Ji ^ 2*al ^ 2*k*u1 - 7*Ji ^ 2*al ^ 2*m*u0 + 6*Ji ^ 2*k*u1 ^ 3 + 3*Ji ^ 2*m*u0*u1 ^ 2 - 2*k*u1 + m*u0)/al

/-- coefficient of u2^1 u3^0 u4^0 (graph_struct.pkl key (1, 0, 0)) -/
def c100 (Ji al k m p q u0 u1 : ℝ) : ℝ :=
  Ji ^ 4*(72*Ji ^ 4*al ^ 3*k ^ 2*u1 ^ 2 - 72*Ji ^ 4*al ^ 3*m ^ 2*u0 ^ 2 + 288*Ji ^ 4*al*k ^ 2*u1 ^ 4 + 432*Ji ^ 4*al*k*m*u0*u1 ^ 3 + 144*Ji ^ 4*al*m ^ 2*u0 ^ 2*u1 ^ 2 - 12*Ji ^ 2*al ^ 3*k ^ 2 + 4*Ji ^ 2*al ^ 2*m*u1 - 3*Ji ^ 2*al ^ 2*p*u0 - 152*Ji ^ 2*al*k ^ 2*u1 ^ 2 - 128*Ji ^ 2*al*k*m*u0*u1 + 12*Ji ^ 2*al*m ^ 2*u0 ^ 2 + 84*Ji ^ 2*m*u1 ^ 3 + 7*Ji ^ 2*p*u0*u1 ^ 2 + 8*al*k ^ 2 - 36*m*u1 - p*u0)/(4*al)

/-- coefficient of u2^1 u3^1 u4^0 (graph_struct.pkl key (1, 1, 0)) -/
def c110 (Ji al k m p q u0 u1 : ℝ) : ℝ :=
  10*Ji ^ 6*u1

/-- coefficient of u2^2 u3^0 u4^0 (graph_struct.pkl key (2, 0, 0)) -/
def c200 (Ji al k m p q u0 u1 : ℝ) : ℝ :=
  -3*Ji ^ 4*(-6*Ji ^ 4*al ^ 2*k*u1 ^ 2 - 12*Ji ^ 4*al ^ 2*m*u0*u1 + 12*Ji ^ 4*k*u1 ^ 4 + 6*Ji ^ 4*m*u0*u1 ^ 3 - 9*Ji ^ 2*k*u1 ^ 2 - Ji ^ 2*m*u0*u1 + k)/al

/-- coefficient of u2^3 u3^0 u4^0 (graph_struct.pkl key (3, 0, 0)) -/
def c300 (Ji al k m p q u0 u1 : ℝ) : ℝ :=
  -3*Ji ^ 6*(6*Ji ^ 2*u1 ^ 2 - 1)


/-- The polynomial `Σ cᵢⱼₗ u2ⁱ u3ʲ u4ˡ` with free `Ji`, `al` (`graph_struct.pkl`). -/
def Fcore (Ji al k m p q u0 u1 u2 u3 u4 : ℝ) : ℝ :=
  c000 Ji al k m p q u0 u1 + c100 Ji al k m p q u0 u1 * u2 + c010 Ji al k m p q u0 u1 * u3
    + c001 Ji al k m p q u0 u1 * u4 + c110 Ji al k m p q u0 u1 * u2 * u3
    + c200 Ji al k m p q u0 u1 * u2 ^ 2 + c300 Ji al k m p q u0 u1 * u2 ^ 3

/-- A coefficient `cᵢⱼₗ` evaluated at `Ji = J⁻¹(U0, U1)`, `al = 1 − kU0` (the `sub` of `pb_nlin.py:15`). -/
def Cof (c : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (k m p q U0 U1 : ℝ) : ℝ :=
  c (Jinv k U0 U1) (alG k U0) k m p q U0 U1

/-- The curvature part of the graph operator, `F_curv = (J/al)(−κ_ss)`, as the polynomial of `graph_struct.pkl`. -/
def Fcurv (k m p q u0 u1 u2 u3 u4 : ℝ) : ℝ :=
  Fcore (Jinv k u0 u1) (alG k u0) k m p q u0 u1 u2 u3 u4

/-- The rescaling part `¼(p + u − u′q/al_g)` (`graph_eq.py`: `(alpha(p+u) − u′q)/(4J)` times `J/alpha`;
`pb_nlin.py:16`). -/
def Fquar (k p q u0 u1 : ℝ) : ℝ := (p + u0 - u1 * q / alG k u0) / 4

/-- **The graph operator** `F(u)` at a jet (`EI_SPEC.md` §2.1: `u_τ = F(u) − a(…) + b(…)`; `pb_nlin.py:15–16`). -/
def Fgr (k m p q u0 u1 u2 u3 u4 : ℝ) : ℝ := Fcurv k m p q u0 u1 u2 u3 u4 + Fquar k p q u0 u1

/-- `c₀ = ¼ − 3m² − kp` (`ei_lemma_v4c_v44.tex:64`; `graph_eq.py`). -/
def c0 (k m p : ℝ) : ℝ := 1 / 4 - 3 * m ^ 2 - k * p

/-- The first-order coefficient `5km + q/4` of `−L` (`ei_lemma_v4c_v44.tex:64`). -/
def l1 (k m q : ℝ) : ℝ := 5 * k * m + q / 4

/-- `L w = −w⁗ − k²w″ − (5km + q/4)w′ + c₀ w` at a jet (`ei_lemma_v4c_v44.tex:64`; `graph_eq.py`, `Lref`). -/
def Lop (k m p q w0 w1 w2 w3 w4 : ℝ) : ℝ := -w4 - k ^ 2 * w2 - l1 k m q * w1 + c0 k m p * w0

/-- `A₁(u) = −u + u′q/al_g(u)` (`EI_SPEC.md` §2.1). -/
def A1 (k q u0 u1 : ℝ) : ℝ := -u0 + u1 * q / alG k u0

/-- `B₁(u) = u′cos θ/al_g(u)` (`EI_SPEC.md` §2.1). -/
def B1 (k cs u0 u1 : ℝ) : ℝ := u1 * cs / alG k u0

/-- The modulation part of the graph equation, `−a(p + u − u′q/al_g) + b(sin θ + u′cos θ/al_g)`
(`EI_SPEC.md` §2.1). -/
def Gmod (a b k p q cs sn u0 u1 : ℝ) : ℝ :=
  -a * (p + u0 - u1 * q / alG k u0) + b * (sn + u1 * cs / alG k u0)

/-! #### The coefficients of `N = c w⁗ + N_low` (`EI_SPEC.md` §2.2) at `U = u₀ + w`, `aⱼ = u₀^{(j)}` -/

/-- `c = 1 − J⁻⁴` at `(U0, U1)` (`ei_lemma_v4c_v44.tex:64`). -/
def cq (k U0 U1 : ℝ) : ℝ := 1 - Jinv k U0 U1 ^ 4

/-- `d₁₀₀`, the coefficient of `w″`. -/
def d100 (k m p q U0 U1 a2 a3 : ℝ) : ℝ :=
  Cof c100 k m p q U0 U1 + 2 * Cof c200 k m p q U0 U1 * a2 + Cof c110 k m p q U0 U1 * a3
    + 3 * Cof c300 k m p q U0 U1 * a2 ^ 2 + k ^ 2

/-- `d₀₁₀`, the coefficient of `w‴`. -/
def d010 (k m p q U0 U1 a2 : ℝ) : ℝ := Cof c010 k m p q U0 U1 + Cof c110 k m p q U0 U1 * a2

/-- `d₂₀₀`, the coefficient of `w″²`. -/
def d200 (k m p q U0 U1 a2 : ℝ) : ℝ := Cof c200 k m p q U0 U1 + 3 * Cof c300 k m p q U0 U1 * a2

/-- `d₁₁₀ = 10J⁻⁶U₁`, the coefficient of `w″w‴`. -/
def d110 (k m p q U0 U1 : ℝ) : ℝ := Cof c110 k m p q U0 U1

/-- `d₃₀₀ = 3J⁻⁶(1 − 6J⁻²U₁²)`, the coefficient of `w″³`. -/
def d300 (k m p q U0 U1 : ℝ) : ℝ := Cof c300 k m p q U0 U1

/-- `d₀₀₀ = G(U₀, U₁) − G(u₀, a₁) − c₀w + (5km + q/4)w′` with `G(V₀, V₁) = F(V₀, V₁, a₂, a₃, a₄)`
(`EI_SPEC.md` §2.2). -/
def d000 (k m p q u0 a1 a2 a3 a4 w0 w1 : ℝ) : ℝ :=
  Fgr k m p q (u0 + w0) (a1 + w1) a2 a3 a4 - Fgr k m p q u0 a1 a2 a3 a4 - c0 k m p * w0 + l1 k m q * w1

/-- `N_low = d₀₁₀w‴ + d₁₀₀w″ + d₂₀₀w″² + d₁₁₀w″w‴ + d₃₀₀w″³ + d₀₀₀` (`ei_lemma_v4c_v44.tex:64`). -/
def Nlow (k m p q u0 a1 a2 a3 a4 w0 w1 w2 w3 : ℝ) : ℝ :=
  d010 k m p q (u0 + w0) (a1 + w1) a2 * w3 + d100 k m p q (u0 + w0) (a1 + w1) a2 a3 * w2
    + d200 k m p q (u0 + w0) (a1 + w1) a2 * w2 ^ 2 + d110 k m p q (u0 + w0) (a1 + w1) * w2 * w3
    + d300 k m p q (u0 + w0) (a1 + w1) * w2 ^ 3 + d000 k m p q u0 a1 a2 a3 a4 w0 w1

/-- `N(w) = F(u₀ + w) − F(u₀) − Lw` at a jet (`EI_SPEC.md` §2.1). -/
def Nop (k m p q u0 a1 a2 a3 a4 w0 w1 w2 w3 w4 : ℝ) : ℝ :=
  Fgr k m p q (u0 + w0) (a1 + w1) (a2 + w2) (a3 + w3) (a4 + w4) - Fgr k m p q u0 a1 a2 a3 a4
    - Lop k m p q w0 w1 w2 w3 w4

/-! ### Function-level objects along `x` -/

variable (S : Shrinker)

/-- `cos θ = ⟪1, T⟫` (`T = e^{iθ}`). -/
def cosTh (x : ℝ) : ℝ := (S.T x).re

/-- `sin θ = Im T`. -/
def sinTh (x : ℝ) : ℝ := (S.T x).im

/-- `F(u)(x)` for a function `u` of `x` (jets by `iteratedDeriv`). -/
def FAt (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  Fgr (S.k x) (S.m x) (S.p x) (S.q x) (u x) (deriv u x) (iteratedDeriv 2 u x) (iteratedDeriv 3 u x)
    (iteratedDeriv 4 u x)

/-- `F_curv(u)(x)`. -/
def FcurvAt (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  Fcurv (S.k x) (S.m x) (S.p x) (S.q x) (u x) (deriv u x) (iteratedDeriv 2 u x) (iteratedDeriv 3 u x)
    (iteratedDeriv 4 u x)

/-- `(L w)(x)`. -/
def LAt (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  Lop (S.k x) (S.m x) (S.p x) (S.q x) (w x) (deriv w x) (iteratedDeriv 2 w x) (iteratedDeriv 3 w x)
    (iteratedDeriv 4 w x)

/-- The right side of the graph equation, `F(u) − a(p + u − u′q/al_g) + b(sin θ + u′cos θ/al_g)`
(`EI_SPEC.md` §2.1). -/
def graphRHS (a b : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  FAt S u x + Gmod a b (S.k x) (S.p x) (S.q x) (cosTh S x) (sinTh S x) (u x) (deriv u x)

/-- `Φ_F = F(u₀) − λ̃(αψ̂₃ + 2α²ĥ₂)` (`ei_lemma_v4c_v44.tex:64`). -/
def PhiF (D : Step3.SlowData) (α x : ℝ) : ℝ :=
  FAt S (Step3.u0 D α) x - D.lamt * (α * D.psi3 x + 2 * α ^ 2 * D.h2 x)

/-- `N(w)(x) = F(u₀ + w) − F(u₀) − Lw` with `u₀ = αψ̂₃ + α²ĥ₂`. -/
def NAt (D : Step3.SlowData) (α : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  Nop (S.k x) (S.m x) (S.p x) (S.q x) (Step3.u0 D α x) (deriv (Step3.u0 D α) x)
    (iteratedDeriv 2 (Step3.u0 D α) x) (iteratedDeriv 3 (Step3.u0 D α) x) (iteratedDeriv 4 (Step3.u0 D α) x)
    (w x) (deriv w x) (iteratedDeriv 2 w x) (iteratedDeriv 3 w x) (iteratedDeriv 4 w x)

/-- `c(x) = 1 − J⁻⁴` at `U = u₀ + w`. -/
def cAt (D : Step3.SlowData) (α : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  cq (S.k x) (Step3.u0 D α x + w x) (deriv (Step3.u0 D α) x + deriv w x)

/-- `N_low(w)(x)`. -/
def NlowAt (D : Step3.SlowData) (α : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  Nlow (S.k x) (S.m x) (S.p x) (S.q x) (Step3.u0 D α x) (deriv (Step3.u0 D α) x)
    (iteratedDeriv 2 (Step3.u0 D α) x) (iteratedDeriv 3 (Step3.u0 D α) x) (iteratedDeriv 4 (Step3.u0 D α) x)
    (w x) (deriv w x) (iteratedDeriv 2 w x) (iteratedDeriv 3 w x)

/-- `M = −βψ̂₃ − 2αβĥ₂ − aψ₁ − bψ₂ + aA₁(u) + bB₁(u)`, `ψ₁ = p`, `ψ₂ = ⟪1, ν⟫ = −sin θ`
(`ei_lemma_v4c_v44.tex:64`; `EI_SPEC.md` §2.1). -/
def MAt (D : Step3.SlowData) (α a b β : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -β * D.psi3 x - 2 * α * β * D.h2 x - a * S.p x - b * Step3.psi2 S x
    + a * A1 (S.k x) (S.q x) (u x) (deriv u x) + b * B1 (S.k x) (cosTh S x) (u x) (deriv u x)

end GraphOp

end CWFlow.Hairclip
