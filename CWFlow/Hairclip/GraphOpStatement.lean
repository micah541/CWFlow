import CWFlow.Hairclip.GraphOpDefs
import CWFlow.Hairclip.RescaledFrameStatement

/-!
# WP-16, statements: the graph equation over `S₁` and the `w`-equation

`writeup/lean_plan/PLAN.md`, WP-16 (K5), rule R5 (statements first). Records: `writeup/lean_wp/WP16/`.
Sources: `v44/ei_lemma_v4c_v44.tex:62–64`; `fix5/ei_spec/EI_SPEC.md` §2.1–2.2; `step3nl_v4c/graph_eq.py`,
`graph_struct.py` (see `GraphOpDefs.lean`).

Three statements.

* `graphGeom_statement` (pure geometry of a normal graph over `S₁`): for `g(y) = Ψ(y, u(y)) = S₁(y) + u(y)ν(y)` with `u`
  `C⁴` near `x` and `al_g = 1 − ku ≠ 0` at `x`: `|g′| = J`, the unit normal is `(al_g ν − u′T)/J`, and
  `κ_ss[g] = −(al_g/J) F_curv(u)`, i.e. `F_curv = (J/al_g)(−κ_ss)` (`graph_eq.py` docstring; `graph_struct.py`).
* `kssNu_reparam_statement` (pure geometry): `κ_ss ν` is invariant under a local `C⁴` change of parameter with
  non-vanishing derivative.
* `wEquation_statement` (the package's goal): along a rescaled curve-diffusion flow with a normal-graph chart `u` over
  `S₁` at `(τ, x)`, `w = u − αψ̂₃ − α²ĥ₂` satisfies `w_τ = Lw + Φ_F + N(w) + M` there.

**Dependency on WP-15.** The normal-graph chart is the hypothesis `NormalGraphChartAt` below: the graph relation
`Γ(τ, ϑ(τ, y)) = Ψ(y, u(τ, y))` near `x` (local `C⁴` regularity in `y`) and the identity
`u_τ = (J/al_g)⟨Γ_τ, N⟩` between `u_τ` and the normal velocity of `Γ`. Producing it (joint smoothness of `u` and the
identity, `U1_regularity_v44.tex:130–134`) is WP-15; its statement is expected to conclude `NormalGraphChartAt`.

**Sign of `b`.** WP-14's frame ODE is `ξ′ = −λ b` with velocity `… + b e₁` (`U1_regularity_v44.tex:139`), while the
graph equation of `EI_SPEC.md` §2.1 has `+b(sin θ + u′cos θ/al_g)` with `sin θ = −⟨e₁, ν⟩`. With
`T = e^{iθ}`, `⟨e₁, ν⟩ = −sin θ`, so the frame `b` enters the graph equation as `−b`: the texts' graph-equation
parameter is `b_graph = −b_frame`. Only `|b|` is used downstream (`EI_SPEC.md` §2.1, "[hand]"), so this is a
convention mismatch, not an error; it is recorded in `WP16_REPORT.md`.
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace CWFlow.Hairclip

namespace GraphOp

open CWFlow.Curve

/-- The normal graph `y ↦ Ψ(y, u(y))` over `S₁` (`GS_lemma_v44.tex:37`). -/
def graphCurve (S : Shrinker) (u : ℝ → ℝ) (y : ℝ) : ℂ := S.Psi y (u y)

/-- **Geometry of a normal graph over `S₁`** (`graph_eq.py`: `J = |Γ_σ|`,
`k = (k₁J² + αu″ − u′α′)/J³`, `u_τ = (J/α)[−κ_ss + …]`; `graph_struct.py`: `F_curv = (J/α)(−κ_ss)` as a polynomial
in `u″, u‴, u⁗`). -/
def graphGeom_statement : Prop :=
  ∀ (S : Shrinker) (u : ℝ → ℝ) (O : Set ℝ) (x : ℝ), IsOpen O → x ∈ O → ContDiffOn ℝ 4 u O →
    alG (S.k x) (u x) ≠ 0 →
      ‖deriv (graphCurve S u) x‖ = Jg (S.k x) (u x) (deriv u x) ∧
      unitNormal (graphCurve S u) x =
        ((alG (S.k x) (u x) : ℂ) * S.nu x - ((deriv u x : ℝ) : ℂ) * S.T x) / (Jg (S.k x) (u x) (deriv u x) : ℂ) ∧
      kss (graphCurve S u) x = -(alG (S.k x) (u x) / Jg (S.k x) (u x) (deriv u x)) * FcurvAt S u x

/-- **`κ_ss ν` is invariant under reparametrisation**: if `g = c ∘ φ` near `x`, `c` smooth and regular, `φ` `C⁴`
near `x` with `φ′(x) ≠ 0`, then `κ_ss[g](x) ν_g(x) = κ_ss[c](φ x) ν_c(φ x)` (both factors change sign when `φ′ < 0`). -/
def kssNu_reparam_statement : Prop :=
  ∀ (c : ℝ → ℂ) (φ : ℝ → ℝ) (g : ℝ → ℂ) (O : Set ℝ) (x : ℝ), ContDiff ℝ ∞ c → (∀ θ, deriv c θ ≠ 0) →
    IsOpen O → x ∈ O → ContDiffOn ℝ 4 φ O → deriv φ x ≠ 0 → (∀ y ∈ O, g y = c (φ y)) →
      (kss g x : ℂ) * unitNormal g x = (kss c (φ x) : ℂ) * unitNormal c (φ x)

/-- **The normal-graph chart at `(τ, x)`** (hypothesis; to be concluded by WP-15, `U1_regularity_v44.tex:130–134`).
`u(τ, ·)` and `ϑ(τ, ·)` are `C⁴` on an open `O ∋ x`, `∂ₓϑ(τ, x) ≠ 0`, `Γ(τ, ϑ(τ, y)) = Ψ(y, u(τ, y))` on `O`, and
`u_τ(τ, x) = (J/al_g)⟨Γ_τ(τ, ϑ(τ, x)), N(x)⟩` with `N` the unit normal of the graph `y ↦ Ψ(y, u(τ, y))`. -/
def NormalGraphChartAt (S : Shrinker) (Γ : ℝ × ℝ → ℂ) (u ϑ : ℝ × ℝ → ℝ) (τ x : ℝ) : Prop :=
  ∃ O : Set ℝ, IsOpen O ∧ x ∈ O ∧ ContDiffOn ℝ 4 (fun y => u (τ, y)) O ∧
    ContDiffOn ℝ 4 (fun y => ϑ (τ, y)) O ∧ deriv (fun y => ϑ (τ, y)) x ≠ 0 ∧
    (∀ y ∈ O, Γ (τ, ϑ (τ, y)) = S.Psi y (u (τ, y))) ∧
    HasDerivAt (fun σ => u (σ, x))
      (Jg (S.k x) (u (τ, x)) (deriv (fun y => u (τ, y)) x) / alG (S.k x) (u (τ, x)) *
        ⟪deriv (fun σ => Γ (σ, ϑ (τ, x))) τ, unitNormal (graphCurve S fun y => u (τ, y)) x⟫) τ

/-- **The graph equation** at `(τ, x)` (`EI_SPEC.md` §2.1; `graph_eq.py`): along the rescaled flow
`Γ = (γ(t(τ), ·) − ξ e₁)/λ` of a curve diffusion flow with the frame ODE of WP-14, a normal-graph chart satisfies
`u_τ = F(u) − a(p + u − u′q/al_g) + b_graph(sin θ + u′cos θ/al_g)`, `b_graph = −b_frame`. -/
def graphEquation_statement : Prop :=
  ∀ (S : Shrinker) (I : Set ℝ) (γ : ℝ × ℝ → ℂ), IsCDF I γ →
  ∀ (t lam xi a b : ℝ → ℝ) (u ϑ : ℝ × ℝ → ℝ) (τ x : ℝ),
    t τ ∈ I → 0 < lam τ →
    HasDerivAt t (lam τ ^ 4) τ → HasDerivAt lam (-(1 / 4 - a τ) * lam τ) τ →
    HasDerivAt xi (-(lam τ * b τ)) τ →
    alG (S.k x) (u (τ, x)) ≠ 0 →
    NormalGraphChartAt S (frameCurve γ t lam xi) u ϑ τ x →
      HasDerivAt (fun σ => u (σ, x)) (graphRHS S (a τ) (-b τ) (fun y => u (τ, y)) x) τ

/-- **WP-16 statement: the `w`-equation** (`ei_lemma_v4c_v44.tex:64`; `EI_SPEC.md` §2.1–2.2). Under the hypotheses
of `graphEquation_statement` and `α_τ = λ̃α + β`, the function `w = u − αψ̂₃ − α²ĥ₂` satisfies at `(τ, x)`
`w_τ = Lw + Φ_F + N(w) + M`, with `L, Φ_F, N, M` of `GraphOpDefs.lean` (`M` with `b_graph = −b_frame`); and
`N(w) = c w⁗ + N_low`, `c = 1 − J⁻⁴` (`GraphOpAlgebra.NAt_eq`). -/
def wEquation_statement : Prop :=
  ∀ (S : Shrinker) (D : Step3.SlowData) (I : Set ℝ) (γ : ℝ × ℝ → ℂ), IsCDF I γ →
  ∀ (t lam xi a b α β : ℝ → ℝ) (u ϑ : ℝ × ℝ → ℝ) (τ x : ℝ),
    t τ ∈ I → 0 < lam τ →
    HasDerivAt t (lam τ ^ 4) τ → HasDerivAt lam (-(1 / 4 - a τ) * lam τ) τ →
    HasDerivAt xi (-(lam τ * b τ)) τ →
    HasDerivAt α (D.lamt * α τ + β τ) τ →
    alG (S.k x) (u (τ, x)) ≠ 0 →
    NormalGraphChartAt S (frameCurve γ t lam xi) u ϑ τ x →
      HasDerivAt (fun σ => Step3.wOf D (α σ) (fun y => u (σ, y)) x)
        (LAt S (Step3.wOf D (α τ) (fun y => u (τ, y))) x + PhiF S D (α τ) x
          + NAt S D (α τ) (Step3.wOf D (α τ) (fun y => u (τ, y))) x
          + MAt S D (α τ) (a τ) (-b τ) (β τ) (fun y => u (τ, y)) x) τ

end GraphOp

end CWFlow.Hairclip
