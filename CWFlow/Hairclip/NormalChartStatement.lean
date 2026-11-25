import CWFlow.Hairclip.GraphOpStatement
import CWFlow.Hairclip.Chart.IFT1D

/-!
# WP-15, statements: the normal-graph chart over `S₁`, joint in time

`writeup/lean_plan/PLAN.md`, WP-15 (K5), rule R5 (statements first). Records: `writeup/lean_wp/WP15/`.
Source: `writeup/lemmaU/bulk/fix27_texts_v44/U1_regularity_v44.tex:120–134` (Definition `U:def:charts`, `Ψ(x, n) =
S₁(x) + n ν_{S₁}(x)`, `DΨ` invertible where `1 − k(x) n ≠ 0`; Lemma `U:lem:graph` and its proof: "Write
`Ψ⁻¹ ∘ G = (X, N)` near the arc (well defined and smooth where `|kN| < 1`, locally). Under (GS), `θ ↦ X(P, θ)` is a
`C¹` bijection from the parameter arc onto `[−X_S, X_S]` … `∂_θ X ≠ 0`. The implicit function theorem applied to
`X(P, θ) − x = 0` gives `θ = Θ(P, x)` smooth …, hence `𝒰 = N(P, Θ(P, x))` smooth").

Lean form (PLAN R4, "chart function `u : ℝ × ℝ → ℝ` (τ, x), jointly smooth, with an equation in coordinates"). The
moving curve is any `Γ : ℝ × ℝ → ℂ`, `(τ, θ) ↦ Γ(τ, θ)` (in use: `Γ = frameCurve γ t λ ξ`, see the third statement).

* `normalCoords_local_statement` (text: "`Ψ⁻¹ ∘ G = (X, N)` … well defined and smooth where `|kN| < 1`, locally"):
  if `Γ` is `C^∞` near `q₀` and `Γ(q₀) = Ψ(x₀, n₀)` with `1 − k(x₀) n₀ ≠ 0`, then near `q₀` there are `C^∞` normal
  coordinates `(X, N)` with `Γ = Ψ(X, N)` and `(X, N)(q₀) = (x₀, n₀)`.
* `normalGraphChart_statement` (**headline**; text: the implicit function step, and the identity between `u_τ` and the
  normal velocity used in the graph equation): given `C^∞` normal coordinates `(X, N)` of `Γ` on an open `V` and a
  moving parameter arc `J(τ) = [um τ, up τ] ⊆ V_τ` on which `∂_θ X > 0` and `X(τ, ·)` runs from `A` to `B`
  (`Chart.MonoArc`), the chart `ϑ(τ, y) = X(τ, ·)⁻¹(y)` and `u(τ, y) = N(τ, ϑ(τ, y))` are `C^∞` jointly on the closed
  rectangle `[ta, tb] × [A, B]`, `Γ(τ, ϑ(τ, y)) = Ψ(y, u(τ, y))` there, and at every interior point with
  `al_g = 1 − k u ≠ 0` WP-16's hypothesis `GraphOp.NormalGraphChartAt` holds, in particular
  `u_τ = (J/al_g)⟨Γ_τ, N_g⟩` with `N_g` the unit normal of the graph `y ↦ Ψ(y, u(τ, y))`.
* `frameCurve_smooth_statement`: for a curve diffusion flow and a `C^∞` path `(t, λ, ξ)` with `λ ≠ 0`, the rescaled
  curve `frameCurve γ t λ ξ` is `C^∞` on the open set `{τ : t(τ) ∈ I} × ℝ` (the text's "`G` is `C^∞`").

Orientation: `MonoArc` asks `∂_θ X > 0`; the text's "`∂_θ X ≠ 0`" with the other sign is the same statement after the
reparametrisation `θ ↦ −θ` of the parameter arc.
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace CWFlow.Hairclip

namespace NormalChart

open CWFlow.Curve Chart GraphOp

/-- **Normal coordinates of `Γ` over `S` on `V`**: `V` is open, `X, N` are `C^∞` on `V` and
`Γ(q) = Ψ(X(q), N(q)) = S₁(X q) + N(q) ν(X q)` on `V` (`U1_regularity_v44.tex:133`, "`Ψ⁻¹ ∘ G = (X, N)`"). -/
structure NormalCoords (S : Shrinker) (Γ : ℝ × ℝ → ℂ) (X N : ℝ × ℝ → ℝ) (V : Set (ℝ × ℝ)) : Prop where
  isOpen : IsOpen V
  smoothX : ContDiffOn ℝ ∞ X V
  smoothN : ContDiffOn ℝ ∞ N V
  eq : ∀ q ∈ V, Γ q = S.Psi (X q) (N q)

/-- The chart parameter `ϑ(τ, y)`: the `θ ∈ [um τ, up τ]` with `X(τ, θ) = y` (`U1_regularity_v44.tex:133`,
`θ = Θ(P, x)`). -/
def chartTheta (X : ℝ × ℝ → ℝ) (um up : ℝ → ℝ) (q : ℝ × ℝ) : ℝ := invCoord X um up q.1 q.2

/-- The chart function `u(τ, y) = N(τ, ϑ(τ, y))` (`U1_regularity_v44.tex:133`, `𝒰 = N(P, Θ(P, x))`). -/
def chartU (X N : ℝ × ℝ → ℝ) (um up : ℝ → ℝ) (q : ℝ × ℝ) : ℝ := N (q.1, chartTheta X um up q)

/-- **Local normal coordinates** (`U1_regularity_v44.tex:123`, "`DΨ` is invertible where `1 − k(x)n ≠ 0`";
`:133`, "`Ψ⁻¹ ∘ G = (X, N)` … well defined and smooth where `|kN| < 1`, locally"). -/
def normalCoords_local_statement : Prop :=
  ∀ (S : Shrinker) (Γ : ℝ × ℝ → ℂ) (V : Set (ℝ × ℝ)) (q₀ : ℝ × ℝ) (x₀ n₀ : ℝ),
    IsOpen V → q₀ ∈ V → ContDiffOn ℝ ∞ Γ V → Γ q₀ = S.Psi x₀ n₀ → alG (S.k x₀) n₀ ≠ 0 →
      ∃ (W : Set (ℝ × ℝ)) (X N : ℝ × ℝ → ℝ), W ⊆ V ∧ q₀ ∈ W ∧ NormalCoords S Γ X N W ∧
        X q₀ = x₀ ∧ N q₀ = n₀

/-- **WP-15 statement: the normal-graph chart, joint in time** (`U1_regularity_v44.tex:130–134`). -/
def normalGraphChart_statement : Prop :=
  ∀ (S : Shrinker) (Γ : ℝ × ℝ → ℂ) (X N : ℝ × ℝ → ℝ) (V : Set (ℝ × ℝ)) (A B ta tb : ℝ) (um up : ℝ → ℝ),
    NormalCoords S Γ X N V → MonoArc X A B ta tb um up →
    (∀ τ ∈ Icc ta tb, ∀ θ ∈ Icc (um τ) (up τ), (τ, θ) ∈ V) →
      ContDiffOn ℝ ∞ (chartTheta X um up) (Icc ta tb ×ˢ Icc A B) ∧
      ContDiffOn ℝ ∞ (chartU X N um up) (Icc ta tb ×ˢ Icc A B) ∧
      (∀ τ ∈ Icc ta tb, ∀ y ∈ Icc A B, chartTheta X um up (τ, y) ∈ Icc (um τ) (up τ) ∧
        Γ (τ, chartTheta X um up (τ, y)) = S.Psi y (chartU X N um up (τ, y))) ∧
      (∀ τ ∈ Ioo ta tb, ∀ x ∈ Ioo A B, alG (S.k x) (chartU X N um up (τ, x)) ≠ 0 →
        NormalGraphChartAt S Γ (chartU X N um up) (chartTheta X um up) τ x)

/-- **The rescaled curve is smooth** (`U1_regularity_v44.tex:133`, "`G(t, λ, ξ, θ) = (Φ(t − t₁, θ) − ξe₁)/λ` is
`C^∞`"), along a `C^∞` path `(t, λ, ξ)` on an open `O` with `λ ≠ 0`. -/
def frameCurve_smooth_statement : Prop :=
  ∀ (I : Set ℝ) (γ : ℝ × ℝ → ℂ), IsCDF I γ →
  ∀ (t lam xi : ℝ → ℝ) (O : Set ℝ), IsOpen O → ContDiffOn ℝ ∞ t O → ContDiffOn ℝ ∞ lam O →
    ContDiffOn ℝ ∞ xi O → (∀ τ ∈ O, lam τ ≠ 0) →
      IsOpen {τ | τ ∈ O ∧ t τ ∈ I} ∧
      ContDiffOn ℝ ∞ (frameCurve γ t lam xi) ({τ | τ ∈ O ∧ t τ ∈ I} ×ˢ univ)

end NormalChart

end CWFlow.Hairclip
