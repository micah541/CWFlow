import CWFlow.Hairclip.Prelude

/-!
# WP-14, statement: the rescaled frame equation

`writeup/lean_plan/PLAN.md`, WP-14 (K5). Sources:

* `writeup/lemmaU/bulk/fix27_texts_v44/U1_regularity_v44.tex:122–123` (Definition `U:def:charts`:
  `Γ_P := (γ(t) − ξ e₁)/λ`, `P = (t, λ, ξ, α)`, `λ > 0`, `ξ ∈ ℝ`) and `:136–140` (frame ODE `U:eq:ode`
  `t′ = λ⁴, λ′ = −(¼ − a)λ, ξ′ = −λ b` and the conclusion
  `⟨Γ_τ, ν⟩ = −κ_ss + (¼ − a)⟨Γ, ν⟩ + b⟨e₁, ν⟩`);
* `writeup/step3_proof_v32/step3_proof_v32.tex:39–44` (§1.1: `d τ = λ⁻⁴ dt`, `λ_τ/λ = −(¼ − a)`, the same
  normal-velocity formula; CDF has normal velocity `−κ_ss`).

The `α`-component of the ODE (`α′ = λ̃ α + β`) does not enter the formula and is omitted.

Lean form (PLAN R4): the flow is `γ : ℝ × ℝ → ℂ` with `IsCDF I γ` (`CWFlow/Curve/Arclength.lean:428`), whose
velocity is `−κ_ss N`, `N = i γ_θ/|γ_θ|`; `e₁ = 1 ∈ ℂ`. The path `(t, λ, ξ)` and the modulation functions `(a, b)` are
arbitrary real functions of `τ`; at each `τ` we assume only `t(τ) ∈ I`, `λ(τ) > 0` and the ODE as pointwise derivatives
(weaker than "`C¹` path", so the statement is stronger). The curvature, arclength derivative and normal of the
rescaled curve `Γ(τ, ·)` are those of the slice `θ ↦ Γ(τ, θ)` (`curv`, `dS` of `CWFlow/Curve/Defs.lean`).

The conclusion gives the full velocity vector `Γ_τ = −κ_ss[Γ] ν + (¼ − a) Γ + b e₁` and its normal component, which is
the text's formula.
-/

namespace CWFlow.Hairclip

open CWFlow.Curve
open scoped RealInnerProductSpace

/-- The rescaled curve `Γ(τ, θ) = (γ(t(τ), θ) − ξ(τ) e₁)/λ(τ)` (`U1_regularity_v44.tex:123`, `Γ_P`). -/
noncomputable def frameCurve (γ : ℝ × ℝ → ℂ) (t lam xi : ℝ → ℝ) (q : ℝ × ℝ) : ℂ :=
  (γ (t q.1, q.2) - (xi q.1 : ℂ)) / (lam q.1 : ℂ)

/-- `κ_ss` of a parametrised plane curve `c`: `∂_s ∂_s κ` with `∂_s = |c′|⁻¹ ∂_θ` (as in `IsCDF.vel`). -/
noncomputable def kss (c : ℝ → ℂ) (θ : ℝ) : ℝ := dS c (dS c (curv c)) θ

/-- The unit normal `ν = i c′/|c′|` of a parametrised plane curve (the `N` of `IsCDF.vel`). -/
noncomputable def unitNormal (c : ℝ → ℂ) (θ : ℝ) : ℂ :=
  Complex.I * (deriv c θ / (‖deriv c θ‖ : ℂ))

/-- **WP-14 statement** (`U1_regularity_v44.tex:136–140`; `step3_proof_v32.tex:39–44`). Along a path solving the frame
ODE `t′ = λ⁴`, `λ′ = −(¼ − a)λ`, `ξ′ = −λ b`, the rescaled curve `Γ = (γ(t(τ), ·) − ξ e₁)/λ` of a curve diffusion flow
has velocity `Γ_τ = −κ_ss ν + (¼ − a)Γ + b e₁`, hence
`⟨Γ_τ, ν⟩ = −κ_ss + (¼ − a)⟨Γ, ν⟩ + b⟨e₁, ν⟩`, with `κ_ss`, `ν` those of `Γ(τ, ·)`. -/
def rescaledFrame_statement : Prop :=
  ∀ (I : Set ℝ) (γ : ℝ × ℝ → ℂ), IsCDF I γ →
  ∀ (t lam xi a b : ℝ → ℝ) (τ : ℝ),
    t τ ∈ I → 0 < lam τ →
    HasDerivAt t (lam τ ^ 4) τ →
    HasDerivAt lam (-(1 / 4 - a τ) * lam τ) τ →
    HasDerivAt xi (-(lam τ * b τ)) τ →
    ∀ θ : ℝ,
      let Γ : ℝ → ℂ := fun x => frameCurve γ t lam xi (τ, x)
      let ν : ℂ := unitNormal Γ θ
      HasDerivAt (fun σ => frameCurve γ t lam xi (σ, θ))
        (-(kss Γ θ : ℂ) * ν + ((1 / 4 - a τ : ℝ) : ℂ) * Γ θ + (b τ : ℂ)) τ ∧
      ⟪deriv (fun σ => frameCurve γ t lam xi (σ, θ)) τ, ν⟫ =
        -kss Γ θ + (1 / 4 - a τ) * ⟪Γ θ, ν⟫ + b τ * ⟪(1 : ℂ), ν⟫

end CWFlow.Hairclip
