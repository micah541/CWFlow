import CWFlow.Hairclip.Chart.IFT1D
import CWFlow.Hairclip.LemmaO.Defs

/-!
# Graph gauge: definitions (WP-6)

Source: `writeup/author_items/author_items.tex` §"Lemma O, read arc by arc", Definition `arc` (l.127–129),
Lemmas O1, O2 (l.131–141), Proposition O3 (l.143: cylinder units `x = ξ/L`, time `(t − t_a)/L⁴`).

* `Cyl`: a cylinder = an oriented Euclidean frame `(ξ, η)` (origin `z0`, unit axis `e`, `η`-axis `i e`), a length
  unit `L > 0` and a half-width `X > 0`;
* `GraphArc γ C ta tb um up`: the graph arc `J(t) = [um t, up t]` of Def. `arc`, for a flow `γ : ℝ × ℝ → ℂ`
  (`θ ∈ ℝ`, `2π`-periodic; `J(t)` is a parameter interval of the lifted parameter);
* `stdCurve`: the flow in cylinder units, `γ̂(τ, θ) = (γ(ta + L⁴τ, θ) − z₀) ē / L`;
* `graphFn`: the graph function in cylinder units, `h(τ, x) = η(γ(t, u))/L` with `t = ta + L⁴τ`, `u ∈ J(t)` the
  parameter with `ξ(γ(t, u)) = L x` (characterised in `Gauge.lean`, `graphFn_spec`).

The graph equation `GraphCDF` and the derivatives `dx` are those of `LemmaO/Defs.lean` (WP-1), used unchanged.
-/

open Set Real CWFlow.Curve CWFlow.Hairclip.Chart

noncomputable section

namespace CWFlow.Hairclip.Gauge

/-- A cylinder (Def. `arc`): an oriented Euclidean frame with origin `z0` and unit `ξ`-axis `e` (the `η`-axis is
`i e`), a length unit `L` and a half-width `X`. -/
structure Cyl where
  z0 : ℂ
  e : ℂ
  L : ℝ
  X : ℝ
  norm_e : ‖e‖ = 1
  L_pos : 0 < L
  X_pos : 0 < X

namespace Cyl

/-- The coordinate `ξ(z) = ⟪z − z0, e⟫`. -/
def xi (C : Cyl) (z : ℂ) : ℝ := ((z - C.z0) * (starRingEnd ℂ) C.e).re

/-- The coordinate `η(z) = ⟪z − z0, i e⟫`. -/
def eta (C : Cyl) (z : ℂ) : ℝ := ((z - C.z0) * (starRingEnd ℂ) C.e).im

end Cyl

/-- `ξ ∘ γ` as a function of `(t, u)`. -/
def xiOf (C : Cyl) (γ : ℝ × ℝ → ℂ) : ℝ × ℝ → ℝ := fun q => C.xi (γ q)

/-- **Graph arc** (Def. `arc`): a continuous family of closed parameter intervals `J(t) = [um t, up t]`,
`t ∈ [ta, tb]`, with `∂_u(ξ ∘ γ)(t, ·) > 0` on `J(t)` and `ξ ∘ γ(t, ·)` running from `−XL` to `XL` on `J(t)`
(so it maps `J(t)` onto `[−XL, XL]`: `Chart.MonoArc.image_eq`). -/
def GraphArc (γ : ℝ × ℝ → ℂ) (C : Cyl) (ta tb : ℝ) (um up : ℝ → ℝ) : Prop :=
  MonoArc (xiOf C γ) (-(C.X * C.L)) (C.X * C.L) ta tb um up

/-- The flow in cylinder units: `γ̂(τ, θ) = (γ(ta + L⁴τ, θ) − z₀) ē / L`. -/
def stdCurve (γ : ℝ × ℝ → ℂ) (C : Cyl) (ta : ℝ) : ℝ × ℝ → ℂ :=
  fun q => (γ (ta + C.L ^ 4 * q.1, q.2) - C.z0) * (starRingEnd ℂ) C.e / (C.L : ℂ)

/-- An end function in cylinder time: `τ ↦ u(ta + L⁴τ)`. -/
def stdEnd (C : Cyl) (ta : ℝ) (u : ℝ → ℝ) : ℝ → ℝ := fun τ => u (ta + C.L ^ 4 * τ)

/-- `ξ̂ = Re γ̂` (`= ξ(γ)/L`). -/
def stdXi (γ : ℝ × ℝ → ℂ) (C : Cyl) (ta : ℝ) : ℝ × ℝ → ℝ := fun q => (stdCurve γ C ta q).re

/-- The parameter `u ∈ J(ta + L⁴τ)` over the cylinder-unit point `x` (the inverse of `ξ̂(τ, ·)` on `J`). -/
def stdParam (γ : ℝ × ℝ → ℂ) (C : Cyl) (ta : ℝ) (um up : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  invCoord (stdXi γ C ta) (stdEnd C ta um) (stdEnd C ta up) q.1 q.2

/-- **Graph function** of a graph arc, in cylinder units (Def. `arc`, Prop. O3):
`h(τ, x) = η(γ(t, u))/L`, `t = ta + L⁴τ`, `u ∈ J(t)` with `ξ(γ(t, u)) = L x`. -/
def graphFn (γ : ℝ × ℝ → ℂ) (C : Cyl) (ta : ℝ) (um up : ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun q => (stdCurve γ C ta (q.1, stdParam γ C ta um up q)).im

end CWFlow.Hairclip.Gauge
