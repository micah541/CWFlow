import CWFlow.Hairclip.Gauge.Defs

/-!
# Graph gauge: statements (WP-6, PLAN rule R5)

`Prop`-valued statements, no proofs; proved in `Gauge.lean` (O1) and `Persist.lean` (O2).
Source: `writeup/author_items/author_items.tex` l.131–141.

* `graphGauge_statement` — **Lemma O1**: the graph function of a graph arc of a curve diffusion flow, in cylinder
  units, is smooth on the closed cylinder and solves the graph equation (`LemmaO.GraphCDF`, the hypothesis `cdf` of
  Lemma O's `OHyp`).
* `arcUnique_statement`, `arcExtend_statement`, `arcPersist_statement` — **Lemma O2** (persistence): a graph arc
  is determined by `J(ta)`; an arc on `[ta, s]`, `s < tb`, extends beyond `s` (so the arcs from `J(ta)` live on a
  maximal interval `[ta, t♯)` or on `[ta, tb]`); if `|h_ξ| ≤ 1/4` on every arc from `J(ta)`, an arc exists on all
  of `[ta, tb]`.

The flow: `γ : ℝ × ℝ → ℂ` with `IsCDF I γ` (`I` open, `[ta, tb] ⊆ I`). A graph arc at the single time `ta` is
`GraphArc γ C ta ta (fun _ => a) (fun _ => b)`.
-/

open Set Real CWFlow.Curve

noncomputable section

namespace CWFlow.Hairclip.Gauge

/-- **Lemma O1** (author_items l.131–132). The graph function of a graph arc on `[ta, tb]`, in cylinder units
(`x = ξ/L`, time `(t − ta)/L⁴`), is `C^∞` on `[0, (tb − ta)/L⁴] × [−X, X]` and solves
`h_τ = −∂_x(a(h_x) h_xxx + b(h_x) h_xx²)` there. -/
def graphGauge_statement : Prop :=
  ∀ (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (C : Cyl) (ta tb : ℝ) (um up : ℝ → ℝ),
    IsCDF I γ → Icc ta tb ⊆ I → ta < tb → GraphArc γ C ta tb um up →
      LemmaO.GraphCDF C.X ((tb - ta) / C.L ^ 4) (graphFn γ C ta um up)

/-- **Lemma O2, uniqueness** (l.134 "unique graph arc"): two graph arcs on `[ta, tb]` with the same `J(ta)`
coincide. -/
def arcUnique_statement : Prop :=
  ∀ (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (C : Cyl) (ta tb : ℝ) (um up um' up' : ℝ → ℝ),
    IsCDF I γ → Icc ta tb ⊆ I → GraphArc γ C ta tb um up → GraphArc γ C ta tb um' up' →
      um ta = um' ta → up ta = up' ta → ∀ t ∈ Icc ta tb, um t = um' t ∧ up t = up' t

/-- **Lemma O2, extension** (l.134 "maximal interval [ta, t♯) or [ta, tb]"; l.136 "they continue uniquely and
smoothly, and positivity … is an open condition"): a graph arc on `[ta, s]` with `s < tb` extends to a graph arc
on `[ta, s']` for some `s' ∈ (s, tb]`. With `s = ta` this is short-time existence from a graph arc at time `ta`. -/
def arcExtend_statement : Prop :=
  ∀ (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (C : Cyl) (ta s tb : ℝ) (um up : ℝ → ℝ),
    IsCDF I γ → Icc ta tb ⊆ I → ta ≤ s → s < tb → GraphArc γ C ta s um up →
      ∃ s' ∈ Ioc s tb, ∃ um' up' : ℝ → ℝ, GraphArc γ C ta s' um' up' ∧
        ∀ t ∈ Icc ta s, um' t = um t ∧ up' t = up t

/-- **Lemma O2, persistence** (l.134–136): let `J(ta) = [a, b]` be a graph arc at time `ta`. If every graph arc
from `J(ta)` on a sub-interval `[ta, s] ⊆ [ta, tb]` has `|h_ξ| ≤ 1/4` (in cylinder units, `|∂_x h| ≤ 1/4`, the
slope bound of Lemma O's (A)) on its interval of existence, then there is a graph arc from `J(ta)` on all of
`[ta, tb]`. -/
def arcPersist_statement : Prop :=
  ∀ (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (C : Cyl) (ta tb a b : ℝ),
    IsCDF I γ → Icc ta tb ⊆ I → ta ≤ tb → GraphArc γ C ta ta (fun _ => a) (fun _ => b) →
      (∀ s ∈ Icc ta tb, ∀ um up : ℝ → ℝ, GraphArc γ C ta s um up → um ta = a → up ta = b →
        ∀ τ ∈ Icc 0 ((s - ta) / C.L ^ 4), ∀ x ∈ Icc (-C.X) C.X,
          |LemmaO.dx C.X (graphFn γ C ta um up) 1 τ x| ≤ 1 / 4) →
      ∃ um up : ℝ → ℝ, GraphArc γ C ta tb um up ∧ um ta = a ∧ up ta = b

end CWFlow.Hairclip.Gauge
