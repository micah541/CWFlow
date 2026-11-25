import CWFlow.Hairclip.NormalChartStatement
import CWFlow.Hairclip.EnergyV0Statement

/-!
# K5 join, statement: `½ d/dτ V₀² = ⟨v, ζ(Lw + Φ_F + N(w) + M)′⟩_W` for the Lean flow's chart function

`writeup/lean_plan/PLAN.md`, K5 kill rule ("WP-14 to 17 compiled and joined"). Records: `writeup/lean_wp/K5/`.
Sources: `v44/ei_lemma_v4c_v44.tex:62–77` (the `w`-equation `w_τ = Lw + Φ_F + N(w) + M` and the first energy identity
`½ d/dτ V₀² = ⟨v, v_τ⟩_W`, `v = ζ g`, `g = w′`, on `[10.25, 60]`); `v44/U1_regularity_v44.tex:130–186` (Lemma
`U:lem:graph`, the frame ODE `U:eq:ode`, Theorem U-1 (a), (b)). `v44/` = `writeup/lemmaU/bulk/fix27_texts_v44/`.

The statement chains, without restating them:

* WP-14 (`RescaledFrameStatement`): the flow `γ` with `IsCDF I γ`, the rescaled curve `frameCurve γ t λ ξ`, and the frame
  ODE `t′ = λ⁴`, `λ′ = −(¼ − a)λ`, `ξ′ = −λ b` (the text's `b`, `U1_regularity_v44.tex:137`);
* WP-15 (`NormalChartStatement`): normal coordinates `(X, N)` of the rescaled curve on an open `V` (`NormalCoords`, the
  hypothesis WP-15 leaves open: gluing of the local normal coordinates along the arc), a monotone parameter arc
  (`Chart.MonoArc`) inside `V`, and the chart function `u = chartU X N um up`;
* WP-8 (`DefsEnergy`): `w = wOf D α u = u − αψ̂₃ − α²ĥ₂`, `v = vOf w = ζ w′`, `V₀² = VSq w 0 = ∫_{10.25}^{60} W v²`;
* WP-16 (`GraphOpStatement`): the right side `Lw + Φ_F + N(w) + M` (`LAt`, `PhiF`, `NAt`, `MAt`);
* WP-17 (`EnergyV0Statement`): the level-0 energy identity.

**Sign of `b`.** WP-16's `M` (`MAt`, `EI_SPEC.md` §2.1) is written with the graph-equation parameter
`b_graph = −b_frame` (`WP16_REPORT.md`, "Discrepancy found"). The headline below keeps the text's frame ODE
`ξ′ = −λ b` and therefore puts `−b` into `M`: `MAt … (a τ) (−b τ) …`. The corollary statement
`k5_join_graphSign_statement` is the same theorem written with `b_graph := −b`, i.e. with frame ODE `ξ′ = λ b_graph` and
`M` containing `+b_graph`, which is the literal form of `ei_lemma_v4c_v44.tex:64`.

**Interval.** The identity is stated on a compact time interval `[τa, τb]` strictly inside the chart's time interval
`(ta, tb)` and for `x ∈ [10.25, 60]` strictly inside the chart's `x`-range `(A, B)`. The paper's chart is on
`[−60, 60]` and is extended past `±60` by Lemma `GS:lem:open` of `GS_lemma_v44.tex` ("`X(P₀, ·)` maps … onto an
interval containing `[−60 − ε′, 60 + ε′]`"); see `K5_REPORT.md` for the open-hypothesis list.
-/

open Set
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace CWFlow.Hairclip

namespace K5

open CWFlow.Curve Chart GraphOp NormalChart

/-- `w(τ, ·) = u(τ, ·) − α(τ) ψ̂₃ − α(τ)² ĥ₂` for a chart function `u` and an amplitude path `α` (WP-8 `wOf`). -/
def wPath (D : Step3.SlowData) (α : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (τ : ℝ) : ℝ → ℝ :=
  Step3.wOf D (α τ) fun y => u (τ, y)

/-- The right side `Lw + Φ_F + N(w) + M` of the `w`-equation at time `τ` (`ei_lemma_v4c_v44.tex:64`; WP-16 `LAt`,
`PhiF`, `NAt`, `MAt`). The argument `bg` is the parameter that multiplies `ψ₂` and `B₁` in `M`, i.e. the
graph-equation `b`. -/
def wRHS (S : Shrinker) (D : Step3.SlowData) (α a bg β : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (τ : ℝ) : ℝ → ℝ :=
  fun y => LAt S (wPath D α u τ) y + PhiF S D (α τ) y + NAt S D (α τ) (wPath D α u τ) y
    + MAt S D (α τ) (a τ) (bg τ) (β τ) (fun y' => u (τ, y')) y

/-- `⟨v, ζ (Lw + Φ_F + N(w) + M)′⟩_W = ∫_{10.25}^{60} W v ζ (Lw + Φ_F + N(w) + M)′` (`ei_lemma_v4c_v44.tex:74`, with
`v_τ = ζ g_τ`, `g_τ = ∂ₓ w_τ`). -/
def pairRHS (S : Shrinker) (D : Step3.SlowData) (α a bg β : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ x in Step3.xIR0..Step3.xOR1,
    Step3.wW x * Step3.vOf (wPath D α u τ) x * (Step3.zeta x * deriv (wRHS S D α a bg β u τ) x)

/-- **K5 join** (`ei_lemma_v4c_v44.tex:64, 74`; Theorem U-1 (a), (b)). For a curve diffusion flow `γ`, a frame path
`(t, λ, ξ, α)` solving the frame ODE with modulation functions `(a, b, β)` on `[τa, τb]`, normal coordinates `(X, N)`
of the rescaled curve `Γ = (γ(t(τ), ·) − ξ)/λ` on an open `V` containing a monotone parameter arc over `[A, B]` for
`τ ∈ [ta, tb]`, with `[τa, τb] ⊂ (ta, tb)`, `[10.25, 60] ⊂ (A, B)` and `1 − k u ≠ 0` on the chart, the chart function
`u = chartU X N um up` and `w = u − αψ̂₃ − α²ĥ₂` satisfy: `τ ↦ V₀²(w(τ))` has, at every `τ ∈ [τa, τb]` (within
`[τa, τb]`), the derivative `2⟨v, ζ (Lw + Φ_F + N(w) + M)′⟩_W`, `M` taken with `b_graph = −b`, and this derivative is
continuous on `[τa, τb]` (`V₀²` is `C¹`). -/
def k5_join_statement : Prop :=
  ∀ (S : Shrinker) (D : Step3.SlowData) (I : Set ℝ) (γ : ℝ × ℝ → ℂ), IsCDF I γ →
  ∀ (t lam xi a b α β : ℝ → ℝ) (X N : ℝ × ℝ → ℝ) (V : Set (ℝ × ℝ)) (A B ta tb τa τb : ℝ)
    (um up : ℝ → ℝ),
    -- the frame path (WP-14) and the amplitude ODE `α′ = λ̃α + β` (WP-16), on `[τa, τb]`
    (∀ τ ∈ Icc τa τb, t τ ∈ I ∧ 0 < lam τ ∧ HasDerivAt t (lam τ ^ 4) τ ∧
      HasDerivAt lam (-(1 / 4 - a τ) * lam τ) τ ∧ HasDerivAt xi (-(lam τ * b τ)) τ ∧
      HasDerivAt α (D.lamt * α τ + β τ) τ) →
    ContinuousOn β (Icc τa τb) →
    -- the normal-graph chart (WP-15)
    NormalCoords S (frameCurve γ t lam xi) X N V →
    MonoArc X A B ta tb um up →
    (∀ τ ∈ Icc ta tb, ∀ θ ∈ Icc (um τ) (up τ), (τ, θ) ∈ V) →
    ta < τa → τb < tb → A < Step3.xIR0 → Step3.xOR1 < B →
    (∀ τ ∈ Icc τa τb, ∀ x ∈ Ioo A B, alG (S.k x) (chartU X N um up (τ, x)) ≠ 0) →
      (∀ τ ∈ Icc τa τb,
        HasDerivWithinAt (fun σ => Step3.VSq (wPath D α (chartU X N um up) σ) 0)
          (2 * pairRHS S D α a (fun σ => -b σ) β (chartU X N um up) τ) (Icc τa τb) τ) ∧
      ContinuousOn (pairRHS S D α a (fun σ => -b σ) β (chartU X N um up)) (Icc τa τb)

/-- **K5 join, graph sign** (the literal form of `ei_lemma_v4c_v44.tex:64`): the same as `k5_join_statement` with the
graph-equation parameter `b_graph`, i.e. frame ODE `ξ′ = λ b_graph` (`= −λ b_frame`) and `M` containing `+b_graph`. -/
def k5_join_graphSign_statement : Prop :=
  ∀ (S : Shrinker) (D : Step3.SlowData) (I : Set ℝ) (γ : ℝ × ℝ → ℂ), IsCDF I γ →
  ∀ (t lam xi a bg α β : ℝ → ℝ) (X N : ℝ × ℝ → ℝ) (V : Set (ℝ × ℝ)) (A B ta tb τa τb : ℝ)
    (um up : ℝ → ℝ),
    (∀ τ ∈ Icc τa τb, t τ ∈ I ∧ 0 < lam τ ∧ HasDerivAt t (lam τ ^ 4) τ ∧
      HasDerivAt lam (-(1 / 4 - a τ) * lam τ) τ ∧ HasDerivAt xi (lam τ * bg τ) τ ∧
      HasDerivAt α (D.lamt * α τ + β τ) τ) →
    ContinuousOn β (Icc τa τb) →
    NormalCoords S (frameCurve γ t lam xi) X N V →
    MonoArc X A B ta tb um up →
    (∀ τ ∈ Icc ta tb, ∀ θ ∈ Icc (um τ) (up τ), (τ, θ) ∈ V) →
    ta < τa → τb < tb → A < Step3.xIR0 → Step3.xOR1 < B →
    (∀ τ ∈ Icc τa τb, ∀ x ∈ Ioo A B, alG (S.k x) (chartU X N um up (τ, x)) ≠ 0) →
      (∀ τ ∈ Icc τa τb,
        HasDerivWithinAt (fun σ => Step3.VSq (wPath D α (chartU X N um up) σ) 0)
          (2 * pairRHS S D α a bg β (chartU X N um up) τ) (Icc τa τb) τ) ∧
      ContinuousOn (pairRHS S D α a bg β (chartU X N um up)) (Icc τa τb)

end K5

end CWFlow.Hairclip
