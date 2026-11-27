import CWFlow.Hairclip.K5JoinStatement
import CWFlow.Hairclip.DefsChart

/-!
# WP-15b, statement: the K5 join with its geometric hypotheses discharged

`writeup/lean_wp/K5_VERDICT/K5_VERDICT.md`, condition C1 ("close H1/H1′/H2–H4 and the joint chart"); records
`writeup/lean_wp/WP15b/`. Same conclusion as `k5_join_statement` (`K5JoinStatement.lean`): for the chart function `u`,
`τ ↦ V₀²(w(τ))` is `C¹` on `[τa, τb]` with `½ d/dτ V₀² = ⟨v, ζ(Lw + Φ_F + N(w) + M)′⟩_W`
(`v44/ei_lemma_v4c_v44.tex:64, 74`; Theorem U-1 (a), (b) of `v44/U1_regularity_v44.tex`).
`v44/` = `writeup/lemmaU/bulk/fix27_texts_v44/`.

What changed against `k5_join_statement` (hypothesis numbering of `K5_REPORT.md`):

* **H1, H2, H3 removed.** No normal coordinates `(X, N)`, no `MonoArc`, no chart past `x = 60`. Instead the chart
  function `u` is characterised as the texts characterise it: for every `τ ∈ [τa, τb]`, `u(τ, ·)` is the graph function
  of a tip chart of the rescaled curve `Γ_{P(τ)}` on `|x| ≤ X_S = 60` with tip parameter `θ_tip` and `|k u| < 1`
  (the part of (GS°) at `P(τ)` that is used, `U1_regularity_v44.tex:125`, `GS_lemma_v44.tex:40`; the bound
  `|u′| < 2` is not needed). (GS) on `[τ₁, τ′]` is what the bootstrap proves (`GS_lemma_v44.tex`, Lemma
  `GS:lem:boot`). The identity holds for *every* such `u`; by WP-8 `tipChart_unique` it is unique on `|x| ≤ 60`, and the
  identity does not see `u` outside `|x| ≤ 60` (`ζ(60) = 0`). The lift of the arc through the local diffeomorphism `Ψ`
  (no tube injectivity, `S₁` self-crosses) is proved in `Lift/TipLift.lean`.
* **H1′ removed.** The modulation functions are `a = Aa(P)`, `b = Ab(P)`, `β = Aβ(P)` with `Aa, Ab, Aβ` `C^∞` on an
  open `𝒪 ⊆ ℝ⁴` (Proposition (P2′)(a) of `U1_regularity_v44.tex` [hand in the paper]); the smoothness of the path in
  `τ` is then proved (ODE bootstrap, `Lift/PathSmooth.lean`), not assumed.
* **H4 removed.** The frame ODE is required on the closed `[τa, τb]` only, with one-sided derivatives at the ends
  ((P2′)(b): a `C¹` solution from `τ₁`); the path is extended past both ends by the local existence theorem.
* **H5, H6 (β continuous) removed**: `1 − k u ≠ 0` follows from `|k u| < 1`, and `β = Aβ(P)` is continuous.
* Kept: H7 (`IsCDF I γ`, `t(τ) ∈ I`), H8 (`SlowData`), H9 (`Shrinker`), `λ > 0`, and `τa < τb`.

The sign convention of `b` is that of `k5_join_statement`: frame ODE `ξ′ = −λ b`, and `M` taken at `b_graph = −b`.
-/

open Set
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace CWFlow.Hairclip

namespace K5

open CWFlow.Curve Step3

/-- The frame point `P(τ) = (t, λ, ξ, α)(τ) ∈ ℝ⁴` of a path. -/
def framePt4 (t lam xi α : ℝ → ℝ) (τ : ℝ) : ℝ × ℝ × ℝ × ℝ := (t τ, lam τ, xi τ, α τ)

/-- **K5 join, version 2** (`ei_lemma_v4c_v44.tex:64, 74`; Theorem U-1 (a), (b)). For a curve diffusion flow `γ`,
`C^∞` modulation functions `Aa, Ab, Aβ` on an open `𝒪 ⊆ ℝ⁴`, a frame path `P = (t, λ, ξ, α)` in `𝒪` solving
`t′ = λ⁴`, `λ′ = −(¼ − a)λ`, `ξ′ = −λb`, `α′ = λ̃α + β` with `(a, b, β) = (Aa, Ab, Aβ)(P)` on `[τa, τb]` (one-sided
at the ends), and any `u` such that `u(τ, ·)` is the graph function of a tip chart of `Γ_{P(τ)}` on `|x| ≤ 60` with
tip parameter `θ_tip` and `|k u| < 1` for every `τ ∈ [τa, τb]`: `τ ↦ V₀²(w(τ))`, `w = u − αψ̂₃ − α²ĥ₂`, has at every
`τ ∈ [τa, τb]` (within `[τa, τb]`) the derivative `2⟨v, ζ(Lw + Φ_F + N(w) + M)′⟩_W` (`M` at `b_graph = −b`), and this
derivative is continuous on `[τa, τb]`. -/
def k5_join_v2_statement : Prop :=
  ∀ (S : Shrinker) (D : Step3.SlowData) (I : Set ℝ) (γ : ℝ × ℝ → ℂ), IsCDF I γ →
  ∀ (𝒪 : Set (ℝ × ℝ × ℝ × ℝ)) (Aa Ab Aβ : ℝ × ℝ × ℝ × ℝ → ℝ), IsOpen 𝒪 →
    ContDiffOn ℝ ∞ Aa 𝒪 → ContDiffOn ℝ ∞ Ab 𝒪 → ContDiffOn ℝ ∞ Aβ 𝒪 →
  ∀ (t lam xi α : ℝ → ℝ) (τa τb θtip : ℝ) (u : ℝ × ℝ → ℝ), τa < τb →
    -- the frame path and the modulation ODE on `[τa, τb]` (Proposition (P2′))
    (∀ τ ∈ Icc τa τb, framePt4 t lam xi α τ ∈ 𝒪 ∧ t τ ∈ I ∧ 0 < lam τ ∧
      HasDerivWithinAt t (lam τ ^ 4) (Icc τa τb) τ ∧
      HasDerivWithinAt lam (-(1 / 4 - Aa (framePt4 t lam xi α τ)) * lam τ) (Icc τa τb) τ ∧
      HasDerivWithinAt xi (-(lam τ * Ab (framePt4 t lam xi α τ))) (Icc τa τb) τ ∧
      HasDerivWithinAt α (D.lamt * α τ + Aβ (framePt4 t lam xi α τ)) (Icc τa τb) τ) →
    -- `u(τ, ·)` is the graph function of the tip chart of `Γ_{P(τ)}` ((GS°) at `P(τ)`)
    (∀ τ ∈ Icc τa τb, ∃ θ : ℝ → ℝ,
      IsTipChart S (fun θ' => frameCurve γ t lam xi (τ, θ')) XS (fun x => u (τ, x)) θ ∧ θ 0 = θtip ∧
      ∀ x ∈ Icc (-XS) XS, |S.k x * u (τ, x)| < 1) →
      (∀ τ ∈ Icc τa τb,
        HasDerivWithinAt (fun σ => VSq (wPath D α u σ) 0)
          (2 * pairRHS S D α (fun σ => Aa (framePt4 t lam xi α σ)) (fun σ => -Ab (framePt4 t lam xi α σ))
            (fun σ => Aβ (framePt4 t lam xi α σ)) u τ) (Icc τa τb) τ) ∧
      ContinuousOn (pairRHS S D α (fun σ => Aa (framePt4 t lam xi α σ)) (fun σ => -Ab (framePt4 t lam xi α σ))
        (fun σ => Aβ (framePt4 t lam xi α σ)) u) (Icc τa τb)

/-- **K5 join, version 2, from (GS°)** (the form of `U1_regularity_v44.tex:125`, `GS_lemma_v44.tex:40`). The same,
with the hypothesis "(GS°) holds at `P(τ)` for every `τ ∈ [τa, τb]`" (`Step3.GSoAt`, WP-8), and the conclusion for
*the* graph function: there is `u` such that for every `τ ∈ [τa, τb]` every tip chart of `Γ_{P(τ)}` on `|x| ≤ 60`
with tip parameter `θ_tip` has graph function `u(τ, ·)` there, and `u` satisfies the energy identity. -/
def k5_join_v2_GSo_statement : Prop :=
  ∀ (S : Shrinker) (D : Step3.SlowData) (I : Set ℝ) (γ : ℝ × ℝ → ℂ), IsCDF I γ →
  ∀ (𝒪 : Set (ℝ × ℝ × ℝ × ℝ)) (Aa Ab Aβ : ℝ × ℝ × ℝ × ℝ → ℝ), IsOpen 𝒪 →
    ContDiffOn ℝ ∞ Aa 𝒪 → ContDiffOn ℝ ∞ Ab 𝒪 → ContDiffOn ℝ ∞ Aβ 𝒪 →
  ∀ (t lam xi α : ℝ → ℝ) (τa τb θtip : ℝ), τa < τb →
    (∀ τ ∈ Icc τa τb, framePt4 t lam xi α τ ∈ 𝒪 ∧ t τ ∈ I ∧ 0 < lam τ ∧
      HasDerivWithinAt t (lam τ ^ 4) (Icc τa τb) τ ∧
      HasDerivWithinAt lam (-(1 / 4 - Aa (framePt4 t lam xi α τ)) * lam τ) (Icc τa τb) τ ∧
      HasDerivWithinAt xi (-(lam τ * Ab (framePt4 t lam xi α τ))) (Icc τa τb) τ ∧
      HasDerivWithinAt α (D.lamt * α τ + Aβ (framePt4 t lam xi α τ)) (Icc τa τb) τ) →
    (∀ τ ∈ Icc τa τb, GSoAt S γ θtip ⟨t τ, lam τ, xi τ, α τ⟩) →
      ∃ u : ℝ × ℝ → ℝ,
        (∀ τ ∈ Icc τa τb, ∀ u' θ' : ℝ → ℝ,
          IsTipChart S (FramePt.curve ⟨t τ, lam τ, xi τ, α τ⟩ γ) XS u' θ' → θ' 0 = θtip →
            ∀ x ∈ Icc (-XS) XS, u' x = u (τ, x)) ∧
        (∀ τ ∈ Icc τa τb,
          HasDerivWithinAt (fun σ => VSq (wPath D α u σ) 0)
            (2 * pairRHS S D α (fun σ => Aa (framePt4 t lam xi α σ)) (fun σ => -Ab (framePt4 t lam xi α σ))
              (fun σ => Aβ (framePt4 t lam xi α σ)) u τ) (Icc τa τb) τ) ∧
        ContinuousOn (pairRHS S D α (fun σ => Aa (framePt4 t lam xi α σ)) (fun σ => -Ab (framePt4 t lam xi α σ))
          (fun σ => Aβ (framePt4 t lam xi α σ)) u) (Icc τa τb)

/-- **K5 join, version 2, graph sign** (the literal form of `ei_lemma_v4c_v44.tex:64`): `k5_join_v2_statement` with
the graph-equation parameter `b_graph = Abg(P)`, i.e. frame ODE `ξ′ = λ b_graph` (`= −λ b_frame`) and `M` containing
`+b_graph`. -/
def k5_join_v2_graphSign_statement : Prop :=
  ∀ (S : Shrinker) (D : Step3.SlowData) (I : Set ℝ) (γ : ℝ × ℝ → ℂ), IsCDF I γ →
  ∀ (𝒪 : Set (ℝ × ℝ × ℝ × ℝ)) (Aa Abg Aβ : ℝ × ℝ × ℝ × ℝ → ℝ), IsOpen 𝒪 →
    ContDiffOn ℝ ∞ Aa 𝒪 → ContDiffOn ℝ ∞ Abg 𝒪 → ContDiffOn ℝ ∞ Aβ 𝒪 →
  ∀ (t lam xi α : ℝ → ℝ) (τa τb θtip : ℝ) (u : ℝ × ℝ → ℝ), τa < τb →
    (∀ τ ∈ Icc τa τb, framePt4 t lam xi α τ ∈ 𝒪 ∧ t τ ∈ I ∧ 0 < lam τ ∧
      HasDerivWithinAt t (lam τ ^ 4) (Icc τa τb) τ ∧
      HasDerivWithinAt lam (-(1 / 4 - Aa (framePt4 t lam xi α τ)) * lam τ) (Icc τa τb) τ ∧
      HasDerivWithinAt xi (lam τ * Abg (framePt4 t lam xi α τ)) (Icc τa τb) τ ∧
      HasDerivWithinAt α (D.lamt * α τ + Aβ (framePt4 t lam xi α τ)) (Icc τa τb) τ) →
    (∀ τ ∈ Icc τa τb, ∃ θ : ℝ → ℝ,
      IsTipChart S (fun θ' => frameCurve γ t lam xi (τ, θ')) XS (fun x => u (τ, x)) θ ∧ θ 0 = θtip ∧
      ∀ x ∈ Icc (-XS) XS, |S.k x * u (τ, x)| < 1) →
      (∀ τ ∈ Icc τa τb,
        HasDerivWithinAt (fun σ => VSq (wPath D α u σ) 0)
          (2 * pairRHS S D α (fun σ => Aa (framePt4 t lam xi α σ)) (fun σ => Abg (framePt4 t lam xi α σ))
            (fun σ => Aβ (framePt4 t lam xi α σ)) u τ) (Icc τa τb) τ) ∧
      ContinuousOn (pairRHS S D α (fun σ => Aa (framePt4 t lam xi α σ)) (fun σ => Abg (framePt4 t lam xi α σ))
        (fun σ => Aβ (framePt4 t lam xi α σ)) u) (Icc τa τb)

end K5

end CWFlow.Hairclip
