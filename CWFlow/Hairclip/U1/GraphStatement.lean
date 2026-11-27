import CWFlow.Hairclip.U1.Defs

/-!
# WP-19-S: statement of Lemma `U:lem:graph` (the (GS°) part) and of Lemma `GS:lem:open`

`v44/U1_regularity_v44.tex:130–134` (Lemma "smooth dependence of the graph functions") and `v44/GS_lemma_v44.tex:107–111`
(Lemma "openness, with the endpoint"). Design: `writeup/lean_wp/WP19S/WP19S_DESIGN.md` §2, §5, §6 (N-1).

Reading (K5 condition C4, `lean_plan/PLAN_CORE_v2.md:120`):

* **The lift.** The chart is a tip chart `(u, θ)` (WP-8 `IsTipChart`): `θ` maps `[−60, 60]` into the parameter line of
  the curve and `Γ_P(θ(x)) = Ψ(x, u(x))`. The graph function is unique among tip charts with `θ(0) = θtip` and
  `|k u| < 1` (WP-8 `tipChart_unique`). `Ψ` is not inverted: it is not injective on any tube over `[−60, 60]`,
  because `S₁` self-crosses.
* **Uniform `ε′` past `±60`.** `𝒰` is `C^∞` on an *open* `V ⊇ 𝒪_GS × [−60, 60]`, so over every compact set of frame
  points the chart extends to `[−60 − ε′, 60 + ε′]` with one `ε′`.
* **Symmetry** (`SymAbout`) is a hypothesis: at nearby frame points the tip condition `θ(0) = θtip` holds because
  `Γ_P(θtip)` stays on the axis (finding N-1). The same symmetry gives evenness, `𝒰(P, −x) = 𝒰(P, x)`.

The ray-graph half of `U:lem:graph` ((G): `𝓗`, `f = ∂_y𝓗`) is not stated here; it belongs to WP-23-S (U-1 (d)).
-/

open Set Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.U1

open CWFlow.Curve Step3

/-- **Lemma `U:lem:graph`, (GS°) part, with `GS:lem:open`** (U1:131; GS:108, first sentence). For a curve diffusion
flow `γ` symmetric about `θtip`: the set `𝒪_GS` of `(t, λ, ξ)` (`t ∈ I`, `λ > 0`) at which (GS°) holds is open, and
there are an open `V ⊇ 𝒪_GS × [−60, 60]` and `𝒰`, `C^∞` on `V`, such that at every `(t, λ, ξ) ∈ 𝒪_GS` and for every
`α` each tip chart of `Γ_P` on `|x| ≤ 60` with `θ(0) = θtip` and `|k u| < 1` has graph function `𝒰((t, λ, ξ), ·)` on
`[−60, 60]`; and `𝒰` is even in `x` there. -/
def graphLemma_statement : Prop :=
  ∀ (S : Shrinker) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ), IsCDF I γ → SymAbout I γ θtip →
    IsOpen (OGS S I γ θtip) ∧
    ∃ (V : Set ((ℝ × ℝ × ℝ) × ℝ)) (𝒰 : (ℝ × ℝ × ℝ) × ℝ → ℝ),
      IsOpen V ∧ OGS S I γ θtip ×ˢ Icc (-XS) XS ⊆ V ∧ ContDiffOn ℝ ∞ 𝒰 V ∧
      (∀ q ∈ OGS S I γ θtip, ∀ (α : ℝ) (u' θ' : ℝ → ℝ),
        IsTipChart S (FramePt.curve ⟨q.1, q.2.1, q.2.2, α⟩ γ) XS u' θ' → θ' 0 = θtip →
        (∀ x ∈ Icc (-XS) XS, |S.k x * u' x| < 1) → ∀ x ∈ Icc (-XS) XS, u' x = 𝒰 (q, x)) ∧
      (∀ q ∈ OGS S I γ θtip, ∀ x ∈ Icc (-XS) XS, 𝒰 (q, -x) = 𝒰 (q, x))

/-- **(GS) with a gap is open** (U1:131 "the same holds for (GS) with a gap"; GS:108, second sentence): if (GS) holds
at `(t₀, λ₀, ξ₀)` with `sup|k u| ≤ c₁ < ½`, `sup|u′| ≤ c₂ < 1`, then (GS) holds at every `(t, λ, ξ)` near it. -/
def gsGap_open_statement : Prop :=
  ∀ (S : Shrinker) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ), IsCDF I γ → SymAbout I γ θtip →
  ∀ (c₁ c₂ : ℝ), c₁ < 1 / 2 → c₂ < 1 →
  ∀ q₀ : ℝ × ℝ × ℝ, q₀.1 ∈ I → 0 < q₀.2.1 →
    GSWith S (FramePt.curve ⟨q₀.1, q₀.2.1, q₀.2.2, 0⟩ γ) θtip XS c₁ c₂ →
      ∀ᶠ q in 𝓝 q₀, GS S (FramePt.curve ⟨q.1, q.2.1, q.2.2, 0⟩ γ) θtip

set_option pp.parens true in
#print graphLemma_statement

set_option pp.parens true in
#print gsGap_open_statement

end CWFlow.Hairclip.U1
