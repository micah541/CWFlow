import CWFlow.Hairclip.Prelude

/-!
# WP-17, statement: the level-0 energy identity `½ d/dτ V₀² = ⟨v, v_τ⟩_W`

`writeup/lean_plan/PLAN.md`, WP-17 (K5). Source: `writeup/lemmaU/bulk/fix27_texts_v44/ei_lemma_v4c_v44.tex:72–77`
(section "Energy identities", first identity) and `U1_regularity_v44.tex`, Theorem U-1 (b) and its proof
(Lemma `U:lem:leib`, "differentiation"). Definitions as in `fix5/ei_spec/EI_SPEC.md` §1 (lines 46–48):
`g = w′`, `v = ζ g`, `V_j = ‖v^{(j)}‖_W` in `L²(W dx)` on `[10.25, 60]`.

The identity needs no PDE: only that `g` and `g_τ := ∂_τ g` are continuous on the closed rectangle
`[τ_a, τ_b] × [a, b]` and that `τ ↦ g(τ, x)` has derivative `g_τ(τ, x)` for `τ` in the open interval; the weight `W` and
the cutoff `ζ` need only be continuous on `[a, b]`. Then `V₀²(τ) = ∫_a^b W v²` has, at every `τ ∈ [τ_a, τ_b]`
(one-sided at the ends), derivative `2⟨v, v_τ⟩_W` with `v_τ = ζ g_τ`, and that derivative is continuous on
`[τ_a, τ_b]`: `V₀²` is `C¹` there. (At level 0 there is no integration by parts and so no boundary term; the boundary
terms of the text concern the level-2 identity `½ d/dτ V₂² = ⟨D₂v, v_τ⟩_W`, which is not part of this package.)

The chart function is `g : ℝ × ℝ → ℝ`, `(τ, x) ↦ g(τ, x)` (PLAN R4, "chart function"); in K5 it is `g = ∂ₓ w` for the
verifier's `w = u − α ψ̂₃ − α² ĥ₂`, and U-1 (a) supplies the hypotheses on `[τ₁, τ'] × [10.25, 60]`.
-/

namespace CWFlow.Hairclip

open Set intervalIntegral

/-- `V₀²(τ) = ∫_a^b W(x) v(τ,x)² dx` with `v = ζ g` (`EI_SPEC.md` §1: `V₀ = ‖v‖_W` on `[a, b] = [10.25, 60]`). -/
noncomputable def V0sq (W ζ : ℝ → ℝ) (g : ℝ × ℝ → ℝ) (a b τ : ℝ) : ℝ :=
  ∫ x in a..b, W x * (ζ x * g (τ, x)) ^ 2

/-- `⟨v, v_τ⟩_W(τ) = ∫_a^b W(x) v(τ,x) v_τ(τ,x) dx` with `v = ζ g`, `v_τ = ζ g_τ` (`ei_lemma_v4c_v44.tex:74`). -/
noncomputable def V0pair (W ζ : ℝ → ℝ) (g gτ : ℝ × ℝ → ℝ) (a b τ : ℝ) : ℝ :=
  ∫ x in a..b, W x * (ζ x * g (τ, x)) * (ζ x * gτ (τ, x))

/-- **WP-17 statement** (`ei_lemma_v4c_v44.tex:74`, first identity; Theorem U-1 (b)): `V₀²` is `C¹` on `[τ_a, τ_b]`
and `½ d/dτ V₀² = ⟨v, v_τ⟩_W` at every `τ ∈ [τ_a, τ_b]` (derivative within `[τ_a, τ_b]`, i.e. one-sided at the ends). -/
def energyV0_identity_statement : Prop :=
  ∀ (W ζ : ℝ → ℝ) (g gτ : ℝ × ℝ → ℝ) (a b τa τb : ℝ), a ≤ b →
    ContinuousOn W (Icc a b) → ContinuousOn ζ (Icc a b) →
    ContinuousOn g (Icc τa τb ×ˢ Icc a b) → ContinuousOn gτ (Icc τa τb ×ˢ Icc a b) →
    (∀ x ∈ Icc a b, ∀ τ ∈ Ioo τa τb, HasDerivAt (fun s => g (s, x)) (gτ (τ, x)) τ) →
    (∀ τ ∈ Icc τa τb,
        HasDerivWithinAt (V0sq W ζ g a b) (2 * V0pair W ζ g gτ a b τ) (Icc τa τb) τ) ∧
      ContinuousOn (V0pair W ζ g gτ a b) (Icc τa τb)

end CWFlow.Hairclip
