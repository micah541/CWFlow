import CWFlow.Hairclip.DefsChart

/-!
# WP-8, statement: the graph function `u` of the tip chart is unique

`writeup/lean_plan/PLAN.md`, WP-8 ("Uniqueness of `u` under GS") and rule R5 (statements first).
Design record: `writeup/lean_wp/WP8/DEFS_DESIGN.md`.

Sources (`/home/claude/s1spec/writeup/lemmaU/bulk/fix27_texts_v44/`):

* `bootstrap_v44.tex:36`: "The verifier's `w = u − α ψ̂₃ − α² ĥ₂` is defined through it", i.e. through the `u` of (GS).
  For `w`, `E`, `E_I`, `Λ` to be functions of the curve, `u` must be determined by the curve.
* `U1_regularity_v44.tex:133` (proof of the graph lemma): "the local solutions agree on overlaps by uniqueness of
  `θ(x)`"; `GS_lemma_v44.tex:110`: `Ψ` is a local diffeomorphism where `|k u| < 1`.

The texts use the uniqueness without stating it. Statement here: two tip charts of the same curve over the same `S`
on `|x| ≤ X` whose parameter maps agree at `x = 0` (both send `0` to the tip) coincide, provided one of them satisfies
`|k u| < 1` (true under (GS), where `|k u| ≤ ½`, and under (GS°)). `S₁` is not embedded, so `Ψ` is not globally
injective and the base point `θ₁(0) = θ₂(0)` cannot be dropped (`DEFS_DESIGN.md`, ambiguity A2).
-/

namespace CWFlow.Hairclip

namespace Step3

open Set

/-- **WP-8 statement: uniqueness of the tip chart.** -/
def tipChart_unique_statement : Prop :=
  ∀ (S : Shrinker) (c : ℝ → ℂ) (X : ℝ) (u₁ θ₁ u₂ θ₂ : ℝ → ℝ),
    IsTipChart S c X u₁ θ₁ → IsTipChart S c X u₂ θ₂ → θ₁ 0 = θ₂ 0 →
    (∀ x ∈ Icc (-X) X, |S.k x * u₁ x| < 1) →
    ∀ x ∈ Icc (-X) X, θ₁ x = θ₂ x ∧ u₁ x = u₂ x

end Step3

end CWFlow.Hairclip
