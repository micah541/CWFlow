import CWFlow.Hairclip.P3.Main

/-!
# WP-27b (review RC4 F-7, optional): the dependence clause in the text's `T − t₀` form

`author_items.tex` l.56: the bound on `∂_s^m κ` depends only on `m, J, a, b, Σ, K, E, T − t₀` and `h(t₀, ·)`.
`P3_uniform_statement` fixes `t₀` and `T`; here one constant serves every `t₀` with the same duration `τ = T − t₀`
and the same initial slice `h(t₀, ·) = h₀` on `[a, b]`. Same proof (`phi_bound0` with `T := τ` and the time shift).
-/

open Set Real Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.P3

/-- **Proposition 1, dependence clause, `T − t₀` form** (l.56). -/
def P3_uniform_shift_statement : Prop :=
  ∀ (a b Sg K E τ : ℝ) (h₀ : ℝ → ℝ) (c d : ℝ), a < c → c ≤ d → d < b → ∀ m : ℕ, ∃ C : ℝ,
    ∀ (t0 : ℝ) (h : ℝ × ℝ → ℝ), P3Hyp a b t0 (t0 + τ) Sg K E h → (∀ x ∈ Icc a b, h (t0, x) = h₀ x) →
      ∀ t ∈ Ico t0 (t0 + τ), ∀ x ∈ Icc c d, |phi a b h m t x| ≤ C

theorem P3_uniform_shift_holds : P3_uniform_shift_statement := by
  intro a b Sg K E τ h₀ c d hac hcd hdb m
  obtain ⟨C, hC⟩ := phi_bound0 (T := τ) (Sg := Sg) (K := K) (E := E) (h₀ := h₀) m hac hcd hdb
  refine ⟨C, fun t₀ h H hinit t ht x hx => ?_⟩
  have H' := H.shift
  rw [show t₀ + τ - t₀ = τ by ring] at H'
  have := hC (shift t₀ h) ⟨H', fun y hy => by simp only [shift, zero_add]; exact hinit y hy⟩
    (t - t₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x hx
  rwa [phi_shift, sub_add_cancel] at this

/-- It implies the fixed-`(t₀, T)` form `P3_uniform_statement` (take `τ = T − t₀`). -/
example : P3_uniform_statement := by
  intro a b t₀ T Sg K E h₀ c d hac hcd hdb m
  obtain ⟨C, hC⟩ := P3_uniform_shift_holds a b Sg K E (T - t₀) h₀ c d hac hcd hdb m
  refine ⟨C, fun h H hinit t ht x hx => ?_⟩
  have e : t₀ + (T - t₀) = T := by ring
  exact hC t₀ h (by rwa [e]) hinit t (by rwa [e]) x hx

set_option pp.parens true in
#print P3_uniform_shift_statement

/-- info: 'CWFlow.Hairclip.P3.P3_uniform_shift_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms P3_uniform_shift_holds

end CWFlow.Hairclip.P3
