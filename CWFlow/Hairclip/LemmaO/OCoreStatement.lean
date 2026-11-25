import CWFlow.Hairclip.LemmaO.OStatement

/-!
# Lemma O: the core statement consumed by step 3 (WP-4, review R1 item 2.1)

`lemmaO_statement` (`OStatement.lean`, WP-1, not edited) bundles four conclusions. Step 3 consumes only the
derivative bounds `|g_x| ≤ C₁√t`, `|g_xx| ≤ C₂√t` on `[-1, 1]` and `∫_{-1}^{1} g_xxx² ≤ C₃ t`
(`author_items.tex:158`: "`H`, `C₀` … play no role"; `v44/bootstrap_v44.tex:41, 63`; `continuation_v44.tex:38–44`).
The first conjunct `|g| ≤ C₀√t` and the mean bound behind it (`mean_statement`) are part of the paper's Theorem O
but not of the critical path. `lemmaO_core_statement` is exactly the derivative part, with the same hypotheses and
the same constants; `lemmaO_core_of_lemmaO` shows that it is implied by the full statement (so it is not a new
claim, only a smaller one).

**How the statement is applied (R1 item 2.3).** `GraphCDF` and hypothesis (A) are imposed on the *closed* time
interval `[0, t₁]`, while the flow is smooth only on half-open intervals `[t₁ᴴ, T)`. This is harmless because
`C₁, C₂, C₃` do not depend on `t₁` (only `C₀` does): the lemma is applied on every closed sub-interval
`[s, s + t₁′] ⊂ [t₁ᴴ, T)`, and the bounds hold uniformly. Here `t₁` is a *duration in cylinder units* (the time
variable of the rescaled graph `h`), not the hand-off time `t₁` of step 4.
-/

open Set Real MeasureTheory

noncomputable section

namespace CWFlow.Hairclip.LemmaO

/-- **Theorem O, core part** (`lemmaO.tex` Theorem 1 l.29–33 without the `C₀` conjunct; cylinder form
`lemmaO_v2.tex` l.18–24; `κ` of `lemmaO_v32.tex` l.11): under `OHyp` and for every `Cs ≥ C_*` (`CsBound`), for
`t ∈ [0, t₁]` and `|x| ≤ 1`: `|h_x − h_{0,x}| ≤ C₁√t`, `|h_xx − h_{0,xx}| ≤ C₂√t`, and
`∫_{-1}^{1} (h_xxx − h_{0,xxx})² ≤ C₃ t`. The constants `C₁ Cs, C₂ Cs, C₃ Cs` do not depend on `t₁`. -/
def lemmaO_core_statement : Prop :=
  ∀ (P : Params) (t₁ Cs : ℝ) (h : ℝ × ℝ → ℝ), OHyp P t₁ h → P.CsBound Cs → ∀ t ∈ Icc 0 t₁,
    (∀ x ∈ Icc (-1 : ℝ) 1,
        |dx P.X h 1 t x - dx P.X h 1 0 x| ≤ P.C1 Cs * √t ∧
        |dx P.X h 2 t x - dx P.X h 2 0 x| ≤ P.C2 Cs * √t) ∧
      ∫ x in (-1 : ℝ)..1, (dx P.X h 3 t x - dx P.X h 3 0 x) ^ 2 ≤ P.C3 Cs * t

/-- The full Theorem O implies the core part (the core is a sub-conjunction, same hypotheses and constants). -/
theorem lemmaO_core_of_lemmaO (H : lemmaO_statement) : lemmaO_core_statement := by
  intro P t₁ Cs h hO hCs t ht
  obtain ⟨hpt, hint⟩ := H P t₁ Cs h hO hCs t ht
  exact ⟨fun x hx => ⟨(hpt x hx).2.1, (hpt x hx).2.2⟩, hint⟩

/-- `CsBound` is upward closed: every statement "for all `Cs` with `CsBound Cs`" covers every `Cs ≥ C_*`. -/
theorem Params.CsBound.mono {P : Params} {Cs Cs' : ℝ} (h : P.CsBound Cs) (hle : Cs ≤ Cs') : P.CsBound Cs' :=
  fun u hu => (h u hu).trans (by linarith)

end CWFlow.Hairclip.LemmaO
