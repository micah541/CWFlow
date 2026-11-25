import CWFlow.Hairclip.LemmaO.OCore
import CWFlow.Hairclip.LemmaO.E1
import CWFlow.Hairclip.LemmaO.E3
import CWFlow.Hairclip.LemmaO.NumbersHeadline

/-!
# Theorem O, core part: proof, and the hair-clip instances (WP-4)

`lemmaO_core_holds : lemmaO_core_statement` from WP-2's `E1_holds`, WP-3's `E3_holds` and `lemmaO_core_of_E1_E3`.

Hair-clip instances with WP-5's kernel-checked constants (`lemmaO_numbers_cone`, `lemmaO_numbers_far`):
* cone family (`coneP`: `X = 3`, `M = 0.12`, `K₂ = K₃ = 0.18`, `w = 0.271`): `C₁ ≤ 18.70`, `C₂ ≤ 98.87`, `C₃ ≤ 3574`;
* far family v3.2 (`farP`: `X = 2`, `M = 0.15`, `K₂ = K₃ = 0.3`, `w = 17/125`): `C₁ ≤ 55.83`, `C₂ ≤ 486.39`,
  `C₃ ≤ 134945`.

How these are applied (R1 item 2.3): on every closed sub-interval of the flow's half-open time interval; the
bounds do not depend on the interval length `t₁` (a duration in cylinder units, not step 4's hand-off time).
-/

open Set Real MeasureTheory

noncomputable section

namespace CWFlow.Hairclip.LemmaO

/-- **Theorem O, core part** (what step 3 consumes), proved. -/
theorem lemmaO_core_holds : lemmaO_core_statement := lemmaO_core_of_E1_E3 E1_holds E3_holds

/-- Core statement with explicit numerical constants `c₁, c₂, c₃ ≥ C₁, C₂, C₃` at an admissible `Cs`. -/
theorem lemmaO_core_numeric {P : Params} {Cs c1 c2 c3 : ℝ} (hCs : P.CsBound Cs) (h1 : P.C1 Cs ≤ c1)
    (h2 : P.C2 Cs ≤ c2) (h3 : P.C3 Cs ≤ c3) :
    ∀ (t₁ : ℝ) (h : ℝ × ℝ → ℝ), OHyp P t₁ h → ∀ t ∈ Icc 0 t₁,
      (∀ x ∈ Icc (-1 : ℝ) 1,
          |dx P.X h 1 t x - dx P.X h 1 0 x| ≤ c1 * √t ∧ |dx P.X h 2 t x - dx P.X h 2 0 x| ≤ c2 * √t) ∧
        ∫ x in (-1 : ℝ)..1, (dx P.X h 3 t x - dx P.X h 3 0 x) ^ 2 ≤ c3 * t := by
  intro t₁ h hO t ht
  obtain ⟨hpt, hint⟩ := lemmaO_core_holds P t₁ Cs h hO hCs t ht
  refine ⟨fun x hx => ⟨(hpt x hx).1.trans (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)),
    (hpt x hx).2.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))⟩,
    hint.trans (mul_le_mul_of_nonneg_right h3 ht.1)⟩

/-- **Hair-clip cone instance** (`lemmaO_v32.tex` § "Near the S1 cone", `X = 3`): under `OHyp coneP`,
`|g_x| ≤ 18.70√t`, `|g_xx| ≤ 98.87√t` on `[-1, 1]`, `∫_{-1}^{1} g_xxx² ≤ 3574 t`. -/
theorem lemmaO_cone :
    ∀ (t₁ : ℝ) (h : ℝ × ℝ → ℝ), OHyp coneP t₁ h → ∀ t ∈ Icc 0 t₁,
      (∀ x ∈ Icc (-1 : ℝ) 1,
          |dx coneP.X h 1 t x - dx coneP.X h 1 0 x| ≤ 1870 / 100 * √t ∧
          |dx coneP.X h 2 t x - dx coneP.X h 2 0 x| ≤ 9887 / 100 * √t) ∧
        ∫ x in (-1 : ℝ)..1, (dx coneP.X h 3 t x - dx coneP.X h 3 0 x) ^ 2 ≤ 3574 * t :=
  lemmaO_core_numeric lemmaO_numbers_cone.1 lemmaO_numbers_cone.2.1 lemmaO_numbers_cone.2.2.1
    lemmaO_numbers_cone.2.2.2.1

/-- **Hair-clip far instance** (`lemmaO_v32.tex` far family v3.2, `X = 2`): under `OHyp farP`,
`|g_x| ≤ 55.83√t`, `|g_xx| ≤ 486.39√t` on `[-1, 1]`, `∫_{-1}^{1} g_xxx² ≤ 134945 t`. -/
theorem lemmaO_far :
    ∀ (t₁ : ℝ) (h : ℝ × ℝ → ℝ), OHyp farP t₁ h → ∀ t ∈ Icc 0 t₁,
      (∀ x ∈ Icc (-1 : ℝ) 1,
          |dx farP.X h 1 t x - dx farP.X h 1 0 x| ≤ 5583 / 100 * √t ∧
          |dx farP.X h 2 t x - dx farP.X h 2 0 x| ≤ 48639 / 100 * √t) ∧
        ∫ x in (-1 : ℝ)..1, (dx farP.X h 3 t x - dx farP.X h 3 0 x) ^ 2 ≤ 134945 * t :=
  lemmaO_core_numeric lemmaO_numbers_far.1 lemmaO_numbers_far.2.1 lemmaO_numbers_far.2.2.1
    lemmaO_numbers_far.2.2.2.1

end CWFlow.Hairclip.LemmaO
