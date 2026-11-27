import CWFlow.Hairclip.Prelude

/-!
# K6: statement of Lemma D (window form), level `k` (used at `k = 0`)

Source: `writeup/lemmaU/bulk/fix27_texts_v44/lemmaU_v44.tex:172–190` (Lemma "D, window form"), with the form of
(D1) of `lemmaS_A_v44.tex:116` (Proposition "level-j inequality") and the constants of `lemmaS_A_v44.tex:317–323`.

Let `k ∈ {0, 1, 2}`. Assume on `[τ₁, τ′]`:
* (D1) `d/dτ E + γ′E + r a_c X′ ≤ 𝔰(τ) + 2√E F + q`, `q = coup + oh` constant, `𝔰` measurable (here: integrable) —
  `X′(τ) = ∫_{ln 28}^{ln 350} εω (z^A_{k+2})² ds` is an abstract integrable function `x`;
* (D2) `∫_{τa}^{τa+T} 𝔰 ≤ D^c + D^s T` on every window, `D^c ≤ D^src`;
* (D3) `E ≤ Ê`.
Then `∫_{τa}^{τa+T} x ≤ C0 + C1 T` with `C0 = (Ê + D^src)/(r a_c)`, `C1 = (2F²/γ′ + coup + oh + D^s)/(r a_c)`.

Regularity, as the text uses it: `E ∈ C¹` (Theorem U-1, `lemmaU_v44.tex:190`: "it makes `E_2 ∈ C¹`"); here `E` is
continuous on `[τ₁, τ′]` with derivative `E′` on `(τ₁, τ′)` and `E′` integrable (weaker than `C¹`), and (D1) is
required for almost every `τ` (the text: "for a.e. `τ`", `lemmaS_A_v44.tex:115`). `E ≥ 0` (an energy).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.K6

/-- **Lemma D, window form** (`lemmaU_v44.tex:173–186`). -/
def LemmaD_statement : Prop :=
  ∀ (τ₁ τ' : ℝ) (E E' x s : ℝ → ℝ) (γ r ac F coup oh Dc Ds Dsrc Eh : ℝ),
    τ₁ ≤ τ' → 0 < γ → 0 < r → 0 < ac →
    ContinuousOn E (Icc τ₁ τ') → (∀ τ ∈ Ioo τ₁ τ', HasDerivAt E (E' τ) τ) → IntervalIntegrable E' volume τ₁ τ' →
    (∀ τ ∈ Icc τ₁ τ', 0 ≤ E τ) → IntervalIntegrable x volume τ₁ τ' → IntervalIntegrable s volume τ₁ τ' →
    -- (D1)
    (∀ᵐ τ ∂volume, τ ∈ Ioo τ₁ τ' →
      E' τ + γ * E τ + r * ac * x τ ≤ s τ + 2 * √(E τ) * F + (coup + oh)) →
    -- (D2)
    (∀ τa T, τ₁ ≤ τa → 0 ≤ T → τa + T ≤ τ' → ∫ τ in τa..τa + T, s τ ≤ Dc + Ds * T) → Dc ≤ Dsrc →
    -- (D3)
    (∀ τ ∈ Icc τ₁ τ', E τ ≤ Eh) →
    ∀ τa T, τ₁ ≤ τa → 0 ≤ T → τa + T ≤ τ' →
      ∫ τ in τa..τa + T, x τ
        ≤ (Eh + Dsrc) / (r * ac) + (2 * F ^ 2 / γ + coup + oh + Ds) / (r * ac) * T

end CWFlow.Hairclip.K6
