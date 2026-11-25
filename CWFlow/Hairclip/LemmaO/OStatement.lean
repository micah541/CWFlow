import CWFlow.Hairclip.LemmaO.Defs

/-!
# Lemma O: statements (WP-1, PLAN rule R5)

`Prop`-valued statements, no proofs. Downstream packages take them as hypotheses `(h : X_statement)`; WP-2, WP-3,
WP-4 prove them. Source: `writeup/lemmaO/lemmaO.tex` Theorem 1 (l.29–35), Props. 2–3 (l.83–113), Lemma 4
(l.135–136), in the cylinder form of `lemmaO_v2.tex` (Theorem, l.18–34) with `κ` of `lemmaO_v32.tex` l.11.
All objects are the `def`s of `Defs.lean`.

Common hypotheses (`OHyp`): admissible data (`X > 1`, `0 < w < (X−1)/2`, `K₃ ≥ 0`), `h` smooth on
`[0,t₁] × [-X,X]` solving the graph equation, and (A), (I) on `[-X, X]`.
-/

open Set Real MeasureTheory

noncomputable section

namespace CWFlow.Hairclip.LemmaO

/-- The standing hypotheses of Lemma O on the cylinder `[-X, X]` and time interval `[0, t₁]` (l.16–27, v2 l.12). -/
structure OHyp (P : Params) (t₁ : ℝ) (h : ℝ × ℝ → ℝ) : Prop where
  adm : P.Admissible
  cdf : GraphCDF P.X t₁ h
  hA : HypA P.X t₁ P.K2 P.K3 h
  hI : HypI P.X P.M h

/-- Proposition 2 (l.83–90; v2 l.26–28, l.37): `E₁(t) = ∫ ζ_E² g_x² ≤ Λ₁ t`, `g = h − h₀`. -/
def E1_statement : Prop :=
  ∀ (P : Params) (t₁ : ℝ) (h : ℝ × ℝ → ℝ), OHyp P t₁ h → ∀ t ∈ Icc 0 t₁,
    ∫ x in (-P.X)..P.X, zetaE P.X P.w x ^ 2 * (dx P.X h 1 t x - dx P.X h 1 0 x) ^ 2 ≤ P.Lam1 * t

/-- Proposition 3 (l.106–113; v2 l.30–32): `E₃(t) = ∫ ζ_E⁴ g_xxx² ≤ C_* t`, for every `Cs ≥ C_* = 2 max f`. -/
def E3_statement : Prop :=
  ∀ (P : Params) (t₁ Cs : ℝ) (h : ℝ × ℝ → ℝ), OHyp P t₁ h → P.CsBound Cs → ∀ t ∈ Icc 0 t₁,
    ∫ x in (-P.X)..P.X, zetaE P.X P.w x ^ 4 * (dx P.X h 3 t x - dx P.X h 3 0 x) ^ 2 ≤ Cs * t

/-- Lemma 4, weak bound (l.135–136; v2 l.24 for `Γ`): `|∫ ζ_p g| ≤ t ‖ζ_p′‖ Γ`, `‖ζ_p′‖ = √(2S₁₁/w)`. -/
def mean_statement : Prop :=
  ∀ (P : Params) (t₁ : ℝ) (h : ℝ × ℝ → ℝ), OHyp P t₁ h → ∀ t ∈ Icc 0 t₁,
    |∫ x in (-P.X)..P.X, zetaP P.w x * (h (t, x) - h (0, x))| ≤ t * √(2 * S11 / P.w) * P.Gam

/-- **Theorem O** (Theorem 1, l.29–33, on the cylinder `[-X, X]` as in v2 l.18–34, `κ` as in v3.2 l.11):
for `t ∈ [0, t₁]` and `|x| ≤ 1`,
`|h − h₀| ≤ C₀√t`, `|h_x − h_{0,x}| ≤ C₁√t`, `|h_xx − h_{0,xx}| ≤ C₂√t`, and `∫_{-1}^{1} (h_xxx − h_{0,xxx})² ≤ C₃ t`.
`C₁, C₂, C₃` are evaluated at any `Cs ≥ C_*` (they are nondecreasing in `Cs`). -/
def lemmaO_statement : Prop :=
  ∀ (P : Params) (t₁ Cs : ℝ) (h : ℝ × ℝ → ℝ), OHyp P t₁ h → P.CsBound Cs → ∀ t ∈ Icc 0 t₁,
    (∀ x ∈ Icc (-1 : ℝ) 1,
        |h (t, x) - h (0, x)| ≤ P.C0 t₁ * √t ∧
        |dx P.X h 1 t x - dx P.X h 1 0 x| ≤ P.C1 Cs * √t ∧
        |dx P.X h 2 t x - dx P.X h 2 0 x| ≤ P.C2 Cs * √t) ∧
      ∫ x in (-1 : ℝ)..1, (dx P.X h 3 t x - dx P.X h 3 0 x) ^ 2 ≤ P.C3 Cs * t

end CWFlow.Hairclip.LemmaO
