import CWFlow.Hairclip.K6.EIStatement

/-!
# WP-21c: the generic level-2 statements (RC3 §6), K6 style

Source: `writeup/lemmaU/bulk/fix27_texts_v44/ei_lemma_v4c_v44.tex` (`ei`), §"Energy identities" (`ei:72–77`) and the
proof items (i), (ix) at level 2 (`ei:129`, `ei:137`); review `writeup/lean_wp/RC3/REVIEW_RC3.md` §4 (D-4 decision:
the *form route*) and §6 (the two generic statements). Verifier `step3nl_v4c/verifier/rhs_iv.py:180–188` (`I2`, lines
"4.1" and "4.9 T8"), `step3nl_v4/agent_int/v2/int_garding.py:18–27` (`mu2 = forms(a2, c1t, c0t)`, `e1`, `e0`).

Conventions as in `K6/EIStatement.lean`: `W = e^{−ψ}` with `P_j = ψ^{(j)}`; `D₂v = (Wv″)″/W = v⁗ − 2P₁v‴ + (P₁² − P₂)v″`
(`ei:73`); `v` of the U-1 class `Jet4 a b B v₀ … v₄` (`v⁗` exists off the finite set `B`).

* `T1_level2_statement` (`ei:129`, item (i), level 2; RC3 §4 and §6 item 1). For `L₁ = −∂⁴ + a₂∂² + a₁∂ + a₀` with
  `a₂, a₁, a₀ ∈ C²`: `⟨D₂v, L₁v⟩_W ≤ −½V₄² − ∫Wμ₂v″² + ∫Wv″(e₁v′ + e₀v)`, `μ₂ = mu1Form(P₁..P₄, a₂, a₂′, a₂″, c₁, c₁′, c₀)`
  with `c₁ = 2a₂′ + a₁`, `c₀ = a₂″ + 2a₁′ + a₀` (`forms(c2, c1, c0)` of `int_garding.py`), `e₁ = a₁″ + 2a₀′`,
  `e₀ = a₀″`. End conditions `v″ = v‴ = 0` only (not `v = v′ = 0`); `W v⁗²` integrable. No sixth derivative and no
  density argument: one flux identity whose flux contains `v … v‴` only (sympy `WP21c/tools/d4_flux.py`, residual 0).
  `K6.T1_level0_statement` is not applied to `v″` (it would need `Jet4` of `v″`).
* `T8_level2_identity_statement` (`ei:137`, `T₈` at level 2; the level-2 form of (I5)–(I7)):
  `⟨D₂v, Av′ + Bv⟩_W = ∫W[((3/2)A′ + P₁A/2 + B)v″² + (A″ + B′)v′v″ − B′vv‴ + B′P₁vv″]` for `A ∈ C²`, `B ∈ C¹`,
  `v″ = v‴ = 0` at both ends (sympy `WP21c/tools/t8_flux.py`, residual 0).
* `energyV2_identity_statement` (`ei:74`, second identity; RC3 §6 item 2; extends WP-17 `energyV0_identity_statement`;
  no PDE): `V₂²(τ) = ∫_a^b W v″(τ, ·)²` has derivative `2⟨D₂v, q⟩_W` within `[τ_a, τ_b]` and that derivative is
  continuous, if `∂_τ v″ = q″` (`q = v_τ`), `q(τ, ·) ∈ C²([a, b])` with derivatives `q₁, q₂`, `v″` and `q₂` continuous
  on the rectangle, and at each end either `q = q₁ = 0` or `v″ = v‴ = 0`. WP-19 instantiates it for
  `U1Concl.V2_deriv`, `V2_cont` (RC3 F-7).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EI2

open CWFlow.Hairclip.K6

/-- `D₂v = v⁗ − 2P₁v‴ + (P₁² − P₂)v″` at one point (`ei:73`). -/
def D2f (P1 P2 v2 v3 v4 : ℝ) : ℝ := v4 - 2 * P1 * v3 + (P1 ^ 2 - P2) * v2

/-- **`T₁`, level 2** (`ei:129`; RC3 §4, §6 item 1). -/
def T1_level2_statement : Prop :=
  ∀ (a b : ℝ) (B : Finset ℝ)
    (W P1 P2 P3 P4 a2 a2' a2'' a1 a1' a1'' a0 a0' a0'' v0 v1 v2 v3 v4 : ℝ → ℝ),
    a ≤ b → WJet4 a b W P1 P2 P3 P4 → C1J a b a2 a2' → C1J a b a2' a2'' → C1J a b a1 a1' →
    C1J a b a1' a1'' → C1J a b a0 a0' → C1J a b a0' a0'' → Jet4 a b B v0 v1 v2 v3 v4 →
    v2 a = 0 → v3 a = 0 → v2 b = 0 → v3 b = 0 →
    IntervalIntegrable (fun x => W x * v4 x ^ 2) volume a b →
    ∫ x in a..b, W x * D2f (P1 x) (P2 x) (v2 x) (v3 x) (v4 x)
        * (-v4 x + a2 x * v2 x + a1 x * v1 x + a0 x * v0 x)
      ≤ -(1 / 2) * (∫ x in a..b, W x * v4 x ^ 2)
        - (∫ x in a..b, W x * mu1Form (P1 x) (P2 x) (P3 x) (P4 x) (a2 x) (a2' x) (a2'' x) (2 * a2' x + a1 x)
            (2 * a2'' x + a1' x) (a2'' x + 2 * a1' x + a0 x) * v2 x ^ 2)
        + ∫ x in a..b, W x * v2 x * ((a1'' x + 2 * a0' x) * v1 x + a0'' x * v0 x)

/-- **`T₈`, level 2, the identity** (`ei:137`; level-2 form of (I5)–(I7)). -/
def T8_level2_identity_statement : Prop :=
  ∀ (a b : ℝ) (B : Finset ℝ) (W P1 P2 A A' A'' Bc Bc' v0 v1 v2 v3 v4 : ℝ → ℝ),
    a ≤ b → WJet2 a b W P1 P2 → C1J a b A A' → C1J a b A' A'' → C1J a b Bc Bc' →
    Jet4 a b B v0 v1 v2 v3 v4 → v2 a = 0 → v3 a = 0 → v2 b = 0 → v3 b = 0 →
    ∫ x in a..b, W x * D2f (P1 x) (P2 x) (v2 x) (v3 x) (v4 x) * (A x * v1 x + Bc x * v0 x)
      = ∫ x in a..b, W x * ((3 / 2 * A' x + P1 x * A x / 2 + Bc x) * v2 x ^ 2 + (A'' x + Bc' x) * (v1 x * v2 x)
          - Bc' x * (v0 x * v3 x) + Bc' x * P1 x * (v0 x * v2 x))

/-- `V₂²(τ) = ∫_a^b W v″(τ, x)² dx`. -/
def V2sq (W : ℝ → ℝ) (v2 : ℝ × ℝ → ℝ) (a b τ : ℝ) : ℝ := ∫ x in a..b, W x * v2 (τ, x) ^ 2

/-- `⟨D₂v, q⟩_W(τ) = ∫_a^b W D₂v(τ, x) q(τ, x) dx` (`ei:74`, `q = v_τ`). -/
def V2pair (W P1 P2 : ℝ → ℝ) (v2 v3 v4 q : ℝ × ℝ → ℝ) (a b τ : ℝ) : ℝ :=
  ∫ x in a..b, W x * D2f (P1 x) (P2 x) (v2 (τ, x)) (v3 (τ, x)) (v4 (τ, x)) * q (τ, x)

/-- **The level-2 energy identity** (`ei:74`; RC3 §6 item 2): `½ d/dτ V₂² = ⟨D₂v, v_τ⟩_W`, `V₂²` is `C¹`. -/
def energyV2_identity_statement : Prop :=
  ∀ (W P1 P2 : ℝ → ℝ) (B : Finset ℝ) (v0 v1 v2 v3 v4 q q1 q2 : ℝ × ℝ → ℝ) (a b τa τb : ℝ), a ≤ b →
    WJet2 a b W P1 P2 →
    (∀ τ ∈ Icc τa τb, Jet4 a b B (fun x => v0 (τ, x)) (fun x => v1 (τ, x)) (fun x => v2 (τ, x))
      (fun x => v3 (τ, x)) (fun x => v4 (τ, x))) →
    (∀ τ ∈ Icc τa τb, C1J a b (fun x => q (τ, x)) (fun x => q1 (τ, x)) ∧
      C1J a b (fun x => q1 (τ, x)) (fun x => q2 (τ, x))) →
    ContinuousOn v2 (Icc τa τb ×ˢ Icc a b) → ContinuousOn q2 (Icc τa τb ×ˢ Icc a b) →
    (∀ x ∈ Icc a b, ∀ τ ∈ Ioo τa τb, HasDerivAt (fun s => v2 (s, x)) (q2 (τ, x)) τ) →
    (∀ τ ∈ Icc τa τb, (q (τ, a) = 0 ∧ q1 (τ, a) = 0) ∨ (v2 (τ, a) = 0 ∧ v3 (τ, a) = 0)) →
    (∀ τ ∈ Icc τa τb, (q (τ, b) = 0 ∧ q1 (τ, b) = 0) ∨ (v2 (τ, b) = 0 ∧ v3 (τ, b) = 0)) →
    (∀ τ ∈ Icc τa τb,
        HasDerivWithinAt (V2sq W v2 a b) (2 * V2pair W P1 P2 v2 v3 v4 q a b τ) (Icc τa τb) τ) ∧
      ContinuousOn (V2pair W P1 P2 v2 v3 v4 q a b) (Icc τa τb)

set_option pp.parens true in
#print T1_level2_statement
set_option pp.parens true in
#print T8_level2_identity_statement
set_option pp.parens true in
#print energyV2_identity_statement

end CWFlow.Hairclip.EI2
