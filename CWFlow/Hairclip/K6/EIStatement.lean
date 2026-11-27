import CWFlow.Hairclip.K6.IBP

/-!
# K6 gate: statements of the level-0 pieces `T₁`, `T₃`, `T₂` of the `E_I` lemma (generic form)

Source: `writeup/lemmaU/bulk/fix27_texts_v44/ei_lemma_v4c_v44.tex` (`ei` below), Lemma "E_I inequality" (`ei:92–120`)
and its proof items (i)–(iii) (`ei:129–131`); derivation `writeup/lemmaU/bulk/fix5/ei_spec/EI_SPEC.md` §3, §4.1–4.3;
verifier `step3nl_v4c/verifier/rhs_iv.py:158–159` (`I0`, lines "4.2", "4.3") and `:365` (`I0n = MU1·V0² + ½V2²`).

The statements here are *generic*: an interval `[a, b]`, a weight `W = e^{−ψ}` given with the derivatives
`P_j = ψ^{(j)}` of `ψ`, coefficient functions, and `v` in the regularity class of Theorem U-1
(`U1_regularity_v44.tex`; `ei:129` "`v ∈ C³` with `v‴` Lipschitz, `v⁗ ∈ L^∞`" with jumps on a finite set `B`).
They are instantiated for the hair-clip data in `K6/EIHair*.lean`.

* `T1_level0_statement` (`ei:129`, item (i), level 0): `⟨v, L₁v⟩_W ≤ −∫W μ₁ v² − ½ V₂²`, with the pointwise
  Gårding function `mu1Form` of `step3nl_v4c/agent_int/v2/int_garding.py` (`forms(a2, a1, a0)`); with
  `μ₁ ≥ MU1` on `[a, b]` this is `≤ −MU1 V₀² − ½V₂²`.
* `T3_level0_statement` (`ei:131`, item (iii), level 0, identity (I1)):
  `⟨v, (c v‴)′⟩_W ≤ c̄ V₂² + (C₁ + 2Ψ₁ c̄) V₁V₂ + (Ψ₁C₁ + Ψ₂ c̄) V₀V₂`.
* `T2_level0_statement` (`ei:130`, item (ii), IR part, level 0):
  `−⟨v, [L₁, ζ]g⟩_{W,IR} = ∫_IR (A_z g² + B_z g′²) ≤ a_f W₁² + b_f B²` (the identity of
  `step3nl_v4c/agent_coup/verify_identity.py`; the bound through `A_z ≤ a_f ρ`, `B_z ≤ b_f ρ` pointwise, as
  `run_coup.py:65–66` computes `a_f, b_f`).

Conventions: `V_j = ‖v^{(j)}‖_W = wl2 W a b v_j`; `⟨f, g⟩_W = ∫_a^b W f g`.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.K6

/-! ### Regularity classes -/

/-- **The class of Theorem U-1 on `[a, b]`** (`ei:129`, `ei:151`): `v = v₀ ∈ C³([a, b])` with derivatives `v₁, v₂, v₃`,
and `v₃′ = v₄` at every point of `(a, b)` outside a finite set `B`, `v₄` integrable (U-1: `v⁗` bounded with jumps
on `B`). -/
structure Jet4 (a b : ℝ) (B : Finset ℝ) (v0 v1 v2 v3 v4 : ℝ → ℝ) : Prop where
  c0 : ContinuousOn v0 (Icc a b)
  c1 : ContinuousOn v1 (Icc a b)
  c2 : ContinuousOn v2 (Icc a b)
  c3 : ContinuousOn v3 (Icc a b)
  d0 : ∀ x ∈ Ioo a b, HasDerivAt v0 (v1 x) x
  d1 : ∀ x ∈ Ioo a b, HasDerivAt v1 (v2 x) x
  d2 : ∀ x ∈ Ioo a b, HasDerivAt v2 (v3 x) x
  d3 : ∀ x ∈ Ioo a b, x ∉ B → HasDerivAt v3 (v4 x) x
  i4 : IntervalIntegrable v4 volume a b

/-- A `C³` function on `[a, b]` with its first three derivatives (no exceptional set): `g = w′` on IR. -/
structure Jet3 (a b : ℝ) (g0 g1 g2 g3 : ℝ → ℝ) : Prop where
  c0 : ContinuousOn g0 (Icc a b)
  c1 : ContinuousOn g1 (Icc a b)
  c2 : ContinuousOn g2 (Icc a b)
  c3 : ContinuousOn g3 (Icc a b)
  d0 : ∀ x ∈ Ioo a b, HasDerivAt g0 (g1 x) x
  d1 : ∀ x ∈ Ioo a b, HasDerivAt g1 (g2 x) x
  d2 : ∀ x ∈ Ioo a b, HasDerivAt g2 (g3 x) x

/-- `f ∈ C¹([a, b])` with derivative `f′`. -/
structure C1J (a b : ℝ) (f f' : ℝ → ℝ) : Prop where
  c : ContinuousOn f (Icc a b)
  c' : ContinuousOn f' (Icc a b)
  d : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x

/-- **A weight `W = e^{−ψ}` with `P_j = ψ^{(j)}`, `j ≤ 2`** on `[a, b]`: `W > 0`, `W′ = −P₁W`, `P₁′ = P₂`, all
continuous on `[a, b]` (`ei:40`, `W = e^{−ψ}`; `ei:73`, `D₂v = (Wv″)″/W`). -/
structure WJet2 (a b : ℝ) (W P1 P2 : ℝ → ℝ) : Prop where
  pos : ∀ x ∈ Icc a b, 0 < W x
  cW : ContinuousOn W (Icc a b)
  dW : ∀ x ∈ Ioo a b, HasDerivAt W (-(P1 x * W x)) x
  p1 : C1J a b P1 P2

/-- The weight with `P_j = ψ^{(j)}` up to `j = 4` (needed by the Gårding form `μ₁`, which contains `ψ⁗`). -/
structure WJet4 (a b : ℝ) (W P1 P2 P3 P4 : ℝ → ℝ) : Prop extends WJet2 a b W P1 P2 where
  p2 : C1J a b P2 P3
  p3 : C1J a b P3 P4

/-! ### `T₁`: the Gårding form -/

/-- The pointwise Gårding function `μ` of `forms(c2, c1, c0)` in `step3nl_v4c/agent_int/v2/int_garding.py:24–27` and
`step3nl_v4c/garding_cert.py` (`forms()`), for the operator `−∂⁴ + a₂∂² + a₁∂ + a₀` in the weight `W = e^{−ψ}`:
`h = P₁² − P₂`, `rr2(f) = (Wf)″/W = f″ − 2P₁f′ + h f`, `A = 2h − a₂`, `V = a₀ − (a₁′ − P₁a₁)/2 + rr2(a₂)/2 − rr2(h)/2`,
`μ = −A²/2 − rr2(A)/2 − V`. Arguments: `P₁..P₄`, `a₂, a₂′, a₂″, a₁, a₁′, a₀` at one point. -/
def mu1Form (P1 P2 P3 P4 a2 a2' a2'' a1 a1' a0 : ℝ) : ℝ :=
  let h := P1 ^ 2 - P2
  let h' := 2 * P1 * P2 - P3
  let h'' := 2 * P2 ^ 2 + 2 * P1 * P3 - P4
  let A := 2 * h - a2
  let A' := 2 * h' - a2'
  let A'' := 2 * h'' - a2''
  let rrA := A'' - 2 * P1 * A' + h * A
  let rra2 := a2'' - 2 * P1 * a2' + h * a2
  let rrh := h'' - 2 * P1 * h' + h * h
  let V := a0 - (a1' - P1 * a1) / 2 + rra2 / 2 - rrh / 2
  (-A ^ 2 / 2 - rrA / 2 - V)

/-- **`T₁`, level 0** (`ei:129`): for every `v` of the U-1 class vanishing with `v′` at both ends,
`⟨v, −v⁗ + a₂v″ + a₁v′ + a₀v⟩_W ≤ −½‖v″‖²_W − ∫_a^b W μ v²`, `μ = mu1Form(…)`. The coefficients are `C²` (`a₂`) and
`C¹` (`a₁`); for the hair clip `a₂ = −k²`, `a₁ = −(7km + q/4)`, `a₀ = e₀ = −8m² − (5/2)kp` (`ei:63`). -/
def T1_level0_statement : Prop :=
  ∀ (a b : ℝ) (B : Finset ℝ) (W P1 P2 P3 P4 a2 a2' a2'' a1 a1' a0 v0 v1 v2 v3 v4 : ℝ → ℝ),
    a ≤ b → WJet4 a b W P1 P2 P3 P4 → C1J a b a2 a2' → C1J a b a2' a2'' → C1J a b a1 a1' →
    ContinuousOn a0 (Icc a b) → Jet4 a b B v0 v1 v2 v3 v4 →
    v0 a = 0 → v1 a = 0 → v0 b = 0 → v1 b = 0 →
    ∫ x in a..b, W x * v0 x * (-v4 x + a2 x * v2 x + a1 x * v1 x + a0 x * v0 x)
      ≤ -(1 / 2) * (∫ x in a..b, W x * v2 x ^ 2)
        - ∫ x in a..b, W x * mu1Form (P1 x) (P2 x) (P3 x) (P4 x) (a2 x) (a2' x) (a2'' x) (a1 x) (a1' x) (a0 x)
            * v0 x ^ 2

/-! ### `T₃` -/

/-- **`T₃`, level 0** (`ei:131`, identity (I1) and its bound): `c ∈ C¹` with `|c| ≤ c̄`, `|c′| ≤ C₁`, `0 ≤ ψ′ ≤ Ψ₁`
(the certified `PSI1` is `sup ψ′`, `v4cert/c1_cut_sups.py:81`), `|ψ′² − ψ″| ≤ Ψ₂` on `[a, b]`; `v` of the U-1 class
with `v = v′ = 0` at both ends. Then `⟨v, (c v‴)′⟩_W ≤ c̄ V₂² + (C₁ + 2Ψ₁c̄) V₁V₂ + (Ψ₁C₁ + Ψ₂c̄) V₀V₂`, where
`(c v‴)′ = c′v‴ + c v⁗` off `B`. -/
def T3_level0_statement : Prop :=
  ∀ (a b : ℝ) (B : Finset ℝ) (W P1 P2 c c' v0 v1 v2 v3 v4 : ℝ → ℝ) (cbar C1 Psi1 Psi2 : ℝ),
    a ≤ b → WJet2 a b W P1 P2 → C1J a b c c' → Jet4 a b B v0 v1 v2 v3 v4 →
    v0 a = 0 → v1 a = 0 → v0 b = 0 → v1 b = 0 →
    (∀ x ∈ Icc a b, |c x| ≤ cbar) → (∀ x ∈ Icc a b, |c' x| ≤ C1) →
    (∀ x ∈ Icc a b, 0 ≤ P1 x ∧ P1 x ≤ Psi1) → (∀ x ∈ Icc a b, |P1 x ^ 2 - P2 x| ≤ Psi2) →
    ∫ x in a..b, W x * v0 x * (c' x * v3 x + c x * v4 x)
      ≤ cbar * wl2 W a b v2 ^ 2 + (C1 + 2 * Psi1 * cbar) * (wl2 W a b v1 * wl2 W a b v2)
        + (Psi1 * C1 + Psi2 * cbar) * (wl2 W a b v0 * wl2 W a b v2)

/-! ### `T₂` on the inner ramp -/

/-- The commutator `[L₁, ζ]g` for `L₁ = −∂⁴ − k²∂² − cc ∂ + e₀` (`ei:63`, `cc = 7km + q/4`), with `ζ_j = ζ^{(j)}` and
`g_j = g^{(j)}` (`step3nl_v4c/agent_coup/verify_identity.py:9`, `comm`). -/
def commL1 (z1 z2 z3 z4 k cc g0 g1 g2 g3 : ℝ) : ℝ :=
  -4 * z1 * g3 - 6 * z2 * g2 - (4 * z3 + 2 * k ^ 2 * z1) * g1 - (z4 + k ^ 2 * z2 + cc * z1) * g0

/-- `A_z` of `verify_identity.py:11`, in terms of the derivatives `G1‴, G2″, G3′, K′` of `G_j = Wζζ^{(j)}`,
`K = Wk²ζζ′`, and `G4 = Wζζ⁗`. -/
def AzForm (G1''' G2'' G3' G4 K' W z z1 z2 k cc : ℝ) : ℝ :=
  -2 * G1''' + 3 * G2'' - 2 * G3' + G4 - K' + W * z * (k ^ 2 * z2 + cc * z1)

/-- `B_z = 6 G1′ − 6 G2` (`verify_identity.py:12`). -/
def BzForm (G1' G2 : ℝ) : ℝ := 6 * G1' - 6 * G2

/-- **`T₂` on IR, level 0: the identity** (`ei:130`; `verify_identity.py`): with `G₁ = Wζζ′` (`C³`), `G₂ = Wζζ″` (`C²`),
`G₃ = Wζζ‴`, `K = Wk²ζζ′` (`C¹`), `G₄ = Wζζ⁗`, `g ∈ C³`, and `ζ′ = ζ″ = ζ‴ = 0` at both ends (hence also `G₁′ = G₁″ = G₂′ = 0`
there; stated as hypotheses, discharged for the instance in `EIHairT2.lean`):
`−∫_a^b W ζ g [L₁, ζ]g = ∫_a^b (A_z g² + B_z g′²)`. -/
def T2_identity_statement : Prop :=
  ∀ (a b : ℝ) (W z z1 z2 z3 z4 k cc G1 G1' G1'' G1''' G2 G2' G2'' G3 G3' K K' g0 g1 g2 g3 : ℝ → ℝ),
    a ≤ b →
    (∀ x, G1 x = W x * z x * z1 x) → (∀ x, G2 x = W x * z x * z2 x) → (∀ x, G3 x = W x * z x * z3 x) →
    (∀ x, K x = W x * k x ^ 2 * z x * z1 x) →
    C1J a b G1 G1' → C1J a b G1' G1'' → C1J a b G1'' G1''' → C1J a b G2 G2' → C1J a b G2' G2'' →
    C1J a b G3 G3' → C1J a b K K' →
    ContinuousOn W (Icc a b) → ContinuousOn z (Icc a b) → ContinuousOn z1 (Icc a b) → ContinuousOn z2 (Icc a b) →
    ContinuousOn z3 (Icc a b) → ContinuousOn z4 (Icc a b) → ContinuousOn k (Icc a b) → ContinuousOn cc (Icc a b) →
    Jet3 a b g0 g1 g2 g3 →
    z1 a = 0 → z2 a = 0 → z3 a = 0 → z1 b = 0 → z2 b = 0 → z3 b = 0 →
    G1' a = 0 → G1'' a = 0 → G2' a = 0 → G1' b = 0 → G1'' b = 0 → G2' b = 0 →
    -∫ x in a..b, W x * (z x * g0 x) * commL1 (z1 x) (z2 x) (z3 x) (z4 x) (k x) (cc x) (g0 x) (g1 x) (g2 x) (g3 x)
      = ∫ x in a..b, (AzForm (G1''' x) (G2'' x) (G3' x) (W x * z x * z4 x) (K' x) (W x) (z x) (z1 x) (z2 x) (k x)
            (cc x) * g0 x ^ 2 + BzForm (G1' x) (G2 x) * g1 x ^ 2)

end CWFlow.Hairclip.K6
