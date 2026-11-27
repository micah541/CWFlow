import CWFlow.Hairclip.EIS.DerivedSups
import CWFlow.Hairclip.EIS.NumT

/-!
# WP-21-S: statement of the `E_I` lemma, both levels (no proof)

`ei_lemma_v4c_v44.tex` (`ei`), Lemma `EI:lem` (`ei:92–120`), with `θ = 0` (`ei:93`); verifier `fin13v4c`,
`s1spec/step3nl_v4c/verifier/rhs_iv.py` `_ei_v4` / `L_list` (sha256 `725faa16…`). Statement-first (PLAN R5): the
proofs are WP-21a–d; downstream packages take `(h : EI_statement)` as a hypothesis.

**Form.** The text states `½ d/dτ V₀² ≤ …` and `½ d/dτ V₂² ≤ …`. By the energy identities (`ei:75`;
`K5JoinV2Statement.lean`: `½ d/dτ V₀² = ⟨v, ζ(Lw + Φ_F + N(w) + M)′⟩_W`; level 2 is WP-21c) these are the pairing
inequalities below at each time, for the state `(α, a, b, β, w)` at that time:

* level 0: `⟨v, v_τ⟩_W ≤ −μ₁V₀² − ½V₂² + I₀ + L₀ + K₀^OR`;
* level 2: `⟨D₂v, v_τ⟩_W ≤ −½V₄² − μ₂V₂² + I₂ + L₂ + K₂^OR`;

with `v_τ = ζ∂ₓ(Lw + Φ_F + N(w) + M)` (`vtau`), `μ₁ = MU1`, `μ₂ = MU2`, `I₀, L₀, I₂, L₂` of `Expr.lean`, `K^OR` of
`Defs.lean` (`ei:79–80`), at `al = |α|`, the true norms `normsOf S w`, and base sups `P` with `SupHyp w P`.

**Hypotheses** (`ei:46–60`): the numerical interface `NumEIW S C`, `NumEIT S D B C` (Table `EI:tab:const`) and its
closed arithmetic `EIArith C` (since RC1: also `ZA_kU, ZB_kU < 1` (E-2) and the signs of the six Hardy constants
(E-1)); the tip enclosure `σ_tip ∈ [−2.25, −2.249]` (certified
`[−2.2490776515195, −2.2490776505754]`, `c1_cut_sups.py:21`); U-1 regularity `EIReg`; (B-a)–(B-d), (B-f) `EIBox`;
(B-e) `BeBox`; the modulation interface `ModBounds`. `|ku| < 1` (`KUBox`) is no longer a hypothesis (RC1 E-2): it
follows from `EIBox`, the `kU` fields and `EIArith` (`KUDerive.lean`, `kuBox_of`). (E0), (E2), (H8), (I3′) (`Hyp.lean`) are
hypotheses of the E/E2 blocks and of the verifier-form corollary (`ei:122–124`, WP-20/22/24), not of this lemma.
`b` is the graph-equation parameter (`M` contains `+bB₁(u)`); the lemma uses `|(a, b)|` only.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EIS

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6

/-- **The numerical interface of the `E_I` lemma for the hair clip** (`Num.EI`): the fields of parts W and T at the
verifier's constants `eiC`. The closed arithmetic `EIArith eiC` is not a field (kind a: a theorem, WP-21a). -/
structure NumEI (S : Shrinker) (D : SlowData) (B : Finset ℝ) : Prop where
  W : NumEIW S eiC
  T : NumEIT S D B eiC

/-- **`E_I` lemma, level 0** (`ei:95`). -/
def EI_level0_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (C : EIC),
    NumEIW S C → NumEIT S D B C → EIArith C → -2.25 ≤ S.sigmaTip → S.sigmaTip ≤ -2.249 →
  ∀ (α a b β : ℝ) (w : ℝ → ℝ) (P : EISup),
    EIReg D B w → SupHyp w P → EIBox S α w → BeBox C w →
    ModBounds C α a b β (normsOf S w) P →
      pair0 S D α a b β w
        ≤ -(C.MU1 * (normsOf S w).V0 ^ 2) - 1 / 2 * (normsOf S w).V2 ^ 2
          + I0 C |α| (normsOf S w) P + L0 C |α| (normsOf S w) + K0OR S D α a b w

/-- **`E_I` lemma, level 2** (`ei:96`). -/
def EI_level2_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (C : EIC),
    NumEIW S C → NumEIT S D B C → EIArith C → -2.25 ≤ S.sigmaTip → S.sigmaTip ≤ -2.249 →
  ∀ (α a b β : ℝ) (w : ℝ → ℝ) (P : EISup),
    EIReg D B w → SupHyp w P → EIBox S α w → BeBox C w →
    ModBounds C α a b β (normsOf S w) P →
      pair2 S D α a b β w
        ≤ -(1 / 2 * (normsOf S w).V4 ^ 2) - C.MU2 * (normsOf S w).V2 ^ 2
          + I2 C |α| (normsOf S w) P + L2 C |α| (normsOf S w) + K2OR S D α a b w

/-- **The `E_I` lemma** (`ei:92–120`): both levels. -/
def EI_statement : Prop := EI_level0_statement ∧ EI_level2_statement

/-- The hair-clip instance (the form WP-28 consumes): `Num.EI` at `eiC`. Follows from `EI_statement` and
`EIArith eiC` (closed arithmetic; proved in `KUDerive.lean`, `eiArith_eiC`). -/
def EI_hair_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ), NumEI S D B → -2.25 ≤ S.sigmaTip → S.sigmaTip ≤ -2.249 →
  ∀ (α a b β : ℝ) (w : ℝ → ℝ) (P : EISup),
    EIReg D B w → SupHyp w P → EIBox S α w → BeBox eiC w →
    ModBounds eiC α a b β (normsOf S w) P →
      pair0 S D α a b β w
          ≤ -(eiC.MU1 * (normsOf S w).V0 ^ 2) - 1 / 2 * (normsOf S w).V2 ^ 2
            + I0 eiC |α| (normsOf S w) P + L0 eiC |α| (normsOf S w) + K0OR S D α a b w ∧
        pair2 S D α a b β w
          ≤ -(1 / 2 * (normsOf S w).V4 ^ 2) - eiC.MU2 * (normsOf S w).V2 ^ 2
            + I2 eiC |α| (normsOf S w) P + L2 eiC |α| (normsOf S w) + K2OR S D α a b w

set_option pp.parens true in
#print EI_level0_statement

set_option pp.parens true in
#print EI_level2_statement

end CWFlow.Hairclip.EIS
