import CWFlow.Hairclip.EIS.EIStatement

/-!
# WP-21a: statements of the level-0 pieces `T₄`, `T₅` (IR, `Z₁`), `T₆` of the `E_I` lemma (no proofs)

`writeup/lean_plan/PLAN_CORE_v2.md` WP-21a. Text: `ei_lemma_v4c_v44.tex` (`ei`) items (iv)–(vii) (`ei:132–135`) and the
level-0 bound `I₀` (`ei:100–102`); verifier `step3nl_v4c/verifier/rhs_iv.py:160–165` (`_ei_v4`, lines "4.4" `V0·RQ`,
"4.5" `(V1 + KAP_Z1·V0)(…)`, "4.6" `(V1 + KAP_IR·V0)·RWR·(…)`, "4.7" `V0·C0W`). The right sides are the summands of
`EIS.I0` (`EIS/Expr.lean`), copied as `rowZ1`, `rowIR`; `I0_split` (proved in `L0Split.lean` by `ring`) shows that
they are exactly those summands.

The hypotheses are those of `EIS.EI_level0_statement` that each piece uses (a subset): the fields `NumEIW`,
`NumEIT`, the closed arithmetic `EIArith`, the tip enclosure, `EIReg`, `SupHyp`, `EIBox`, `BeBox`.

* `T4_level0_statement` (`ei:132`, item (iv), IR part): `⟨v, −cK₄ − c′K₃⟩_{W,IR} ≤ V₀R_Q`. The OR part is in `K₀^OR`.
* `T5IR_level0_statement`, `T5Z1_level0_statement` (`ei:133–134`, items (v), (vi), level 0): after the cutoff
  integration by parts (I10), `−∫_{zone}(Wζv)′N_low ≤` the IR, resp. `Z₁` row of `I₀`. The OR part
  `−∫_{57}^{60}(Wζv)′N_low` is the second term of `K₀^OR`.
* `T5_split_statement` (I10 with the zone rule): `⟨v, ζf′⟩_W = −∫_IR(Wζv)′f − ∫_{Z₁}(Wζv)′f − ∫_OR(Wζv)′f` for `f`
  continuous on `[10.25, 60]` and differentiable off a finite set with integrable derivative (for `f = N_low`).
* `T6_level0_statement` (`ei:135`, item (vii), level 0): `⟨v, ζc₀′w⟩_{W,[10.25,57]} ≤ V₀C_{0W}`. The OR part is in
  `K₀^OR`.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EI

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS

/-- The `Z₁` row of `I₀` (`ei:101`; `rhs_iv.py:161–162`), verbatim from `EIS.I0`. -/
def rowZ1 (C : EIC) (N : EINorms) (P : EISup) : ℝ :=
  (N.V1 + C.KAP_Z1 * N.V0) * (max C.ZA_d010 C.ZB_d010 * N.V2 + max C.ZA_d100 C.ZB_d100 * N.V1
      + max C.ZA_A1 C.ZB_A1 * N.V0 + max C.ZA_d200 C.ZB_d200 * sZ C P * N.V1
      + max C.ZA_d110 C.ZB_d110 * sZ C P * N.V2 + max C.ZA_d300 C.ZB_d300 * sZ C P ^ 2 * N.V1
      + C.hA0 * P.sw16 + C.HA0 * N.V0)

/-- The IR row of `I₀` (`ei:102`; `rhs_iv.py:163–164`), verbatim from `EIS.I0`. -/
def rowIR (C : EIC) (N : EINorms) (P : EISup) : ℝ :=
  (N.V1 + C.KAP_IR * N.V0) * C.RWR * (C.IR_d010 * N.W3 + C.IR_d100 * N.B + C.IR_A1 * N.W1 + C.IR_A0 * N.A
      + C.IR_d200 * P.S2r * N.B + C.IR_d110 * P.S2r * N.W3 + C.IR_d300 * P.S2r ^ 2 * N.B)

/-- The `T₂`, `T₃` summands of `I₀` (K6, `ei:100` first line). -/
def I0T23 (C : EIC) (N : EINorms) (P : EISup) : ℝ :=
  C.AF * N.W1 ^ 2 + C.BF * N.B ^ 2
  + cbar C * N.V2 ^ 2 + (C1 C P + C.two_PSI1 * cbar C) * (N.V1 * N.V2)
  + (C.PSI1 * C1 C P + C.PSI2 * cbar C) * (N.V0 * N.V2)

/-- The `T₈`–`T₁₂` summands of `I₀` (WP-21b, `ei:103`). -/
def I0mod (C : EIC) (al : ℝ) (N : EINorms) (P : EISup) : ℝ :=
  AB C al N P * C.T0 * N.V0 ^ 2 + AB C al N P * C.TC0 * C.QUF * N.W1 ^ 2 + ABx C al N P * al * C.NAB * N.V0
  + BTx C al N P * np3 C al * N.V0 + ABx C al N P * C.NP12 * N.V0
  + AB C al N P * (max (max C.ZA_DQ0 C.ZB_DQ0) C.IR_DQ0 * (N.V0 * N.V1)
      + max (max C.ZA_DQ1 C.ZB_DQ1) C.IR_DQ1 * N.V0 ^ 2)
  + AB C al N P * N.V0 * EAt C N P

/-- **`T₄`, level 0, IR** (`ei:132`): `∫_IR W v (−cK₄ − c′K₃) ≤ V₀ R_Q`. -/
def T4_level0_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (C : EIC),
    NumEIW S C → NumEIT S D B C → EIArith C → -2.25 ≤ S.sigmaTip → S.sigmaTip ≤ -2.249 →
  ∀ (α : ℝ) (w : ℝ → ℝ) (P : EISup), EIReg D B w → SupHyp w P → EIBox S α w →
    ∫ x in xIR0..xIR1, wW x * vOf w x * (-(cAt S D α w x * K4 w x) - deriv (cAt S D α w) x * K3 w x)
      ≤ (normsOf S w).V0 * RQ C (normsOf S w) P

/-- **`T₅` on IR, level 0** (`ei:134`): `−∫_IR (Wζv)′ N_low ≤` the IR row of `I₀`. -/
def T5IR_level0_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (C : EIC),
    NumEIW S C → NumEIT S D B C → EIArith C → -2.25 ≤ S.sigmaTip → S.sigmaTip ≤ -2.249 →
  ∀ (α : ℝ) (w : ℝ → ℝ) (P : EISup), EIReg D B w → SupHyp w P → EIBox S α w →
    -(∫ x in xIR0..xIR1, deriv (fun y => wW y * zeta y * vOf w y) x * NlowAt S D α w x)
      ≤ rowIR C (normsOf S w) P

/-- **`T₅` on `Z₁`, level 0** (`ei:133`): `−∫_{Z₁} (Wζv)′ N_low ≤` the `Z₁` row of `I₀`. -/
def T5Z1_level0_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (C : EIC),
    NumEIW S C → NumEIT S D B C → EIArith C → -2.25 ≤ S.sigmaTip → S.sigmaTip ≤ -2.249 →
  ∀ (α : ℝ) (w : ℝ → ℝ) (P : EISup), EIReg D B w → SupHyp w P → EIBox S α w → BeBox C w →
    -(∫ x in xIR1..xOR0, deriv (fun y => wW y * zeta y * vOf w y) x * NlowAt S D α w x)
      ≤ rowZ1 C (normsOf S w) P

/-- **(I10) with the zone rule for `T₅`** (`ei:77`, `ei:133–134`): for `f` continuous on `[10.25, 60]`, differentiable
off a finite set with interval-integrable derivative `f₁`, `⟨v, ζf₁⟩_W` splits into the three zone integrals of
`−(Wζv)′f`. -/
def T5_split_statement : Prop :=
  ∀ (D : SlowData) (B : Finset ℝ) (w f f1 : ℝ → ℝ), EIReg D B w →
    ContinuousOn f (Icc xIR0 xOR1) → (∀ x ∈ Ioo xIR0 xOR1, x ∉ B → HasDerivAt f (f1 x) x) →
    IntervalIntegrable f1 volume xIR0 xOR1 →
    ∫ x in xIR0..xOR1, wW x * vOf w x * (zeta x * f1 x)
      = -(∫ x in xIR0..xIR1, deriv (fun y => wW y * zeta y * vOf w y) x * f x)
        + -(∫ x in xIR1..xOR0, deriv (fun y => wW y * zeta y * vOf w y) x * f x)
        + -(∫ x in xOR0..xOR1, deriv (fun y => wW y * zeta y * vOf w y) x * f x)

/-- **`T₆`, level 0** (`ei:135`): `∫_{10.25}^{57} W v ζc₀′w ≤ V₀ C_{0W}`. -/
def T6_level0_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (C : EIC),
    NumEIW S C → NumEIT S D B C → EIArith C → -2.25 ≤ S.sigmaTip → S.sigmaTip ≤ -2.249 →
  ∀ (α : ℝ) (w : ℝ → ℝ) (P : EISup), EIReg D B w → SupHyp w P → EIBox S α w →
    ∫ x in xIR0..xOR0, wW x * vOf w x * (zeta x * c0x' S x * w x) ≤ (normsOf S w).V0 * C0W C (normsOf S w) P

set_option pp.parens true in
#print T4_level0_statement
set_option pp.parens true in
#print T5IR_level0_statement
set_option pp.parens true in
#print T5Z1_level0_statement
set_option pp.parens true in
#print T5_split_statement
set_option pp.parens true in
#print T6_level0_statement
set_option pp.parens true in
#print rowZ1
set_option pp.parens true in
#print rowIR

end CWFlow.Hairclip.EI
