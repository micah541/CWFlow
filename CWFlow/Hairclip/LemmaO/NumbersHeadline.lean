import CWFlow.Hairclip.LemmaO.NumbersCone
import CWFlow.Hairclip.LemmaO.NumbersFar

/-!
# Lemma O numbers: headline statements and axiom checks (WP-5)

The certified numbers of `lemmaO_v32/lemmaO_v32.tex` (§ "Near the S1 cone", § "Far-curve regime" v3.2 family)
as theorems about the `def`s of `Defs.lean`, kernel-checked by `norm_num` (no `native_decide`).
`C_*` is represented by the rational `Cs` for which `CsBound` is proved (all constants are nondecreasing in `Cs`);
cone `Cs = 3573.51`, far `Cs = 134945` (the script's `C3_upper`).
-/

set_option linter.unusedSimpArgs false

noncomputable section

namespace CWFlow.Hairclip.LemmaO

/-- Cone, `X = 3`, `M = 0.12`, `K₂ = K₃ = 0.18`, `w = 0.271`, `f = ½`: `C_* ≤ 3573.51`, `C₁ ≤ 18.70`, `C₂ ≤ 98.87`,
`C₃ ≤ 3574`, `t* ≥ 3.683e-7`, margin `2.30` over the needed `1.6001e-7`. -/
theorem lemmaO_numbers_cone :
    coneP.CsBound (357351 / 100) ∧ coneP.C1 (357351 / 100) ≤ 1870 / 100 ∧ coneP.C2 (357351 / 100) ≤ 9887 / 100 ∧
    coneP.C3 (357351 / 100) ≤ 3574 ∧ (3683 / 10 ^ 10 : ℝ) ≤ coneP.tstar (1 / 2) (357351 / 100) ∧
    (23 / 10 : ℝ) * (16001 / 10 ^ 11) ≤ coneP.tstar (1 / 2) (357351 / 100) :=
  ⟨cone_CsBound, cone_C1.trans (by norm_num), cone_C2.trans (by norm_num), cone_C3.trans (by norm_num),
    le_trans (by norm_num) cone_tstar, le_trans (by norm_num) cone_margin⟩

/-- Far family (v3.2), `X = 2`, `M = 0.15`, `K₂ = K₃ = 0.3`, `w = 17/125`, `f = 1`: `C_* ≤ 134945`, `C₁ ≤ 55.83`,
`C₂ ≤ 486.39`, `C₃ ≤ 134945`, `t* ≥ 9.5108e-8`, margin `15.5` over the needed `6.134e-9`. -/
theorem lemmaO_numbers_far :
    farP.CsBound 134945 ∧ farP.C1 134945 ≤ 5583 / 100 ∧ farP.C2 134945 ≤ 48639 / 100 ∧
    farP.C3 134945 ≤ 134945 ∧ (95108 / 10 ^ 12 : ℝ) ≤ farP.tstar 1 134945 ∧
    (155 / 10 : ℝ) * (6134 / 10 ^ 12) ≤ farP.tstar 1 134945 :=
  ⟨far_CsBound, far_C1.trans (by norm_num), far_C2.trans (by norm_num), far_C3, le_trans (by norm_num) far_tstar, le_trans (by norm_num) far_margin⟩

end CWFlow.Hairclip.LemmaO

/-- info: 'CWFlow.Hairclip.LemmaO.lemmaO_numbers_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.lemmaO_numbers_cone
/-- info: 'CWFlow.Hairclip.LemmaO.lemmaO_numbers_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.lemmaO_numbers_far
/-- info: 'CWFlow.Hairclip.LemmaO.cone_CsBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.cone_CsBound
/-- info: 'CWFlow.Hairclip.LemmaO.cone_C1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.cone_C1
/-- info: 'CWFlow.Hairclip.LemmaO.cone_C2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.cone_C2
/-- info: 'CWFlow.Hairclip.LemmaO.cone_C3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.cone_C3
/-- info: 'CWFlow.Hairclip.LemmaO.cone_tstar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.cone_tstar
/-- info: 'CWFlow.Hairclip.LemmaO.cone_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.cone_margin
/-- info: 'CWFlow.Hairclip.LemmaO.cone_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.cone_poly
/-- info: 'CWFlow.Hairclip.LemmaO.cone_Lam1_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.cone_Lam1_le
/-- info: 'CWFlow.Hairclip.LemmaO.cone_C1_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.cone_C1_pos
/-- info: 'CWFlow.Hairclip.LemmaO.cone_C2_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.cone_C2_pos
/-- info: 'CWFlow.Hairclip.LemmaO.far_CsBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.far_CsBound
/-- info: 'CWFlow.Hairclip.LemmaO.far_C1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.far_C1
/-- info: 'CWFlow.Hairclip.LemmaO.far_C2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.far_C2
/-- info: 'CWFlow.Hairclip.LemmaO.far_C3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.far_C3
/-- info: 'CWFlow.Hairclip.LemmaO.far_tstar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.far_tstar
/-- info: 'CWFlow.Hairclip.LemmaO.far_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.far_margin
/-- info: 'CWFlow.Hairclip.LemmaO.far_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.far_poly
/-- info: 'CWFlow.Hairclip.LemmaO.far_Lam1_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.far_Lam1_le
/-- info: 'CWFlow.Hairclip.LemmaO.far_C1_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.far_C1_pos
/-- info: 'CWFlow.Hairclip.LemmaO.far_C2_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.LemmaO.far_C2_pos
