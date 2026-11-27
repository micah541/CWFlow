import CWFlow.Hairclip.SA.Statement
import CWFlow.Hairclip.Toolkit2.Integrate

/-!
# WP-23a: Lemma A:lem:int, rule (R-sup), proved

`writeup/lean_plan/PLAN_CORE_v2.md`, WP-23a. Statement `SA_int_statement` (`SA/Statement.lean`, RC1-reviewed),
text `lemmaU/bulk/fix27_texts_v44/lemmaS_A_v44.tex:300–308` (proof of (R-sup), l.306). The proof is
`Toolkit2.rsup_bound` with `F = √F2` (variation of constants, `M = sup E` on the compact interval, the quadratic
step), then `(√F2/γ)² = F2/γ²`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA

/-- **Lemma A:lem:int (R-sup)** holds (`SA:300–308`). -/
theorem SA_int_holds : SA_int_statement := by
  intro τ₁ τ' E E' 𝔰 q γ F2 Dsrc chat oh E0 hle1 hγ hF2 hco hc hd hi hE0 hs hq hineq hqc hD hEa τ hτ
  have h := Toolkit2.rsup_bound (F := √F2) (c := chat + oh) (D := Dsrc) hle1 hγ (Real.sqrt_nonneg _) hco
    hc hd hi hE0 hs hq hineq hqc (fun t ht => hD t ht) hEa τ hτ
  have e : (√F2 / γ) ^ 2 = F2 / γ ^ 2 := by rw [div_pow, Real.sq_sqrt hF2]
  rw [e] at h
  unfold rsup
  exact h

/-- info: 'CWFlow.Hairclip.Step3.SA.SA_int_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SA_int_holds

end CWFlow.Hairclip.Step3.SA
