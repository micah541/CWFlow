import CWFlow.Hairclip.SAProof.LemmaD

/-!
# WP-23a: the closed arithmetic of Lemma S(A), part 1 (helper lemmas and a numerical probe)

Helpers for `SA_leaf_statement` (`SA/Statement.lean`): an upper bound of the rule (R-sup) from rational square-root
witnesses (`rsup_le_of`), monotonicity of `Aof` in the outer data `N̄²` and the lower-level energies, signs of
the `SAlit` tables. The witnesses are computed in exact rationals by `writeup/lean_wp/WP23a/tools/gen_leaf.py`
(record `leaf_lits.json`).
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Step3.SA

/-- **Upper bound of the rule (R-sup)** from witnesses `f ≥ √F2`, `w ≥ √(A̅ + F2/γ²)`. -/
theorem rsup_le_of {γ F2 A Ab f w R : ℝ} (hγ : 0 < γ) (hA : A ≤ Ab) (hf0 : 0 ≤ f) (hf : F2 ≤ f ^ 2)
    (hw0 : 0 ≤ w) (hw : Ab + F2 / γ ^ 2 ≤ w ^ 2) (hR : Ab + 2 * (F2 / γ ^ 2) + 2 * (f / γ) * w ≤ R) :
    rsup γ F2 A ≤ R := by
  unfold rsup
  have h1 : √F2 ≤ f := (Real.sqrt_le_sqrt hf).trans_eq (Real.sqrt_sq hf0)
  have h2 : √(A + F2 / γ ^ 2) ≤ w := (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq hw0)
  have h3 : √F2 / γ ≤ f / γ := div_le_div_of_nonneg_right h1 hγ.le
  have h5 : √F2 / γ * √(A + F2 / γ ^ 2) ≤ f / γ * w :=
    mul_le_mul h3 h2 (Real.sqrt_nonneg _) (div_nonneg hf0 hγ.le)
  linarith

theorem ohOf_le_of {kap : Fin 3 → Fin 3 → ℝ} {N2 Nb : Fin 3 → ℝ} {j : Fin 3} (hk : ∀ k, 0 ≤ kap j k)
    (hN : ∀ k, N2 k ≤ Nb k) : ohOf kap N2 j ≤ ohOf kap Nb j :=
  Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hN k) (hk k)

/-- `Aof` is monotone in `N̄²` and in the lower-level energies. -/
theorem Aof_le (K : SAConsts) {N2 Nb HO E Eb : Fin 3 → ℝ} {j : Fin 3} (hgp : 0 < K.gp j)
    (hG : ∀ i l, 0 ≤ K.Gh i l) (hk : ∀ k, 0 ≤ K.kap j k) (hN : ∀ k, N2 k ≤ Nb k)
    (hE : ∀ i : Fin 3, i < j → E i ≤ Eb i) : K.Aof N2 HO E j ≤ K.Aof Nb HO Eb j := by
  unfold SAConsts.Aof
  have := div_le_div_of_nonneg_right (add_le_add (coupOf_le hG hE) (ohOf_le_of hk hN)) hgp.le
  linarith

theorem fin3_0_lt_1 : (0 : Fin 3) < 1 := by decide
theorem fin3_0_lt_2 : (0 : Fin 3) < 2 := by decide
theorem fin3_1_lt_2 : (1 : Fin 3) < 2 := by decide

theorem SAlit_Gh_nonneg : ∀ i l, 0 ≤ SAlit.Gh i l := by
  intro i l
  fin_cases i <;> fin_cases l <;> norm_num [SAlit, G10, G20, G21]

theorem SAlit_kap_nonneg : ∀ i l, 0 ≤ SAlit.kap i l := by
  intro i l
  fin_cases i <;> fin_cases l <;>
    norm_num [SAlit, kap00, kap01, kap02, kap10, kap11, kap12, kap20, kap21, kap22]

theorem SAlit_gp_pos : ∀ j, 0 < SAlit.gp j := by
  intro j; fin_cases j <;> norm_num [SAlit, gp0, gp1, gp2]

/-- Numerical probe: `A̅₀` at the supersolution box. -/
example : SAlit.Aof N2sup HOdat (fun _ => 0) 0 ≤ 1.194897761819817822536e-6 := by
  norm_num [SAConsts.Aof, coupOf, ohOf, Fin.sum_univ_three, SAlit, HOdat, H2thr, H2fthr, N2sup, Dsrc0, gp0,
    kap00, kap01, kap02, N2_0, N2_1, N2_2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

/-- info: 'CWFlow.Hairclip.Step3.SA.rsup_le_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rsup_le_of
/-- info: 'CWFlow.Hairclip.Step3.SA.Aof_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Aof_le

end CWFlow.Hairclip.Step3.SA
