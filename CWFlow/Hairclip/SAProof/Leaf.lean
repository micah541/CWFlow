import CWFlow.Hairclip.SAProof.LeafBox
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# WP-23a: the closed arithmetic of Lemma S(A) (`SA_leaf_statement`), proved

Items 1, 2: `LeafBox.lean`. Item 3: `N2sup ≤ 4N₂^ref`. Items 4, 5 (B2′, Lemma A:lem:z1, the ramp box;
`lemmaU/bulk/fix27_texts_v44/lemmaS_A_v44.tex:99, 106, 139, 331`, `bootstrap_v44.tex:39`) with
* `ℓ = ln(60/28) > ln 2 + 1/15 > 0.6931471803 + 1/15` (`Real.log_two_gt_d9`, `1 − x⁻¹ ≤ ln x` at `x = 15/14`);
* `x^p ≤ x(1 + (123/5000)(x − 1))` for `x ≥ 1`, `p = 5123/5000` (Bernoulli, `Real.rpow_one_add_le_one_add_mul_self`);
* rational square-root witnesses from `writeup/lean_wp/WP23a/tools/leaf_witness.py` (12 digits, outward).
Exact-rational ratios (`leaf_witness.py`): ×2.122, ×5.785, ×3.058, ×3.905, **×1.0098** (z1), ×4.856, ×17.09,
×1.2011, ×1.1758 (the last four with the Bernoulli bound for `U(28)`; the true ratios are in `RC1_FIX_REPORT.md`).
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Step3.SA

theorem ellCore_gt : (0.6931471803 : ℝ) + 1 / 15 < ellCore := by
  unfold ellCore
  have h1 : Real.log (60 / 28) = Real.log 2 + Real.log (15 / 14) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h2 := Real.log_two_gt_d9
  have h3 : 1 - (15 / 14 : ℝ)⁻¹ ≤ Real.log (15 / 14) := Real.one_sub_inv_le_log_of_pos (by norm_num)
  rw [h1]; norm_num at h3 ⊢; linarith

/-- `√(X/ℓ + 2√Y) ≤ s` from `Y ≤ y²`, `X/ℓ_lo + 2y ≤ s²`, `ℓ ≥ ℓ_lo`. -/
theorem score_le {X Y y s : ℝ} (hX : 0 ≤ X) (hy0 : 0 ≤ y) (hY : Y ≤ y ^ 2) (hs0 : 0 ≤ s)
    (hs : X / ((0.6931471803 : ℝ) + 1 / 15) + 2 * y ≤ s ^ 2) : √(X / ellCore + 2 * √Y) ≤ s := by
  have h1 : √Y ≤ y := (Real.sqrt_le_sqrt hY).trans_eq (Real.sqrt_sq hy0)
  have h2 : X / ellCore ≤ X / ((0.6931471803 : ℝ) + 1 / 15) :=
    div_le_div_of_nonneg_left hX (by norm_num) ellCore_gt.le
  exact (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq hs0)

/-- Bernoulli: `x^p ≤ x(1 + (123/5000)(x − 1))` for `x ≥ 1`. -/
theorem rpow_pExp_le {x : ℝ} (hx : 1 ≤ x) : x ^ pExp ≤ x * (1 + 123 / 5000 * (x - 1)) := by
  have hp : pExp = 1 + 123 / 5000 := by norm_num [pExp]
  rw [hp, Real.rpow_add (by linarith), Real.rpow_one]
  have h := rpow_one_add_le_one_add_mul_self (s := x - 1) (by linarith) (p := 123 / 5000) (by norm_num)
    (by norm_num)
  rw [show 1 + (x - 1) = x by ring] at h
  exact mul_le_mul_of_nonneg_left h (by linarith)

theorem S0_Ehdisp_le : S0core Ehdisp ≤ 223972007561 / 31250000000000 := by
  unfold S0core
  exact score_le (y := 29988729707 / 1250000000000000) (by norm_num [Ehdisp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]) (by norm_num)
    (by norm_num [Ehdisp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]) (by norm_num) (by norm_num [Ehdisp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons])

theorem S1_Ehdisp_le : S1core Ehdisp ≤ 1036358751257 / 10000000000000 := by
  unfold S1core
  exact score_le (y := 261147629703 / 50000000000000) (by norm_num [Ehdisp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]) (by norm_num)
    (by norm_num [Ehdisp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]) (by norm_num) (by norm_num [Ehdisp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons])

theorem S1_2Ehdisp_le : S1core (fun j => 2 * Ehdisp j) ≤ 183204075189 / 1250000000000 := by
  unfold S1core
  exact score_le (y := 261147629703 / 25000000000000) (by norm_num [Ehdisp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]) (by norm_num)
    (by norm_num [Ehdisp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]) (by norm_num) (by norm_num [Ehdisp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons])

theorem U60_le : cU * alpha1 * (60 : ℝ) ^ pExp ≤ cU * alpha1 * (60 * (1 + 123 / 5000 * (60 - 1))) :=
  mul_le_mul_of_nonneg_left (rpow_pExp_le (by norm_num)) (by norm_num [cU, alpha1])

theorem U28_le : cU * alpha1 * (28 : ℝ) ^ pExp ≤ cU * alpha1 * (28 * (1 + 123 / 5000 * (28 - 1))) :=
  mul_le_mul_of_nonneg_left (rpow_pExp_le (by norm_num)) (by norm_num [cU, alpha1])

/-- **The closed arithmetic of Lemma S(A)** holds (`SA_leaf_statement`, kind (a)). -/
theorem SA_leaf_holds : SA_leaf_statement := by
  have h0 := S0_Ehdisp_le; have h1 := S1_Ehdisp_le; have h2 := S1_2Ehdisp_le
  have u60 := U60_le; have u28 := U28_le
  have hp : (0 : ℝ) ≤ pExp := by norm_num [pExp]
  have u60p := mul_le_mul_of_nonneg_left u60 hp
  have u28p := mul_le_mul_of_nonneg_left u28 hp
  refine ⟨fun N2 _ hN => ⟨fun j => ?_, C0_0_sup hN, C0_1_sup hN, C1_0_sup hN, C1_1_sup hN⟩,
    fun N2 _ hN => ⟨C0_2_ref4 hN, C1_2_ref4 hN⟩, fun k => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hb := eh_box_sup hN
    fin_cases j
    · exact hb.1.trans (by norm_num [Ehdisp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons])
    · exact hb.2.1.trans (by norm_num [Ehdisp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons])
    · exact hb.2.2.trans (by norm_num [Ehdisp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons])
  · fin_cases k <;> norm_num [N2sup, N2ref, N2_0, N2_1, N2_2]
  · have : dCore 0 = dC0 := rfl
    rw [this]; norm_num [dC0] at h0 ⊢; linarith
  · have e1 : dCore 1 = dC1 := rfl
    rw [e1]; norm_num [dC1, chiC1] at h1 ⊢; linarith
  · norm_num [cU, alpha1] at u60 h0 ⊢; linarith
  · norm_num [cU, alpha1, pExp] at u60p h1 ⊢; linarith
  · norm_num at h2 ⊢; linarith
  · have e0 : dRamp 0 = dR0 := rfl; have e0' : chiRamp 0 = chiR0 := rfl
    rw [e0, e0']; norm_num [cU, alpha1, sI1, dR0, chiR0] at u28 ⊢; linarith
  · have e0 : dRamp 0 = dR0 := rfl; have e0' : chiRamp 0 = chiR0 := rfl
    rw [e0, e0']; norm_num [sI1, dR0, chiR0]
  · have e1 : dRamp 1 = dR1 := rfl; have e1' : chiRamp 1 = chiR1 := rfl
    rw [e1, e1']; norm_num [M1ver, ws19, dR1, chiR1]
  · have e1 : dRamp 1 = dR1 := rfl; have e1' : chiRamp 1 = chiR1 := rfl
    rw [e1, e1']; norm_num [M1ver, ws19, dR1, chiR1, cU, alpha1, pExp] at u28p ⊢; linarith

/-- info: 'CWFlow.Hairclip.Step3.SA.SA_leaf_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SA_leaf_holds

end CWFlow.Hairclip.Step3.SA
