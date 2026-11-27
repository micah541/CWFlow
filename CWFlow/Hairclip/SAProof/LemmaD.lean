import CWFlow.Hairclip.SA.Statement
import CWFlow.Hairclip.Toolkit2.Integrate

/-!
# WP-23a: Lemma D (window form, certified form), proved

`writeup/lean_plan/PLAN_CORE_v2.md`, WP-23a. Statement `SA_lemmaD_statement` (`SA/Statement.lean`, RC1-reviewed;
certified form of text item T-1: constants `C0_k = (Ê_k + D^src_k)/(r a)`, `C1_k = (2F2/γ + ĉ_k + oh_k + D^s_k)/(r a)`
with the constant coupling `ĉ_k = coupOf Gh Ê k`). Text: `lemmaU/bulk/fix27_texts_v44/lemmaU_v44.tex:173–190`
(proof l.186), `lemmaS_A_v44.tex:317–322`.

Proof (`LU:186`): `2√E √F2 ≤ (γ/2)E + 2F2/γ`; `coup_k(τ) ≤ ĉ_k` from (D3) at the levels `i < k` and `Ĝ ≥ 0`;
integrate over the window (`Toolkit2.window_integral_le`), drop `E(τ_a + T) ≥ 0` and `(γ/2)∫E ≥ 0`, use (D2) and
(D3) at `τ_a`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA

/-- `2√E √F2 ≤ (γ/2)E + 2F2/γ` (Young). -/
theorem two_sqrt_mul_le {E F2 γ : ℝ} (hE : 0 ≤ E) (hF2 : 0 ≤ F2) (hγ : 0 < γ) :
    2 * √E * √F2 ≤ γ / 2 * E + 2 * F2 / γ := by
  set s := √E; set f := √F2
  have hs : s ^ 2 = E := Real.sq_sqrt hE
  have hf : f ^ 2 = F2 := Real.sq_sqrt hF2
  rw [← hs, ← hf, ← sub_nonneg]
  have : γ / 2 * s ^ 2 + 2 * f ^ 2 / γ - 2 * s * f = (γ * s - 2 * f) ^ 2 / (2 * γ) := by
    field_simp; ring
  rw [this]; positivity

/-- `coup_k(τ) ≤ ĉ_k` from `E_i(τ) ≤ Ê_i` (`i < k`) and `Ĝ ≥ 0`. -/
theorem coupOf_le {Gh : Fin 3 → Fin 3 → ℝ} {E Eh : Fin 3 → ℝ} {k : Fin 3} (hG : ∀ i l : Fin 3, 0 ≤ Gh i l)
    (hE : ∀ i : Fin 3, i < k → E i ≤ Eh i) : coupOf Gh E k ≤ coupOf Gh Eh k := by
  unfold coupOf
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h
  · have he : 0 ≤ e28 := by unfold e28; positivity
    exact mul_le_mul_of_nonneg_left (hE i h) (mul_nonneg (hG k i) he)
  · exact le_rfl

/-- **Lemma D (window form, certified form)** holds (`LU:173–190`, `SA:317–322`). -/
theorem SA_lemmaD_holds : SA_lemmaD_statement := by
  intro τ₁ τ' E E' x 𝔰 k Gh kap N2 Eh γ r a F2 Dsrc Ds _hle1 hγ hr ha hF2 hG hc hd hi hE0 _hEi hx hs hineq
    hwin hEh τa T hW
  obtain ⟨h1, hT, h2⟩ := hW
  have hab : τa ≤ τa + T := by linarith
  have hsub : Icc τa (τa + T) ⊆ Icc τ₁ τ' := Icc_subset_Icc h1 h2
  have hsubu : uIcc τa (τa + T) ⊆ uIcc τ₁ τ' := by
    rw [uIcc_of_le hab, uIcc_of_le (h1.trans (hab.trans h2))]; exact hsub
  have hsubo : Ioo τa (τa + T) ⊆ Ioo τ₁ τ' := Ioo_subset_Ioo h1 h2
  set C := 2 * F2 / γ + coupOf Gh Eh k + ohOf kap N2 k
  have hra : 0 < r * a := mul_pos hr ha
  have hpt : ∀ t ∈ Ioo τa (τa + T), E' k t + r * a * x t ≤ 𝔰 t + C := by
    intro t ht
    have ht' := hsubo ht
    have htc : t ∈ Icc τ₁ τ' := Ioo_subset_Icc_self ht'
    have hi1 := hineq t ht'
    have hE := hE0 t htc
    have hy := two_sqrt_mul_le hE hF2 hγ
    have hcp := coupOf_le (E := fun i => E i t) (Eh := Eh) (k := k) hG
      (fun i hik => hEh i hik.le t htc)
    have hγE : 0 ≤ γ / 2 * E k t := by positivity
    simp only [C]
    linarith
  have hg : IntervalIntegrable (fun t => 𝔰 t + C) volume τa (τa + T) :=
    (hs.mono_set hsubu).add intervalIntegrable_const
  have hmain := Toolkit2.window_integral_le (L := E k) (L' := E' k) (x := x) (g := fun t => 𝔰 t + C)
    (Lmax := Eh k) hab hra ((hc.mono hsub)) (fun t ht => hd t (hsubo ht)) (hi.mono_set hsubu) (hx.mono_set hsubu)
    hg hpt (hE0 _ (hsub (right_mem_Icc.mpr hab))) (hEh k le_rfl τa (hsub (left_mem_Icc.mpr hab)))
  rw [intervalIntegral.integral_add (hs.mono_set hsubu) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hmain
  have hwk := hwin τa T ⟨h1, hT, h2⟩
  have hfin : (Eh k + ((∫ t in τa..τa + T, 𝔰 t) + T * C)) / (r * a)
      ≤ (Eh k + Dsrc) / (r * a) + (C + Ds) / (r * a) * T := by
    have e2 : (Eh k + Dsrc) / (r * a) + (C + Ds) / (r * a) * T = (Eh k + Dsrc + (C + Ds) * T) / (r * a) := by
      ring
    rw [e2]
    exact div_le_div_of_nonneg_right (by linarith) hra.le
  have e : C + Ds = 2 * F2 / γ + coupOf Gh Eh k + ohOf kap N2 k + Ds := by simp only [C]
  rw [e] at hfin
  exact hmain.trans hfin

/-- info: 'CWFlow.Hairclip.Step3.SA.SA_lemmaD_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SA_lemmaD_holds

end CWFlow.Hairclip.Step3.SA
