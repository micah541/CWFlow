import CWFlow.Hairclip.SA.Statement
import CWFlow.Hairclip.Toolkit2.WindowSobolev

/-!
# WP-23a: the core Sobolev step (Lemma A:lem:z1, Theorem (c)), proved

`writeup/lean_plan/PLAN_CORE_v2.md`, WP-23a. Statement `SA_coreSobolev_statement` (`SA/Statement.lean`).
Text `lemmaU/bulk/fix27_texts_v44/lemmaS_A_v44.tex:106–108` (Lemma A:lem:z1 proof), `:331` (Theorem (c));
script `fix13_v37chain/t2_A/rigor/assembly_rep.py` (`conv = 60/28`, `ell = ln(60/28)`, `S0`, `S1`).

On `I = [ln 28, ln 60]`, `ℓ = ln(60/28)`: `ω = 28/e^s ≥ 28/60`, so `∫_I z_j² ≤ (60/28)E_j =: E^u_j`; then the window
Sobolev bound (`Toolkit2.abs_le_of_energy`) with `G = z₀`, `G′ = z₁` gives `|z₀| ≤ S^v_0(E)`, and with `G = z₁`,
`G′ = z₂` gives `|z₁| ≤ (E^u_1/ℓ + 2√(E^u_1E^u_2))^{1/2} ≤ S^v_1(E)`. (The statement's `S^v_1` has
`√(E^u_1(E^u_1 + E^u_2))`, the form of `SA:108`; it dominates.)
-/

open Set Real MeasureTheory intervalIntegral
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.SA

open CWFlow.Hairclip.Toolkit2

/-- `ω = 28/e^s ≥ 28/60` on `[ln 28, ln 60]` turns the `ω`-energy into an unweighted bound. -/
theorem unweighted_le {g : ℝ → ℝ} {E : ℝ} (hg : ContinuousOn g (Icc (Real.log 28) (Real.log 60)))
    (h : (∫ s in Real.log 28..Real.log 60, 28 / Real.exp s * g s ^ 2) ≤ E) :
    (∫ s in Real.log 28..Real.log 60, g s ^ 2) ≤ 60 / 28 * E := by
  have hl : Real.log 28 ≤ Real.log 60 := Real.log_le_log (by norm_num) (by norm_num)
  have hpt : ∀ s ∈ Icc (Real.log 28) (Real.log 60), g s ^ 2 ≤ 60 / 28 * (28 / Real.exp s * g s ^ 2) := by
    intro s hs
    have he : Real.exp s ≤ 60 := by
      calc Real.exp s ≤ Real.exp (Real.log 60) := Real.exp_le_exp.mpr hs.2
        _ = 60 := Real.exp_log (by norm_num)
    have hpos := Real.exp_pos s
    have h1 : 1 ≤ 60 / 28 * (28 / Real.exp s) := by
      rw [show 60 / 28 * (28 / Real.exp s) = 60 / Real.exp s by field_simp]
      rw [le_div_iff₀ hpos]; linarith
    nlinarith [sq_nonneg (g s)]
  calc (∫ s in Real.log 28..Real.log 60, g s ^ 2)
      ≤ ∫ s in Real.log 28..Real.log 60, 60 / 28 * (28 / Real.exp s * g s ^ 2) :=
        intervalIntegral.integral_mono_on hl ((hg.pow 2).intervalIntegrable_of_Icc hl)
          (((Continuous.continuousOn (continuous_const.div Real.continuous_exp fun s => (Real.exp_pos s).ne')).mul (hg.pow 2)).const_smul (60 / 28 : ℝ)
            |>.intervalIntegrable_of_Icc hl) hpt
    _ = 60 / 28 * ∫ s in Real.log 28..Real.log 60, 28 / Real.exp s * g s ^ 2 :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ 60 / 28 * E := mul_le_mul_of_nonneg_left h (by norm_num)

/-- **The core Sobolev step** holds (`SA:108`, `SA:331`). -/
theorem SA_coreSobolev_holds : SA_coreSobolev_statement := by
  intro v E hv hE y hy
  set g : ℝ → ℝ := fun s => v (Real.exp s)
  set U := Ioo (Real.log 14) (Real.log 700)
  have hU : IsOpen U := isOpen_Ioo
  set a := Real.log 28; set b := Real.log 60
  have hab : a < b := Real.log_lt_log (by norm_num) (by norm_num)
  have hIU : Icc a b ⊆ U := Icc_subset_Ioo (Real.log_lt_log (by norm_num) (by norm_num))
    (Real.log_lt_log (by norm_num) (by norm_num))
  -- regularity of `g`, `g′`, `g″` on `[a, b]`
  have hd1 : ContDiffOn ℝ 1 (deriv g) U := hv.deriv_of_isOpen hU (by norm_num)
  have cg : ContinuousOn g (Icc a b) := hv.continuousOn.mono hIU
  have cg1 : ContinuousOn (deriv g) (Icc a b) := (hv.continuousOn_deriv_of_isOpen hU (by norm_num)).mono hIU
  have cg2 : ContinuousOn (deriv (deriv g)) (Icc a b) :=
    (hd1.continuousOn_deriv_of_isOpen hU le_rfl).mono hIU
  have dg : ∀ z ∈ Ioo a b, HasDerivAt g (deriv g z) z := fun z hz =>
    ((hv.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds (hIU (Ioo_subset_Icc_self hz)))).hasDerivAt
  have dg1 : ∀ z ∈ Ioo a b, HasDerivAt (deriv g) (deriv (deriv g) z) z := fun z hz =>
    ((hd1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hIU (Ioo_subset_Icc_self hz)))).hasDerivAt
  have s0 : ∀ s, sDer 0 v s = g s := fun s => by simp [g]
  have s1 : ∀ s, sDer 1 v s = deriv g s := fun s => by simp only [sDer, iteratedDeriv_one]; rfl
  have s2 : ∀ s, sDer 2 v s = deriv (deriv g) s := fun s => by
    simp only [sDer, iteratedDeriv_succ]; rfl
  -- unweighted energies
  have hE0 := hE 0; have hE1 := hE 1; have hE2 := hE 2
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at hE0 hE1 hE2
  simp only [s0] at hE0; simp only [s1] at hE1; simp only [s2] at hE2
  have u0 := unweighted_le cg hE0
  have u1 := unweighted_le cg1 hE1
  have u2 := unweighted_le cg2 hE2
  have hell : b - a = ellCore := by
    simp only [a, b, ellCore]; rw [Real.log_div (by norm_num) (by norm_num)]
  have hy0 : 0 < y := by linarith [hy.1]
  have hs : Real.log y ∈ Icc a b := ⟨Real.log_le_log (by norm_num) hy.1, Real.log_le_log hy0 hy.2⟩
  have hE1n : 0 ≤ 60 / 28 * E 1 :=
    (intervalIntegral.integral_nonneg hab.le fun _ _ => sq_nonneg _).trans u1
  constructor
  · have h := abs_le_of_energy hab cg cg1 dg u0 u1 (Real.log y) hs
    rw [hell] at h
    have e : g (Real.log y) = v y := by simp only [g]; rw [Real.exp_log hy0]
    rw [e] at h
    exact h
  · have h := abs_le_of_energy hab cg1 cg2 dg1 u1 u2 (Real.log y) hs
    rw [hell, ← s1] at h
    refine h.trans (Real.sqrt_le_sqrt ?_)
    have hE2n : 0 ≤ 60 / 28 * E 2 :=
      (intervalIntegral.integral_nonneg hab.le fun _ _ => sq_nonneg _).trans u2
    have : √(60 / 28 * E 1 * (60 / 28 * E 2)) ≤ √(60 / 28 * E 1 * (60 / 28 * E 1 + 60 / 28 * E 2)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) hE1n)
    linarith

/-- info: 'CWFlow.Hairclip.Step3.SA.SA_coreSobolev_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SA_coreSobolev_holds

end CWFlow.Hairclip.Step3.SA
