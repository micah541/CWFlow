import CWFlow.Hairclip.P3.Energy

/-!
# WP-27, Step 3 (l.71–72): (EI) as one integral

`d/dt ∫ η⁴ φ_j² ≤ ∫ EIint_j`, `EIint_j = −(3/2) η⁴ φ_{j+2}² + 16c₁² φ_{j+1}² + 4c₂² φ_j² + 2Σ η⁴ |φ_1 φ_j φ_{j+2}|
+ 2Σ η⁴ |φ_2 φ_j φ_{j+1}| + 2η⁴ φ_j Q_j`, `c₁ = 4M₁ + ΣK`, `c₂ = 12M₁² + 4M₂ + 12M₁ΣK + K²`.
-/

open Set Real Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.P3

open CWFlow.Hairclip.LemmaO

variable {t₁ a b : ℝ} {h : ℝ × ℝ → ℝ}

/-- The (EI) integrand (l.71). -/
def EIint (t₁ a b : ℝ) (h : ℝ × ℝ → ℝ) (η : ℝ → ℝ) (M₁ M₂ Sg Kb : ℝ) (j : ℕ) (t x : ℝ) : ℝ :=
  -(3 / 2) * η x ^ 4 * Phi t₁ a b h (j + 2) (t, x) ^ 2 +
    16 * (4 * M₁ + Sg * Kb) ^ 2 * Phi t₁ a b h (j + 1) (t, x) ^ 2 +
    4 * (12 * M₁ ^ 2 + 4 * M₂ + 12 * M₁ * Sg * Kb + Kb ^ 2) ^ 2 * Phi t₁ a b h j (t, x) ^ 2 +
    2 * Sg * η x ^ 4 * |Phi t₁ a b h 1 (t, x) * Phi t₁ a b h j (t, x) * Phi t₁ a b h (j + 2) (t, x)| +
    2 * Sg * η x ^ 4 * |Phi t₁ a b h 2 (t, x) * Phi t₁ a b h j (t, x) * Phi t₁ a b h (j + 1) (t, x)| +
    2 * η x ^ 4 * Phi t₁ a b h j (t, x) * qev (Phi t₁ a b h) (Qs j) (t, x)

section
variable (ht : 0 < t₁) (hab : a < b) (hh : Sm t₁ a b h)
  (heq : ∀ q ∈ rect t₁ a b, pdt t₁ a b h q = -(Vf t₁ a b h q * Phi t₁ a b h 2 q))
  {α β M₁ M₂ : ℝ} {η η₁ η₂ : ℝ → ℝ} (hα : a ≤ α) (hαβ : α ≤ β) (hβ : β ≤ b) (hc : Cut α β M₁ M₂ η η₁ η₂)
include ht hab hh heq hα hαβ hβ hc

theorem continuousOn_EIint (Sg Kb : ℝ) (j : ℕ) {t : ℝ} (htI : t ∈ Icc 0 t₁) :
    ContinuousOn (fun x => EIint t₁ a b h η M₁ M₂ Sg Kb j t x) (Icc α β) := by
  have cF := fun i => slice_cont (sm_Phi ht hab hh i) htI hα hβ
  have cQ := slice_cont (sm_qev ht hab hh (Qs j)) htI hα hβ
  have := hc.cont0.continuousOn (s := Icc α β)
  have := cF 1; have := cF 2; have := cF j; have := cF (j + 1); have := cF (j + 2)
  simp only [EIint]
  fun_prop

/-- **(EI)** (l.71–72). -/
theorem EI_integral (Sg Kb : ℝ) (j : ℕ) {t : ℝ} (htI : t ∈ Ioo 0 t₁)
    (hPb : ∀ x ∈ Icc α β, |Pf t₁ a b h (t, x)| ≤ Sg) (hKb : ∀ x ∈ Icc α β, |Kf t₁ a b h (t, x)| ≤ Kb) :
    ∫ x in α..β, η x ^ 4 * (2 * Phi t₁ a b h j (t, x) * pdt t₁ a b (Phi t₁ a b h j) (t, x)) ≤
      ∫ x in α..β, EIint t₁ a b h η M₁ M₂ Sg Kb j t x := by
  have htI' : t ∈ Icc 0 t₁ := ⟨htI.1.le, htI.2.le⟩
  have cF := fun i => slice_cont (sm_Phi ht hab hh i) htI' hα hβ
  have cQ := slice_cont (sm_qev ht hab hh (Qs j)) htI' hα hβ
  have cP := slice_cont (sm_P ht hab hh) htI' hα hβ
  have cK := slice_cont (sm_K ht hab hh) htI' hα hβ
  have cW := slice_cont (sm_W ht hab hh) htI' hα hβ
  have c0 := hc.cont0.continuousOn (s := Icc α β)
  have c1 := hc.cont1.continuousOn (s := Icc α β)
  have c2 := hc.c2.continuousOn (s := Icc α β)
  set A : ℝ → ℝ := fun x => η x ^ 4 * (Phi t₁ a b h j (t, x) * Phi t₁ a b h (j + 4) (t, x))
  set C : ℝ → ℝ := fun x => 2 * η x ^ 4 * Phi t₁ a b h j (t, x) * qev (Phi t₁ a b h) (Qs j) (t, x) +
    2 * η x ^ 4 * Zf t₁ a b h (t, x) * Phi t₁ a b h j (t, x) * Phi t₁ a b h (j + 1) (t, x)
  set B : ℝ → ℝ := fun x => η x ^ 4 * Phi t₁ a b h (j + 2) (t, x) ^ 2 +
    2 * chiP t₁ a b h η η₁ (t, x) * Phi t₁ a b h (j + 1) (t, x) * Phi t₁ a b h (j + 2) (t, x) +
    gP t₁ a b h η η₁ η₂ (t, x) * Phi t₁ a b h j (t, x) * Phi t₁ a b h (j + 2) (t, x)
  have iA : IntervalIntegrable A volume α β := by
    refine ContinuousOn.intervalIntegrable_of_Icc hαβ ?_
    have := cF j; have := cF (j + 4); simp only [A]; fun_prop
  have iB : IntervalIntegrable B volume α β := by
    refine ContinuousOn.intervalIntegrable_of_Icc hαβ ?_
    have := cF 1; have := cF j; have := cF (j + 1); have := cF (j + 2)
    simp only [B, chiP, gP]; fun_prop
  have iC : IntervalIntegrable C volume α β := by
    refine ContinuousOn.intervalIntegrable_of_Icc hαβ ?_
    have := cF 2; have := cF j; have := cF (j + 1)
    simp only [C, Zf]; fun_prop
  have e1 : ∫ x in α..β, η x ^ 4 * (2 * Phi t₁ a b h j (t, x) * pdt t₁ a b (Phi t₁ a b h j) (t, x)) =
      ∫ x in α..β, (-2 * A x + C x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hαβ] at hx
    have hq : (t, x) ∈ rect t₁ a b := ⟨htI', hα.trans hx.1, hx.2.trans hβ⟩
    simp only [A, C]
    rw [pdt_Phi ht hab hh heq j hq]
    ring
  have e2 : ∫ x in α..β, (-2 * A x + C x) = ∫ x in α..β, (-2 * B x + C x) := by
    rw [intervalIntegral.integral_add (iA.const_mul _) iC, intervalIntegral.integral_add (iB.const_mul _) iC,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    congr 2
    exact flux_identity ht hab hh hα hαβ hβ hc j htI'
  rw [e1, e2]
  apply intervalIntegral.integral_mono_on hαβ ((iB.const_mul _).add iC)
    ((continuousOn_EIint ht hab hh heq hα hαβ hβ hc Sg Kb j htI').intervalIntegrable_of_Icc hαβ)
  intro x hx
  have hq : (t, x) ∈ rect t₁ a b := ⟨htI', hα.trans hx.1, hx.2.trans hβ⟩
  simp only [B, C, EIint, chiP, gP, Zf]
  have := ei_pointwise (e := η x) (e1 := η₁ x) (e2 := η₂ x) (P := Pf t₁ a b h (t, x)) (K := Kf t₁ a b h (t, x))
    (W := Wf t₁ a b h (t, x)) (F1 := Phi t₁ a b h 1 (t, x)) (F2 := Phi t₁ a b h 2 (t, x))
    (f0 := Phi t₁ a b h j (t, x)) (f1 := Phi t₁ a b h (j + 1) (t, x)) (f2 := Phi t₁ a b h (j + 2) (t, x))
    (Q := qev (Phi t₁ a b h) (Qs j) (t, x)) (hc.nonneg x) (hc.le_one x) (hc.b1 x) (hc.b2 x) (hPb x hx) (hKb x hx)
    (Wf_pos _).le (Wf_le_one _)
  convert this using 1 <;> ring

end

end CWFlow.Hairclip.P3
