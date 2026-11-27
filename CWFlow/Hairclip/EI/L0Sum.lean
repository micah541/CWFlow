import CWFlow.Hairclip.EI.L0Common

/-!
# WP-21a: Minkowski for finite sums of `cᵢ|fᵢ|` (continuous `fᵢ`, `cᵢ ≥ 0`)

`‖Σᵢ cᵢ|fᵢ|‖_W ≤ Σᵢ cᵢ‖fᵢ‖_W`: the step "monomial by monomial" of `ei:133–134`.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EI

open CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit

theorem wl2_zero (W : ℝ → ℝ) (a b : ℝ) : wl2 W a b (fun _ => (0 : ℝ)) = 0 := by simp [wl2]

theorem wl2_sum_le {ι : Type*} (s : Finset ι) {W : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hW : ∀ x ∈ Icc a b, 0 ≤ W x)
    (hWc : ContinuousOn W (Icc a b)) (c : ι → ℝ) (f : ι → ℝ → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hf : ∀ i ∈ s, ContinuousOn (f i) (Icc a b)) :
    wl2 W a b (fun x => ∑ i ∈ s, c i * |f i x|) ≤ ∑ i ∈ s, c i * wl2 W a b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wl2_zero]
  | insert j s hj ih =>
    have hcj := hc j (Finset.mem_insert_self j s)
    have hfj := hf j (Finset.mem_insert_self j s)
    have hcs : ∀ i ∈ s, 0 ≤ c i := fun i hi => hc i (Finset.mem_insert_of_mem hi)
    have hfs : ∀ i ∈ s, ContinuousOn (f i) (Icc a b) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have cs : ContinuousOn (fun x => ∑ i ∈ s, c i * |f i x|) (Icc a b) :=
      continuousOn_finsetSum _ fun i hi => continuousOn_const.mul (hfs i hi).abs
    simp only [Finset.sum_insert hj]
    calc wl2 W a b (fun x => c j * |f j x| + ∑ i ∈ s, c i * |f i x|)
        ≤ wl2 W a b (fun x => c j * |f j x|) + wl2 W a b (fun x => ∑ i ∈ s, c i * |f i x|) :=
          wl2_add_le_c hab hW hWc (continuousOn_const.mul hfj.abs) cs
      _ ≤ c j * wl2 W a b (f j) + ∑ i ∈ s, c i * wl2 W a b (f i) := by
          rw [wl2_cabs hcj]; exact add_le_add le_rfl (ih hcs hfs)

end CWFlow.Hairclip.EI
