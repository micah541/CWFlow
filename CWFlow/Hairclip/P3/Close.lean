import CWFlow.Hairclip.P3.Sob
import CWFlow.Hairclip.P3.Gronwall
import CWFlow.Hairclip.P3.StepsPt

/-!
# WP-27: closing one energy step with Grönwall (Steps 4–6, l.76, l.84, l.105)

Context `RCtx`: on `R = [0, t₁] × [a, b]`, `h` smooth, (G) in the form `∂_t h = −V φ_2`, `|h_x| ≤ Σ`, `|κ| ≤ K`,
`∫_a^b φ_1² ≤ E`. With `Y_m = ∫ η⁴ φ_m²`, `D_m = ∫ η⁴ φ_{m+2}²` on a window, a step inequality
`∫ EIint_m ≤ −D_m + c_A(1 + An_2 + An_3) Y_m + c_B(1 + An_m + An_{m+1})` gives, by (EI) and Grönwall,
`Y_m ≤ (Y_m(0) + I_m) e^{I_{23}}` and `∫₀^{t₁} D_m ≤ …` (`close_step`).
-/

open Set Real Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.P3

open CWFlow.Hairclip.LemmaO

/-- The rectangle context of Proposition 1 on `[0, t₁] × [a, b]`. -/
structure RCtx (t₁ a b Sg Kb E : ℝ) (h : ℝ × ℝ → ℝ) : Prop where
  ht : 0 < t₁
  hab : a < b
  hh : Sm t₁ a b h
  heq : ∀ q ∈ rect t₁ a b, pdt t₁ a b h q = -(Vf t₁ a b h q * Phi t₁ a b h 2 q)
  hP : ∀ q ∈ rect t₁ a b, |Pf t₁ a b h q| ≤ Sg
  hK : ∀ q ∈ rect t₁ a b, |Kf t₁ a b h q| ≤ Kb
  hE : ∀ t ∈ Icc 0 t₁, ∫ x in a..b, Phi t₁ a b h 1 (t, x) ^ 2 ≤ E

/-- `Y = ∫_α^β η⁴ φ_i²`. -/
def Yc (t₁ a b : ℝ) (h : ℝ × ℝ → ℝ) (η : ℝ → ℝ) (α β : ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  ∫ x in α..β, η x ^ 4 * Phi t₁ a b h i (t, x) ^ 2

variable {t₁ a b Sg Kb E : ℝ} {h : ℝ × ℝ → ℝ}

section
variable (C : RCtx t₁ a b Sg Kb E h) {α β : ℝ} (hα : a ≤ α) (hαβ : α ≤ β) (hβ : β ≤ b)
include C hα hαβ hβ

theorem RCtx.cont_An (i : ℕ) : ContinuousOn (An t₁ a b h α β i) (Icc 0 t₁) := by
  have hsub : Icc 0 t₁ ×ˢ Icc α β ⊆ rect t₁ a b := prod_mono le_rfl (Icc_subset_Icc hα hβ)
  have := cutoffEnergy_continuousOn (φ := fun _ => (1 : ℝ)) hαβ continuousOn_const
    ((sm_Phi C.ht C.hab C.hh i).continuousOn.mono hsub)
  show ContinuousOn (fun s => ∫ x in α..β, Phi t₁ a b h i (s, x) ^ 2) (Icc 0 t₁)
  simpa using this

theorem RCtx.cont_Yc {η : ℝ → ℝ} (hη : Continuous η) (i : ℕ) : ContinuousOn (Yc t₁ a b h η α β i) (Icc 0 t₁) := by
  have hsub : Icc 0 t₁ ×ˢ Icc α β ⊆ rect t₁ a b := prod_mono le_rfl (Icc_subset_Icc hα hβ)
  exact cutoffEnergy_continuousOn (φ := fun x => η x ^ 4) hαβ ((hη.pow 4).continuousOn)
    ((sm_Phi C.ht C.hab C.hh i).continuousOn.mono hsub)

theorem RCtx.An1_le {t : ℝ} (ht : t ∈ Icc 0 t₁) : An t₁ a b h α β 1 t ≤ E := by
  refine le_trans ?_ (C.hE t ht)
  have hc := (slice_cont (sm_Phi C.ht C.hab C.hh 1) ht le_rfl le_rfl).pow 2
  exact intervalIntegral.integral_mono_interval hα hαβ hβ
    (Eventually.of_forall fun _ => sq_nonneg _) (hc.intervalIntegrable_of_Icc C.hab.le)

theorem RCtx.An0_le {t : ℝ} (ht : t ∈ Icc 0 t₁) : An t₁ a b h α β 0 t ≤ Kb ^ 2 * (β - α) := by
  have hc := (slice_cont (sm_Phi C.ht C.hab C.hh 0) ht hα hβ).pow 2
  calc An t₁ a b h α β 0 t ≤ ∫ x in α..β, Kb ^ 2 :=
        intervalIntegral.integral_mono_on hαβ (hc.intervalIntegrable_of_Icc hαβ) intervalIntegrable_const
          fun x hx => sq_le_of_abs_le (C.hK _ ⟨ht, hα.trans hx.1, hx.2.trans hβ⟩)
    _ = Kb ^ 2 * (β - α) := by simp; ring

end

/-- **Closing a step** with (EI) and Grönwall. -/
theorem close_step (C : RCtx t₁ a b Sg Kb E h) {α β M₁ M₂ : ℝ} {η η₁ η₂ : ℝ → ℝ} (hα : a ≤ α) (hαβ : α ≤ β)
    (hβ : β ≤ b) (hc : Cut α β M₁ M₂ η η₁ η₂) (m : ℕ) {cA cB I23 Im : ℝ} (hcA : 0 ≤ cA) (hcB : 0 ≤ cB)
    (hstep : ∀ t ∈ Ioo 0 t₁, ∫ x in α..β, EIint t₁ a b h η M₁ M₂ Sg Kb m t x ≤
      -Yc t₁ a b h η α β (m + 2) t +
        cA * (1 + An t₁ a b h α β 2 t + An t₁ a b h α β 3 t) * Yc t₁ a b h η α β m t +
        cB * (1 + An t₁ a b h α β m t + An t₁ a b h α β (m + 1) t))
    (hI23 : ∫ t in (0 : ℝ)..t₁, cA * (1 + An t₁ a b h α β 2 t + An t₁ a b h α β 3 t) ≤ I23)
    (hIm : ∫ t in (0 : ℝ)..t₁, cB * (1 + An t₁ a b h α β m t + An t₁ a b h α β (m + 1) t) ≤ Im) :
    (∀ t ∈ Icc 0 t₁, Yc t₁ a b h η α β m t ≤ (Yc t₁ a b h η α β m 0 + Im) * exp I23) ∧
      ∫ t in (0 : ℝ)..t₁, Yc t₁ a b h η α β (m + 2) t ≤
        Yc t₁ a b h η α β m 0 + Im + I23 * ((Yc t₁ a b h η α β m 0 + Im) * exp I23) := by
  have cA2 := C.cont_An hα hαβ hβ 2; have cA3 := C.cont_An hα hαβ hβ 3
  have cAm := C.cont_An hα hαβ hβ m; have cAm1 := C.cont_An hα hαβ hβ (m + 1)
  have nn : ∀ i t, 0 ≤ An t₁ a b h α β i t := fun i t => An_nonneg hαβ i t
  have Ynn : ∀ i t, 0 ≤ Yc t₁ a b h η α β i t := fun i t =>
    intervalIntegral.integral_nonneg hαβ fun x _ => mul_nonneg (pow_nonneg (hc.nonneg x) 4) (sq_nonneg _)
  have hA0 : ∀ t ∈ Icc 0 t₁, 0 ≤ cA * (1 + An t₁ a b h α β 2 t + An t₁ a b h α β 3 t) := fun t _ =>
    mul_nonneg hcA (by have := nn 2 t; have := nn 3 t; linarith)
  have hB0 : ∀ t ∈ Icc 0 t₁, 0 ≤ cB * (1 + An t₁ a b h α β m t + An t₁ a b h α β (m + 1) t) := fun t _ =>
    mul_nonneg hcB (by have := nn m t; have := nn (m + 1) t; linarith)
  refine gronwall_D C.ht (C.cont_Yc hα hαβ hβ hc.cont0 m)
    (fun t ht => energy_hasDerivAt C.ht C.hab C.hh hα hαβ hβ hc m ht)
    (C.cont_Yc hα hαβ hβ hc.cont0 (m + 2)) (continuousOn_const.mul ((continuousOn_const.add cA2).add cA3))
    (continuousOn_const.mul ((continuousOn_const.add cAm).add cAm1)) (fun t _ => Ynn _ _) (fun t _ => Ynn _ _)
    hA0 hB0 (fun t ht => ?_) hI23 hIm
  have hPb : ∀ x ∈ Icc α β, |Pf t₁ a b h (t, x)| ≤ Sg := fun x hx =>
    C.hP _ ⟨⟨ht.1.le, ht.2.le⟩, hα.trans hx.1, hx.2.trans hβ⟩
  have hKb : ∀ x ∈ Icc α β, |Kf t₁ a b h (t, x)| ≤ Kb := fun x hx =>
    C.hK _ ⟨⟨ht.1.le, ht.2.le⟩, hα.trans hx.1, hx.2.trans hβ⟩
  have h1 := EI_integral C.ht C.hab C.hh C.heq hα hαβ hβ hc Sg Kb m ht hPb hKb
  have h2 := hstep t ht
  show (∫ x in α..β, η x ^ 4 * (2 * Phi t₁ a b h m (t, x) * pdt t₁ a b (Phi t₁ a b h m) (t, x))) +
      Yc t₁ a b h η α β (m + 2) t ≤ cA * (1 + An t₁ a b h α β 2 t + An t₁ a b h α β 3 t) *
        Yc t₁ a b h η α β m t + cB * (1 + An t₁ a b h α β m t + An t₁ a b h α β (m + 1) t)
  linarith

/-- info: 'CWFlow.Hairclip.P3.close_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms close_step

end CWFlow.Hairclip.P3
