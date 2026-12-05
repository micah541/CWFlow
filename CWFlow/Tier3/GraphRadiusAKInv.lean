import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Smooth inverse of an injective local diffeomorphism on an open set (P14g2, part 1)

`exists_smooth_inverse`: if `Υ` is `C^∞` on an open `B`, injective on `B`, with bijective derivative on `B`,
then `Υ '' B` is open and `Function.invFunOn Υ B` is `C^∞` on `Υ '' B` (inverse function theorem, glued along
the injectivity).  `fderiv_comp_inverse`: `DΥ (g v) ∘ Dg v = id`.
-/

open Set Filter Function
open scoped ContDiff Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace CWFlow.AK

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem exists_smooth_inverse {Υ : E → F} {B : Set E} (hB : IsOpen B) (hsm : ContDiffOn ℝ ∞ Υ B)
    (hbij : ∀ w ∈ B, Function.Bijective (fderiv ℝ Υ w)) (hinj : InjOn Υ B) :
    IsOpen (Υ '' B) ∧ ContDiffOn ℝ ∞ (invFunOn Υ B) (Υ '' B) := by
  have key : ∀ w ∈ B, (Υ '' B ∈ 𝓝 (Υ w)) ∧ ContDiffAt ℝ ∞ (invFunOn Υ B) (Υ w) := by
    intro w hw
    have hf : ContDiffAt ℝ ∞ Υ w := hsm.contDiffAt (hB.mem_nhds hw)
    have hdf : DifferentiableAt ℝ Υ w := hf.differentiableAt (by simp)
    set f' : E ≃L[ℝ] F := ContinuousLinearEquiv.ofBijective (fderiv ℝ Υ w)
      (LinearMap.ker_eq_bot.2 (hbij w hw).1) (LinearMap.range_eq_top.2 (hbij w hw).2) with hf'def
    have hf' : HasFDerivAt Υ (f' : E →L[ℝ] F) w := by
      have : (f' : E →L[ℝ] F) = fderiv ℝ Υ w := rfl
      rw [this]; exact hdf.hasFDerivAt
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hstrict := hf.hasStrictFDerivAt' hf' hn
    have hnhds : Υ '' B ∈ 𝓝 (Υ w) := by
      rw [← hstrict.map_nhds_eq_of_equiv]
      exact image_mem_map (hB.mem_nhds hw)
    refine ⟨hnhds, ?_⟩
    have hli := hf.to_localInverse hf' hn
    refine hli.congr_of_eventuallyEq ?_
    have h1 : ∀ᶠ y in 𝓝 (Υ w), Υ (hstrict.localInverse Υ f' w y) = y := hstrict.eventually_right_inverse
    have h2 : ∀ᶠ y in 𝓝 (Υ w), hstrict.localInverse Υ f' w y ∈ B :=
      (hstrict.localInverse_continuousAt).eventually (by
        have : hstrict.localInverse Υ f' w (Υ w) = w := hstrict.localInverse_apply_image
        rw [this]; exact hB.mem_nhds hw)
    filter_upwards [h1, h2, hnhds] with y hy1 hy2 hy3
    have h3 : invFunOn Υ B y ∈ B ∧ Υ (invFunOn Υ B y) = y := invFunOn_pos hy3
    refine hinj h3.1 hy2 ?_
    rw [h3.2]
    exact hy1.symm
  refine ⟨?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨w, hw, rfl⟩
    exact (key w hw).1
  · rintro _ ⟨w, hw, rfl⟩
    exact (key w hw).2.contDiffWithinAt

/-- `invFunOn` is a left inverse on `B`. -/
theorem invFunOn_apply_image {Υ : E → F} {B : Set E} (hinj : InjOn Υ B) {w : E} (hw : w ∈ B) :
    invFunOn Υ B (Υ w) = w :=
  hinj.leftInvOn_invFunOn hw

/-- `Υ ∘ g = id` on the image, so `DΥ (g v) ∘ Dg v = id`. -/
theorem fderiv_comp_inverse {Υ : E → F} {B : Set E} (hB : IsOpen B) (hsm : ContDiffOn ℝ ∞ Υ B)
    (hbij : ∀ w ∈ B, Function.Bijective (fderiv ℝ Υ w)) (hinj : InjOn Υ B) {v : F} (hv : v ∈ Υ '' B) :
    (fderiv ℝ Υ (invFunOn Υ B v)).comp (fderiv ℝ (invFunOn Υ B) v) = ContinuousLinearMap.id ℝ F := by
  obtain ⟨hopen, hg⟩ := exists_smooth_inverse hB hsm hbij hinj
  have hgd : DifferentiableAt ℝ (invFunOn Υ B) v :=
    (hg.contDiffAt (hopen.mem_nhds hv)).differentiableAt (by simp)
  have hwB : invFunOn Υ B v ∈ B := (invFunOn_pos hv).1
  have hΥd : DifferentiableAt ℝ Υ (invFunOn Υ B v) :=
    (hsm.contDiffAt (hB.mem_nhds hwB)).differentiableAt (by simp)
  have hev : (Υ ∘ invFunOn Υ B) =ᶠ[𝓝 v] id := by
    filter_upwards [hopen.mem_nhds hv] with y hy
    exact (invFunOn_pos hy).2
  have := hev.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp v hΥd hgd, fderiv_id] at this
  exact this

end CWFlow.AK
