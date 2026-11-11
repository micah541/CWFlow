import CWFlow.Weinstein.Global

/-!
# Intrinsic hypotheses

A smooth map `F : M → V` whose `mfderiv` is injective at every point and satisfies `F*ω₀ = 0` is a Lagrangian
immersion in the chartwise sense `IsLagImmersion` (`isLagImmersion_of_mfderiv`). This uses
`D(F ∘ φ⁻¹)(y) = mfderiv F ∘ mfderiv φ⁻¹` (`fderiv_chartRep`), where `mfderiv φ⁻¹` is invertible. The Weinstein
theorem `weinstein_global_of_mfderiv` is then stated with these intrinsic hypotheses.
-/

open Set Function

open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace

noncomputable section

namespace CWFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {J : V →L[ℝ] V} {F : M → V}

theorem mdifferentiableAt_chart_symm {z : M} {y : E} (hy : y ∈ (chart E z).target) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chart E z).symm y :=
  (mdifferentiableWithinAt_extChartAt_symm hy).mdifferentiableAt
    (by rw [ModelWithCorners.range_eq_univ]; exact Filter.univ_mem)

theorem isInvertible_mfderiv_chart_symm {z : M} {y : E} (hy : y ∈ (chart E z).target) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chart E z).symm y).IsInvertible := by
  have h := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, E)) hy
  rwa [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h

theorem fderiv_chartRep (hF : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, V) F) {z : M} {y : E}
    (hy : y ∈ (chart E z).target) :
    fderiv ℝ (chartRep E F z) y =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) F ((chart E z).symm y)).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chart E z).symm y) := by
  rw [← mfderiv_eq_fderiv, chartRep]
  exact mfderiv_comp y (hF _) (mdifferentiableAt_chart_symm hy)

/-- Intrinsic hypotheses imply the chartwise ones. -/
theorem isLagImmersion_of_mfderiv (hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ F)
    (himm : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) F x))
    (hlag : ∀ x u w, ⟪J (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) F x u), mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) F x w⟫ = 0) :
    IsLagImmersion E J F := by
  have hFd : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, V) F := hF.mdifferentiable (by simp)
  refine ⟨fun z => ?_, fun z y hy => ?_, fun z y hy u w => ?_⟩
  · exact contMDiffOn_iff_contDiffOn.1 (hF.comp_contMDiffOn (contMDiffOn_extChartAt_symm z))
  · rw [fderiv_chartRep hFd hy]
    obtain ⟨e, he⟩ := isInvertible_mfderiv_chart_symm hy
    rw [← he]
    exact (himm _).comp e.injective
  · rw [fderiv_chartRep hFd hy]
    exact hlag _ _ _

/-- **The immersed Weinstein theorem on a manifold, intrinsic hypotheses.** -/
theorem weinstein_global_of_mfderiv [T2Space M] (hJi : ∀ u v, ⟪J u, J v⟫ = ⟪u, v⟫)
    (hJJ : ∀ v, J (J v) = -v) (hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ F)
    (himm : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) F x))
    (hlag : ∀ x u w, ⟪J (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) F x u), mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) F x w⟫ = 0) :
    (∀ z : M, IsLocalWeinstein (omega0 J) (chartRep E F z) (chartDom E J F z) (chartPsi E J F z) ∧
      ∀ y ∈ (chart E z).target, (y, (0 : E →L[ℝ] ℝ)) ∈ chartDom E J F z) ∧
    ∀ (z w : M) (q : E × (E →L[ℝ] ℝ)), q ∈ chartDom E J F z → q.1 ∈ overlap E z w →
      cotLift (transition E z w) q ∈ chartDom E J F w →
      chartPsi E J F w (cotLift (transition E z w) q) = chartPsi E J F z q :=
  weinstein_global hJi hJJ (isLagImmersion_of_mfderiv hF himm hlag)

end CWFlow
