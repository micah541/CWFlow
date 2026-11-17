import CWFlow.Flow.Shrinker

/-!
# Lagrangian immersions and self-shrinkers given by local parametrizations

The definitions `IsLagImmersion` and `IsShrinker` refer to the charts `extChartAt` of the manifold. For an
explicit example one has instead explicit local parametrizations `φ : U → M` (`U ⊆ E` open) covering `M`, in
which `F ∘ φ = X` is a known map. `isLagImmersion_and_isShrinker_of_param`: if `F` is smooth and every point
lies in the image of a smooth `φ` with `X = F ∘ φ` a Lagrangian immersion satisfying
`J∇div(JH) = −c X^⊥`, then `F` is a Lagrangian immersion and a self-shrinker in the chart sense.

Only smoothness of `φ` is assumed: `κ = (chart z) ∘ φ` has invertible derivative because `X = (F ∘ chart⁻¹) ∘ κ`
is an immersion, and the velocity and the normal part are invariant under reparametrization.
-/

open Set Filter
open scoped InnerProductSpace RealInnerProductSpace Topology ContDiff Manifold

noncomputable section

set_option linter.unusedSectionVars false

namespace CWFlow

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- An injective endomorphism of a finite-dimensional space, as an equivalence. -/
theorem exists_equiv_of_injective {f : E →L[ℝ] E} (hf : Function.Injective f) :
    ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = f :=
  ⟨(LinearEquiv.ofInjectiveEndo (f : E →ₗ[ℝ] E) hf).toContinuousLinearEquiv, by
    ext a
    rfl⟩

variable {J : V →L[ℝ] V} {F : M → V} {c : ℝ}

/-- The local comparison of a parametrization with a chart. -/
theorem param_chart (hFs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ F) {U : Set E} {φ : E → M} {X : E → V}
    (hU : IsOpen U) (hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ U) (hFX : ∀ y ∈ U, F (φ y) = X y)
    (hX : ContDiffOn ℝ ∞ X U) (hXinj : ∀ y ∈ U, Function.Injective (fderiv ℝ X y)) (z : M) :
    IsOpen (U ∩ φ ⁻¹' (chart E z).source) ∧
      ContDiffOn ℝ ∞ (fun y => chart E z (φ y)) (U ∩ φ ⁻¹' (chart E z).source) ∧
      MapsTo (fun y => chart E z (φ y)) (U ∩ φ ⁻¹' (chart E z).source) (chart E z).target ∧
      ContDiffOn ℝ ∞ (chartRep E F z) (chart E z).target ∧
      (∀ y ∈ U ∩ φ ⁻¹' (chart E z).source, X y = chartRep E F z (chart E z (φ y))) ∧
      (∀ y ∈ U ∩ φ ⁻¹' (chart E z).source, ∃ e : E ≃L[ℝ] E,
        (e : E →L[ℝ] E) = fderiv ℝ (fun y => chart E z (φ y)) y ∧
          fderiv ℝ X y = (fderiv ℝ (chartRep E F z) (chart E z (φ y))).comp (e : E →L[ℝ] E)) := by
  have hN : IsOpen (U ∩ φ ⁻¹' (chart E z).source) :=
    hφ.continuousOn.isOpen_inter_preimage hU (isOpen_extChartAt_source (I := 𝓘(ℝ, E)) z)
  have hmaps : MapsTo φ (U ∩ φ ⁻¹' (chart E z).source) (chartAt E z).source := by
    intro y hy
    have h := hy.2
    rwa [mem_preimage, extChartAt_source] at h
  have hκ : ContDiffOn ℝ ∞ (fun y => chart E z (φ y)) (U ∩ φ ⁻¹' (chart E z).source) :=
    ((contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (n := ∞) (x := z)).comp
      (hφ.mono inter_subset_left) hmaps).contDiffOn
  have hrep : ContDiffOn ℝ ∞ (chartRep E F z) (chart E z).target :=
    (hFs.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) z)).contDiffOn
  have heq : ∀ y ∈ U ∩ φ ⁻¹' (chart E z).source, X y = chartRep E F z (chart E z (φ y)) := by
    intro y hy
    simp only [chartRep, Function.comp_apply]
    rw [(chart E z).left_inv hy.2, hFX y hy.1]
  have hκmaps : MapsTo (fun y => chart E z (φ y)) (U ∩ φ ⁻¹' (chart E z).source)
      (chart E z).target := fun y hy => (chart E z).map_source hy.2
  refine ⟨hN, hκ, hκmaps, hrep, heq, fun y hy => ?_⟩
  have hdκ : DifferentiableAt ℝ (fun y => chart E z (φ y)) y :=
    (hκ.contDiffAt (hN.mem_nhds hy)).differentiableAt (by simp)
  have hdr : DifferentiableAt ℝ (chartRep E F z) (chart E z (φ y)) :=
    (hrep.contDiffAt ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) z).mem_nhds
      (hκmaps hy))).differentiableAt (by simp)
  have hev : X =ᶠ[𝓝 y] chartRep E F z ∘ fun y => chart E z (φ y) := by
    filter_upwards [hN.mem_nhds hy] with w hw using heq w hw
  have hchain : fderiv ℝ X y = (fderiv ℝ (chartRep E F z) (chart E z (φ y))).comp
      (fderiv ℝ (fun y => chart E z (φ y)) y) := by
    have hc : HasFDerivAt (chartRep E F z ∘ fun y => chart E z (φ y))
        ((fderiv ℝ (chartRep E F z) (chart E z (φ y))).comp
          (fderiv ℝ (fun y => chart E z (φ y)) y)) y :=
      hdr.hasFDerivAt.comp y hdκ.hasFDerivAt
    rw [hev.fderiv_eq, hc.fderiv]
  have hinjκ : Function.Injective (fderiv ℝ (fun y => chart E z (φ y)) y) := by
    intro a b hab
    apply hXinj y hy.1
    rw [hchain, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hab]
  obtain ⟨e, he⟩ := exists_equiv_of_injective hinjκ
  exact ⟨e, he, by rw [he]; exact hchain⟩

/-- **From local parametrizations to charts.** -/
theorem isLagImmersion_and_isShrinker_of_param (hFs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ F)
    (hpar : ∀ p : M, ∃ (U : Set E) (φ : E → M) (X : E → V) (y₀ : E), IsOpen U ∧ y₀ ∈ U ∧ φ y₀ = p ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ U ∧ (∀ y ∈ U, F (φ y) = X y) ∧ ContDiffOn ℝ ∞ X U ∧
      (∀ y ∈ U, Function.Injective (fderiv ℝ X y)) ∧
      (∀ y ∈ U, ∀ a b, ⟪J (fderiv ℝ X y a), fderiv ℝ X y b⟫ = 0) ∧
      (∀ y ∈ U, flowVel J X y = -c • perpOf (fderiv ℝ X y) (X y))) :
    IsLagImmersion E J F ∧ IsShrinker E J F c := by
  -- the data at a point of a chart
  have key : ∀ (z : M) (y₁ : E), y₁ ∈ (chart E z).target →
      ∃ (N : Set E) (κ : E → E) (X : E → V) (y₀ : E) (e : E ≃L[ℝ] E), IsOpen N ∧ y₀ ∈ N ∧
        κ y₀ = y₁ ∧ ContDiffOn ℝ ∞ κ N ∧ MapsTo κ N (chart E z).target ∧
        (∀ y ∈ N, ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = fderiv ℝ κ y) ∧
        (∀ y ∈ N, X y = chartRep E F z (κ y)) ∧
        fderiv ℝ X y₀ = (fderiv ℝ (chartRep E F z) y₁).comp (e : E →L[ℝ] E) ∧
        Function.Injective (fderiv ℝ X y₀) ∧
        (∀ a b, ⟪J (fderiv ℝ X y₀ a), fderiv ℝ X y₀ b⟫ = 0) ∧
        flowVel J X y₀ = -c • perpOf (fderiv ℝ X y₀) (X y₀) := by
    intro z y₁ hy₁
    obtain ⟨U, φ, X, y₀, hU, hy₀, hφy₀, hφ, hFX, hX, hXinj, hXlag, hXS⟩ :=
      hpar ((chart E z).symm y₁)
    obtain ⟨hN, hκ, hκmaps, -, heq, hder⟩ := param_chart hFs hU hφ hFX hX hXinj z
    have hy₀N : y₀ ∈ U ∩ φ ⁻¹' (chart E z).source := by
      refine ⟨hy₀, ?_⟩
      rw [mem_preimage, hφy₀]
      exact (chart E z).map_target hy₁
    have hκy₀ : chart E z (φ y₀) = y₁ := by rw [hφy₀, (chart E z).right_inv hy₁]
    obtain ⟨e, -, he2⟩ := hder y₀ hy₀N
    rw [hκy₀] at he2
    exact ⟨_, fun y => chart E z (φ y), X, y₀, e, hN, hy₀N, hκy₀, hκ, hκmaps,
      fun y hy => (hder y hy).imp fun e h => h.1, heq, he2, hXinj y₀ hy₀, hXlag y₀ hy₀,
      hXS y₀ hy₀⟩
  have hsmooth : ∀ z : M, ContDiffOn ℝ ∞ (chartRep E F z) (chart E z).target := fun z =>
    (hFs.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) z)).contDiffOn
  have hinj : ∀ z : M, ∀ y ∈ (chart E z).target,
      Function.Injective (fderiv ℝ (chartRep E F z) y) := by
    intro z y₁ hy₁ a b hab
    obtain ⟨N, κ, X, y₀, e, -, -, -, -, -, -, -, hfd, hXinj, -, -⟩ := key z y₁ hy₁
    have h : fderiv ℝ X y₀ (e.symm a) = fderiv ℝ X y₀ (e.symm b) := by
      rw [hfd]
      simpa using hab
    exact e.symm.injective (hXinj h)
  refine ⟨⟨hsmooth, hinj, fun z y₁ hy₁ a b => ?_⟩, fun z y₁ hy₁ => ?_⟩
  · obtain ⟨N, κ, X, y₀, e, -, -, -, -, -, -, -, hfd, -, hXlag, -⟩ := key z y₁ hy₁
    have h := hXlag (e.symm a) (e.symm b)
    rw [hfd] at h
    simpa using h
  · obtain ⟨N, κ, X, y₀, e, hN, hy₀, hκy₀, hκ, hκmaps, hκinv, heq, hfd, -, -, hXS⟩ := key z y₁ hy₁
    have hev : X =ᶠ[𝓝 y₀] chartRep E F z ∘ κ := by
      filter_upwards [hN.mem_nhds hy₀] with w hw using heq w hw
    have h1 := flowVel_comp' (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) z) (hsmooth z) (hinj z) J hN
      hκ hκinv hκmaps hy₀
    rw [hκy₀] at h1
    rw [← h1, ← flowVel_congr_of_eventuallyEq hev, hXS, hfd,
      perpOf_comp_equiv (hinj z y₁ hy₁) e, heq y₀ hy₀, hκy₀]

end CWFlow
