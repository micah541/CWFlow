import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.SmoothDependence.GlobalClosedManifold
import CWFlow.Ham.UniqueFwd

/-!
# Forward uniqueness of integral curves of a time-dependent vector field (P15d)

Two continuous curves on `[a, b]` in a manifold, each solving `γ' = X t (γ t)` on `[a, b)` (one-sided
derivative within `Icc a b`) and agreeing at `a`, agree on `[a, b]`.  Reduction to DG's
`forward_integral_curves_eqOn_of_jointC1` on `Icc a c`, `c < b`, then continuity at `b`.
-/

open Set Function Filter Bundle
open scoped Topology ContDiff Manifold

namespace CWFlow.Ham

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M]

omit [CompleteSpace E] in
theorem eqOn_Icc_of_integralCurves (X : ℝ → ∀ x : M, TangentSpace I x)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (Bundle.TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle I M)))
    {a b : ℝ} (γ₁ γ₂ : ℝ → M) (h0 : γ₁ a = γ₂ a)
    (hc₁ : ContinuousOn γ₁ (Icc a b)) (hc₂ : ContinuousOn γ₂ (Icc a b))
    (h₁ : ∀ t ∈ Ico a b, HasMFDerivWithinAt 𝓘(ℝ, ℝ) I γ₁ (Icc a b) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ₁ t))))
    (h₂ : ∀ t ∈ Ico a b, HasMFDerivWithinAt 𝓘(ℝ, ℝ) I γ₂ (Icc a b) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ₂ t)))) :
    EqOn γ₁ γ₂ (Icc a b) := by
  have hX1 := DifferentialGeometry.Analysis.ODE.autonomizedFieldJointC1_of_contMDiff
    (I := I) X hX
  rcases lt_trichotomy a b with hab | hab | hab
  · -- strictly inside: `Icc a c` for `c < b`
    have hlt : ∀ c, a ≤ c → c < b → ∀ t ∈ Icc a c, γ₁ t = γ₂ t := by
      intro c hac hcb
      have hsub : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hcb.le
      have key := CWFlow.Ham.Fwd.forward_integral_curves_eqOn_of_jointC1
        (I := I) X hX1 (fun u _ => γ₁ u) (fun u _ => γ₂ u) (γ₁ a) (γ₁ a)
        (a := a) (b := c)
        (fun t ht => (h₁ t ⟨ht.1, lt_of_le_of_lt ht.2 hcb⟩).mono hsub)
        (fun t ht => (h₂ t ⟨ht.1, lt_of_le_of_lt ht.2 hcb⟩).mono hsub) h0
      exact key
    intro t ht
    rcases lt_or_eq_of_le ht.2 with htb | htb
    · exact hlt t ht.1 htb t ⟨ht.1, le_rfl⟩
    · subst htb
      haveI : (𝓝[Ico a t] t).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT hab]; infer_instance
      have t₁ : Tendsto γ₁ (𝓝[Ico a t] t) (𝓝 (γ₁ t)) :=
        (hc₁ t ⟨ht.1, le_rfl⟩).mono Ico_subset_Icc_self
      have t₂ : Tendsto γ₂ (𝓝[Ico a t] t) (𝓝 (γ₂ t)) :=
        (hc₂ t ⟨ht.1, le_rfl⟩).mono Ico_subset_Icc_self
      refine tendsto_nhds_unique t₁ (t₂.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hlt s hs.1 hs.2 s ⟨hs.1, le_rfl⟩).symm
  · subst hab
    intro t ht
    have : t = a := le_antisymm ht.2 ht.1
    subst this; exact h0
  · intro t ht; exact absurd (ht.1.trans ht.2) (not_le.mpr hab)

end CWFlow.Ham

/-- info: 'CWFlow.Ham.eqOn_Icc_of_integralCurves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CWFlow.Ham.eqOn_Icc_of_integralCurves
