import CWFlow.Tier3.IntAKFlow

/-!
# The energy as a sum of chart integrals (P14h2, part 4a)

`energyAK_eq_sum`: for a finite partition `Σ h_a = 1` of smooth functions with `tsupport h_a ⊆ σ_a '' B_a` for
parametrizations `σ_a`, `energyAK l F = Σ_a ∫_{B_a} h_a(σ_a x) · densAtAK (eDensH · l) F σ_a x dx`
(tier 1: `energyM_eq_sum`).
-/

open Set MeasureTheory
open scoped ContDiff Matrix Topology Manifold

namespace CWFlow.AK

open CWFlow.Extension

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
  {A : AKMfd ι N} {F : M → N}

/-- The energy as a sum over a partition of unity subordinate to parametrizations. -/
theorem energyAK_eq_sum [T2Space M] [CompactSpace M]
    (atlas : IntAtlas (E := EuclideanSpace ℝ (Fin n)) M) (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F)
    {α : Type*} (s : Finset α) (h : α → M → ℝ)
    (hh : ∀ a ∈ s, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ (h a))
    (hsum : ∀ p, ∑ a ∈ s, h a p = 1) (B : α → Set (EuclideanSpace ℝ (Fin n)))
    (σ : α → EuclideanSpace ℝ (Fin n) → M) (hσ : ∀ a ∈ s, IsParam (ide n) (B a) (σ a))
    (hsupp : ∀ a ∈ s, tsupport (h a) ⊆ σ a '' B a) (l : ℕ) :
    energyAK atlas A l F (fun _ => 1) =
      ∑ a ∈ s, ∫ x in B a, h a (σ a x) * densAtAK A (fun d X => eDensH d X l) F (σ a) x := by
  have h1 : (fun _ : M => (1 : ℝ)) = fun p => ∑ a ∈ s, h a p := funext fun p => (hsum p).symm
  have hnd := isNatDensAK_eDensH (n := n) (ι := ι) l
  unfold energyAK
  rw [h1, intAK_densOf_sum atlas hnd hA hF s h hh]
  exact Finset.sum_congr rfl fun a ha => intAK_eq_param atlas hnd hA hF (hh a ha) (hσ a ha) (hsupp a ha)

/-- info: 'CWFlow.AK.energyAK_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms energyAK_eq_sum

end CWFlow.AK
