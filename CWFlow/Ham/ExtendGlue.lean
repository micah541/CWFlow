import CWFlow.Ham.ExtendLocal

/-!
# Extension of a function from a moving embedded compact submanifold (tier 4(a), P15a)

Blueprint §"Optional statements", Target `T:opt(a)`: if `Φ_t : M → N` is a family of embeddings (jointly smooth on
`[0, T]`, in charts) of a compact manifold `M` and `u_t` is a smooth family of functions on `M`, then there is
a smooth `f : ℝ × N → ℝ` with `f_t ∘ Φ_t = u_t` for `t ∈ [0, T]`.

The local extensions of `local_extension_data` are glued with a smooth partition of unity on `ℝ × N` subordinate to
these open sets together with the complement of the (compact) graph `{(t, Φ_t x)}`.
-/

open Set Filter Function
open scoped ContDiff Topology Manifold

set_option linter.unusedSectionVars false

namespace CWFlow.Ham

open CWFlow.AK

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] [CompactSpace M] [T2Space M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N] [T2Space N] [SigmaCompactSpace N]

theorem exists_extension_of_embedding {T : ℝ} (hT : 0 < T) {Φ : ℝ → M → N} {u : ℝ → M → ℝ}
    (hcont : ContinuousOn (fun q : ℝ × M => Φ q.1 q.2) (Icc 0 T ×ˢ univ))
    (hsm : ∀ α p, ContDiffOn ℝ ∞ (CWFlow.AK.flowRepAK (n := n) (ι := ι) Φ α p)
      (CWFlow.AK.flowDomAK (n := n) (ι := ι) T Φ α p))
    (himm : ∀ t ∈ Icc 0 T, ∀ α p, ∀ y ∈ CWFlow.AK.chartDomF (n := n) (ι := ι) (Φ t) α p,
      Function.Injective (fderiv ℝ (CWFlow.AK.chartMap (n := n) (ι := ι) (Φ t) α p) y))
    (hinj : ∀ t ∈ Icc 0 T, Function.Injective (Φ t))
    (hu : ∀ α : M, ContDiffOn ℝ ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) => u q.1 ((chart (EuclideanSpace ℝ (Fin n)) α).symm q.2))
      (Icc 0 T ×ˢ (chart (EuclideanSpace ℝ (Fin n)) α).target)) :
    ∃ f : ℝ → N → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ ι)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × N => f q.1 q.2) ∧
      ∀ t ∈ Icc 0 T, ∀ x, f t (Φ t x) = u t x := by
  classical
  have hloc : ∀ j : ℝ × M, ∃ (U : Set (ℝ × N)) (g : ℝ × N → ℝ), IsOpen U ∧
      (j.1 ∈ Icc 0 T → (j.1, Φ j.1 j.2) ∈ U) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ ι)) 𝓘(ℝ, ℝ) ∞ g U ∧
      ∀ t ∈ Icc 0 T, ∀ x, (t, Φ t x) ∈ U → g (t, Φ t x) = u t x := by
    intro j
    by_cases hj : j.1 ∈ Icc 0 T
    · obtain ⟨U, hU, hmem, g, hg, heq⟩ :=
        local_extension_data (n := n) (ι := ι) hT hcont hsm himm hinj hu hj j.2
      exact ⟨U, g, hU, fun _ => hmem, hg, heq⟩
    · exact ⟨∅, fun _ => 0, isOpen_empty, fun h => absurd h hj, contMDiffOn_const, by simp⟩
  choose U g hU hmem hg heq using hloc
  set Γ : Set (ℝ × N) := (fun z : ℝ × M => (z.1, Φ z.1 z.2)) '' (Icc 0 T ×ˢ univ) with hΓ
  have hΓc : IsClosed Γ :=
    (((isCompact_Icc.prod isCompact_univ).image_of_continuousOn
      (continuousOn_fst.prodMk hcont))).isClosed
  set UU : Option (ℝ × M) → Set (ℝ × N) := fun o => o.elim Γᶜ U with hUU
  set gg : Option (ℝ × M) → ℝ × N → ℝ := fun o => o.elim (fun _ => 0) g with hgg
  have hUUopen : ∀ i, IsOpen (UU i) := by
    rintro (_ | j)
    · exact hΓc.isOpen_compl
    · exact hU j
  have hcover : (univ : Set (ℝ × N)) ⊆ ⋃ i, UU i := by
    intro z _
    by_cases hz : z ∈ Γ
    · obtain ⟨⟨t, x⟩, ⟨ht, -⟩, rfl⟩ := hz
      exact mem_iUnion.2 ⟨some (t, x), hmem (t, x) ht⟩
    · exact mem_iUnion.2 ⟨none, hz⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ ι)) isClosed_univ UU hUUopen hcover
  refine ⟨fun t q => ∑ᶠ i, ρ i (t, q) • gg i (t, q), ?_, ?_⟩
  · refine hρ.contMDiff_finsum_smul hUUopen ?_
    rintro (_ | j)
    · exact contMDiffOn_const
    · exact hg j
  · intro t ht x
    have hz : (t, Φ t x) ∈ Γ := ⟨(t, x), ⟨ht, mem_univ _⟩, rfl⟩
    have hterm : ∀ i, ρ i (t, Φ t x) • gg i (t, Φ t x) = ρ i (t, Φ t x) • u t x := by
      rintro (_ | j)
      · have : (t, Φ t x) ∉ tsupport (ρ none) := fun h => hρ none h hz
        rw [image_eq_zero_of_notMem_tsupport this, zero_smul, zero_smul]
      · by_cases hj : (t, Φ t x) ∈ U j
        · change ρ (some j) (t, Φ t x) • g j (t, Φ t x) = ρ (some j) (t, Φ t x) • u t x
          rw [heq j t ht x hj]
        · have : (t, Φ t x) ∉ tsupport (ρ (some j)) := fun h => hj (hρ (some j) h)
          rw [image_eq_zero_of_notMem_tsupport this, zero_smul, zero_smul]
    show ∑ᶠ i, ρ i (t, Φ t x) • gg i (t, Φ t x) = u t x
    rw [finsum_congr hterm, ← finsum_smul, ρ.sum_eq_one (mem_univ _), one_smul]

end CWFlow.Ham

/-- info: 'CWFlow.Ham.exists_extension_of_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CWFlow.Ham.exists_extension_of_embedding
