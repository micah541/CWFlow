import CWFlow.Tier3.GlobalSetupAK
import CWFlow.Tier3.PartitionAK2

/-!
# The global setup with the hypotheses of the chart estimates (P14 glue)

`exists_global_setupAK` with `exists_partition_cutoffAK'`: additionally `δ ≤ 1/8`, `c₀ ≤ 1/100`, and the flat jet-3
constant `(1 + c₀²)^{3/2} cFlat ≤ 1`, so the jet-3 bound is `K₃ ≤ 1`; the conclusion adds
`tsupport (ρ_j ∘ σ_j) ⊆ ball 0 (7/4)`, `‖jet 3 φ_j‖ ≤ 1`, the smoothness/partition-of-unity properties of `ρ`, and the
cover `M = ⋃ σ_j '' ball 0 1`.  The proof is that of `exists_global_setupAK`, copied.
-/

open Set Function Metric MeasureTheory
open scoped ContDiff Matrix Topology Manifold RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

open CWFlow.Extension

section Setup

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
  {A : AKMfd ι N} {r : ℝ}

open Classical in
theorem exists_global_setupAK' [T2Space M] [CompactSpace M] [T2Space N]
    (atlas : IntAtlas (E := EuclideanSpace ℝ (Fin n)) M)
    (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) (hr : 0 < r) (D : DarbouxNet n A r)
    {ε δ K c₀ : ℝ} (hD : IsDarbouxNet D ε δ) (hε : 0 ≤ ε) (hsm : ((n : ℝ) + n) * ε ≤ 1 / 4)
    (hK0 : 0 ≤ K) (hc₀ : 0 < c₀) (hδ : 0 ≤ δ) (hδ4 : δ ≤ 1 / 4) (hδ8 : δ ≤ 1 / 8) (hc₀1 : c₀ ≤ 1 / 100)
    (hcF : (1 + c₀ ^ 2) ^ ((3 : ℝ) / 2) * cFlat n r K ε ≤ 1) (hb : δ + 6 * c₀ < 1)
    (hsmall : (n : ℝ) * δ + 6 * (cFlat n r K ε * (1 + c₀ ^ 2) ^ ((3 : ℝ) / 2)) < c₀) (V₀ : ℝ) :
    ∃ (N₀ : ℕ) (Λ : ℝ), ∀ {I : Set ℝ} {Φ : ℝ → M → N}, IsFlowAKM (n := n) A I Φ →
      (∀ t ∈ I, ∀ α : M, ∀ q : N, ∀ y ∈ chartDomF (n := n) (ι := ι) (Φ t) α q,
        aNormSqH (A.d q) (chartMap (n := n) (Φ t) α q) y ≤ K ^ 2) →
      ∀ {t₀ : ℝ}, t₀ ∈ I → volAK atlas A (Φ t₀) (fun _ => 1) ≤ V₀ →
      ∃ (N' : ℕ) (k : Fin N' → Fin D.K) (p : Fin N' → M)
        (y₀ : Fin N' → EuclideanSpace ℝ (Fin n ⊕ Fin n))
        (σ : Fin N' → EuclideanSpace ℝ (Fin n) → M) (φ : Fin N' → EuclideanSpace ℝ (Fin n) → ℝ)
        (ρ : Fin N' → M → ℝ),
        N' ≤ N₀ ∧
        (∀ j, IsGraphChartAK D (k j) (Φ t₀) c₀ δ (p j) (y₀ j) (σ j) (φ j)) ∧
        (∀ j, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6,
          ‖CWFlow.Interp.jet 3 (φ j) x‖ ≤ (1 + c₀ ^ 2) ^ ((3 : ℝ) / 2) * cFlat n r K ε) ∧
        (∀ j, IsCutoff (fun x => if x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6 then ρ j (σ j x) else 0) Λ) ∧
        (∀ j, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6, ∀ l N'' : ℕ, l + 3 ≤ N'' →
          densAtAK A (fun d X => eDensH d X l) (Φ t₀) (σ j) x =
            r ^ n / r ^ (2 * l + 2) * eSymH (D.data (k j)) l
              (jp N'' (fun x'' => φ j (x'' - hpart (y₀ j))) (x + hpart (y₀ j)))) ∧
        (∀ s ∈ I, ∀ l : ℕ, energyAK atlas A l (Φ s) (fun _ => 1) =
          ∑ j, ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 6,
            (if x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6 then ρ j (σ j x) else 0) ^ 2 *
              densAtAK A (fun d X => eDensH d X l) (Φ s) (σ j) x) ∧
        (∀ j, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6, ‖CWFlow.Interp.jet 3 (φ j) x‖ ≤ 1) ∧
        (∀ j, tsupport (fun x => if x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6 then ρ j (σ j x) else 0) ⊆
          ball (0 : EuclideanSpace ℝ (Fin n)) (7 / 4)) ∧
        (∀ j, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ (ρ j)) ∧ (∀ q, ∑ j, ρ j q ^ 2 = 1) ∧
        (∀ q : M, ∃ j, q ∈ σ j '' ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  obtain ⟨C, hC, hcov⟩ := exists_coverAK3 atlas hdim hA hr D hD hε hsm hK0 hc₀ hδ hδ4 hb hsmall
  obtain ⟨Λ, hΛ⟩ := exists_partition_cutoffAK' (A := A) (M := M) D hD (D.K * ⌊C * V₀⌋₊)
    (K₃ := (1 + c₀ ^ 2) ^ ((3 : ℝ) / 2) * cFlat n r K ε) hc₀.le hδ hb
  refine ⟨D.K * ⌊C * V₀⌋₊, Λ, ?_⟩
  intro I Φ hΦ hK t₀ ht₀ hV
  obtain ⟨N', k, p, y₀, σ, φ, hN', hch, hj3, hcov'⟩ := hcov (hΦ.imm t₀ ht₀) (hK t₀ ht₀) V₀ hV
  obtain ⟨ρ, hρs, hρ1, hρsupp, hρc, hρ74⟩ := hΛ (hΦ.imm t₀ ht₀) N' hN' k p y₀ σ φ hch hj3 hcov'
  refine ⟨N', k, p, y₀, σ, φ, ρ, hN', hch, hj3, hρc, ?_, ?_, fun j x hx => (hj3 j x hx).trans hcF, hρ74, hρs, hρ1, hcov'⟩
  · intro j x hx l N'' hN''
    exact densAtAK_graph_chart hdim hA (hΦ.imm t₀ ht₀) hr D hD (hch j) hN'' hx
  · intro s hs l
    rw [energyAK_eq_sum atlas hA (hΦ.imm s hs) Finset.univ (fun j q => ρ j q ^ 2)
      (fun j _ => (hρs j).pow 2) (fun q => hρ1 q) (fun _ => ball 0 6) σ
      (fun j _ => (hch j).param)
      (fun j _ => (gsA_tsupport_sq_subset (ρ j)).trans
        ((hρsupp j).trans (image_mono (ball_subset_ball (by norm_num)))))
      l]
    refine Finset.sum_congr rfl fun j _ => setIntegral_congr_fun measurableSet_ball ?_
    intro x hx
    simp [hx]

end Setup

/-- info: 'CWFlow.AK.exists_global_setupAK'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_global_setupAK'

end CWFlow.AK
