import CWFlow.Tier3.PartitionAK

/-!
# The partition cut-offs are supported in `ball 0 (7/4)` (P14 glue)

`exists_partition_cutoffAK` with the extra conjunct `tsupport (fun x => if x ∈ ball 0 6 then ρ j (σ j x) else 0) ⊆
ball 0 (7/4)` (in fact `⊆ closedBall 0 (3/2)`, since `η` vanishes for `‖x‖ ≥ 3/2`), which is needed by
`exists_const_chart_energy_derivAK`.  The proof is that of `exists_partition_cutoffAK`, copied.
-/

open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Matrix Topology Manifold RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

open CWFlow.Extension

section Main

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
  {A : AKMfd ι N} {r : ℝ}

open Classical in
/-- **The partition of unity `Σ ρ_j² = 1`** subordinate to a cover by graph charts (tier-3 `exists_partition_cutoff`):
`tsupport ρ_j ⊆ σ_j '' ball 0 2`, and each `ρ_j ∘ σ_j` is an `IsCutoff` with a constant `Λ` depending only on the
net, `δ`, `c₀`, `K₃` and the bound `N₀` on the number of charts (not on `F`). -/
theorem exists_partition_cutoffAK' [T2Space M] [CompactSpace M] [T2Space N]
    {ε δ : ℝ} (D : DarbouxNet n A r) (hD : IsDarbouxNet D ε δ) (N₀ : ℕ) {c₀ K₃ : ℝ}
    (hc₀ : 0 ≤ c₀) (hδ : 0 ≤ δ) (hb : δ + 6 * c₀ < 1) :
    ∃ Λ : ℝ, ∀ {F : M → N}, IsLagImmAK (n := n) A F → ∀ (N' : ℕ), N' ≤ N₀ →
      ∀ (k : Fin N' → Fin D.K) (p : Fin N' → M) (y₀ : Fin N' → EuclideanSpace ℝ (Fin n ⊕ Fin n))
        (σ : Fin N' → EuclideanSpace ℝ (Fin n) → M) (φ : Fin N' → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ j, IsGraphChartAK D (k j) F c₀ δ (p j) (y₀ j) (σ j) (φ j)) →
      (∀ j, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6, ‖CWFlow.Interp.jet 3 (φ j) x‖ ≤ K₃) →
      (∀ q : M, ∃ j, q ∈ σ j '' ball 0 1) →
      ∃ ρ : Fin N' → M → ℝ, (∀ j, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ (ρ j)) ∧
        (∀ q, ∑ j, ρ j q ^ 2 = 1) ∧ (∀ j, tsupport (ρ j) ⊆ σ j '' ball 0 2) ∧
        (∀ j, IsCutoff (fun x => if x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6 then ρ j (σ j x) else 0)
          Λ) ∧
        ∀ j, tsupport (fun x => if x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6 then ρ j (σ j x) else 0) ⊆
          ball (0 : EuclideanSpace ℝ (Fin n)) (7 / 4) := by
  obtain ⟨η, hη, hη0, hη1, hηone, hηs, B₁, B₂, hB1, hB2⟩ := pc_eta n
  choose C₁ C₂ hC using fun k k' : Fin D.K => net_transition_bound D hD k k'
  set CC₁ : ℝ := ∑ k, ∑ k', |C₁ k k'| with hCC₁
  set CC₂ : ℝ := ∑ k, ∑ k', |C₂ k k'| with hCC₂
  have hle : ∀ (C : Fin D.K → Fin D.K → ℝ) (k k' : Fin D.K), |C k k'| ≤ ∑ k, ∑ k', |C k k'| := by
    intro C k k'
    exact (Finset.single_le_sum (f := fun k' => |C k k'|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ k')).trans
      (Finset.single_le_sum (f := fun k => ∑ k', |C k k'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k))
  have hB1' : 0 ≤ B₁ := (norm_nonneg _).trans (hB1 0)
  have hB2' : 0 ≤ B₂ := le_trans (ContinuousLinearMap.opNorm_nonneg _) (hB2 0)
  have hK0 : 0 ≤ max K₃ 0 := le_max_right _ _
  have hCC1 : 0 ≤ CC₁ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hCC2 : 0 ≤ CC₂ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hc01 : 0 ≤ 1 + c₀ := by linarith
  refine ⟨pcLam N₀ B₁ B₂ (B₁ * CC₁ * (1 + c₀))
    ((B₂ * CC₁ ^ 2 + B₁ * CC₂) * (1 + c₀) ^ 2 + B₁ * CC₁ * max K₃ 0), ?_⟩
  intro F hF N' hN k p y₀ σ φ hch hjet hcov
  have h3 : ∀ j, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6, ‖CWFlow.Interp.jet 3 (φ j) x‖ ≤ max K₃ 0 :=
    fun j x hx => (hjet j x hx).trans (le_max_left _ _)
  have hhor : ∀ l, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6,
      horC U0 (y₀ l) (Gmap F (D.p (k l)) (D.Υ (k l)) (σ l x)) = x :=
    fun l x hx => (hch l).graph x hx |>.2.2.2.2.1
  set χ : Fin N' → M → ℝ := fun l => cvChi η U0 (y₀ l) (σ l) (Gmap F (D.p (k l)) (D.Υ (k l))) with hχ
  have hGat : ∀ l, ∀ q ∈ σ l '' ball (0 : EuclideanSpace ℝ (Fin n)) 6,
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n ⊕ Fin n)) ∞
        (Gmap F (D.p (k l)) (D.Υ (k l))) q := by
    rintro l _ ⟨x, hx, rfl⟩
    exact gmap_contMDiffAt D hD (k l) hF ((hch l).mem_Wset hx)
  have hχs : ∀ l, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ (χ l) := fun l =>
    cvP_contMDiff hη hηs (hGat l) (hch l).param (hhor l)
  have hχσ : ∀ l, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6, χ l (σ l x) = η x := by
    intro l x hx
    simp only [hχ, cvChi]
    rw [if_pos (mem_image_of_mem _ hx), hhor l x hx]
  have hS1 : ∀ q, 1 ≤ ∑ l, χ l q ^ 2 := by
    intro q
    obtain ⟨l, x, hx, rfl⟩ := hcov q
    have hx6 : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6 := ball_subset_ball (by norm_num) hx
    have h1 : χ l (σ l x) = 1 := by
      rw [hχσ l x hx6]
      exact hηone x (by simpa using hx.out.le)
    calc (1 : ℝ) = χ l (σ l x) ^ 2 := by rw [h1]; norm_num
      _ ≤ ∑ l', χ l' (σ l x) ^ 2 :=
        Finset.single_le_sum (f := fun l' => χ l' (σ l x) ^ 2) (fun i _ => sq_nonneg _)
          (Finset.mem_univ l)
  have hSsm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ (fun q => ∑ l, χ l q ^ 2) := by
    refine cv_contMDiff_sum Finset.univ (fun l q => χ l q ^ 2) fun l _ => ?_
    have : (fun q => χ l q ^ 2) = fun q => χ l q * χ l q := funext fun q => sq _
    rw [this]
    exact (hχs l).mul (hχs l)
  have hTsm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞
      (fun q => (∑ l, χ l q ^ 2) ^ (-(1 / 2 : ℝ))) := by
    intro q
    have hne : (∑ l, χ l q ^ 2) ≠ 0 := by have := hS1 q; linarith
    have hc : ContDiffAt ℝ ∞ (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) (∑ l, χ l q ^ 2) :=
      Real.contDiffAt_rpow_const_of_ne hne
    exact hc.contMDiffAt.comp q (hSsm q)
  have hT2 : ∀ q, ((∑ l, χ l q ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 = (∑ l, χ l q ^ 2)⁻¹ := by
    intro q
    have h0 : 0 ≤ ∑ l, χ l q ^ 2 := by have := hS1 q; linarith
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num [Real.rpow_neg_one]
  have key : ∀ j l : Fin N', ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6,
      PcBd (fun y => χ l (σ j y)) x 1 (B₁ * CC₁ * (1 + c₀))
        ((B₂ * CC₁ ^ 2 + B₁ * CC₂) * (1 + c₀) ^ 2 + B₁ * CC₁ * max K₃ 0) ∧
      ContDiffAt ℝ ∞ (fun y => χ l (σ j y)) x := by
    intro j l x hx
    have h := pcA_f_bd (F := F) hη hη0 hη1 hηs hB1 hB2 hc₀ hδ hb D (k j) (k l)
      (C₁ := |C₁ (k j) (k l)|) (C₂ := |C₂ (k j) (k l)|) (K := max K₃ 0)
      (abs_nonneg _) (abs_nonneg _) hK0
      (fun z w hz hw he => by
        obtain ⟨a, b, c, d⟩ := hC (k j) (k l) z w hz hw he
        exact ⟨a, b, c.trans (le_abs_self _), d.trans (le_abs_self _)⟩)
      (hch j) (hch l) (h3 j) hx
    refine ⟨h.1.mono le_rfl ?_ ?_, h.2⟩
    · have := hle C₁ (k j) (k l)
      gcongr
    · have h1 := hle C₁ (k j) (k l)
      have h2 := hle C₂ (k j) (k l)
      have h0 := abs_nonneg (C₁ (k j) (k l))
      gcongr
  refine ⟨fun l q => χ l q * (∑ l', χ l' q ^ 2) ^ (-(1 / 2 : ℝ)), fun l => (hχs l).mul hTsm,
    fun q => ?_, fun l => ?_, fun j => ?_, fun j => ?_⟩
  · have hne : (∑ l, χ l q ^ 2) ≠ 0 := by have := hS1 q; linarith
    calc ∑ l, (χ l q * (∑ l', χ l' q ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2
        = (∑ l, χ l q ^ 2) * ((∑ l', χ l' q ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => mul_pow _ _ _
      _ = 1 := by rw [hT2 q]; exact mul_inv_cancel₀ hne
  · refine (closure_mono (fun q hq => ?_)).trans
      ((pc_chi_tsupport (ide n) hηs (hch l).param (hhor l)).trans
        (image_mono (closedBall_subset_ball (by norm_num))))
    exact left_ne_zero_of_mul (Function.mem_support.1 hq)
  · exact pc_abstract hη hη0 hη1 hηs hB1 hB2 hN (fun l x => χ l (σ j x))
      (fun l x hx => (key j l x hx).2.contDiffWithinAt)
      (fun l x hx => (key j l x hx).1)
      j (hχσ j) (fun x _ => hS1 (σ j x))
  · refine (closure_minimal (s := Function.support _)
      (t := closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 2)) (fun x hx => ?_) isClosed_closedBall).trans
      (closedBall_subset_ball (show (3 / 2 : ℝ) < 7 / 4 by norm_num))
    by_contra hxc
    have hx32 : 3 / 2 ≤ ‖x‖ := by
      by_contra hlt
      exact hxc (by rw [mem_closedBall, dist_zero_right]; linarith)
    apply hx
    by_cases hm : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6
    · simp only [if_pos hm]
      have := hχσ j x hm
      simp only [this, hηs x hx32, zero_mul]
    · simp only [if_neg hm]

end Main

/-- info: 'CWFlow.AK.exists_partition_cutoffAK'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_partition_cutoffAK'

end CWFlow.AK
