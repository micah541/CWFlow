import CWFlow.Tier3.CoverAK
import CWFlow.Tier3.GraphJet3AK

/-!
# The adapted cover with the third-derivative bound (P14h2, part 2b)

`exists_coverAK3` is `exists_coverAK` with the extra conclusion `‖D³φ_j‖ ≤ (1 + c₀²)^{3/2} cFlat n r K ε` on
`ball 0 6` for every chart of the cover (the charts being those given by `graph_chart_at3`).
-/

open Set Function Metric Filter MeasureTheory TopologicalSpace
open scoped ContDiff Matrix Topology Manifold RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

open CWFlow.Extension

section Cover

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
  {A : AKMfd ι N} {r : ℝ}

theorem exists_coverAK3 [CompactSpace M] [T2Space M] [T2Space N]
    (atlas : IntAtlas (E := EuclideanSpace ℝ (Fin n)) M)
    (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) (hr : 0 < r) (D : DarbouxNet n A r)
    {ε δ K c₀ : ℝ} (hD : IsDarbouxNet D ε δ) (hε : 0 ≤ ε) (hsm : ((n : ℝ) + n) * ε ≤ 1 / 4)
    (hK0 : 0 ≤ K) (hc₀ : 0 < c₀) (hδ : 0 ≤ δ) (hδ4 : δ ≤ 1 / 4) (hb : δ + 6 * c₀ < 1)
    (hsmall : (n : ℝ) * δ + 6 * (cFlat n r K ε * (1 + c₀ ^ 2) ^ ((3 : ℝ) / 2)) < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : M → N}, IsLagImmAK (n := n) A F →
      (∀ α : M, ∀ q : N, ∀ y ∈ chartDomF (n := n) (ι := ι) F α q,
        aNormSqH (A.d q) (chartMap (n := n) F α q) y ≤ K ^ 2) →
      ∀ V₀ : ℝ, volAK atlas A F (fun _ => 1) ≤ V₀ →
      ∃ (N' : ℕ) (k : Fin N' → Fin D.K) (p : Fin N' → M)
        (y₀ : Fin N' → EuclideanSpace ℝ (Fin n ⊕ Fin n))
        (σ : Fin N' → EuclideanSpace ℝ (Fin n) → M) (φ : Fin N' → EuclideanSpace ℝ (Fin n) → ℝ),
        N' ≤ D.K * ⌊C * V₀⌋₊ ∧
        (∀ j, IsGraphChartAK D (k j) F c₀ δ (p j) (y₀ j) (σ j) (φ j)) ∧
        (∀ j, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6,
          ‖CWFlow.Interp.jet 3 (φ j) x‖ ≤ (1 + c₀ ^ 2) ^ ((3 : ℝ) / 2) * cFlat n r K ε) ∧
        ∀ q : M, ∃ j, q ∈ σ j '' ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  classical
  have hvol : ∀ k : Fin D.K, ∃ c : ℝ, 0 < c ∧ ∀ {F : M → N}, IsLagImmAK (n := n) A F →
      ∀ {p : M} {y₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)} {σ : EuclideanSpace ℝ (Fin n) → M}
        {φ : EuclideanSpace ℝ (Fin n) → ℝ}, IsGraphChartAK D k F c₀ δ p y₀ σ φ →
        ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6,
          c ≤ densAtAK A (fun d X => volH d X) F σ x :=
    fun k => exists_vol_lowerAK hdim hA D hD k hc₀ hδ hb
  choose c hcpos hc using hvol
  set c0 : ℝ := (1 + ∑ k, (c k)⁻¹)⁻¹ with hc0
  have hsumpos : 0 ≤ ∑ k, (c k)⁻¹ := Finset.sum_nonneg fun k _ => (inv_pos.2 (hcpos k)).le
  have hc0pos : 0 < c0 := inv_pos.2 (by linarith)
  have hc0le : ∀ k, c0 ≤ c k := by
    intro k
    rw [hc0, inv_le_comm₀ (by linarith) (hcpos k)]
    have : (c k)⁻¹ ≤ ∑ k, (c k)⁻¹ :=
      Finset.single_le_sum (f := fun k => (c k)⁻¹) (fun k _ => (inv_pos.2 (hcpos k)).le)
        (Finset.mem_univ k)
    linarith
  set v : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 16))).toReal with hv
  have hvpos : 0 < v := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume _ (by norm_num)).ne' measure_ball_lt_top.ne
  obtain ⟨η, hη, hη0, hηle, hη1, hη2⟩ := cv_cutoff (n := n)
  refine ⟨(c0 * v)⁻¹, inv_pos.2 (mul_pos hc0pos hvpos), ?_⟩
  intro F hF hK V₀ hV
  have hg := fun p => graph_chart_at3 hdim hA hF hr D hD hε hsm hK0 hK hc₀ hδ hb hsmall p
  choose kk yy σ φ hch' using hg
  have hch : ∀ a, IsGraphChartAK D (kk a) F c₀ δ a (yy a) (σ a) (φ a) := fun a => (hch' a).1
  let χ : M → M → ℝ := fun a => cvChi η U0 (yy a) (σ a) (Gmap F (D.p (kk a)) (D.Υ (kk a)))
  have hhor : ∀ a, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6,
      horC U0 (yy a) (Gmap F (D.p (kk a)) (D.Υ (kk a)) (σ a x)) = x :=
    fun a x hx => (hch a).graph x hx |>.2.2.2.2.1
  have hGat : ∀ a, ∀ q ∈ σ a '' ball (0 : EuclideanSpace ℝ (Fin n)) 6,
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n ⊕ Fin n)) ∞
        (Gmap F (D.p (kk a)) (D.Υ (kk a))) q := by
    rintro a _ ⟨x, hx, rfl⟩
    exact gmap_contMDiffAt D hD (kk a) hF ((hch a).mem_Wset hx)
  have hχ : ∀ a, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ (χ a) := fun a =>
    cvA_contMDiff hη hη2 (hGat a) (hch a).param (hhor a)
  have hlow : ∀ a, c0 * v ≤ volAK atlas A F (χ a) := fun a =>
    le_trans (mul_le_mul_of_nonneg_right (hc0le (kk a)) hvpos.le)
      (cvA_vol_lower atlas hA hF hη hη0 hη1 hη2 (hGat a) (hch a).param (hhor a) (hcpos (kk a)).le
        (hc (kk a) hF (hch a)))
  have hq0 : ∀ q, q ∈ σ q '' ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8) := fun q =>
    ⟨0, mem_ball_self (by norm_num), (hch q).center⟩
  have hcount : ∀ (k : Fin D.K) (S : Finset M), (∀ a ∈ S, kk a = k) →
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (σ a '' ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8))
        (σ b '' ball 0 (1 / 8))) → S.card ≤ ⌊(c0 * v)⁻¹ * V₀⌋₊ := by
    intro k S hSk hSd
    have hsum : ∀ p, ∑ a ∈ S, χ a p ≤ 1 := by
      intro p
      by_cases h : ∃ q₀ ∈ S, p ∈ σ q₀ '' ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8)
      · obtain ⟨q₀, hq₀, hp⟩ := h
        rw [Finset.sum_eq_single_of_mem q₀ hq₀ (fun q hq hne =>
          cv_chi_vanish (F := Gmap F (D.p (kk q)) (D.Υ (kk q))) (η := η) hη2 (hhor q) p
            (fun hpq => Set.disjoint_left.1 (hSd q hq q₀ hq₀ hne) hpq hp))]
        exact (cv_chi_bounds (F := Gmap F (D.p (kk q₀)) (D.Υ (kk q₀))) hη0 hηle U0 (yy q₀) (σ q₀) p).2
      · rw [Finset.sum_eq_zero (fun q hq =>
          cv_chi_vanish (F := Gmap F (D.p (kk q)) (D.Υ (kk q))) (η := η) hη2 (hhor q) p
            (fun hpq => h ⟨q, hq, hpq⟩))]
        exact zero_le_one
    have hcard := cvA_count atlas hA hF χ hχ S (fun q _ => hlow q) hsum
    refine Nat.le_floor ?_
    rw [← div_eq_inv_mul, le_div_iff₀ (mul_pos hc0pos hvpos)]
    exact hcard.trans hV
  obtain ⟨S, hSc, hScov⟩ := exists_cover_comb (K := D.K) kk
    (fun q => σ q '' ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8))
    (fun q p => q ∈ σ p '' ball (0 : EuclideanSpace ℝ (Fin n)) 1) ⌊(c0 * v)⁻¹ * V₀⌋₊ hq0
    (fun q p hk hne => by
      obtain ⟨m, hm1, hm2⟩ := hne
      have hq' : IsGraphChartAK D (kk p) F c₀ δ q (yy q) (σ q) (φ q) := hk ▸ hch q
      exact nestAK hδ4 hb (hch p) hq' hc₀ hm1 hm2 (hq0 q))
    hcount
  refine ⟨S.card, fun j => kk ((S.equivFin.symm j : S) : M), fun j => ((S.equivFin.symm j : S) : M),
    fun j => yy ((S.equivFin.symm j : S) : M), fun j => σ ((S.equivFin.symm j : S) : M),
    fun j => φ ((S.equivFin.symm j : S) : M), ?_, fun j => hch _, fun j => (hch' _).2, fun q => ?_⟩
  · exact hSc
  · obtain ⟨p, hp, hq⟩ := hScov q
    refine ⟨S.equivFin ⟨p, hp⟩, ?_⟩
    simpa using hq

end Cover

/-- info: 'CWFlow.AK.exists_coverAK3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_coverAK3

end CWFlow.AK
