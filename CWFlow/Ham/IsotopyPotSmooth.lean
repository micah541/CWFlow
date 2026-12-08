import CWFlow.Ham.IsotopyPot

/-!
# Smoothness of the potential of a flow in a chart (P15c)

`contDiffOn_potAtAK_chart`: `(t, y) ↦ potAtAK A Φ t ((chart α)⁻¹ y)` is smooth on `[0, T] × (chart α).target`.
Locally in `(t, y)` it is `potH` of the jointly smooth family `flowRepAK Φ α p` (`contDiffOn_potH_family`), applied
on a sub-interval `[a, b] ⊆ [0, T]` after the time shift `s ↦ a + s`.
-/

open Set Filter Bundle
open scoped ContDiff Matrix Topology Manifold

noncomputable section

set_option linter.unusedSectionVars false

namespace CWFlow.Ham

open CWFlow CWFlow.AK

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N] {A : AKMfd ι N}

/-- **The potential of a flow is smooth in every chart of `M`.** -/
theorem contDiffOn_potAtAK_chart (hA : IsAKMfd A) {T : ℝ} (hT : 0 < T) {Φ : ℝ → M → N}
    (hΦ : IsFlowAK (n := n) A T Φ) (α : M) :
    ContDiffOn ℝ ∞ (fun q : ℝ × 𝔼 => potAtAK (n := n) A Φ q.1 ((chart 𝔼 α).symm q.2))
      (Icc 0 T ×ˢ (chart 𝔼 α).target) := by
  rintro ⟨t0, y0⟩ ⟨ht0, hy0⟩
  obtain ⟨p, hpdef⟩ : ∃ p : N, p = Φ t0 ((chart 𝔼 α).symm y0) := ⟨_, rfl⟩
  have hmem : (t0, y0) ∈ flowDomAK (n := n) (ι := ι) T Φ α p :=
    ⟨ht0, hy0, by
      rw [mem_preimage, mem_preimage, hpdef]
      exact mem_extChartAt_source (I := 𝓘(ℝ, 𝕍)) _⟩
  obtain ⟨W, hW, hS⟩ := exists_open_flowDomAK (n := n) (ι := ι) hΦ.continuousOn α p
  have hmemW : (t0, y0) ∈ W := by
    rw [hS] at hmem
    exact hmem.2
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 (hW.mem_nhds hmemW)
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.1 hu
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ε / 2 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; positivity
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = max 0 (t0 - δ) := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = min T (t0 + δ) := ⟨_, rfl⟩
  have hab : a < b := by
    rw [hadef, hbdef, max_lt_iff, lt_min_iff, lt_min_iff]
    refine ⟨⟨hT, by linarith [ht0.1]⟩, by linarith [ht0.2], by linarith⟩
  have ha0 : 0 ≤ a := by rw [hadef]; exact le_max_left _ _
  have hbT : b ≤ T := by rw [hbdef]; exact min_le_left _ _
  have hat : t0 - δ ≤ a := by rw [hadef]; exact le_max_right _ _
  have hbt : b ≤ t0 + δ := by rw [hbdef]; exact min_le_right _ _
  obtain ⟨B, hBdef⟩ : ∃ B : Set 𝔼, B = interior v := ⟨_, rfl⟩
  have hBo : IsOpen B := by rw [hBdef]; exact isOpen_interior
  have hyB : y0 ∈ B := by rw [hBdef]; exact mem_interior_iff_mem_nhds.2 hv
  have hsub : ∀ t ∈ Icc a b, ∀ y ∈ B, (t, y) ∈ flowDomAK (n := n) (ι := ι) T Φ α p := by
    intro t ht y hy
    rw [hS]
    refine ⟨⟨⟨ha0.trans ht.1, ht.2.trans hbT⟩, mem_univ _⟩, huv ⟨?_, ?_⟩⟩
    · refine hεu ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    · rw [hBdef] at hy
      exact interior_subset hy
  -- the time-shifted family
  have hw : ContDiffOn ℝ ∞ (fun q : ℝ × 𝔼 => flowRepAK (n := n) (ι := ι) Φ α p (a + q.1, q.2))
      (Icc 0 (b - a) ×ˢ B) := by
    refine (hΦ.smooth α p).comp (contDiff_const.add contDiff_fst |>.prodMk contDiff_snd).contDiffOn ?_
    intro q hq
    exact hsub _ ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩ _ hq.2
  have hfam := contDiffOn_potH_family (d := A.d p) (O := (chart 𝕍 p).target) (hA.isAK p) (sub_pos.2 hab) hBo
    (w := fun q : ℝ × 𝔼 => flowRepAK (n := n) (ι := ι) Φ α p (a + q.1, q.2)) hw
    (fun q hq => by
      have ht' : a + q.1 ∈ Icc a b := ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
      have hqs := hsub _ ht' _ hq.2
      have hts : a + q.1 ∈ Icc 0 T := ⟨ha0.trans ht'.1, ht'.2.trans hbT⟩
      refine ⟨chartDomF (n := n) (ι := ι) (Φ (a + q.1)) α p, (hΦ.lag _ hts).lag α p,
        fun x hx => nf_mem_target hx, hqs.2⟩)
  -- transport to `[a, b] × B`
  have hH : ContDiffOn ℝ ∞ (fun r : ℝ × 𝔼 => potAtAK (n := n) A Φ r.1 ((chart 𝔼 α).symm r.2))
      (Icc a b ×ˢ B) := by
    have hf : ContDiff ℝ ∞ (fun r : ℝ × 𝔼 => ((r.1 - a, r.2) : ℝ × 𝔼)) :=
      (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
    have hmp : MapsTo (fun r : ℝ × 𝔼 => ((r.1 - a, r.2) : ℝ × 𝔼)) (Icc a b ×ˢ B) (Icc 0 (b - a) ×ˢ B) :=
      fun r hr => ⟨⟨by linarith [hr.1.1], by linarith [hr.1.2]⟩, hr.2⟩
    have hshift := ContDiffOn.comp hfam hf.contDiffOn hmp
    refine hshift.congr ?_
    intro r hr
    have hts : r.1 ∈ Icc 0 T := ⟨ha0.trans hr.1.1, hr.1.2.trans hbT⟩
    have hqs := hsub _ hr.1 _ hr.2
    rw [potAtAK_chart hA hΦ hts hqs.2]
    have : (fun z => flowRepAK (n := n) (ι := ι) Φ α p (a + (r.1 - a), z)) =
        chartMap (n := n) (ι := ι) (Φ r.1) α p := by
      funext z
      simp only [flowRepAK, chartMap, Function.comp_apply]
      rw [add_sub_cancel]
    simp only [Function.comp_apply]
    rw [this]
  have hn1 : Icc a b ∈ 𝓝[Icc 0 T] t0 := by
    refine Filter.mem_of_superset (inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Icc_mem_nhds (a := t0 - δ) (b := t0 + δ) (by linarith) (by linarith)))) ?_
    rintro s ⟨hs1, hs2⟩
    refine ⟨?_, ?_⟩
    · rw [hadef]; exact max_le hs1.1 hs2.1
    · rw [hbdef]; exact le_min hs1.2 hs2.2
  have hn : Icc a b ×ˢ B ∈ 𝓝[Icc 0 T ×ˢ (chart 𝔼 α).target] (t0, y0) := by
    rw [nhdsWithin_prod_eq]
    exact prod_mem_prod hn1 (nhdsWithin_le_nhds (hBo.mem_nhds hyB))
  have hat0 : (t0, y0) ∈ Icc a b ×ˢ B :=
    ⟨⟨by rw [hadef]; exact max_le ht0.1 (by linarith), by rw [hbdef]; exact le_min ht0.2 (by linarith)⟩, hyB⟩
  exact (hH (t0, y0) hat0).mono_of_mem_nhdsWithin hn

/-- info: 'CWFlow.Ham.contDiffOn_potAtAK_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contDiffOn_potAtAK_chart

end CWFlow.Ham
