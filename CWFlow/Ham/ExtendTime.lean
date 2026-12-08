import Mathlib
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.BorelHalfLine.Parametric

/-!
# Time extension near a point of `[0, T] × E` (tier 4(a), P15a)

A function `(t, y) ↦ (Xf t y, uf t y)` smooth on a relatively open subset `S` of `[0, T] × E` is, near any point
`(t₀, y₀) ∈ S` with `t₀ ∈ [0, T]`, the restriction to `[0, T]` of a function smooth on `ℝ × Vn` (parametric Borel
extension on a sub-interval `[a, b] ∋ t₀`, translated to `[0, b - a]`).
-/

open Set Filter Function Metric
open scoped ContDiff Topology

namespace CWFlow.Ham

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem local_time_extension {T : ℝ} (hT : 0 < T) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T) {y₀ : E}
    {Xf : ℝ → E → V} {uf : ℝ → E → ℝ} {W : Set (ℝ × E)} (hW : IsOpen W) (hy : (t₀, y₀) ∈ W)
    (hX : ContDiffOn ℝ ∞ (uncurry Xf) ((Icc 0 T ×ˢ univ) ∩ W))
    (hu : ContDiffOn ℝ ∞ (uncurry uf) ((Icc 0 T ×ˢ univ) ∩ W)) :
    ∃ (Xe : ℝ → E → V) (ue : ℝ → E → ℝ) (Vn : Set E), IsOpen Vn ∧ y₀ ∈ Vn ∧
      ContDiffOn ℝ ∞ (uncurry Xe) (univ ×ˢ Vn) ∧ ContDiffOn ℝ ∞ (uncurry ue) (univ ×ˢ Vn) ∧
      ∀ᶠ q in 𝓝 (t₀, y₀), q.1 ∈ Icc 0 T →
        q ∈ (Icc 0 T ×ˢ univ) ∩ W ∧ Xe q.1 q.2 = Xf q.1 q.2 ∧ ue q.1 q.2 = uf q.1 q.2 := by
  obtain ⟨u, hu', v, hv, huv⟩ := mem_nhds_prod_iff.1 (hW.mem_nhds hy)
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.1 hu'
  obtain ⟨r, hr, hrv⟩ := Metric.mem_nhds_iff.1 hv
  set δ := ε / 2 with hδ
  have hδpos : 0 < δ := by positivity
  set a := max 0 (t₀ - δ) with ha
  set b := min T (t₀ + δ) with hb
  have hab : a < b := by
    rw [ha, hb]
    have := ht₀.1; have := ht₀.2
    refine max_lt (lt_min hT (by linarith)) (lt_min (by linarith) (by linarith))
  set K : Set E := closedBall y₀ (r / 2) with hK
  have hKint : y₀ ∈ interior K :=
    mem_interior.2 ⟨ball y₀ (r / 2), ball_subset_closedBall, isOpen_ball, mem_ball_self (by positivity)⟩
  have hR : Icc a b ×ˢ K ⊆ (Icc 0 T ×ˢ univ) ∩ W := by
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    have h1 : s ∈ Icc 0 T := ⟨le_trans (le_max_left _ _) hs.1, le_trans hs.2 (min_le_left _ _)⟩
    have h2 : s ∈ ball t₀ ε := by
      rw [mem_ball, Real.dist_eq, abs_lt]
      have := le_trans (le_max_right _ _) hs.1; have := le_trans hs.2 (min_le_right _ _)
      constructor <;> linarith
    have h3 : z ∈ ball y₀ r := by
      have := mem_closedBall.1 hz
      rw [mem_ball]; linarith
    exact ⟨⟨h1, mem_univ _⟩, huv ⟨hεu h2, hrv h3⟩⟩
  let g : ℝ → E → V × ℝ := fun s z => (Xf (a + s) z, uf (a + s) z)
  have hg : ContDiffOn ℝ ∞ (uncurry g) (Icc 0 (b - a) ×ˢ K) := by
    have hshift : ContDiff ℝ ∞ (fun q : ℝ × E => (a + q.1, q.2)) :=
      (contDiff_const.add contDiff_fst).prodMk contDiff_snd
    have hmaps : MapsTo (fun q : ℝ × E => (a + q.1, q.2)) (Icc 0 (b - a) ×ˢ K) (Icc 0 T ×ˢ univ ∩ W) := by
      rintro ⟨s, z⟩ ⟨hs, hz⟩
      exact hR ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hz⟩
    exact (hX.prodMk hu).comp hshift.contDiffOn hmaps
  obtain ⟨gext, V', hV', hgext, hgeq⟩ :=
    DifferentialGeometry.Analysis.borel_interval_extend_param g (b - a) (sub_pos.2 hab) K y₀ hKint hg
  set Vn := interior V' with hVn
  refine ⟨fun t z => (gext (t - a) z).1, fun t z => (gext (t - a) z).2, Vn, isOpen_interior,
    mem_interior_iff_mem_nhds.2 hV', ?_, ?_, ?_⟩
  · have hshift : ContDiff ℝ ∞ (fun q : ℝ × E => (q.1 - a, q.2)) :=
      (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
    have hmaps : MapsTo (fun q : ℝ × E => (q.1 - a, q.2)) (univ ×ˢ Vn) (univ ×ˢ V') :=
      fun q hq => ⟨mem_univ _, interior_subset hq.2⟩
    exact (contDiff_fst.comp_contDiffOn (hgext.comp hshift.contDiffOn hmaps))
  · have hshift : ContDiff ℝ ∞ (fun q : ℝ × E => (q.1 - a, q.2)) :=
      (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
    have hmaps : MapsTo (fun q : ℝ × E => (q.1 - a, q.2)) (univ ×ˢ Vn) (univ ×ˢ V') :=
      fun q hq => ⟨mem_univ _, interior_subset hq.2⟩
    exact (contDiff_snd.comp_contDiffOn (hgext.comp hshift.contDiffOn hmaps))
  · have h1 : ∀ᶠ q : ℝ × E in 𝓝 (t₀, y₀), q.1 ∈ ball t₀ δ :=
      continuousAt_fst.preimage_mem_nhds (ball_mem_nhds _ hδpos)
    have h2 : ∀ᶠ q : ℝ × E in 𝓝 (t₀, y₀), q.2 ∈ Vn ∩ ball y₀ (r / 2) :=
      continuousAt_snd.preimage_mem_nhds
        (inter_mem (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hV'))
          (ball_mem_nhds _ (by positivity)))
    filter_upwards [h1, h2] with q hq1 hq2 hq
    have hq1' := Real.dist_eq _ _ ▸ mem_ball.1 hq1
    have hqab : q.1 ∈ Icc a b := by
      rw [abs_lt] at hq1'
      exact ⟨max_le hq.1 (by linarith), le_min hq.2 (by linarith)⟩
    have hqK : q.2 ∈ K := ball_subset_closedBall hq2.2
    have hv' : q.2 ∈ V' := interior_subset hq2.1
    have := hgeq (q.1 - a) ⟨by linarith [hqab.1], by linarith [hqab.2]⟩ q.2 hv'
    refine ⟨hR ⟨hqab, hqK⟩, ?_, ?_⟩
    · show (gext (q.1 - a) q.2).1 = _
      rw [this]; simp [g]
    · show (gext (q.1 - a) q.2).2 = _
      rw [this]; simp [g]

end CWFlow.Ham
