import CWFlow.AK.NormalFlowAKField
import CWFlow.Ham.ExtendEuclid
import CWFlow.Ham.ExtendTime

/-!
# Local extension of `u` along the flow in a pair of charts (tier 4(a), P15a)

For `t₀ ∈ [0, T]` and `x₀ ∈ M`, read `Φ` and `u` in the chart `x₀` of `M` and the chart `p₀ = Φ t₀ x₀` of `N`.
By `local_time_extension` the pair `(flowRepAK Φ x₀ p₀, u)` extends smoothly in time, and by `local_extend_euclid`
(the immersion hypothesis) `u` becomes, near `(t₀, chart x₀ x₀)`, a smooth function `h` of `(t, chart p₀ (Φ t x))`.
-/

open Set Filter Function
open scoped ContDiff Topology Manifold

set_option linter.unusedSectionVars false

namespace CWFlow.Ham

open CWFlow.AK

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]

theorem local_chart_data {T : ℝ} (hT : 0 < T) {Φ : ℝ → M → N} {u : ℝ → M → ℝ}
    (hcont : ContinuousOn (fun q : ℝ × M => Φ q.1 q.2) (Icc 0 T ×ˢ univ))
    (hsm : ∀ α p, ContDiffOn ℝ ∞ (flowRepAK (n := n) (ι := ι) Φ α p) (flowDomAK (n := n) (ι := ι) T Φ α p))
    (himm : ∀ t ∈ Icc 0 T, ∀ α p, ∀ y ∈ chartDomF (n := n) (ι := ι) (Φ t) α p,
      Function.Injective (fderiv ℝ (chartMap (n := n) (ι := ι) (Φ t) α p) y))
    (hu : ∀ α : M, ContDiffOn ℝ ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) => u q.1 ((chart (EuclideanSpace ℝ (Fin n)) α).symm q.2))
      (Icc 0 T ×ˢ (chart (EuclideanSpace ℝ (Fin n)) α).target))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T) (x₀ : M) :
    ∃ W : Set (ℝ × EuclideanSpace ℝ ι), IsOpen W ∧
      (t₀, chart (EuclideanSpace ℝ ι) (Φ t₀ x₀) (Φ t₀ x₀)) ∈ W ∧
      ∃ h : ℝ × EuclideanSpace ℝ ι → ℝ, ContDiffOn ℝ ∞ h W ∧
        ∀ᶠ q in 𝓝 (t₀, chart (EuclideanSpace ℝ (Fin n)) x₀ x₀), q.1 ∈ Icc 0 T →
          Φ q.1 ((chart (EuclideanSpace ℝ (Fin n)) x₀).symm q.2) ∈ (chart (EuclideanSpace ℝ ι) (Φ t₀ x₀)).source ∧
          (q.1, chart (EuclideanSpace ℝ ι) (Φ t₀ x₀)
            (Φ q.1 ((chart (EuclideanSpace ℝ (Fin n)) x₀).symm q.2))) ∈ W ∧
          h (q.1, chart (EuclideanSpace ℝ ι) (Φ t₀ x₀)
            (Φ q.1 ((chart (EuclideanSpace ℝ (Fin n)) x₀).symm q.2))) =
            u q.1 ((chart (EuclideanSpace ℝ (Fin n)) x₀).symm q.2) := by
  set p₀ := Φ t₀ x₀ with hp₀
  set y₀ := chart (EuclideanSpace ℝ (Fin n)) x₀ x₀ with hy₀
  obtain ⟨W₁, hW₁, hS⟩ := exists_open_flowDomAK (n := n) (ι := ι) hcont x₀ p₀
  have hy₀S : (t₀, y₀) ∈ flowDomAK (n := n) (ι := ι) T Φ x₀ p₀ :=
    ⟨ht₀, nf_mem_chartDomF (mem_extChartAt_source x₀) (mem_extChartAt_source p₀)⟩
  have hy₀chart : y₀ ∈ chartDomF (n := n) (ι := ι) (Φ t₀) x₀ p₀ := hy₀S.2
  rw [hS] at hy₀S
  have hsm' := hsm x₀ p₀
  rw [hS] at hsm'
  have hu' : ContDiffOn ℝ ∞ (uncurry fun t y => u t ((chart (EuclideanSpace ℝ (Fin n)) x₀).symm y))
      ((Icc 0 T ×ˢ univ) ∩ W₁) := by
    refine (hu x₀).mono ?_
    rintro ⟨s, z⟩ hq
    have : (s, z) ∈ flowDomAK (n := n) (ι := ι) T Φ x₀ p₀ := by rw [hS]; exact hq
    exact ⟨this.1, this.2.1⟩
  obtain ⟨Xe, ue, Vn, hVn, hy₀Vn, hXe, hue, hev1⟩ :=
    local_time_extension (Xf := fun t y => flowRepAK (n := n) (ι := ι) Φ x₀ p₀ (t, y))
      (uf := fun t y => u t ((chart (EuclideanSpace ℝ (Fin n)) x₀).symm y)) hT ht₀ hW₁ hy₀S.2 hsm' hu'
  have hev1' : ∀ᶠ y in 𝓝 y₀, Xe t₀ y = flowRepAK (n := n) (ι := ι) Φ x₀ p₀ (t₀, y) := by
    have : Tendsto (fun y => (t₀, y)) (𝓝 y₀) (𝓝 (t₀, y₀)) :=
      (continuousAt_const.prodMk continuousAt_id).tendsto
    exact (this.eventually hev1).mono fun y hy => (hy ht₀).2.1
  have hinj : Injective (fderiv ℝ (Xe t₀) y₀) := by
    have hev1'' : Xe t₀ =ᶠ[𝓝 y₀] chartMap (n := n) (ι := ι) (Φ t₀) x₀ p₀ := hev1'
    rw [hev1''.fderiv_eq]
    exact himm t₀ ht₀ x₀ p₀ y₀ hy₀chart
  obtain ⟨W, hW, hmemW, h, hh, hev2⟩ := local_extend_euclid hVn hy₀Vn hXe hue hinj
  refine ⟨W, hW, ?_, h, hh, ?_⟩
  · have := hev1'.self_of_nhds
    have e1 : Xe t₀ y₀ = chart (EuclideanSpace ℝ ι) p₀ p₀ := by
      rw [this]
      show chart (EuclideanSpace ℝ ι) p₀ (Φ t₀ ((chart (EuclideanSpace ℝ (Fin n)) x₀).symm y₀)) = _
      rw [hy₀, (chart (EuclideanSpace ℝ (Fin n)) x₀).left_inv (mem_extChartAt_source x₀)]
    rwa [e1] at hmemW
  · filter_upwards [hev1, hev2] with q h1 h2 hq
    obtain ⟨hqS, hXq, huq⟩ := h1 hq
    have hqS' : q ∈ flowDomAK (n := n) (ι := ι) T Φ x₀ p₀ := by rw [hS]; exact hqS
    have hsrc : Φ q.1 ((chart (EuclideanSpace ℝ (Fin n)) x₀).symm q.2) ∈ (chart (EuclideanSpace ℝ ι) p₀).source :=
      hqS'.2.2
    have hXq' : Xe q.1 q.2 = chart (EuclideanSpace ℝ ι) p₀
        (Φ q.1 ((chart (EuclideanSpace ℝ (Fin n)) x₀).symm q.2)) := hXq
    refine ⟨hsrc, ?_, ?_⟩
    · rw [← hXq']; exact h2.1
    · rw [← hXq', h2.2]; exact huq

end CWFlow.Ham
