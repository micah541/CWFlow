import CWFlow.Tier3.GraphUniqueAKS
import CWFlow.AK.FlowUniqueAK

/-!
# Restarting a flow in an almost Kähler manifold: reversal, diffeomorphisms, gluing (tier 3, P14m)

The almost Kähler versions of the elementary parts of `Flow/Restart.lean` and `Flow/NormalTransport.lean`:

* `rst_reverseAK`: the time reversal `s ↦ Φ (T - s)` of a flow on `[0, T]` is an `IsFlowAKS (-1) T`;
* `IsFlowAK.comp_diffeo`: a flow composed with a fixed diffeomorphism of `M` is a flow;
* `rst_glueAK`: `Φ` on `[0, a + s]` followed by `Θ (· - a)` is a flow on `[0, a + T₁]`, if `Θ` is a flow on `[0, T₁]`
  agreeing with `Φ (a + ·)` on `[0, s]`.
-/

open Set Filter Bundle
open scoped ContDiff Matrix Topology Manifold

noncomputable section

set_option linter.unusedSectionVars false

namespace CWFlow.AK

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
variable {A : AKMfd ι N}

/-- The time reversal of a flow on `[0, T]` is an `IsFlowAKS (-1)`. -/
theorem rst_reverseAK {T : ℝ} {Φ : ℝ → M → N} (h : IsFlowAK (n := n) A T Φ) :
    IsFlowAKS (n := n) A (-1) T (fun s => Φ (T - s)) where
  continuousOn := by
    have hc : ContinuousOn (fun q : ℝ × M => ((T - q.1, q.2) : ℝ × M)) (Icc 0 T ×ˢ univ) :=
      ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
    exact ContinuousOn.comp (g := fun q : ℝ × M => Φ q.1 q.2)
      (f := fun q : ℝ × M => ((T - q.1, q.2) : ℝ × M)) h.continuousOn hc
      (fun q hq => ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩, mem_univ _⟩)
  smooth α p := by
    have hf : ContDiffOn ℝ ∞ (fun q : ℝ × 𝔼 => ((T - q.1, q.2) : ℝ × 𝔼))
        (flowDomAK (n := n) (ι := ι) T (fun s => Φ (T - s)) α p) :=
      ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd).contDiffOn
    exact ContDiffOn.comp (g := flowRepAK (n := n) (ι := ι) Φ α p)
      (f := fun q : ℝ × 𝔼 => ((T - q.1, q.2) : ℝ × 𝔼)) (h.smooth α p) hf (fun q hq =>
        ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩, hq.2⟩)
  lag t ht := h.lag (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  vel t ht α p y hy := by
    have h1 : HasDerivWithinAt (fun s : ℝ => T - s) (-1) (Icc 0 T) t :=
      (hasDerivWithinAt_id t _).const_sub T
    exact HasDerivWithinAt.scomp t
      (h.vel (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ α p y hy) h1
      (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)

section diffeo

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]

/-- **A flow composed with a fixed diffeomorphism is a flow.** -/
theorem IsFlowAK.comp_diffeo (hA : IsAKMfd A) {T : ℝ} {Φ : ℝ → M → N} (hΦ : IsFlowAK (n := n) A T Φ)
    (φ : M ≃ₘ⟮𝓘(ℝ, 𝔼), 𝓘(ℝ, 𝔼)⟯ M) : IsFlowAK (n := n) A T (fun t x => Φ t (φ x)) where
  continuousOn := by
    have hc : ContinuousOn (fun q : ℝ × M => ((q.1, φ q.2) : ℝ × M)) (Icc 0 T ×ˢ univ) :=
      (continuous_fst.prodMk (φ.continuous.comp continuous_snd)).continuousOn
    exact ContinuousOn.comp (g := fun q : ℝ × M => Φ q.1 q.2)
      (f := fun q : ℝ × M => ((q.1, φ q.2) : ℝ × M)) hΦ.continuousOn hc
      (fun q hq => ⟨hq.1, mem_univ _⟩)
  smooth α p := by
    have hχ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, 𝔼) ∞ (fun q : ℝ × M => φ q.2)
        (Icc 0 T ×ˢ univ) := (φ.contMDiff.comp contMDiff_snd).contMDiffOn
    exact contDiffOn_flowRepAK_reparamS hΦ.toS (χ := fun _ x => φ x) hχ α p
  lag t ht := isLagImmAK_comp_diffeo (hΦ.lag t ht) φ
  vel t ht α p y hy := by
    have hβ : φ ((chart 𝔼 α).symm y) ∈ (chart 𝔼 (φ ((chart 𝔼 α).symm y))).source :=
      mem_extChartAt_source (I := 𝓘(ℝ, 𝔼)) _
    have hp : Φ t (φ ((chart 𝔼 α).symm y)) ∈ (chart 𝕍 p).source := hy.2
    have hy0 : chart 𝔼 (φ ((chart 𝔼 α).symm y)) (φ ((chart 𝔼 α).symm y)) ∈
        chartDomF (n := n) (ι := ι) (Φ t) (φ ((chart 𝔼 α).symm y)) p := nf_mem_chartDomF hβ hp
    have h := hΦ.vel t ht (φ ((chart 𝔼 α).symm y)) p _ hy0
    have hv := velH_chartMap_comp_diffeo (n := n) (ι := ι) hA (hΦ.lag t ht) φ (α := α) (p := p) (y := y) hy
    have hfun : (fun s => flowRepAK (n := n) (ι := ι) Φ (φ ((chart 𝔼 α).symm y)) p
        (s, chart 𝔼 (φ ((chart 𝔼 α).symm y)) (φ ((chart 𝔼 α).symm y)))) =
        fun s => flowRepAK (n := n) (ι := ι) (fun t x => Φ t (φ x)) α p (s, y) := by
      funext s
      simp only [flowRepAK]
      rw [(chart 𝔼 (φ ((chart 𝔼 α).symm y))).left_inv hβ]
    rw [hfun] at h
    have hv' : velH (A.d p) (chartMap (n := n) (ι := ι) (fun x => Φ t (φ x)) α p) y =
        velH (A.d p) (chartMap (n := n) (ι := ι) (Φ t) (φ ((chart 𝔼 α).symm y)) p)
          (chart 𝔼 (φ ((chart 𝔼 α).symm y)) (φ ((chart 𝔼 α).symm y))) := hv
    rw [hv']
    exact h

/-- info: 'CWFlow.AK.IsFlowAK.comp_diffeo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IsFlowAK.comp_diffeo

end diffeo

/-! ### Gluing -/

section glue

/-- **Gluing**: `Φ` on `[0, a + s]` followed by `Θ (· - a)` is a flow on `[0, a + T₁]`, if `Θ` is a flow on
`[0, T₁]` agreeing with `Φ (a + ·)` on `[0, s]`, `0 < s ≤ T₁`. -/
theorem rst_glueAK {a s T₁ : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hsT : s ≤ T₁)
    {Φ Θ : ℝ → M → N} (hΦ : IsFlowAK (n := n) A (a + s) Φ) (hΘ : IsFlowAK (n := n) A T₁ Θ)
    (hag : ∀ t ∈ Icc (0 : ℝ) s, Θ t = Φ (a + t)) :
    ∃ Ψ : ℝ → M → N, IsFlowAK (n := n) A (a + T₁) Ψ ∧ ∀ t ∈ Icc (0 : ℝ) (a + s), Ψ t = Φ t := by
  obtain ⟨Ψ, hL, hR'⟩ : ∃ Ψ : ℝ → M → N, (∀ t, t ≤ a + s → Ψ t = Φ t) ∧
      ∀ t, a + s < t → Ψ t = Θ (t - a) :=
    ⟨fun t => if t ≤ a + s then Φ t else Θ (t - a), fun t ht => if_pos ht,
      fun t ht => if_neg (not_le.2 ht)⟩
  have hR : ∀ t ∈ Icc a (a + T₁), Ψ t = Θ (t - a) := by
    intro t ht
    by_cases h : t ≤ a + s
    · rw [hL t h, hag (t - a) ⟨by linarith [ht.1], by linarith⟩, add_sub_cancel]
    · exact hR' t (not_le.1 h)
  have hfL : ∀ (α : M) (p : N) (q : ℝ × 𝔼), q.1 ≤ a + s →
      flowRepAK (n := n) (ι := ι) Ψ α p q = flowRepAK (n := n) (ι := ι) Φ α p q := by
    intro α p q hq
    simp only [flowRepAK]
    rw [hL q.1 hq]
  have hfR : ∀ (α : M) (p : N) (q : ℝ × 𝔼), q.1 ∈ Icc a (a + T₁) →
      flowRepAK (n := n) (ι := ι) Ψ α p q = flowRepAK (n := n) (ι := ι) Θ α p (q.1 - a, q.2) := by
    intro α p q hq
    simp only [flowRepAK]
    rw [hR q.1 hq]
  refine ⟨Ψ, ⟨?_, ?_, ?_, ?_⟩, fun t ht => hL t ht.2⟩
  · rintro ⟨t, x⟩ ⟨ht, -⟩
    by_cases h : t < a + s
    · have h1 : ContinuousWithinAt (fun q : ℝ × M => Φ q.1 q.2) (Icc 0 (a + s) ×ˢ univ) (t, x) :=
        hΦ.continuousOn (t, x) ⟨⟨ht.1, h.le⟩, mem_univ _⟩
      have hn : Icc 0 (a + s) ×ˢ (univ : Set M) ∈ 𝓝[Icc 0 (a + T₁) ×ˢ univ] (t, x) :=
        mem_nhdsWithin.2 ⟨Iio (a + s) ×ˢ univ, isOpen_Iio.prod isOpen_univ, ⟨h, mem_univ _⟩,
          fun q hq => ⟨⟨hq.2.1.1, hq.1.1.le⟩, mem_univ _⟩⟩
      have he : (fun q : ℝ × M => Ψ q.1 q.2) =ᶠ[𝓝[Icc 0 (a + T₁) ×ˢ univ] (t, x)]
          fun q : ℝ × M => Φ q.1 q.2 := by
        have hn' : {q : ℝ × M | q.1 ≤ a + s} ∈ 𝓝[Icc 0 (a + T₁) ×ˢ univ] (t, x) :=
          mem_nhdsWithin.2 ⟨Iio (a + s) ×ˢ univ, isOpen_Iio.prod isOpen_univ, ⟨h, mem_univ _⟩,
            fun q hq => le_of_lt (show q.1 < a + s from hq.1.1)⟩
        filter_upwards [hn'] with q hq
        simp only [hL q.1 hq]
      exact (h1.mono_of_mem_nhdsWithin hn).congr_of_eventuallyEq he (by simp only [hL t h.le])
    · have h' : a < t := by linarith [not_lt.1 h]
      have h1 : ContinuousWithinAt (fun q : ℝ × M => Θ q.1 q.2) (Icc 0 T₁ ×ˢ univ) (t - a, x) :=
        hΘ.continuousOn (t - a, x) ⟨⟨by linarith, by linarith [ht.2]⟩, mem_univ _⟩
      have hf : ContinuousWithinAt (fun q : ℝ × M => ((q.1 - a, q.2) : ℝ × M)) (Icc a (a + T₁) ×ˢ univ) (t, x) :=
        ((continuous_fst.sub continuous_const).prodMk continuous_snd).continuousWithinAt
      have hm : MapsTo (fun q : ℝ × M => ((q.1 - a, q.2) : ℝ × M)) (Icc a (a + T₁) ×ˢ univ)
          (Icc 0 T₁ ×ˢ univ) := fun q hq =>
        ⟨⟨by show 0 ≤ q.1 - a; linarith [hq.1.1], by show q.1 - a ≤ T₁; linarith [hq.1.2]⟩, mem_univ _⟩
      have h3 := ContinuousWithinAt.comp (g := fun q : ℝ × M => Θ q.1 q.2)
        (f := fun q : ℝ × M => ((q.1 - a, q.2) : ℝ × M)) h1 hf hm
      have hn : Icc a (a + T₁) ×ˢ (univ : Set M) ∈ 𝓝[Icc 0 (a + T₁) ×ˢ univ] (t, x) :=
        mem_nhdsWithin.2 ⟨Ioi a ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨h', mem_univ _⟩,
          fun q hq => ⟨⟨hq.1.1.le, hq.2.1.2⟩, mem_univ _⟩⟩
      have he : (fun q : ℝ × M => Ψ q.1 q.2) =ᶠ[𝓝[Icc 0 (a + T₁) ×ˢ univ] (t, x)]
          fun q : ℝ × M => Θ (q.1 - a) q.2 := by
        have hn' : {q : ℝ × M | q.1 ∈ Icc a (a + T₁)} ∈ 𝓝[Icc 0 (a + T₁) ×ˢ univ] (t, x) :=
          mem_nhdsWithin.2 ⟨Ioi a ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨h', mem_univ _⟩,
            fun q hq => ⟨hq.1.1.le, hq.2.1.2⟩⟩
        filter_upwards [hn'] with q hq
        simp only [hR q.1 hq]
      exact (h3.mono_of_mem_nhdsWithin hn).congr_of_eventuallyEq he
        (by
          show Ψ t x = Θ (t - a) x
          rw [hR t ⟨h'.le, ht.2⟩])
  · intro α p
    rintro ⟨t, y⟩ hq
    by_cases h : t < a + s
    · have hmem : (t, y) ∈ flowDomAK (n := n) (ι := ι) (a + s) Φ α p :=
        ⟨⟨hq.1.1, h.le⟩, by
          have h2 : y ∈ chartDomF (n := n) (ι := ι) (Ψ t) α p := hq.2
          rwa [hL t h.le] at h2⟩
      have h1 := hΦ.smooth α p _ hmem
      have hn : flowDomAK (n := n) (ι := ι) (a + s) Φ α p ∈
          𝓝[flowDomAK (n := n) (ι := ι) (a + T₁) Ψ α p] (t, y) :=
        mem_nhdsWithin.2 ⟨Iio (a + s) ×ˢ univ, isOpen_Iio.prod isOpen_univ, ⟨h, mem_univ _⟩,
          fun q hq' => ⟨⟨hq'.2.1.1, hq'.1.1.le⟩, by
            have h2 : q.2 ∈ chartDomF (n := n) (ι := ι) (Ψ q.1) α p := hq'.2.2
            rwa [hL q.1 hq'.1.1.le] at h2⟩⟩
      have hn' : {q : ℝ × 𝔼 | q.1 ≤ a + s} ∈ 𝓝[flowDomAK (n := n) (ι := ι) (a + T₁) Ψ α p] (t, y) :=
        mem_nhdsWithin.2 ⟨Iio (a + s) ×ˢ univ, isOpen_Iio.prod isOpen_univ, ⟨h, mem_univ _⟩,
          fun q hq' => le_of_lt (show q.1 < a + s from hq'.1.1)⟩
      have he : flowRepAK (n := n) (ι := ι) Ψ α p =ᶠ[𝓝[flowDomAK (n := n) (ι := ι) (a + T₁) Ψ α p] (t, y)]
          flowRepAK (n := n) (ι := ι) Φ α p := by
        filter_upwards [hn'] with q hq'
        exact hfL α p q hq'
      exact (h1.mono_of_mem_nhdsWithin hn).congr_of_eventuallyEq he (hfL α p _ h.le)
    · have h' : a < t := by linarith [not_lt.1 h]
      have hmem : (t - a, y) ∈ flowDomAK (n := n) (ι := ι) T₁ Θ α p :=
        ⟨⟨by linarith, by linarith [hq.1.2]⟩, by
          have h2 : y ∈ chartDomF (n := n) (ι := ι) (Ψ t) α p := hq.2
          rwa [hR t ⟨h'.le, hq.1.2⟩] at h2⟩
      have h1 := hΘ.smooth α p _ hmem
      have hf : ContDiffWithinAt ℝ ∞ (fun q : ℝ × 𝔼 => ((q.1 - a, q.2) : ℝ × 𝔼))
          (flowDomAK (n := n) (ι := ι) (a + T₁) Ψ α p ∩ Ioi a ×ˢ univ) (t, y) :=
        ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contDiffWithinAt
      have hm : MapsTo (fun q : ℝ × 𝔼 => ((q.1 - a, q.2) : ℝ × 𝔼))
          (flowDomAK (n := n) (ι := ι) (a + T₁) Ψ α p ∩ Ioi a ×ˢ univ)
          (flowDomAK (n := n) (ι := ι) T₁ Θ α p) := fun q hq' =>
        ⟨⟨by show 0 ≤ q.1 - a; linarith [show a < q.1 from hq'.2.1],
          by show q.1 - a ≤ T₁; linarith [hq'.1.1.2]⟩, by
            have h2 : q.2 ∈ chartDomF (n := n) (ι := ι) (Ψ q.1) α p := hq'.1.2
            rwa [hR q.1 ⟨(show a < q.1 from hq'.2.1).le, hq'.1.1.2⟩] at h2⟩
      have h3 := ContDiffWithinAt.comp (g := flowRepAK (n := n) (ι := ι) Θ α p)
        (f := fun q : ℝ × 𝔼 => ((q.1 - a, q.2) : ℝ × 𝔼)) (t, y) h1 hf hm
      have hs0 : flowDomAK (n := n) (ι := ι) (a + T₁) Ψ α p ∩ Ioi a ×ˢ univ ∈
          𝓝[flowDomAK (n := n) (ι := ι) (a + T₁) Ψ α p] (t, y) :=
        inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
          ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨h', mem_univ _⟩))
      have he : flowRepAK (n := n) (ι := ι) Ψ α p =ᶠ[𝓝[flowDomAK (n := n) (ι := ι) (a + T₁) Ψ α p] (t, y)]
          flowRepAK (n := n) (ι := ι) Θ α p ∘ fun q : ℝ × 𝔼 => ((q.1 - a, q.2) : ℝ × 𝔼) := by
        filter_upwards [hs0] with q hq'
        exact hfR α p q ⟨hq'.2.1.le, hq'.1.1.2⟩
      exact (h3.mono_of_mem_nhdsWithin hs0).congr_of_eventuallyEq he
        (hfR α p _ ⟨h'.le, hq.1.2⟩)
  · intro t ht
    by_cases h : t ≤ a + s
    · rw [hL t h]
      exact hΦ.lag t ⟨ht.1, h⟩
    · rw [hR t ⟨by linarith [not_le.1 h], ht.2⟩]
      exact hΘ.lag (t - a) ⟨by linarith [not_le.1 h], by linarith [ht.2]⟩
  · intro t ht α p y hy
    by_cases h : t < a + s
    · have h2 : y ∈ chartDomF (n := n) (ι := ι) (Φ t) α p := by
        have h3 : y ∈ chartDomF (n := n) (ι := ι) (Ψ t) α p := hy
        rwa [hL t h.le] at h3
      have hv := hΦ.vel t ⟨ht.1, h.le⟩ α p y h2
      have hn : Icc 0 (a + s) ∈ 𝓝[Icc 0 (a + T₁)] t :=
        mem_nhdsWithin.2 ⟨Iio (a + s), isOpen_Iio, h, fun r hr => ⟨hr.2.1, hr.1.le⟩⟩
      rw [hL t h.le]
      exact (hv.congr (fun r hr => hfL α p (r, y) hr.2) (hfL α p (t, y) h.le)).mono_of_mem_nhdsWithin hn
    · have h' : a < t := by linarith [not_lt.1 h]
      have h2 : y ∈ chartDomF (n := n) (ι := ι) (Θ (t - a)) α p := by
        have h3 : y ∈ chartDomF (n := n) (ι := ι) (Ψ t) α p := hy
        rwa [hR t ⟨h'.le, ht.2⟩] at h3
      have hv := hΘ.vel (t - a) ⟨by linarith, by linarith [ht.2]⟩ α p y h2
      have h1 : HasDerivWithinAt (fun r : ℝ => r - a) 1 (Icc a (a + T₁)) t :=
        (hasDerivWithinAt_id t _).sub_const a
      have hm : MapsTo (fun r : ℝ => r - a) (Icc a (a + T₁)) (Icc 0 T₁) :=
        fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have h3 := HasDerivWithinAt.scomp t hv h1 hm
      rw [one_smul] at h3
      have hn : Icc a (a + T₁) ∈ 𝓝[Icc 0 (a + T₁)] t :=
        mem_nhdsWithin.2 ⟨Ioi a, isOpen_Ioi, h', fun r hr => ⟨hr.1.le, hr.2.2⟩⟩
      rw [hR t ⟨h'.le, ht.2⟩]
      exact (h3.congr (fun r hr => hfR α p (r, y) hr) (hfR α p (t, y) ⟨h'.le, ht.2⟩)).mono_of_mem_nhdsWithin hn

/-- info: 'CWFlow.AK.rst_glueAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rst_glueAK

/-- info: 'CWFlow.AK.rst_reverseAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rst_reverseAK
end glue

end CWFlow.AK
