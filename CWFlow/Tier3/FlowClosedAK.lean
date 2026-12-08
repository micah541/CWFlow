import CWFlow.Tier3.LimitGlueAK
import CWFlow.Tier3.EnergyBoundAK
import CWFlow.Tier3.PersistAK
import CWFlow.Tier3.CoverAKJ3
import CWFlow.Tier3.NetAdaptAK
import CWFlow.Tier3.LimitChartAK

/-!
# A flow with bounded second fundamental form extends to the closed interval (tier 3, P14l-c2)

Almost Kähler version of `Extension/FlowClosed.lean` (`isFlow_closed_of_bound`).  If `Φ` is an `IsFlowAK` on
`[0, T']` for every `T' < T` and `|A|² ≤ K²` on `[0, T)`, then `Φ` extends to an `IsFlowAK` on `[0, T]`.

Proof: `Φ` is an `IsFlowAKM` on `(0, T)` (`fcA_isFlowAKM_of_forall`); a Darboux net with small constants
(`exists_darbouxNet`, `r` small as in the rescaling of tier 1), the energy bounds (`energyAK_bounded`), persistence
(`exists_persistAK`), the cover of `Φ t₀` by graph charts (`exists_coverAK3`), the chart limits and the glue
`lgA_glue` give a flow on `[t₁, T]`; it is glued to `Φ` on `[0, t₁ + s]` (`fcA_glue`).

The chart limit is `exists_limit_chartAK` (radius `7/4`).
-/

open Metric Set Filter Function
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Manifold Topology Matrix

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
variable {A : AKMfd ι N}

/-! ### Gluing two flows -/

/-- `rst_glueAK` with the glued family `Ψ` given explicitly (`Ψ = Φ` up to `a + s`, `Ψ = Θ (· - a)` after). -/
theorem fcA_glue {a s T₁ : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hsT : s ≤ T₁)
    {Φ Θ Ψ : ℝ → M → N} (hΦ : IsFlowAK (n := n) A (a + s) Φ) (hΘ : IsFlowAK (n := n) A T₁ Θ)
    (hag : ∀ t ∈ Icc (0 : ℝ) s, Θ t = Φ (a + t))
    (hL : ∀ t, t ≤ a + s → Ψ t = Φ t) (hR' : ∀ t, a + s < t → Ψ t = Θ (t - a)) :
    IsFlowAK (n := n) A (a + T₁) Ψ := by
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
  refine ⟨?_, ?_, ?_, ?_⟩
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

/-! ### Flows on open time intervals -/

theorem fcA_isFlowAKM_mono {I I' : Set ℝ} {Φ : ℝ → M → N} (h : IsFlowAKM (n := n) A I Φ)
    (hI' : IsOpen I') (hsub : I' ⊆ I) : IsFlowAKM (n := n) A I' Φ where
  isOpen := hI'
  continuousOn := h.continuousOn.mono (prod_mono hsub subset_rfl)
  smooth α p := (h.smooth α p).mono fun q hq => ⟨hsub hq.1, hq.2⟩
  imm t ht := h.imm t (hsub ht)
  vel t ht α p y hy := h.vel t (hsub ht) α p y hy

theorem fcA_mid {T t : ℝ} (ht : t ∈ Ioo 0 T) : (t + T) / 2 ∈ Ioo 0 T ∧ t ∈ Ioo 0 ((t + T) / 2) :=
  ⟨⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩, ⟨ht.1, by linarith [ht.1, ht.2]⟩⟩

/-- A family that is an `IsFlowAK` on `[0, T']` for every `T' < T` is an `IsFlowAKM` on `(0, T)`. -/
theorem fcA_isFlowAKM_of_forall {T : ℝ} {Φ : ℝ → M → N}
    (hΦ : ∀ T' ∈ Ioo 0 T, IsFlowAK (n := n) A T' Φ) : IsFlowAKM (n := n) A (Ioo 0 T) Φ where
  isOpen := isOpen_Ioo
  continuousOn := by
    rintro ⟨t, x⟩ ⟨ht, -⟩
    obtain ⟨hm, htm⟩ := fcA_mid ht
    have h := (hΦ _ hm).isFlowAKM
    exact (h.continuousOn.continuousAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨htm, mem_univ _⟩)).continuousWithinAt
  smooth α p := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    obtain ⟨hm, htm⟩ := fcA_mid ht
    have h := (hΦ _ hm).isFlowAKM
    have h1 := h.smooth α p (t, y) ⟨htm, hy⟩
    refine h1.mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin]
    refine ⟨Iio ((t + T) / 2) ×ˢ univ, isOpen_Iio.prod isOpen_univ, ⟨htm.2, mem_univ _⟩, ?_⟩
    rintro ⟨s, w⟩ ⟨⟨hs, -⟩, hS⟩
    exact ⟨⟨hS.1.1, hs⟩, hS.2⟩
  imm t ht := (hΦ _ (fcA_mid ht).1).isFlowAKM.imm t (fcA_mid ht).2
  vel t ht α p y hy := (hΦ _ (fcA_mid ht).1).isFlowAKM.vel t (fcA_mid ht).2 α p y hy

/-- The constants of the Darboux net: for `K ≥ 0` there are `c₀, δ, r` satisfying all the smallness conditions
(for `ε = cN * r`). -/
theorem fcA_constants (n : ℕ) {r₀ cN K : ℝ} (hr₀ : 0 < r₀) (hcN : 0 < cN) (hK : 0 ≤ K) :
    ∃ c₀ δ r : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 100 ∧ 0 < δ ∧ δ ≤ 1 / 8 ∧ 0 < r ∧ r ≤ r₀ ∧
      ((n : ℝ) + n) * (cN * r) ≤ 1 / 4 ∧
      (1 + c₀ ^ 2) ^ ((3 : ℝ) / 2) * cFlat n r K (cN * r) ≤ 1 ∧
      (1 + (2 * c₀) ^ 2) ^ ((3 : ℝ) / 2) * cFlat n r K (cN * r) ≤ 1 ∧ δ + 6 * c₀ < 1 ∧
      (n : ℝ) * δ + 6 * (cFlat n r K (cN * r) * (1 + c₀ ^ 2) ^ ((3 : ℝ) / 2)) < c₀ := by
  obtain ⟨c₀, hc₀def⟩ : ∃ c₀ : ℝ, c₀ = 1 / 100 := ⟨_, rfl⟩
  have hc₀ : 0 < c₀ := by rw [hc₀def]; norm_num
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hB1 : (1 : ℝ) ≤ (1 + c₀ ^ 2) ^ ((3 : ℝ) / 2) :=
    Real.one_le_rpow (by nlinarith [sq_nonneg c₀]) (by norm_num)
  have hB2 : (1 + c₀ ^ 2) ^ ((3 : ℝ) / 2) ≤ 11 / 10 := by
    have h1 : (1 : ℝ) ≤ 1 + c₀ ^ 2 := by nlinarith [sq_nonneg c₀]
    calc (1 + c₀ ^ 2) ^ ((3 : ℝ) / 2) ≤ (1 + c₀ ^ 2) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      _ = (1 + c₀ ^ 2) ^ 2 := Real.rpow_two _
      _ ≤ 11 / 10 := by rw [hc₀def]; norm_num
  have hB2b : (1 + (2 * c₀) ^ 2) ^ ((3 : ℝ) / 2) ≤ 11 / 10 := by
    have h1 : (1 : ℝ) ≤ 1 + (2 * c₀) ^ 2 := by nlinarith [sq_nonneg (2 * c₀)]
    calc (1 + (2 * c₀) ^ 2) ^ ((3 : ℝ) / 2) ≤ (1 + (2 * c₀) ^ 2) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      _ = (1 + (2 * c₀) ^ 2) ^ 2 := Real.rpow_two _
      _ ≤ 11 / 10 := by rw [hc₀def]; norm_num
  have hB1b : (1 : ℝ) ≤ (1 + (2 * c₀) ^ 2) ^ ((3 : ℝ) / 2) :=
    Real.one_le_rpow (by nlinarith [sq_nonneg (2 * c₀)]) (by norm_num)
  set Bc : ℝ := (1 + c₀ ^ 2) ^ ((3 : ℝ) / 2) with hBc
  set Q : ℝ := 2 * K + (n : ℝ) ^ 2 * (3 * ((n : ℝ) + n) ^ 4 * cN) with hQ
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hcF : ∀ r : ℝ, cFlat n r K (cN * r) = r * Q := by
    intro r; simp only [cFlat, hQ]; ring
  set u : ℝ := ((n : ℝ) + n) * cN with hu
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  set r : ℝ := min r₀ (min (1 / (4 * (u + 1))) (c₀ / (20 * (Q + 1)))) with hr
  have hrpos : 0 < r := lt_min hr₀ (lt_min (by positivity) (by positivity))
  have hr1 : r ≤ r₀ := min_le_left _ _
  have hr2 : r ≤ 1 / (4 * (u + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hr3 : r ≤ c₀ / (20 * (Q + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hr2' : r * (4 * (u + 1)) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hr2
  have hr3' : r * (20 * (Q + 1)) ≤ c₀ := by rwa [le_div_iff₀ (by positivity)] at hr3
  have hrQ : r * Q ≤ c₀ / 20 := by nlinarith
  have hrQ0 : 0 ≤ r * Q := mul_nonneg hrpos.le hQ0
  set δ : ℝ := min (1 / 8) (c₀ / (8 * ((n : ℝ) + 1))) with hδ
  have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 8 := min_le_left _ _
  have hδ2 : δ ≤ c₀ / (8 * ((n : ℝ) + 1)) := min_le_right _ _
  have hnδ : (n : ℝ) * δ ≤ c₀ / 8 := by
    calc (n : ℝ) * δ ≤ (n : ℝ) * (c₀ / (8 * ((n : ℝ) + 1))) := mul_le_mul_of_nonneg_left hδ2 hn0
      _ ≤ c₀ / 8 := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  refine ⟨c₀, δ, r, hc₀, by rw [hc₀def], hδpos, hδ1, hrpos, hr1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu] at hr2'
    nlinarith
  · rw [hcF]
    nlinarith
  · rw [hcF]
    nlinarith
  · rw [hc₀def]; linarith
  · rw [hcF]
    nlinarith

/-- **A flow with bounded second fundamental form extends to the closed interval** (almost Kähler
`isFlow_closed_of_bound`). -/
theorem isFlowAK_closed_of_bound [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
    (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A)
    {T : ℝ} (hT : 0 < T) {Φ : ℝ → M → N} (hΦ : ∀ T' ∈ Ioo 0 T, IsFlowAK (n := n) A T' Φ) {K : ℝ}
    (hK : ∀ t ∈ Ico 0 T, ∀ α : M, ∀ q : N, ∀ y ∈ chartDomF (n := n) (ι := ι) (Φ t) α q,
      aNormSqH (A.d q) (chartMap (n := n) (Φ t) α q) y ≤ K ^ 2) :
    ∃ Φbar : ℝ → M → N, IsFlowAK (n := n) A T Φbar ∧ ∀ t ∈ Ico 0 T, Φbar t = Φ t := by
  classical
  obtain ⟨atlas⟩ := exists_intAtlas (E := 𝔼) (M := M)
  obtain ⟨r₀, hr₀, cN, hcN, hnet⟩ := exists_darbouxNet hA hdim
  obtain ⟨c₀, δ, r, hc₀, hc₀1, hδ, hδ8, hr, hr₀le, hsm, hcF, hcF2, hb, hsmall⟩ :=
    fcA_constants n hr₀ hcN (abs_nonneg K)
  obtain ⟨D, hD⟩ := hnet r ⟨hr, hr₀le⟩ δ hδ
  have hε : 0 ≤ cN * r := mul_nonneg hcN.le hr.le
  have hK0 : 0 ≤ |K| := abs_nonneg K
  have hbd : ∀ t ∈ Ioo 0 T, ∀ α : M, ∀ q : N, ∀ y ∈ chartDomF (n := n) (ι := ι) (Φ t) α q,
      aNormSqH (A.d q) (chartMap (n := n) (Φ t) α q) y ≤ |K| ^ 2 := by
    intro t ht α q y hy
    rw [sq_abs]
    exact hK t ⟨ht.1.le, ht.2⟩ α q y hy
  have hM : IsFlowAKM (n := n) A (Ioo 0 T) Φ := fcA_isFlowAKM_of_forall hΦ
  have hTT : T / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
  have hEB := energyAK_bounded atlas hdim hA hr D hD hε hsm hK0 hc₀ hδ.le (by linarith) hδ8 hc₀1 hcF hb
    hsmall hM hbd hTT
  choose B hB using hEB
  have hsubI : Ioo (T / 2) T ⊆ Ioo 0 T := Ioo_subset_Ioo_left (by linarith)
  have hMa : IsFlowAKM (n := n) A (Ioo (T / 2) T) Φ := fcA_isFlowAKM_mono hM isOpen_Ioo hsubI
  have hbdA : ∀ t ∈ Ioo (T / 2) T, ∀ α : M, ∀ q : N,
      ∀ y ∈ chartDomF (n := n) (ι := ι) (Φ t) α q,
      aNormSqH (A.d q) (chartMap (n := n) (Φ t) α q) y ≤ |K| ^ 2 :=
    fun t ht => hbd t (hsubI ht)
  have hEA : ∀ t ∈ Ioo (T / 2) T, ∀ l, energyAK atlas A l (Φ t) (fun _ => 1) ≤ B l :=
    fun t ht l => hB l t ⟨ht.1.le, ht.2⟩
  obtain ⟨τ₀, hτ₀, hpers⟩ := exists_persistAK atlas hdim hA hr D hD hε hsm hK0 hc₀ hδ.le (by linarith)
    hδ8 hc₀1 hcF hb hsmall B
  set t₀ : ℝ := max (T - τ₀ / 2) (3 * T / 4) with ht₀def
  have ht₀ : t₀ ∈ Ioo (T / 2) T := by
    refine ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), max_lt (by linarith) (by linarith)⟩
  have hTt₀ : T - t₀ < τ₀ := by
    have := le_max_left (T - τ₀ / 2) (3 * T / 4)
    linarith
  -- the cover of `Φ t₀` by graph charts
  obtain ⟨C, hCpos, hC⟩ := exists_coverAK3 atlas hdim hA hr D hD hε hsm hK0 hc₀ hδ.le (by linarith)
    (by linarith) hsmall
  obtain ⟨J, k, pm, y₀, σ, φ, -, hch, -, hcov⟩ := hC (hMa.imm t₀ ht₀)
    (fun α q y hy => hbdA t₀ ht₀ α q y hy) (volAK atlas A (Φ t₀) (fun _ => 1)) le_rfl
  have hp : ∀ j, ∀ t ∈ Ioo t₀ T,
      (∀ y ∈ ball (0 : 𝔼) 6, (t, y) ∈ GoodSet (Ioo (T / 2) T) (ball (0 : 𝔼) 6) Φ (σ j) (D.p (k j))
          (D.Υ (k j)) ∧ ‖Gmap (Φ t) (D.p (k j)) (D.Υ (k j)) (σ j y)‖ ≤ 15 / 2) ∧
      ∀ y ∈ ball (0 : 𝔼) (11 / 2),
        ‖fderiv ℝ (fun y' => horC U0 (y₀ j) (Gmap (Φ t) (D.p (k j)) (D.Υ (k j)) (σ j y'))) y -
          ContinuousLinearMap.id ℝ _‖ ≤ 1 / 8 ∧
        ‖horC U0 (y₀ j) (Gmap (Φ t) (D.p (k j)) (D.Υ (k j)) (σ j y)) - y‖ ≤ 1 / 8 ∧
        ‖verC J0 U0 (y₀ j) (Gmap (Φ t) (D.p (k j)) (D.Υ (k j)) (σ j y))‖ ≤ 1 / 2 ∧
        slopeLE J0 U0 (2 * c₀) (fderiv ℝ (fun y' => Gmap (Φ t) (D.p (k j)) (D.Υ (k j)) (σ j y')) y) ∧
        ‖slopeZ J0 U0 (fderiv ℝ (fun y' => Gmap (Φ t) (D.p (k j)) (D.Υ (k j)) (σ j y')) y)‖ ≤
          2 * c₀ := by
    intro j t ht
    have h := hpers hMa hbdA hEA ht₀ (hch j) t ⟨ht.1.le, by linarith [ht.2]⟩ ht.2
    exact h
  have hlimj := fun j => exists_limit_chartAK atlas hdim hA hr D hD hε hsm hK0 hδ8 hc₀1 hcF2 B hMa hbdA hEA
    ht₀ (hch j) (fun t ht y hy => (hp j t ht).1 y hy |>.1)
    (fun t ht y hy => let h := (hp j t ht).2 y hy; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩)
  choose t₁j ht₁j Ybar hYs hYe hYK hYq using hlimj
  have hlc : ∀ j, LimChartAK (n := n) A (Ioo (T / 2) T) Φ (t₁j j) T (7 / 4) r (σ j) (D.p (k j))
      (D.Υ (k j)) (Ybar j) := by
    intro j
    have hb6 : ball (0 : 𝔼) (7 / 4) ⊆ ball (0 : 𝔼) 6 := ball_subset_ball (by norm_num)
    have hb5 : ball (0 : 𝔼) (7 / 4) ⊆ ball (0 : 𝔼) (11 / 2) := ball_subset_ball (by norm_num)
    refine ⟨by norm_num, hr, (hch j).param, netChartOKS_of_isDarbouxNet D hD (k j), (ht₁j j).2, ?_, ?_, ?_,
      ⟨y₀ j, hYq j⟩, hYs j, hYe j⟩
    · intro t ht
      exact ⟨by linarith [ht₀.1, (ht₁j j).1, ht.1], ht.2⟩
    · intro t ht y hy
      exact (hp j t ⟨(ht₁j j).1.trans ht.1, ht.2⟩).1 y (hb6 hy) |>.1
    · intro t ht y hy
      exact (mem_closedBall_zero_iff.1 (hYK j t ht y hy)).trans (by norm_num)
  obtain ⟨t₁, ht₁, Φbar, hP1, hI⟩ := lgA_glue (r := fun _ => r) (ρ := fun _ => (7 / 4 : ℝ)) hdim hA hMa ht₀ hcov hlc
  have hΘ := hI.toFlowAK
  have ht₁0 : 0 < t₁ := by linarith [ht₁.1]
  set s : ℝ := (T - t₁) / 2 with hs
  have hs0 : 0 < s := by rw [hs]; linarith [ht₁.2]
  have hsT : s ≤ T - t₁ := by rw [hs]; linarith [ht₁.2]
  have hts : t₁ + s < T := by rw [hs]; linarith [ht₁.2]
  have hΦs : IsFlowAK (n := n) A (t₁ + s) Φ := hΦ _ ⟨by linarith, hts⟩
  have hglue := fcA_glue (A := A) ht₁0.le hs0 hsT (Ψ := Φbar) hΦs hΘ
    (fun t ht => by
      show Φbar (t + t₁) = Φ (t₁ + t)
      rw [add_comm t₁ t]
      exact hP1 _ (ne_of_lt (by linarith [ht.2])))
    (fun t ht => hP1 t (ne_of_lt (by linarith)))
    (fun t ht => by
      show Φbar t = Φbar (t - t₁ + t₁)
      rw [sub_add_cancel])
  have e : t₁ + (T - t₁) = T := by ring
  rw [e] at hglue
  exact ⟨Φbar, hglue, fun t ht => hP1 t (ne_of_lt ht.2)⟩

end CWFlow.AK

/-- info: 'CWFlow.AK.isFlowAK_closed_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.isFlowAK_closed_of_bound

/-- info: 'CWFlow.AK.fcA_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.fcA_glue
