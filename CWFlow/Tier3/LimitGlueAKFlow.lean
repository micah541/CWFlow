import CWFlow.Tier3.TargetChangeAK
import CWFlow.Tier3.RestartAKFlow

/-!
# A flow on `[t₁, T]` and the pointwise-in-time glue (tier 3, P14l-c2)

* `IsFlowAKI A t₁ T Φ`: a flow on the closed interval `[t₁, T]` (the `IsFlowAK` predicate is `[0, T]`-based);
  `IsFlowAKI.toFlowAK` translates it to `IsFlowAK A (T - t₁) (fun t => Φ (t + t₁))`.
* `lgA_isLagH_of_local`: `IsLagH` is a local property.
* `lgA_flow_of_atT` (the almost Kähler `lm_glue`): a family `Φbar` that equals the flow `Φ` for `t ≠ T`, is
  continuous at `(T, x)` for every `x` and satisfies the local statement `LocalAtT` at `(T, y)` in every pair of
  charts `(α, p')`, is an `IsFlowAKI A t₁ T`.
* `fcA_glue`: `rst_glueAK` with the glued family given explicitly.
-/

open Metric Set Filter Function
open scoped ContDiff Manifold Topology

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
variable {A : AKMfd ι N}

/-- **A flow on `[t₁, T]`.** -/
structure IsFlowAKI (A : AKMfd ι N) (t₁ T : ℝ) (Φ : ℝ → M → N) : Prop where
  continuousOn : ContinuousOn (fun q : ℝ × M => Φ q.1 q.2) (Icc t₁ T ×ˢ univ)
  smooth : ∀ α p, ContDiffOn ℝ ∞ (flowRepAK (n := n) (ι := ι) Φ α p)
    (flowDomI (n := n) (ι := ι) (Icc t₁ T) Φ α p)
  lag : ∀ t ∈ Icc t₁ T, IsLagImmAK (n := n) A (Φ t)
  vel : ∀ t ∈ Icc t₁ T, ∀ α p, ∀ y ∈ chartDomF (n := n) (ι := ι) (Φ t) α p,
    HasDerivWithinAt (fun s => flowRepAK (n := n) (ι := ι) Φ α p (s, y))
      (velH (A.d p) (chartMap (n := n) (Φ t) α p) y) (Icc t₁ T) t

/-- A flow on `[t₁, T]`, translated to `[0, T - t₁]`, is an `IsFlowAK`. -/
theorem IsFlowAKI.toFlowAK {t₁ T : ℝ} {Φ : ℝ → M → N} (h : IsFlowAKI (n := n) A t₁ T Φ) :
    IsFlowAK (n := n) A (T - t₁) (fun t => Φ (t + t₁)) where
  continuousOn := by
    have hc : ContinuousOn (fun q : ℝ × M => ((q.1 + t₁, q.2) : ℝ × M)) (Icc 0 (T - t₁) ×ˢ univ) :=
      ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn
    exact ContinuousOn.comp (g := fun q : ℝ × M => Φ q.1 q.2)
      (f := fun q : ℝ × M => ((q.1 + t₁, q.2) : ℝ × M)) h.continuousOn hc
      (fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, mem_univ _⟩)
  smooth := fun α p => by
    have hf : ContDiffOn ℝ ∞
        (fun q : ℝ × EuclideanSpace ℝ (Fin n) => ((q.1 + t₁, q.2) : ℝ × EuclideanSpace ℝ (Fin n)))
        (flowDomAK (n := n) (ι := ι) (T - t₁) (fun t => Φ (t + t₁)) α p) :=
      (((contDiff_fst.add contDiff_const).prodMk contDiff_snd)).contDiffOn
    exact ContDiffOn.comp (g := flowRepAK (n := n) (ι := ι) Φ α p)
      (f := fun q : ℝ × EuclideanSpace ℝ (Fin n) => ((q.1 + t₁, q.2) : ℝ × EuclideanSpace ℝ (Fin n)))
      (h.smooth α p) hf (fun q hq =>
        ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩)
  lag := fun t ht => h.lag (t + t₁) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  vel := fun t ht α p y hy => by
    have h1 : HasDerivWithinAt (fun s : ℝ => s + t₁) 1 (Icc 0 (T - t₁)) t :=
      (hasDerivWithinAt_id t _).add_const t₁
    have hm : MapsTo (fun s : ℝ => s + t₁) (Icc 0 (T - t₁)) (Icc t₁ T) :=
      fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h2 := HasDerivWithinAt.scomp t
      (h.vel (t + t₁) ⟨by linarith [ht.1], by linarith [ht.2]⟩ α p y hy) h1 hm
    rw [one_smul] at h2
    exact h2

/-- `IsLagH` is a local property. -/
theorem lgA_isLagH_of_local {d : AKData ι} {X : 𝔼 → 𝕍} {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (h : ∀ y ∈ Ω, ∃ N' : Set 𝔼, IsLagH d X N' ∧ y ∈ N') : IsLagH d X Ω := by
  refine ⟨hΩ, fun y hy => ?_, fun y hy => ?_, fun y hy a b => ?_⟩
  · obtain ⟨N', hN', hyN⟩ := h y hy
    exact (hN'.smooth.contDiffAt (hN'.isOpen.mem_nhds hyN)).contDiffWithinAt
  · obtain ⟨N', hN', hyN⟩ := h y hy
    exact hN'.inj y hyN
  · obtain ⟨N', hN', hyN⟩ := h y hy
    exact hN'.lag y hyN a b

theorem lgA_flowRep_eq {Φ Φbar : ℝ → M → N} {s : ℝ} (hs : Φbar s = Φ s) (α : M) (p : N) (y : 𝔼) :
    flowRepAK (n := n) (ι := ι) Φbar α p (s, y) = flowRepAK (n := n) (ι := ι) Φ α p (s, y) := by
  simp only [flowRepAK, hs]

theorem lgA_chartDomF_eq {Φ Φbar : ℝ → M → N} {s : ℝ} (hs : Φbar s = Φ s) (α : M) (p : N) :
    chartDomF (n := n) (ι := ι) (Φbar s) α p = chartDomF (n := n) (ι := ι) (Φ s) α p := by
  rw [hs]

/-- **The glue at the final time** (the almost Kähler `lm_glue`). -/
theorem lgA_flow_of_atT [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] {a T t₁ : ℝ}
    {Φ Φbar : ℝ → M → N} (hΦ : IsFlowAKM (n := n) A (Ioo a T) Φ) (ht₁ : t₁ ∈ Ioo a T)
    (hP1 : ∀ t, t ≠ T → Φbar t = Φ t)
    (hcT : ∀ x : M, ContinuousWithinAt (fun q : ℝ × M => Φbar q.1 q.2) (Icc t₁ T ×ˢ univ) (T, x))
    (hAtT : ∀ α : M, ∀ p : N, ∀ y ∈ chartDomF (n := n) (ι := ι) (Φbar T) α p,
      ∃ N' : Set 𝔼, LocalAtT (n := n) A t₁ T Φbar α p y N') :
    IsFlowAKI (n := n) A t₁ T Φbar := by
  classical
  have hlt : ∀ t, t ∈ Icc t₁ T → t ≠ T → t ∈ Ioo a T := fun t ht h =>
    ⟨by linarith [ht.1, ht₁.1], lt_of_le_of_ne ht.2 h⟩
  have hcont : ContinuousOn (fun q : ℝ × M => Φbar q.1 q.2) (Icc t₁ T ×ˢ univ) := by
    rintro ⟨t, x⟩ ⟨ht, -⟩
    rcases eq_or_ne t T with h | h
    · rw [h]; exact hcT x
    · have ht' := hlt t ht h
      have h1 : ContinuousAt (fun q : ℝ × M => Φ q.1 q.2) (t, x) :=
        hΦ.continuousOn.continuousAt ((hΦ.isOpen.prod isOpen_univ).mem_nhds ⟨ht', mem_univ _⟩)
      have hev : (fun q : ℝ × M => Φbar q.1 q.2) =ᶠ[𝓝 (t, x)] fun q : ℝ × M => Φ q.1 q.2 := by
        have : ∀ᶠ q : ℝ × M in 𝓝 (t, x), q.1 ≠ T :=
          (continuous_fst.tendsto (t, x)).eventually (isOpen_ne.mem_nhds h)
        filter_upwards [this] with q hq
        simp only [hP1 q.1 hq]
      exact (h1.congr_of_eventuallyEq hev).continuousWithinAt
  have hTt : T ∈ Icc t₁ T := right_mem_Icc.mpr ht₁.2.le
  have hcontT : Continuous (Φbar T) := by
    exact hcont.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => (⟨hTt, mem_univ _⟩ : ((T, x) : ℝ × M) ∈ Icc t₁ T ×ˢ (univ : Set M)))
  refine ⟨hcont, ?_, ?_, ?_⟩
  · -- smoothness
    intro α p
    rintro ⟨t, y⟩ hq
    rcases eq_or_ne t T with h | h
    · subst h
      obtain ⟨N', hL⟩ := hAtT α p y hq.2
      refine hL.smooth.mono_of_mem_nhdsWithin ?_
      rw [mem_nhdsWithin]
      refine ⟨univ ×ˢ N', isOpen_univ.prod hL.isOpen, ⟨mem_univ _, hL.mem⟩, ?_⟩
      rintro ⟨s, w⟩ ⟨⟨-, hw⟩, hS⟩
      exact ⟨hS.1, hw⟩
    · have ht' := hlt t hq.1 h
      have hy : y ∈ chartDomF (n := n) (ι := ι) (Φ t) α p := by
        have := hq.2
        rwa [lgA_chartDomF_eq (hP1 t h)] at this
      have h1 := hΦ.smooth α p (t, y) ⟨ht', hy⟩
      have hn : flowDomI (n := n) (ι := ι) (Ioo a T) Φ α p ∈
          𝓝[flowDomI (n := n) (ι := ι) (Icc t₁ T) Φbar α p] (t, y) := by
        rw [mem_nhdsWithin]
        refine ⟨Iio T ×ˢ univ, isOpen_Iio.prod isOpen_univ, ⟨lt_of_le_of_ne hq.1.2 h, mem_univ _⟩, ?_⟩
        rintro ⟨s, w⟩ ⟨⟨hs, -⟩, hS⟩
        have hs' : s ∈ Ioo a T := ⟨by linarith [hS.1.1, ht₁.1], hs⟩
        refine ⟨hs', ?_⟩
        have := hS.2
        rwa [lgA_chartDomF_eq (hP1 s (ne_of_lt hs))] at this
      have hev : flowRepAK (n := n) (ι := ι) Φbar α p =ᶠ[𝓝[flowDomI (n := n) (ι := ι) (Icc t₁ T) Φbar α p] (t, y)]
          flowRepAK (n := n) (ι := ι) Φ α p := by
        have hn' : {q : ℝ × 𝔼 | q.1 ≠ T} ∈ 𝓝[flowDomI (n := n) (ι := ι) (Icc t₁ T) Φbar α p] (t, y) :=
          mem_nhdsWithin_of_mem_nhds
            ((continuous_fst.tendsto (t, y)).eventually (isOpen_ne.mem_nhds h))
        filter_upwards [hn'] with q hq'
        exact lgA_flowRep_eq (hP1 q.1 hq') α p q.2
      exact (h1.mono_of_mem_nhdsWithin hn).congr_of_eventuallyEq hev (lgA_flowRep_eq (hP1 t h) α p y)
  · -- Lagrangian immersions
    intro t ht
    rcases eq_or_ne t T with h | h
    · rw [h]
      refine ⟨hcontT, fun α p => ?_⟩
      refine lgA_isLagH_of_local (isOpen_chartDomF hcontT α p) fun y hy => ?_
      obtain ⟨N', hL⟩ := hAtT α p y hy
      exact ⟨N' ∩ chartDomF (n := n) (ι := ι) (Φbar T) α p,
        lmA_isLagH_congr hL.lag (hL.isOpen.inter (isOpen_chartDomF hcontT α p)) inter_subset_left
          (fun _ _ => rfl), hL.mem, hy⟩
    · rw [hP1 t h]
      exact hΦ.imm t (hlt t ht h)
  · -- velocity
    intro t ht α p y hy
    rcases eq_or_ne t T with h | h
    · subst h
      obtain ⟨N', hL⟩ := hAtT α p y hy
      exact hL.vel
    · have ht' := hlt t ht h
      have hy' : y ∈ chartDomF (n := n) (ι := ι) (Φ t) α p := by
        rwa [lgA_chartDomF_eq (hP1 t h)] at hy
      have hd := hΦ.vel t ht' α p y hy'
      have hd' : HasDerivAt (fun s => flowRepAK (n := n) (ι := ι) Φbar α p (s, y))
          (velH (A.d p) (chartMap (n := n) (Φ t) α p) y) t := by
        refine hd.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ne.mem_nhds h] with s hs
        exact lgA_flowRep_eq (hP1 s hs) α p y
      rw [hP1 t h]
      exact hd'.hasDerivWithinAt

/-- info: 'CWFlow.AK.lgA_flow_of_atT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lgA_flow_of_atT

/-- info: 'CWFlow.AK.IsFlowAKI.toFlowAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IsFlowAKI.toFlowAK

end CWFlow.AK
