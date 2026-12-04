import CWFlow.AK.ShortUniqueAK
import CWFlow.AK.WeinsteinAK
import CWFlow.AK.InducedMetricAK
import CWFlow.AK.ExistenceAK

/-!
# Uniqueness of the flow in an almost Kähler manifold (tier 2, UA6)

The almost Kähler version of `Flow/FlowUnique.lean` and `Flow/UniqueMain.lean`.

* `IsFlowAK.shift`: a flow restarted at the time `a`.
* `flow_uniqueAK_of_metric`: two flows on `[0, T]` with the same initial immersion coincide (open-closed argument
  with `flow_unique_shortAK`), with a spray on `N` and an auxiliary metric on `M` given.
* `flow_uniqueAK`: no metric on `M` (the induced metric of the initial immersion is used).
* `flow_uniqueAK_of_compact`: no spray either, for compact `N`.
-/

open Set Filter
open DifferentialGeometry ShortTime
open scoped ContDiff Matrix Topology Manifold

namespace CWFlow.AK

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]

/-- A flow restarted at the time `a`. -/
theorem IsFlowAK.shift {A : AKMfd ι N} {T a : ℝ} {Φ : ℝ → M → N} (h : IsFlowAK (n := n) A T Φ)
    (ha : 0 ≤ a) : IsFlowAK (n := n) A (T - a) (fun t => Φ (t + a)) where
  continuousOn := by
    have hc : ContinuousOn (fun q : ℝ × M => ((q.1 + a, q.2) : ℝ × M)) (Icc 0 (T - a) ×ˢ univ) :=
      ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn
    exact ContinuousOn.comp (g := fun q : ℝ × M => Φ q.1 q.2)
      (f := fun q : ℝ × M => ((q.1 + a, q.2) : ℝ × M)) h.continuousOn hc
      (fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, mem_univ _⟩)
  smooth := fun α p => by
    have hf : ContDiffOn ℝ ∞
        (fun q : ℝ × EuclideanSpace ℝ (Fin n) => ((q.1 + a, q.2) : ℝ × EuclideanSpace ℝ (Fin n)))
        (flowDomAK (n := n) (ι := ι) (T - a) (fun t => Φ (t + a)) α p) :=
      (((contDiff_fst.add contDiff_const).prodMk contDiff_snd)).contDiffOn
    exact ContDiffOn.comp (g := flowRepAK (n := n) (ι := ι) Φ α p)
      (f := fun q : ℝ × EuclideanSpace ℝ (Fin n) => ((q.1 + a, q.2) : ℝ × EuclideanSpace ℝ (Fin n)))
      (h.smooth α p) hf (fun q hq =>
        ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩)
  lag := fun t ht => h.lag (t + a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  vel := fun t ht α p y hy => by
    have h1 : HasDerivWithinAt (fun s : ℝ => s + a) 1 (Icc 0 (T - a)) t :=
      (hasDerivWithinAt_id t _).add_const a
    have hm : MapsTo (fun s : ℝ => s + a) (Icc 0 (T - a)) (Icc 0 T) :=
      fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h2 := HasDerivWithinAt.scomp t
      (h.vel (t + a) ⟨by linarith [ht.1], by linarith [ht.2]⟩ α p y hy) h1
      hm
    rw [one_smul] at h2
    exact h2

section unique

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
  [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N] [T2Space N]

/-- **Uniqueness of the flow in an almost Kähler manifold**, with a spray on `N` and an auxiliary metric on `M`
given. -/
theorem flow_uniqueAK_of_metric (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M)
    {A : AKMfd ι N} {S : Spray (EuclideanSpace ℝ ι) N}
    (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) (hS : S.IsSpray) {T : ℝ} {Φ₁ Φ₂ : ℝ → M → N}
    (hΦ₁ : IsFlowAK (n := n) A T Φ₁) (hΦ₂ : IsFlowAK (n := n) A T Φ₂) (h0 : Φ₁ 0 = Φ₂ 0) :
    ∀ t ∈ Icc (0 : ℝ) T, Φ₁ t = Φ₂ t := by
  have hcont : ∀ {Φ : ℝ → M → N}, IsFlowAK (n := n) A T Φ → ∀ x : M,
      ContinuousOn (fun t => Φ t x) (Icc 0 T) := fun {Φ} hΦ x =>
    ContinuousOn.comp (g := fun q : ℝ × M => Φ q.1 q.2) (f := fun t : ℝ => ((t, x) : ℝ × M))
      hΦ.continuousOn (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨ht, mem_univ _⟩)
  have hsub : Icc (0 : ℝ) T ⊆ {t | Φ₁ t = Φ₂ t} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ h0 ?_
    · have hcl : ∀ x : M, IsClosed (Icc (0 : ℝ) T ∩ (fun t => (Φ₁ t x, Φ₂ t x)) ⁻¹' diagonal N) :=
        fun x => ((hcont hΦ₁ x).prodMk (hcont hΦ₂ x)).preimage_isClosed_of_isClosed isClosed_Icc
          isClosed_diagonal
      have he : {t | Φ₁ t = Φ₂ t} ∩ Icc (0 : ℝ) T =
          Icc (0 : ℝ) T ∩ ⋂ x : M, (Icc (0 : ℝ) T ∩ (fun t => (Φ₁ t x, Φ₂ t x)) ⁻¹' diagonal N) := by
        ext t
        constructor
        · rintro ⟨ht, hI⟩
          exact ⟨hI, mem_iInter.2 fun x => ⟨hI, congrFun ht x⟩⟩
        · rintro ⟨hI, hx⟩
          exact ⟨funext fun x => (mem_iInter.1 hx x).2, hI⟩
      rw [he]
      exact isClosed_Icc.inter (isClosed_iInter hcl)
    · rintro a ⟨ha, haI⟩
      have ha' : Φ₁ a = Φ₂ a := ha
      have haT : a ∈ Icc (0 : ℝ) T := ⟨haI.1, haI.2.le⟩
      have hF := hΦ₁.lag a haT
      obtain ⟨D, Ψ, hD, hΨ⟩ := exists_weinstein_AK hdim hA hF hS
      have i1 : (fun s => Φ₁ (s + a)) 0 = Φ₁ a := by
        show Φ₁ (0 + a) = Φ₁ a
        rw [zero_add]
      have i2 : (fun s => Φ₂ (s + a)) 0 = Φ₁ a := by
        show Φ₂ (0 + a) = Φ₁ a
        rw [zero_add, ha']
      obtain ⟨δ, hδ, -, hag⟩ := flow_unique_shortAK g hdim hA hD hΨ (sub_pos.2 haI.2)
        (hΦ₁.shift haI.1) (hΦ₂.shift haI.1) i1 i2
      rw [mem_nhdsGT_iff_exists_Ioc_subset]
      refine ⟨a + δ, lt_add_of_pos_right a hδ, fun s hs => ?_⟩
      have h : Φ₁ ((s - a) + a) = Φ₂ ((s - a) + a) :=
        hag (s - a) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have e : (s - a) + a = s := by ring
      rw [e] at h
      exact h
  exact fun t ht => hsub ht

/-- **Uniqueness of the flow in an almost Kähler manifold** (Chen–Warren Thm 3.4), with a spray on `N` given. No
metric on `M` is assumed (the induced metric of the initial immersion is used). -/
theorem flow_uniqueAK {A : AKMfd ι N} {S : Spray (EuclideanSpace ℝ ι) N}
    (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) (hS : S.IsSpray) {T : ℝ} {Φ₁ Φ₂ : ℝ → M → N}
    (hΦ₁ : IsFlowAK (n := n) A T Φ₁) (hΦ₂ : IsFlowAK (n := n) A T Φ₂) (h0 : Φ₁ 0 = Φ₂ 0) :
    ∀ t ∈ Icc (0 : ℝ) T, Φ₁ t = Φ₂ t := by
  intro t ht
  obtain ⟨g, -⟩ := exists_inducedMetricAK hA (hΦ₁.lag 0 ⟨le_rfl, ht.1.trans ht.2⟩)
  exact flow_uniqueAK_of_metric g hdim hA hS hΦ₁ hΦ₂ h0 t ht

/-- **Uniqueness of the flow in a compact almost Kähler manifold** (Chen–Warren Thm 3.4): no spray and no metric
needed. -/
theorem flow_uniqueAK_of_compact [CompactSpace N] {A : AKMfd ι N}
    (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) {T : ℝ} {Φ₁ Φ₂ : ℝ → M → N}
    (hΦ₁ : IsFlowAK (n := n) A T Φ₁) (hΦ₂ : IsFlowAK (n := n) A T Φ₂) (h0 : Φ₁ 0 = Φ₂ 0) :
    ∀ t ∈ Icc (0 : ℝ) T, Φ₁ t = Φ₂ t := by
  obtain ⟨S, hS⟩ := exists_spray (EuclideanSpace ℝ ι) N
  exact flow_uniqueAK hdim hA hS hΦ₁ hΦ₂ h0

end unique

/-- info: 'CWFlow.AK.flow_uniqueAK_of_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flow_uniqueAK_of_compact

/-- info: 'CWFlow.AK.flow_uniqueAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flow_uniqueAK

end CWFlow.AK
