import CWFlow.Tier3.LimitMAuxAK
import CWFlow.Tier3.IntAKFlow
import CWFlow.Tier3.IntAKDens
import CWFlow.AK.WeinsteinAKData

/-!
# Change of the target chart for the limit at the final time (tier 3, P14l-c2)

`lmA_local_T` (`LimitMAuxAK.lean`) gives the limit statement at `T` in the pair of charts `(α, p)` where `p` is the
chart of the net chart in which the limit was constructed.  The extended flow has to be a flow in *every* pair
of charts `(α, p')` (`IsFlowAK`).  Here, `LocalAtT` records the local statement at `(T, y)` in the pair `(α, p)`,
and `tcA_change` transports it to `(α, p')` along the transition `p → p'` of `N`
(`IsAKMfd.compat`, `gf_isLagH_target`, `velH_target`).

* `tcA_hinv`: the Jacobian of a transition map of `N` is invertible;
* `tcA_isAK_mono`: restriction of almost Kähler data to an open subset;
* `LocalAtT`, `tcA_change`, `tcA_cont`.
-/

open Metric Set Filter Function
open CWFlow.Extension
open scoped ContDiff Manifold Topology

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι

theorem tcA_jacW_id (y : 𝕍) : jacW (id : 𝕍 → 𝕍) y = 1 := by
  ext j i
  simp [jacW, Matrix.one_apply, ebW, PiLp.single_apply, eq_comm]

theorem tcA_isAK_mono {d : AKData ι} {O O' : Set 𝕍} (h : IsAK d O) (hO' : IsOpen O') (hsub : O' ⊆ O) :
    IsAK d O' where
  isOpen := hO'
  smooth_h i j := (h.smooth_h i j).mono hsub
  smooth_J i j := (h.smooth_J i j).mono hsub
  smooth_om i j := (h.smooth_om i j).mono hsub
  h_symm y hy := h.h_symm y (hsub hy)
  h_pos y hy := h.h_pos y (hsub hy)
  J_sq y hy := h.J_sq y (hsub hy)
  h_J y hy := h.h_J y (hsub hy)
  om_eq y hy := h.om_eq y (hsub hy)
  closed y hy i j k := h.closed y (hsub hy) i j k

section Target

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]

/-- The Jacobian matrix of a transition map of `N` is invertible on the overlap. -/
theorem tcA_hinv {p q : N} {y : 𝕍} (hy : y ∈ overlap 𝕍 p q) :
    ∃ B : Matrix ι ι ℝ, B * jacW (transition 𝕍 p q) y = 1 ∧ jacW (transition 𝕍 p q) y * B = 1 := by
  have hτ := ((contDiffOn_transition (E := 𝕍) p q).contDiffAt
    ((isOpen_overlap (E := 𝕍) p q).mem_nhds hy)).differentiableAt (by simp)
  have hy' := transition_mem_overlap hy
  have hτ' := ((contDiffOn_transition (E := 𝕍) q p).contDiffAt
    ((isOpen_overlap (E := 𝕍) q p).mem_nhds hy')).differentiableAt (by simp)
  have hid : transition 𝕍 q p ∘ transition 𝕍 p q =ᶠ[𝓝 y] id := by
    filter_upwards [(isOpen_overlap (E := 𝕍) p q).mem_nhds hy] with y' hy'' using
      transition_transition hy''
  have h := jacW_comp hτ' hτ
  rw [jacW_congr hid, tcA_jacW_id] at h
  refine ⟨jacW (transition 𝕍 q p) (transition 𝕍 p q y), h.symm, ?_⟩
  exact mul_eq_one_comm.1 h.symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {A : AKMfd ι N}

/-- The local limit statement at `(T, y)` in the pair of charts `(α, p)`: the output of `lmA_local_T`. -/
structure LocalAtT (A : AKMfd ι N) (t₁ T : ℝ) (F : ℝ → M → N) (α : M) (p : N) (y : 𝔼)
    (N' : Set 𝔼) : Prop where
  isOpen : IsOpen N'
  mem : y ∈ N'
  sub : N' ⊆ (chart 𝔼 α).target
  smooth : ContDiffWithinAt ℝ ∞ (flowRepAK (n := n) (ι := ι) F α p) (Icc t₁ T ×ˢ N') (T, y)
  lag : IsLagH (A.d p) (chartMap (n := n) (F T) α p) N'
  vel : HasDerivWithinAt (fun s => flowRepAK (n := n) (ι := ι) F α p (s, y))
    (velH (A.d p) (chartMap (n := n) (F T) α p) y) (Icc t₁ T) T

/-- **Change of the target chart.**  The local limit statement in the pair `(α, p)` implies the one in the pair
`(α, p')`, provided `F s ∘ (chart α)⁻¹` stays in the source of `p` on `N'` and `F T x` lies in the source of `p'`. -/
theorem tcA_change (hA : IsAKMfd A) {F : ℝ → M → N} {t₁ T : ℝ} (ht : t₁ ≤ T) {α : M} {p p' : N} {y : 𝔼}
    {N' : Set 𝔼} (hL : LocalAtT A t₁ T F α p y N')
    (hsrc : ∀ s ∈ Icc t₁ T, ∀ w ∈ N', F s ((chart 𝔼 α).symm w) ∈ (chart 𝕍 p).source)
    (hy' : F T ((chart 𝔼 α).symm y) ∈ (chart 𝕍 p').source) :
    ∃ N'' : Set 𝔼, N'' ⊆ N' ∧ LocalAtT A t₁ T F α p' y N'' := by
  classical
  have hTt : T ∈ Icc t₁ T := right_mem_Icc.mpr ht
  set G : 𝔼 → N := fun w => F T ((chart 𝔼 α).symm w) with hG
  have hGeq : ∀ w ∈ N', G w = (chart 𝕍 p).symm (chartMap (n := n) (F T) α p w) := by
    intro w hw
    exact ((chart 𝕍 p).left_inv (hsrc T hTt w hw)).symm
  have hGc : ContinuousOn G N' := by
    have h1 : ContinuousOn (fun w => (chart 𝕍 p).symm (chartMap (n := n) (F T) α p w)) N' :=
      (continuousOn_extChartAt_symm (I := 𝓘(ℝ, 𝕍)) p).comp hL.lag.smooth.continuousOn
        (fun w hw => (chart 𝕍 p).map_source (hsrc T hTt w hw))
    exact h1.congr hGeq
  set N'' : Set 𝔼 := N' ∩ G ⁻¹' (chart 𝕍 p').source with hN''
  have hN''o : IsOpen N'' := hGc.isOpen_inter_preimage hL.isOpen (isOpen_extChartAt_source (I := 𝓘(ℝ, 𝕍)) p')
  have hyN'' : y ∈ N'' := ⟨hL.mem, hy'⟩
  have hov : ∀ w ∈ N'', chartMap (n := n) (F T) α p w ∈ overlap 𝕍 p p' := by
    intro w hw
    refine ⟨(chart 𝕍 p).map_source (hsrc T hTt w hw.1), ?_⟩
    rw [mem_preimage, ← hGeq w hw.1]
    exact hw.2
  have hchart : ∀ s ∈ Icc t₁ T, ∀ w ∈ N',
      flowRepAK (n := n) (ι := ι) F α p' (s, w) =
        transition 𝕍 p p' (flowRepAK (n := n) (ι := ι) F α p (s, w)) := by
    intro s hs w hw
    show chart 𝕍 p' (F s ((chart 𝔼 α).symm w)) =
      chart 𝕍 p' ((chart 𝕍 p).symm (chart 𝕍 p (F s ((chart 𝔼 α).symm w))))
    rw [(chart 𝕍 p).left_inv (hsrc s hs w hw)]
  have hcm : ∀ w ∈ N', chartMap (n := n) (F T) α p' w =
      (transition 𝕍 p p' ∘ chartMap (n := n) (F T) α p) w := fun w hw => hchart T hTt w hw
  have hlagp : IsLagH (A.d p) (chartMap (n := n) (F T) α p) N'' :=
    lmA_isLagH_congr hL.lag hN''o inter_subset_left (fun _ _ => rfl)
  have hpb := hA.compat p p'
  have hinv1 : ∀ z ∈ overlap 𝕍 p p', ∃ B : Matrix ι ι ℝ, B * jacW (transition 𝕍 p p') z = 1 :=
    fun z hz => (tcA_hinv hz).imp fun B hB => hB.1
  have h1 : IsLagH (A.d p') (transition 𝕍 p p' ∘ chartMap (n := n) (F T) α p) N'' :=
    gf_isLagH_target (isOpen_overlap (E := 𝕍) p p') (contDiffOn_transition (E := 𝕍) p p') hpb hinv1
      hlagp hov
  have hlag' : IsLagH (A.d p') (chartMap (n := n) (F T) α p') N'' :=
    lmA_isLagH_congr h1 hN''o subset_rfl (fun w hw => hcm w hw.1)
  refine ⟨N'', inter_subset_left, ?_, hyN'', hL.sub.trans' inter_subset_left, ?_, hlag', ?_⟩
  · exact hN''o
  · -- smoothness
    have hyov := hov y hyN''
    have hτat : ContDiffAt ℝ ∞ (transition 𝕍 p p')
        (flowRepAK (n := n) (ι := ι) F α p (T, y)) :=
      (contDiffOn_transition (E := 𝕍) p p').contDiffAt
        ((isOpen_overlap (E := 𝕍) p p').mem_nhds hyov)
    have hsm1 := hL.smooth.mono (prod_mono (subset_refl (Icc t₁ T)) (inter_subset_left (s := N')
      (t := G ⁻¹' (chart 𝕍 p').source)))
    have h2 := hτat.comp_contDiffWithinAt (g := transition 𝕍 p p') (T, y) hsm1
    refine h2.congr (fun q hq => ?_) ?_
    · exact hchart q.1 hq.1 q.2 hq.2.1
    · exact hchart T hTt y hL.mem
  · -- velocity
    have hyov := hov y hyN''
    have hc : flowRepAK (n := n) (ι := ι) F α p (T, y) = chartMap (n := n) (F T) α p y := rfl
    have hτd : HasFDerivAt (transition 𝕍 p p')
        (fderiv ℝ (transition 𝕍 p p') (chartMap (n := n) (F T) α p y))
        (flowRepAK (n := n) (ι := ι) F α p (T, y)) := by
      rw [hc]
      exact (((contDiffOn_transition (E := 𝕍) p p').contDiffAt
        ((isOpen_overlap (E := 𝕍) p p').mem_nhds hyov)).differentiableAt (by simp)).hasFDerivAt
    have hcomp := hτd.comp_hasDerivWithinAt T hL.vel
    have hvel : velH (A.d p') (chartMap (n := n) (F T) α p') y =
        fderiv ℝ (transition 𝕍 p p') (chartMap (n := n) (F T) α p y)
          (velH (A.d p) (chartMap (n := n) (F T) α p) y) := by
      have hev : chartMap (n := n) (F T) α p' =ᶠ[nhds y]
          transition 𝕍 p p' ∘ chartMap (n := n) (F T) α p := by
        filter_upwards [hN''o.mem_nhds hyN''] with w hw using hcm w hw.1
      rw [velH_congr hev]
      have hd : IsAK (A.d p) (overlap 𝕍 p p') :=
        tcA_isAK_mono (hA.isAK p) (isOpen_overlap (E := 𝕍) p p') inter_subset_left
      exact velH_target hd (hA.isAK p') (contDiffOn_transition (E := 𝕍) p p')
        (fun z hz => mapsTo_transition (E := 𝕍) p p' hz) hpb (fun z hz => tcA_hinv hz) hlagp hov
        hyN''
    rw [hvel]
    refine hcomp.congr (fun s hs => ?_) ?_
    · exact hchart s hs y hL.mem
    · exact hchart T hTt y hL.mem

/-- Continuity of the extended family in the chart `α` at `(T, y)`, from the local statement. -/
theorem tcA_cont {F : ℝ → M → N} {t₁ T : ℝ} (ht : t₁ ≤ T) {α : M} {p : N} {y : 𝔼} {N' : Set 𝔼}
    (hL : LocalAtT A t₁ T F α p y N')
    (hsrc : ∀ s ∈ Icc t₁ T, ∀ w ∈ N', F s ((chart 𝔼 α).symm w) ∈ (chart 𝕍 p).source) :
    ContinuousWithinAt (fun q : ℝ × 𝔼 => F q.1 ((chart 𝔼 α).symm q.2)) (Icc t₁ T ×ˢ N') (T, y) := by
  have hTt : T ∈ Icc t₁ T := right_mem_Icc.mpr ht
  have hc := hL.smooth.continuousWithinAt
  have hmem : flowRepAK (n := n) (ι := ι) F α p (T, y) ∈ (chart 𝕍 p).target :=
    (chart 𝕍 p).map_source (hsrc T hTt y hL.mem)
  have h1 : ContinuousAt (chart 𝕍 p).symm (flowRepAK (n := n) (ι := ι) F α p (T, y)) :=
    (continuousOn_extChartAt_symm (I := 𝓘(ℝ, 𝕍)) p).continuousAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, 𝕍)) p).mem_nhds hmem)
  have h2 := h1.comp_continuousWithinAt hc
  refine h2.congr (fun q hq => ?_) ?_
  · exact ((chart 𝕍 p).left_inv (hsrc q.1 hq.1 q.2 hq.2)).symm
  · exact ((chart 𝕍 p).left_inv (hsrc T hTt y hL.mem)).symm

end Target

end CWFlow.AK

/-- info: 'CWFlow.AK.tcA_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.tcA_change

/-- info: 'CWFlow.AK.tcA_cont' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.tcA_cont
