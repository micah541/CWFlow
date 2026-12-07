import CWFlow.Tier3.GraphChartAK
import CWFlow.Tier3.GraphRadiusAKInv

/-!
# Bounds for the transition between two net charts (P14h2, part 1)

`netT D k k' = Υ_{k'}⁻¹ ∘ (chart (p k') ∘ (chart (p k))⁻¹) ∘ Υ_k` (with `Υ_{k'}⁻¹ = invFunOn`).
`net_transition_bound`: on the compact set of pairs `(z, w)`, `‖z‖ ≤ 8`, `‖w‖ ≤ 4`, with
`(chart p_k)⁻¹ (Υ_k z) = (chart p_{k'})⁻¹ (Υ_{k'} w)` (the same point of `N` in the two net charts), `netT z = w`,
`netT` is smooth at `z`, and `‖D netT z‖ ≤ C₁`, `‖D² netT z‖ ≤ C₂` with `C₁, C₂` depending only on the net.
Proof: compactness of the set of such `z`, and continuity of the derivatives of the smooth function `netT` there.
-/

open Set Function Metric
open scoped ContDiff Manifold Topology

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

section Aux

theorem norm_fderiv2_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E} {s : Set E}
    (hs : ∀ z ∈ s, ContDiffAt ℝ ∞ f z) : ContinuousOn (fun z => ‖fderiv ℝ (fderiv ℝ f) z‖) s := fun z hz => by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ f) z := (hs z hz).fderiv_right (m := ∞) (by simp)
  have h2 : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ f)) z := h1.fderiv_right (m := ∞) (by simp)
  exact h2.continuousAt.norm.continuousWithinAt

end Aux

section Trans

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N] {A : AKMfd ι N} {r : ℝ}

/-- The transition `Υ_{k'}⁻¹ ∘ (chart p_{k'} ∘ (chart p_k)⁻¹) ∘ Υ_k` between two net charts. -/
def netT (D : DarbouxNet n A r) (k k' : Fin D.K) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  invFunOn (D.Υ k') (ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10)
    (chart (EuclideanSpace ℝ ι) (D.p k') ((chart (EuclideanSpace ℝ ι) (D.p k)).symm (D.Υ k z)))

theorem netT_spec {ε δ : ℝ} (D : DarbouxNet n A r) (hD : IsDarbouxNet D ε δ) (k k' : Fin D.K)
    {z w : EuclideanSpace ℝ (Fin n ⊕ Fin n)} (hz : ‖z‖ < 10) (hw : ‖w‖ < 10)
    (heq : (chart (EuclideanSpace ℝ ι) (D.p k)).symm (D.Υ k z) =
      (chart (EuclideanSpace ℝ ι) (D.p k')).symm (D.Υ k' w)) :
    netT D k k' z = w ∧ ContDiffAt ℝ ∞ (netT D k k') z := by
  have hzb : z ∈ ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10 := mem_ball_zero_iff.2 hz
  have hwb : w ∈ ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10 := mem_ball_zero_iff.2 hw
  have hzt := hD.maps_target k z hzb
  have hwt := hD.maps_target k' w hwb
  have hsrc : (chart (EuclideanSpace ℝ ι) (D.p k)).symm (D.Υ k z) ∈
      (chart (EuclideanSpace ℝ ι) (D.p k')).source := by
    rw [heq]; exact (chart (EuclideanSpace ℝ ι) (D.p k')).map_target hwt
  have htr : chart (EuclideanSpace ℝ ι) (D.p k') ((chart (EuclideanSpace ℝ ι) (D.p k)).symm (D.Υ k z)) =
      D.Υ k' w := by
    rw [heq]; exact (chart (EuclideanSpace ℝ ι) (D.p k')).right_inv hwt
  refine ⟨?_, ?_⟩
  · unfold netT
    rw [htr]
    exact invFunOn_apply_image (hD.injOn k') hwb
  · have hmem : D.Υ k z ∈ overlap (EuclideanSpace ℝ ι) (D.p k) (D.p k') := ⟨hzt, hsrc⟩
    have h1 : ContDiffAt ℝ ∞ (D.Υ k) z := (hD.smooth k).contDiffAt (isOpen_ball.mem_nhds hzb)
    have h2 : ContDiffAt ℝ ∞ (transition (EuclideanSpace ℝ ι) (D.p k) (D.p k')) (D.Υ k z) :=
      (contDiffOn_transition (E := EuclideanSpace ℝ ι) (D.p k) (D.p k')).contDiffAt
        ((isOpen_overlap (E := EuclideanSpace ℝ ι) (D.p k) (D.p k')).mem_nhds hmem)
    obtain ⟨hopen, hg⟩ := exists_smooth_inverse (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)))
      (ε := 10)) (hD.smooth k') (hD.bijective k') (hD.injOn k')
    have h3 : ContDiffAt ℝ ∞ (invFunOn (D.Υ k') (ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10))
        (D.Υ k' w) := hg.contDiffAt (hopen.mem_nhds ⟨w, hwb, rfl⟩)
    have h2' : ContDiffAt ℝ ∞ (transition (EuclideanSpace ℝ ι) (D.p k) (D.p k')) (D.Υ k z) := h2
    have e : transition (EuclideanSpace ℝ ι) (D.p k) (D.p k') (D.Υ k z) = D.Υ k' w := htr
    rw [← e] at h3
    exact h3.comp z (h2'.comp z h1)

theorem net_transition_bound [T2Space N] {ε δ : ℝ} (D : DarbouxNet n A r) (hD : IsDarbouxNet D ε δ)
    (k k' : Fin D.K) :
    ∃ C₁ C₂ : ℝ, ∀ z w : EuclideanSpace ℝ (Fin n ⊕ Fin n), ‖z‖ ≤ 8 → ‖w‖ ≤ 4 →
      (chart (EuclideanSpace ℝ ι) (D.p k)).symm (D.Υ k z) =
        (chart (EuclideanSpace ℝ ι) (D.p k')).symm (D.Υ k' w) →
      netT D k k' z = w ∧ ContDiffAt ℝ ∞ (netT D k k') z ∧
        ‖fderiv ℝ (netT D k k') z‖ ≤ C₁ ∧ ‖fderiv ℝ (fderiv ℝ (netT D k k')) z‖ ≤ C₂ := by
  set 𝕎' := EuclideanSpace ℝ (Fin n ⊕ Fin n) with h𝕎
  let K : Set (𝕎' × 𝕎') := closedBall (0 : 𝕎') 8 ×ˢ closedBall (0 : 𝕎') 4
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hΥc : ∀ k'' : Fin D.K, ∀ z : 𝕎', ‖z‖ < 10 → ContinuousAt (D.Υ k'') z := fun k'' z hz =>
    ((hD.smooth k'').contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz))).continuousAt
  have ha : ContinuousOn (fun x : 𝕎' × 𝕎' => (chart (EuclideanSpace ℝ ι) (D.p k)).symm (D.Υ k x.1)) K := by
    refine (continuousOn_extChartAt_symm (I := 𝓘(ℝ, EuclideanSpace ℝ ι)) (D.p k)).comp ?_ ?_
    · intro x hx
      exact (hΥc k x.1 (by have := mem_closedBall_zero_iff.1 hx.1; linarith)).continuousWithinAt.comp
        continuous_fst.continuousWithinAt (mapsTo_univ _ _) |> fun h => h
    · intro x hx
      exact hD.maps_target k x.1 (mem_ball_zero_iff.2 (by have := mem_closedBall_zero_iff.1 hx.1; linarith))
  have hb : ContinuousOn (fun x : 𝕎' × 𝕎' => (chart (EuclideanSpace ℝ ι) (D.p k')).symm (D.Υ k' x.2)) K := by
    refine (continuousOn_extChartAt_symm (I := 𝓘(ℝ, EuclideanSpace ℝ ι)) (D.p k')).comp ?_ ?_
    · intro x hx
      exact (hΥc k' x.2 (by have := mem_closedBall_zero_iff.1 hx.2; linarith)).continuousWithinAt.comp
        continuous_snd.continuousWithinAt (mapsTo_univ _ _) |> fun h => h
    · intro x hx
      exact hD.maps_target k' x.2 (mem_ball_zero_iff.2 (by have := mem_closedBall_zero_iff.1 hx.2; linarith))
  let S : Set (𝕎' × 𝕎') := K ∩ (fun x => ((chart (EuclideanSpace ℝ ι) (D.p k)).symm (D.Υ k x.1),
    (chart (EuclideanSpace ℝ ι) (D.p k')).symm (D.Υ k' x.2))) ⁻¹' diagonal N
  have hSc : IsClosed S := (ha.prodMk hb).preimage_isClosed_of_isClosed hKc.isClosed isClosed_diagonal
  have hSK : IsCompact S := hKc.of_isClosed_subset hSc inter_subset_left
  have hP : IsCompact (Prod.fst '' S) := hSK.image continuous_fst
  have hsm : ∀ z ∈ Prod.fst '' S, ContDiffAt ℝ ∞ (netT D k k') z := by
    rintro _ ⟨⟨z, w⟩, ⟨hzw, hdiag⟩, rfl⟩
    have hz : ‖z‖ ≤ 8 := mem_closedBall_zero_iff.1 hzw.1
    have hw : ‖w‖ ≤ 4 := mem_closedBall_zero_iff.1 hzw.2
    exact (netT_spec D hD k k' (by linarith) (by linarith) hdiag).2
  have hd1 : ∀ z ∈ Prod.fst '' S, ContDiffAt ℝ ∞ (fderiv ℝ (netT D k k')) z := fun z hz =>
    (hsm z hz).fderiv_right (m := ∞) (by simp)
  have hc1 : ContinuousOn (fun z => ‖fderiv ℝ (netT D k k') z‖) (Prod.fst '' S) := fun z hz =>
    (hd1 z hz).continuousAt.norm.continuousWithinAt
  have hc2 : ContinuousOn (fun z => ‖fderiv ℝ (fderiv ℝ (netT D k k')) z‖) (Prod.fst '' S) :=
    norm_fderiv2_continuousOn hsm
  obtain ⟨C₁, hC₁⟩ := hP.exists_bound_of_continuousOn hc1
  obtain ⟨C₂, hC₂⟩ := hP.exists_bound_of_continuousOn hc2
  refine ⟨C₁, C₂, fun z w hz hw heq => ?_⟩
  have hmem : z ∈ Prod.fst '' S := ⟨(z, w), ⟨⟨mem_closedBall_zero_iff.2 hz, mem_closedBall_zero_iff.2 hw⟩, heq⟩, rfl⟩
  obtain ⟨h1, h2⟩ := netT_spec D hD k k' (by linarith) (by linarith) heq
  refine ⟨h1, h2, ?_, ?_⟩
  · have := hC₁ z hmem
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans this)
  · have := hC₂ z hmem
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans this)

end Trans

/-- info: 'CWFlow.AK.net_transition_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms net_transition_bound

end CWFlow.AK
