import CWFlow.Tier3.NetTransitionAK

/-!
# Bounds for the transition between two net charts, both sides up to radius 8 (P14l-a)

`NetTransitionAK.net_transition_bound` needs `‖z‖ ≤ 8` and `‖w‖ ≤ 4`.  For the persistence of graph charts
(`PersistAK`) one needs the bounds for the derivative of `netT D k' k` at a point `w` of norm `≤ 4` whose image
has norm up to `8`, and of `netT D k k'` at `z` with `‖z‖ ≤ 8`, `‖w‖ ≤ 8`.  Here both radii are `8`
(the proof of `net_transition_bound` is copied with `K = closedBall 0 8 ×ˢ closedBall 0 8`).
-/

open Set Function Metric
open scoped ContDiff Manifold Topology

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

section Trans8

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N] {A : AKMfd ι N} {r : ℝ}

theorem net_transition_bound8 [T2Space N] {ε δ : ℝ} (D : DarbouxNet n A r) (hD : IsDarbouxNet D ε δ)
    (k k' : Fin D.K) :
    ∃ C₁ C₂ : ℝ, ∀ z w : EuclideanSpace ℝ (Fin n ⊕ Fin n), ‖z‖ ≤ 8 → ‖w‖ ≤ 8 →
      (chart (EuclideanSpace ℝ ι) (D.p k)).symm (D.Υ k z) =
        (chart (EuclideanSpace ℝ ι) (D.p k')).symm (D.Υ k' w) →
      netT D k k' z = w ∧ ContDiffAt ℝ ∞ (netT D k k') z ∧
        ‖fderiv ℝ (netT D k k') z‖ ≤ C₁ ∧ ‖fderiv ℝ (fderiv ℝ (netT D k k')) z‖ ≤ C₂ := by
  set 𝕎' := EuclideanSpace ℝ (Fin n ⊕ Fin n) with h𝕎
  let K : Set (𝕎' × 𝕎') := closedBall (0 : 𝕎') 8 ×ˢ closedBall (0 : 𝕎') 8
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
    have hw : ‖w‖ ≤ 8 := mem_closedBall_zero_iff.1 hzw.2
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

end Trans8

/-- info: 'CWFlow.AK.net_transition_bound8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms net_transition_bound8

end CWFlow.AK
