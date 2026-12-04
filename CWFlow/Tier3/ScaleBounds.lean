import CWFlow.AK.WeinsteinAKData

/-!
# Scaling of derivative bounds (tier 3, P13c)

Generic: `P` a normed space, `W = 𝕎`.  `G : P × 𝕎 → ℝ` smooth on an open `U ⊇ {π} × closedBall 0 s` for `π ∈ K`
compact.  Then for every `j` there is `B` with `‖D^j (w ↦ G (π, r w)) (w)‖ ≤ B r^j` on `ball 0 10` whenever
`10 r ≤ s` (`exists_scale_bound`); and `‖g w − g 0‖ ≤ 10 B₁ r` (`scale_value_bound`).
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

section SB

variable {n : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

theorem exists_scale_bound {K : Set P} (hK : IsCompact K) {U : Set (P × 𝕎)} (hU : IsOpen U) (G : P × 𝕎 → ℝ)
    (hG : ContDiffOn ℝ ∞ G U) {s : ℝ} (hKs : ∀ π ∈ K, ∀ w ∈ Metric.closedBall (0 : 𝕎) s, (π, w) ∈ U) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ π ∈ K, ∀ r : ℝ, 0 < r → 10 * r ≤ s → ∀ w ∈ Metric.ball (0 : 𝕎) 10,
      ‖iteratedFDeriv ℝ j (fun w' : 𝕎 => G (π, r • w')) w‖ ≤ B * r ^ j := by
  have hS : IsCompact (K ×ˢ Metric.closedBall (0 : 𝕎) s) := hK.prod (isCompact_closedBall _ _)
  have hSU : K ×ˢ Metric.closedBall (0 : 𝕎) s ⊆ U := fun z hz => hKs z.1 hz.1 z.2 hz.2
  have hc1 : ContinuousOn (iteratedFDerivWithin ℝ j G U) U :=
    hG.continuousOn_iteratedFDerivWithin (m := j) (by exact_mod_cast le_top) hU.uniqueDiffOn
  have hc2 : ContinuousOn (iteratedFDeriv ℝ j G) U := hc1.congr (iteratedFDerivWithin_of_isOpen j hU).symm
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (hc2.mono hSU)
  refine ⟨max C 0, le_max_right _ _, fun π hπ r hr hrs w hw => ?_⟩
  set L : 𝕎 →L[ℝ] P × 𝕎 := (ContinuousLinearMap.inr ℝ P 𝕎).comp (r • ContinuousLinearMap.id ℝ 𝕎) with hL
  have hLw : ∀ w' : 𝕎, L w' = (0, r • w') := fun w' => rfl
  have hLn : ‖L‖ ≤ r := by
    calc ‖L‖ ≤ ‖ContinuousLinearMap.inr ℝ P 𝕎‖ * ‖r • ContinuousLinearMap.id ℝ 𝕎‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * r := by
          refine mul_le_mul (ContinuousLinearMap.norm_inr_le_one ℝ P 𝕎) ?_ (norm_nonneg _) zero_le_one
          refine ContinuousLinearMap.opNorm_le_bound _ hr.le fun u => ?_
          simp [norm_smul, abs_of_pos hr]
      _ = r := one_mul r
  set f : P × 𝕎 → ℝ := fun z => G (z + (π, 0)) with hf
  set t : Set (P × 𝕎) := (fun z => z + (π, (0 : 𝕎))) ⁻¹' U with ht
  have hto : IsOpen t := hU.preimage (continuous_id.add continuous_const)
  have hft : ContDiffOn ℝ ∞ f t :=
    hG.comp (contDiff_id.add contDiff_const).contDiffOn (fun z hz => hz)
  have hgf : (fun w' : 𝕎 => G (π, r • w')) = f ∘ L := by
    funext w'
    simp [hf, hLw]
  have hmaps : MapsTo L (Metric.ball (0 : 𝕎) 10) t := by
    intro w' hw'
    show L w' + (π, (0 : 𝕎)) ∈ U
    rw [hLw]
    have : ((0 : P), r • w') + (π, (0 : 𝕎)) = (π, r • w') := by simp
    rw [this]
    refine hKs π hπ _ ?_
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have := mem_ball_zero_iff.1 hw'
    nlinarith
  have hw' : w ∈ Metric.ball (0 : 𝕎) 10 := hw
  have hLo : IsOpen (L ⁻¹' t) := hto.preimage L.continuous
  have hwL : L w ∈ t := hmaps hw'
  have h1 := L.iteratedFDerivWithin_comp_right hft hto.uniqueDiffOn hLo.uniqueDiffOn hwL
    (i := j) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen j hLo hwL, ← hgf] at h1
  rw [h1]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h2 : ‖iteratedFDerivWithin ℝ j f t (L w)‖ ≤ max C 0 := by
    rw [iteratedFDerivWithin_of_isOpen j hto (hmaps hw'), hf, iteratedFDeriv_comp_add_right]
    have : L w + (π, (0 : 𝕎)) = (π, r • w) := by rw [hLw]; simp
    rw [this]
    refine (hC (π, r • w) ⟨hπ, ?_⟩).trans (le_max_left _ _)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have := mem_ball_zero_iff.1 hw
    nlinarith
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc ‖iteratedFDerivWithin ℝ j f t (L w)‖ * ‖L‖ ^ j ≤ max C 0 * r ^ j := by
        refine mul_le_mul h2 (pow_le_pow_left₀ (norm_nonneg _) hLn j) (by positivity) (le_max_right C 0)
    _ = max C 0 * r ^ j := rfl

end SB

end CWFlow.AK
