import CWFlow.Tier3.ChartEnergyH
import CWFlow.Interp.SupBall

/-!
# Pointwise bounds for graph functions from bounded energies, variable metric (P14f, part 3)

Variable-`h` version of `Extension/ChartSup.lean`.  Let `φ` be smooth with jets in `admSetH n N K B` on
`ball 0 5` and with the local energies `∫_{ball 0 4} eSymH d l (jp N φ)` bounded by `Bn l` for `l ≤ m + n`.
Then `‖D^m φ‖ ≤ C` on `ball 0 2`, with `C` depending only on `d, O, K, B, m, Bn` (and `n, N`).

The proof combines the flat local sup bound `exists_const_sup_jet` with the chart `L²` bound
`exists_const_energy3_le_eSymH`; the orders `< 3` are bounded by the admissibility of the jets.  (The chart
structure replacing `IsGraphChart`, with the transfer of global energies to chart energies, belongs to P14h.)
-/

open Metric Set MeasureTheory
open CWFlow.Interp
open scoped ContDiff

namespace CWFlow.AK

open CWFlow.Extension

variable {n N : ℕ} {d : AKData (Fin n ⊕ Fin n)} {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}

/-- The jets of order `< 3` are bounded on admissible jets (no hypothesis on the metric). -/
theorem chsH_low {A : Set (P n N)} (hAd : AdmH O A) (hN3 : 3 ≤ N) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j : ℕ, j < 3 → ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ)
      (x : EuclideanSpace ℝ (Fin n)), jp N φ x ∈ A → ‖jet j φ x‖ ≤ M := by
  have hex : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ (j < 3 → ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ)
      (x : EuclideanSpace ℝ (Fin n)), jp N φ x ∈ A → ‖jet j φ x‖ ≤ M) := by
    intro j
    by_cases hj : j < 3
    · obtain ⟨M, hM⟩ := hAd.hlow ⟨j, by omega⟩ (by simp; omega)
      refine ⟨max M 0, le_max_right _ _, fun _ φ x hx => ?_⟩
      exact (hM _ hx).trans (le_max_left _ _)
    · exact ⟨0, le_rfl, fun h => absurd h hj⟩
  choose M hM0 hM using hex
  refine ⟨∑ j ∈ Finset.range 3, M j, Finset.sum_nonneg fun j _ => hM0 j, fun j hj φ x hx => ?_⟩
  exact (hM j hj φ x hx).trans (Finset.single_le_sum (f := M) (fun i _ => hM0 i)
    (Finset.mem_range.2 hj))

theorem exists_const_chart_supH (hd : IsDarboux d O) {K : Set (QH n)} (hK : IsCompact K)
    (hKU : K ⊆ UH n O) (B : ℝ) (m : ℕ) (Bn : ℕ → ℝ) (hN : m + n ≤ N) (hN3 : 3 ≤ N) :
    ∃ C : ℝ, ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 5, jp N φ x ∈ admSetH n N K B) →
      (∀ l ≤ m + n, ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 4, eSymH d l (jp N φ x) ≤ Bn l) →
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 2, ‖jet m φ x‖ ≤ C := by
  obtain ⟨A, hAd, hsub⟩ := exists_admH_of_compact (N := N) hd.toIsAK.isOpen hK hKU B
  obtain ⟨M, hM0, hM⟩ := chsH_low hAd hN3
  obtain ⟨C_S, hCS0, hCS⟩ := exists_const_sup_jet (n := n) m (ρ := 2) (R := 3) (by norm_num)
    (by norm_num)
  have hex : ∀ q : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (q + 3 ≤ N →
      ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (4 + 1), jp N φ x ∈ admSetH n N K B) →
      energy3 q 3 φ ≤ C * (1 + ∑ l ∈ Finset.range (q + 1),
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 4, eSymH d l (jp N φ x))) := by
    intro q
    by_cases hq : q + 3 ≤ N
    · obtain ⟨C, hC0, hC⟩ := exists_const_energy3_le_eSymH hd hK hKU B q hq (ρ := 3) (R := 4)
        (by norm_num) (by norm_num)
      exact ⟨C, hC0, fun _ => hC⟩
    · exact ⟨0, le_rfl, fun h => absurd h hq⟩
  choose C4 hC4nn hC4 using hex
  set S : ℝ := ∑ l ∈ Finset.range (m + n + 1), max (Bn l) 0 with hS
  set vol3 : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 3)).toReal with hvol
  set D : ℝ := M ^ 2 * vol3 + ∑ q ∈ Finset.range (m + n + 1), C4 q * (1 + S) with hD
  refine ⟨C_S * (1 + (n + 1) * D), fun φ hφ hadm hE x hx => ?_⟩
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ => le_max_right _ _
  have hvol0 : 0 ≤ vol3 := ENNReal.toReal_nonneg
  have hDsum : 0 ≤ ∑ q ∈ Finset.range (m + n + 1), C4 q * (1 + S) :=
    Finset.sum_nonneg fun q _ => mul_nonneg (hC4nn q) (by linarith)
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hbd : ∀ j ≤ m + n, ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 3, ‖jet j φ y‖ ^ 2 ≤ D := by
    intro j hj
    by_cases hj3 : j < 3
    · have h1 := norm_setIntegral_le_of_norm_le_const_ae (μ := volume)
        (s := ball (0 : EuclideanSpace ℝ (Fin n)) 3) (f := fun y => ‖jet j φ y‖ ^ 2) (C := M ^ 2)
        measure_ball_lt_top
        (ae_restrict_of_forall_mem measurableSet_ball fun y hy => by
          have h2 := hM j hj3 φ y (hsub (hadm y (ball_subset_ball (by norm_num) hy)))
          have h3 := norm_nonneg (jet j φ y)
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          nlinarith)
      have h4 : ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 3, ‖jet j φ y‖ ^ 2 ≤ M ^ 2 * vol3 := by
        refine (le_abs_self _).trans ?_
        rw [← Real.norm_eq_abs]
        simpa [measureReal_def, hvol, mul_comm] using h1
      rw [hD]
      linarith
    · obtain ⟨q, rfl⟩ : ∃ q, j = 3 + q := ⟨j - 3, by omega⟩
      have hq : q ≤ m + n := by omega
      have hqN : q + 3 ≤ N := by omega
      have h1 : ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 3, ‖jet (3 + q) φ y‖ ^ 2 ≤
          energy3 q 3 φ :=
        Finset.single_le_sum (f := fun i => ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 3,
          ‖jet (3 + i) φ y‖ ^ 2) (fun i _ => setIntegral_nonneg measurableSet_ball fun y _ => by
            positivity) (Finset.mem_range.2 (Nat.lt_succ_self q))
      have h2 := hC4 q hqN φ hφ (by
        rw [show ((4 : ℝ) + 1) = 5 by norm_num]; exact hadm)
      have h3' : ∑ l ∈ Finset.range (q + 1),
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 4, eSymH d l (jp N φ x) ≤ S := by
        calc ∑ l ∈ Finset.range (q + 1),
              ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 4, eSymH d l (jp N φ x)
            ≤ ∑ l ∈ Finset.range (q + 1), max (Bn l) 0 :=
              Finset.sum_le_sum fun l hl => (hE l (by
                have := Finset.mem_range.1 hl; omega)).trans (le_max_left _ _)
          _ ≤ S := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_subset_range.2 (by omega)) fun l _ _ => le_max_right _ _
      have h4 : energy3 q 3 φ ≤ C4 q * (1 + S) :=
        h2.trans (mul_le_mul_of_nonneg_left (by linarith) (hC4nn q))
      have h5 : C4 q * (1 + S) ≤ ∑ q ∈ Finset.range (m + n + 1), C4 q * (1 + S) :=
        Finset.single_le_sum (f := fun q => C4 q * (1 + S))
          (fun q _ => mul_nonneg (hC4nn q) (by linarith)) (Finset.mem_range.2 (by omega))
      have h6 : 0 ≤ M ^ 2 * vol3 := by positivity
      rw [hD]
      linarith
  have hx' := hCS φ hφ x hx
  have hsum : ∑ i ∈ Finset.range (n + 1),
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 3, ‖jet (m + i) φ y‖ ^ 2 ≤ (n + 1) * D := by
    have := Finset.sum_le_card_nsmul (Finset.range (n + 1))
      (fun i => ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 3, ‖jet (m + i) φ y‖ ^ 2) D
      fun i hi => hbd (m + i) (by have := Finset.mem_range.1 hi; omega)
    simpa using this
  exact hx'.trans (mul_le_mul_of_nonneg_left (by linarith) hCS0)

/-- info: 'CWFlow.AK.exists_const_chart_supH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_const_chart_supH

end CWFlow.AK
