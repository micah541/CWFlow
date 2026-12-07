import CWFlow.Tier3.ChartDerivAKAux
import CWFlow.Extension.GraphPiece

/-!
# Jets of the shifted graph function against the chart function (tier 3, P14j second half)

`ψ = Ψ(t₀, ·)` agrees with `φ₀ − c` on `ball 0 4`; the evolution is run for the shifted function
`ψ(· − h)`, `‖h‖ ≤ 1/8`. These lemmas convert the energies of `ψ(· − h)` into energies of `φ₀`.
-/

open Set Function Metric MeasureTheory
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

theorem cdJ_jet_eq {ψ φ : 𝔼 → ℝ} {c : ℝ} (hφ : ContDiffOn ℝ ∞ φ (ball (0 : 𝔼) 6))
    (h : ∀ x ∈ ball (0 : 𝔼) 4, ψ x = φ x - c) {m : ℕ} (hm : 1 ≤ m) {x : 𝔼}
    (hx : x ∈ ball (0 : 𝔼) 4) : jet m ψ x = jet m φ x := by
  have hev : ψ =ᶠ[𝓝 x] fun v => φ v - c := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy using h y hy
  rw [jet_congr_of_eventuallyEq hev m]
  exact jet_sub_const_at (hφ.contDiffAt (isOpen_ball.mem_nhds
    (ball_subset_ball (by norm_num) hx))) c m hm

theorem cdJ_jet_shift {ψ : 𝔼 → ℝ} (h w : 𝔼) (m : ℕ) :
    jet m (fun y => ψ (y - h)) w = jet m ψ (w - h) := by
  have := jet_shift_sub ψ h m (w - h)
  rwa [sub_add_cancel] at this

theorem cdJ_integral_main {ψ φ : 𝔼 → ℝ} {c : ℝ} (hφ : ContDiffOn ℝ ∞ φ (ball (0 : 𝔼) 6))
    (h4 : ∀ x ∈ ball (0 : 𝔼) 4, ψ x = φ x - c) {ρ : 𝔼 → ℝ}
    (hρ : ∀ y, y ∉ ball (0 : 𝔼) 2 → ρ y = 0) (h : 𝔼) {m : ℕ} (hm : 1 ≤ m) :
    (∫ w, (fun w => ρ (w - h)) w ^ 2 * ‖jet m (fun y => ψ (y - h)) w‖ ^ 2) =
      ∫ z, ρ z ^ 2 * ‖jet m φ z‖ ^ 2 := by
  have h1 : (∫ w, (fun w => ρ (w - h)) w ^ 2 * ‖jet m (fun y => ψ (y - h)) w‖ ^ 2) =
      ∫ w, (fun z => ρ z ^ 2 * ‖jet m ψ z‖ ^ 2) (w - h) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [cdJ_jet_shift]
  rw [h1, integral_sub_right_eq_self (fun z => ρ z ^ 2 * ‖jet m ψ z‖ ^ 2) h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ ball (0 : 𝔼) 2
  · simp only
    rw [cdJ_jet_eq hφ h4 hm (ball_subset_ball (by norm_num) hz)]
  · simp only [hρ z hz]; simp

theorem cdJ_integral_le {ψ φ : 𝔼 → ℝ} {c : ℝ} (hφ : ContDiffOn ℝ ∞ φ (ball (0 : 𝔼) 6))
    (hψ : ContDiff ℝ ∞ ψ) (h4 : ∀ x ∈ ball (0 : 𝔼) 4, ψ x = φ x - c) {h : 𝔼} (hh : ‖h‖ ≤ 1 / 8)
    {R R' : ℝ} (hR : R + 1 / 8 ≤ R') (hR' : R' ≤ 4) {m : ℕ} (hm : 1 ≤ m) :
    (∫ w in ball (0 : 𝔼) R, ‖jet m (fun y => ψ (y - h)) w‖ ^ 2) ≤
      ∫ z in ball (0 : 𝔼) R', ‖jet m φ z‖ ^ 2 := by
  have hcont : Continuous fun z => ‖jet m ψ z‖ ^ 2 :=
    ((contDiff_jet hψ m).continuous.norm).pow 2
  have h1 : (∫ w in ball (0 : 𝔼) R, ‖jet m (fun y => ψ (y - h)) w‖ ^ 2) =
      ∫ w in ball (0 : 𝔼) R, (fun z => ‖jet m ψ z‖ ^ 2) (-h + w) := by
    refine setIntegral_congr_fun measurableSet_ball fun w _ => ?_
    simp only [cdJ_jet_shift, neg_add_eq_sub]
  rw [h1, gp_integral_translate (fun z => ‖jet m ψ z‖ ^ 2) (-h) R]
  have hsub : ball (-h) R ⊆ ball (0 : 𝔼) R' := by
    intro y hy
    rw [mem_ball, dist_eq_norm] at hy
    rw [mem_ball_zero_iff]
    calc ‖y‖ = ‖(y - -h) + -h‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - -h‖ + ‖-h‖ := norm_add_le _ _
      _ < R' := by rw [norm_neg]; linarith
  have hint : IntegrableOn (fun z => ‖jet m ψ z‖ ^ 2) (ball (0 : 𝔼) R') :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : 𝔼) R')).mono_set
      ball_subset_closedBall
  calc (∫ y in ball (-h) R, ‖jet m ψ y‖ ^ 2) ≤ ∫ y in ball (0 : 𝔼) R', ‖jet m ψ y‖ ^ 2 :=
        setIntegral_mono_set hint (Filter.Eventually.of_forall fun y => by positivity)
          (Filter.Eventually.of_forall hsub)
    _ = ∫ z in ball (0 : 𝔼) R', ‖jet m φ z‖ ^ 2 := by
        refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
        rw [cdJ_jet_eq hφ h4 hm (ball_subset_ball hR' hz)]

theorem cdJ_energy3_le {ψ φ : 𝔼 → ℝ} {c : ℝ} (hφ : ContDiffOn ℝ ∞ φ (ball (0 : 𝔼) 6))
    (hψ : ContDiff ℝ ∞ ψ) (h4 : ∀ x ∈ ball (0 : 𝔼) 4, ψ x = φ x - c) {h : 𝔼} (hh : ‖h‖ ≤ 1 / 8)
    (m : ℕ) : energy3 m 3 (fun y => ψ (y - h)) ≤ energy3 m (7 / 2) φ := by
  unfold energy3
  refine Finset.sum_le_sum fun i _ => ?_
  exact cdJ_integral_le hφ hψ h4 hh (R := 3) (R' := 7 / 2) (by norm_num) (by norm_num) (by omega)

end CWFlow.AK
