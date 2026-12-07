import CWFlow.Tier3.SeamCheckAK
import CWFlow.Extension.ChartAbsorb

/-!
# Translating a chart function: bookkeeping for the global energy inequality (P14k)

Let `ϕ` be a graph function (smooth near the relevant balls), `h` a shift with `‖h‖ ≤ 1/8` and `ψ` a global smooth
function with `ϕ(· − h) = ψ` near every point of `ball 0 5`.  The chart estimates of tier 3 are stated for the
shifted function (`jp ψ`, cut-off `ρ(· − h)`, balls around `0`), while the derivative estimate
(`exists_const_net_energy_derivAK`) is stated for `ϕ` itself.  The lemmas below compare the two:

* `gk_energy3_up`, `gk_energy3_down`, `gk_energy3_mono`: `energy3 m R ϕ ≤ energy3 m (R + 1/8) ψ` and
  `energy3 m R ψ ≤ energy3 m (R + 1/8) ϕ`;
* `gk_cut_jet`: `∫ ρ(w − h)² |jet ψ|² = ∫ ρ² |jet ϕ|²`;
* `gk_cut_dens`: `∫_{ball 0 6} ρ² · (c · E (jp ϕ(· − h) (x + h))) = c ∫ ρ(w − h)² E (jp ψ w)`.
-/

open Set Function Metric MeasureTheory
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Topology

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

section Shift

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

theorem gk_jet_shift (ϕ : 𝔼 → ℝ) (h : 𝔼) (m : ℕ) (w : 𝔼) :
    jet m (fun v => ϕ (v - h)) w = jet m ϕ (w - h) := by
  have := cet_jet_shift_sub ϕ h m (w - h)
  rwa [sub_add_cancel] at this

theorem gk_jet_eq {ϕ ψ : 𝔼 → ℝ} {h : 𝔼}
    (hev : ∀ x ∈ ball (0 : 𝔼) 5, (fun w => ϕ (w - h)) =ᶠ[𝓝 x] ψ) (m : ℕ) {x : 𝔼}
    (hx : x ∈ ball (0 : 𝔼) 5) : jet m ψ x = jet m ϕ (x - h) := by
  rw [← jet_congr_of_eventuallyEq (hev x hx) m, gk_jet_shift]

theorem gk_setIntegral_add (f : 𝔼 → ℝ) (h : 𝔼) (s : Set 𝔼) :
    ∫ x in (fun x => x + h) ⁻¹' s, f (x + h) = ∫ y in s, f y :=
  (measurePreserving_add_right (volume : Measure 𝔼) h).setIntegral_preimage_emb
    (measurableEmbedding_addRight h) f s

theorem gk_add_mem {h : 𝔼} (hh : ‖h‖ ≤ 1 / 8) {R : ℝ} {x : 𝔼} (hx : x ∈ ball (0 : 𝔼) R) :
    x + h ∈ ball (0 : 𝔼) (R + 1 / 8) := by
  rw [mem_ball_zero_iff] at hx ⊢
  calc ‖x + h‖ ≤ ‖x‖ + ‖h‖ := norm_add_le _ _
    _ < R + 1 / 8 := by linarith

theorem gk_sub_mem {h : 𝔼} (hh : ‖h‖ ≤ 1 / 8) {R : ℝ} {w : 𝔼} (hw : w - h ∈ ball (0 : 𝔼) R) :
    w ∈ ball (0 : 𝔼) (R + 1 / 8) := by
  have := gk_add_mem hh hw
  rwa [sub_add_cancel] at this

variable {ϕ ψ : EuclideanSpace ℝ (Fin n) → ℝ} {h : EuclideanSpace ℝ (Fin n)}

theorem gk_integrableG (hψ : ContDiff ℝ ∞ ψ)
    (hev : ∀ x ∈ ball (0 : 𝔼) 5, (fun w => ϕ (w - h)) =ᶠ[𝓝 x] ψ) (hh : ‖h‖ ≤ 1 / 8) (m : ℕ)
    {R : ℝ} (hR : R + 1 / 8 ≤ 5) :
    IntegrableOn (fun x => ‖jet m ϕ x‖ ^ 2) (ball (0 : 𝔼) R) := by
  have hc : Continuous fun x => ‖jet m ψ x‖ ^ 2 := (contDiff_jet hψ m).continuous.norm.pow 2
  have hcs : Continuous fun x => ‖jet m ψ (x + h)‖ ^ 2 := hc.comp (continuous_id.add continuous_const)
  refine (CWFlow.Extension.integrableOn_ball_of_continuous hcs R).congr_fun (fun x hx => ?_) measurableSet_ball
  have hx5 : x + h ∈ ball (0 : 𝔼) 5 := ball_subset_ball hR (gk_add_mem hh hx)
  show ‖jet m ψ (x + h)‖ ^ 2 = ‖jet m ϕ x‖ ^ 2
  rw [gk_jet_eq hev m hx5, add_sub_cancel_right]

theorem gk_int_up (hψ : ContDiff ℝ ∞ ψ)
    (hev : ∀ x ∈ ball (0 : 𝔼) 5, (fun w => ϕ (w - h)) =ᶠ[𝓝 x] ψ) (hh : ‖h‖ ≤ 1 / 8) (m : ℕ)
    {R : ℝ} (hR : R + 1 / 8 ≤ 5) :
    ∫ x in ball (0 : 𝔼) R, ‖jet m ϕ x‖ ^ 2 ≤ ∫ x in ball (0 : 𝔼) (R + 1 / 8), ‖jet m ψ x‖ ^ 2 := by
  have hc : Continuous fun x => ‖jet m ψ x‖ ^ 2 := (contDiff_jet hψ m).continuous.norm.pow 2
  have hcs : Continuous fun x => ‖jet m ψ (x + h)‖ ^ 2 := hc.comp (continuous_id.add continuous_const)
  have h1 : ∫ x in ball (0 : 𝔼) R, ‖jet m ϕ x‖ ^ 2 = ∫ x in ball (0 : 𝔼) R, ‖jet m ψ (x + h)‖ ^ 2 := by
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    have hx5 : x + h ∈ ball (0 : 𝔼) 5 := ball_subset_ball hR (gk_add_mem hh hx)
    show ‖jet m ϕ x‖ ^ 2 = ‖jet m ψ (x + h)‖ ^ 2
    rw [gk_jet_eq hev m hx5, add_sub_cancel_right]
  rw [h1, ← gk_setIntegral_add (fun y => ‖jet m ψ y‖ ^ 2) h (ball (0 : 𝔼) (R + 1 / 8))]
  refine setIntegral_mono_set ?_ (Filter.Eventually.of_forall fun x => sq_nonneg _) ?_
  · refine (hcs.continuousOn.integrableOn_compact (isCompact_closedBall (0 : 𝔼) (|R| + 1))).mono_set ?_
    intro x hx
    rw [mem_preimage, mem_ball_zero_iff] at hx
    rw [mem_closedBall_zero_iff]
    calc ‖x‖ = ‖(x + h) - h‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖x + h‖ + ‖h‖ := norm_sub_le _ _
      _ ≤ |R| + 1 := by linarith [le_abs_self R]
  · have hsub : ball (0 : 𝔼) R ⊆ (fun x : 𝔼 => x + h) ⁻¹' ball (0 : 𝔼) (R + 1 / 8) :=
      fun x hx => gk_add_mem hh hx
    exact hsub.eventuallyLE

theorem gk_int_down (hψ : ContDiff ℝ ∞ ψ)
    (hev : ∀ x ∈ ball (0 : 𝔼) 5, (fun w => ϕ (w - h)) =ᶠ[𝓝 x] ψ) (hh : ‖h‖ ≤ 1 / 8) (m : ℕ)
    {R : ℝ} (hR : R + 1 / 4 ≤ 5) :
    ∫ x in ball (0 : 𝔼) R, ‖jet m ψ x‖ ^ 2 ≤ ∫ x in ball (0 : 𝔼) (R + 1 / 8), ‖jet m ϕ x‖ ^ 2 := by
  have hGe : ∀ x ∈ ball (0 : 𝔼) (R + 1 / 8), ‖jet m ϕ x‖ ^ 2 = ‖jet m ψ (x + h)‖ ^ 2 := by
    intro x hx
    have hx5 : x + h ∈ ball (0 : 𝔼) 5 := ball_subset_ball (by linarith) (gk_add_mem hh hx)
    rw [gk_jet_eq hev m hx5, add_sub_cancel_right]
  have hint : IntegrableOn (fun x => ‖jet m ϕ x‖ ^ 2) (ball (0 : 𝔼) (R + 1 / 8)) :=
    gk_integrableG hψ hev hh m (by linarith)
  rw [← gk_setIntegral_add (fun y => ‖jet m ψ y‖ ^ 2) h (ball (0 : 𝔼) R)]
  have hpre : (fun x : 𝔼 => x + h) ⁻¹' ball (0 : 𝔼) R ⊆ ball (0 : 𝔼) (R + 1 / 8) := by
    intro x hx
    rw [mem_preimage, mem_ball_zero_iff] at hx
    rw [mem_ball_zero_iff]
    calc ‖x‖ = ‖(x + h) - h‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖x + h‖ + ‖h‖ := norm_sub_le _ _
      _ < R + 1 / 8 := by linarith
  calc ∫ x in (fun x : 𝔼 => x + h) ⁻¹' ball (0 : 𝔼) R, ‖jet m ψ (x + h)‖ ^ 2
      = ∫ x in (fun x : 𝔼 => x + h) ⁻¹' ball (0 : 𝔼) R, ‖jet m ϕ x‖ ^ 2 :=
        setIntegral_congr_fun (measurableSet_ball.preimage (measurable_add_const h))
          fun x hx => (hGe x (hpre hx)).symm
    _ ≤ ∫ x in ball (0 : 𝔼) (R + 1 / 8), ‖jet m ϕ x‖ ^ 2 :=
        setIntegral_mono_set hint (Filter.Eventually.of_forall fun x => sq_nonneg _)
          hpre.eventuallyLE

theorem gk_energy3_up (hψ : ContDiff ℝ ∞ ψ)
    (hev : ∀ x ∈ ball (0 : 𝔼) 5, (fun w => ϕ (w - h)) =ᶠ[𝓝 x] ψ) (hh : ‖h‖ ≤ 1 / 8) (m : ℕ)
    {R : ℝ} (hR : R + 1 / 8 ≤ 5) : energy3 m R ϕ ≤ energy3 m (R + 1 / 8) ψ := by
  unfold energy3
  exact Finset.sum_le_sum fun i _ => gk_int_up hψ hev hh (3 + i) hR

theorem gk_energy3_down (hψ : ContDiff ℝ ∞ ψ)
    (hev : ∀ x ∈ ball (0 : 𝔼) 5, (fun w => ϕ (w - h)) =ᶠ[𝓝 x] ψ) (hh : ‖h‖ ≤ 1 / 8) (m : ℕ)
    {R : ℝ} (hR : R + 1 / 4 ≤ 5) : energy3 m R ψ ≤ energy3 m (R + 1 / 8) ϕ := by
  unfold energy3
  exact Finset.sum_le_sum fun i _ => gk_int_down hψ hev hh (3 + i) hR

theorem gk_int_mono (hψ : ContDiff ℝ ∞ ψ)
    (hev : ∀ x ∈ ball (0 : 𝔼) 5, (fun w => ϕ (w - h)) =ᶠ[𝓝 x] ψ) (hh : ‖h‖ ≤ 1 / 8) (m : ℕ)
    {R R' : ℝ} (hRR : R ≤ R') (hR' : R' + 1 / 8 ≤ 5) :
    ∫ x in ball (0 : 𝔼) R, ‖jet m ϕ x‖ ^ 2 ≤ ∫ x in ball (0 : 𝔼) R', ‖jet m ϕ x‖ ^ 2 :=
  setIntegral_mono_set (gk_integrableG hψ hev hh m hR') (Filter.Eventually.of_forall fun x => sq_nonneg _)
    (ball_subset_ball hRR).eventuallyLE

theorem gk_energy3_mono (hψ : ContDiff ℝ ∞ ψ)
    (hev : ∀ x ∈ ball (0 : 𝔼) 5, (fun w => ϕ (w - h)) =ᶠ[𝓝 x] ψ) (hh : ‖h‖ ≤ 1 / 8) (m : ℕ)
    {R R' : ℝ} (hRR : R ≤ R') (hR' : R' + 1 / 8 ≤ 5) : energy3 m R ϕ ≤ energy3 m R' ϕ := by
  unfold energy3
  exact Finset.sum_le_sum fun i _ => gk_int_mono hψ hev hh (3 + i) hRR hR'

/-- A single order is bounded by `energy3`. -/
theorem gk_single_le_energy3 (f : 𝔼 → ℝ) (R : ℝ) {m i : ℕ} (hi : i ≤ m) :
    ∫ x in ball (0 : 𝔼) R, ‖jet (3 + i) f x‖ ^ 2 ≤ energy3 m R f := by
  unfold energy3
  exact Finset.single_le_sum (f := fun i => ∫ x in ball (0 : 𝔼) R, ‖jet (3 + i) f x‖ ^ 2)
    (fun i _ => setIntegral_nonneg measurableSet_ball fun x _ => sq_nonneg _)
    (Finset.mem_range.2 (by omega))

theorem gk_cut_jet {ρ : 𝔼 → ℝ} {Λ : ℝ} (hρ : IsCutoff ρ Λ)
    (hev : ∀ x ∈ ball (0 : 𝔼) 5, (fun w => ϕ (w - h)) =ᶠ[𝓝 x] ψ) (hh : ‖h‖ ≤ 1 / 8) (m : ℕ) :
    ∫ w, ρ (w - h) ^ 2 * ‖jet m ψ w‖ ^ 2 = ∫ x, ρ x ^ 2 * ‖jet m ϕ x‖ ^ 2 := by
  rw [← integral_sub_right_eq_self (fun x => ρ x ^ 2 * ‖jet m ϕ x‖ ^ 2) h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  show ρ (w - h) ^ 2 * ‖jet m ψ w‖ ^ 2 = ρ (w - h) ^ 2 * ‖jet m ϕ (w - h)‖ ^ 2
  by_cases h2 : w - h ∈ ball (0 : 𝔼) 2
  · have h5 : w ∈ ball (0 : 𝔼) 5 := ball_subset_ball (by norm_num) (gk_sub_mem hh h2)
    rw [gk_jet_eq hev m h5]
  · rw [ca_rho_zero hρ h2]; ring

theorem gk_cut_dens {ρ : 𝔼 → ℝ} {Λ : ℝ} (hρ : IsCutoff ρ Λ)
    (hev : ∀ x ∈ ball (0 : 𝔼) 5, (fun w => ϕ (w - h)) =ᶠ[𝓝 x] ψ) (hh : ‖h‖ ≤ 1 / 8) {N' : ℕ}
    (E : P n N' → ℝ) (c : ℝ) (Dn : 𝔼 → ℝ)
    (hDn : ∀ x ∈ ball (0 : 𝔼) 6, Dn x = c * E (jp N' (fun v => ϕ (v - h)) (x + h))) :
    ∫ x in ball (0 : 𝔼) 6, ρ x ^ 2 * Dn x = c * ∫ w, ρ (w - h) ^ 2 * E (jp N' ψ w) := by
  have hz : ∀ x, x ∉ ball (0 : 𝔼) 6 → ρ x = 0 := fun x hx =>
    ca_rho_zero hρ (fun h2 => hx (ball_subset_ball (by norm_num) h2))
  calc ∫ x in ball (0 : 𝔼) 6, ρ x ^ 2 * Dn x
      = ∫ x in ball (0 : 𝔼) 6, c * (ρ x ^ 2 * E (jp N' (fun v => ϕ (v - h)) (x + h))) := by
        refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
        show ρ x ^ 2 * Dn x = c * (ρ x ^ 2 * E (jp N' (fun v => ϕ (v - h)) (x + h)))
        rw [hDn x hx]; ring
    _ = ∫ x, c * (ρ x ^ 2 * E (jp N' (fun v => ϕ (v - h)) (x + h))) := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
        rw [hz x hx]; ring
    _ = c * ∫ x, ρ x ^ 2 * E (jp N' (fun v => ϕ (v - h)) (x + h)) := integral_const_mul _ _
    _ = c * ∫ w, ρ (w - h) ^ 2 * E (jp N' (fun v => ϕ (v - h)) w) := by
        congr 1
        have := integral_shift (fun w => ρ (w - h) ^ 2 * E (jp N' (fun v => ϕ (v - h)) w)) h
        simp only [add_sub_cancel_right] at this
        exact this
    _ = c * ∫ w, ρ (w - h) ^ 2 * E (jp N' ψ w) := by
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
        show ρ (w - h) ^ 2 * E (jp N' (fun v => ϕ (v - h)) w) = ρ (w - h) ^ 2 * E (jp N' ψ w)
        by_cases h2 : w - h ∈ ball (0 : 𝔼) 2
        · have h5 : w ∈ ball (0 : 𝔼) 5 := ball_subset_ball (by norm_num) (gk_sub_mem hh h2)
          rw [cb_jp_congr N' (hev w h5)]
        · rw [ca_rho_zero hρ h2]; ring

end Shift

end CWFlow.AK

/-- info: 'CWFlow.AK.gk_cut_dens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.gk_cut_dens

/-- info: 'CWFlow.AK.gk_energy3_down' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.gk_energy3_down

/-- info: 'CWFlow.AK.gk_energy3_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.gk_energy3_up

/-- info: 'CWFlow.AK.gk_cut_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.gk_cut_jet
