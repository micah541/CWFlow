import CWFlow.Tier3.PersistAKVel
import CWFlow.Extension.Persist

/-!
# Uniform persistence of graph charts along a flow in a net chart (tier 3, P14l part a)

Almost Kähler version of `Extension/Persist.lean` (`exists_persist`).  A graph chart `(k, y₀, σ, φ₀)` of `Φ t₀`
(`IsGraphChartAK`) persists for `t ∈ [t₀, t₀ + τ₀) ∩ [t₀, T)` with `τ₀` independent of the flow, the chart and
`t₀`: `Y_t = Gmap (Φ t) (D.p k) (D.Υ k) ∘ σ` is defined on `ball 0 6` (`GoodSet`), its horizontal map
`horC U0 y₀ ∘ Y_t` stays `C¹`-close to the identity on `ball 0 (11/2)`, and the slope stays `≤ 2 c₀`.

Unlike tier 1 the family is only defined where the flow lies in the net chart, so the Gronwall argument is run
after a continuity argument (`psA_bootstrap`): for each `y`, `Y(s, y)` stays in `GoodSet` with `‖Y(s, y)‖ ≤ 15/2`
as long as the velocity bound `psA_vel_bound` (valid for `‖Y‖ ≤ 8`) moves it by at most `1/8`.
-/

open Set Function Metric TopologicalSpace
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Matrix Topology Manifold RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

section Boot

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
  {A : AKMfd ι N} {r : ℝ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

/-- The limit step: if `(s', y) ∈ GoodSet` with `‖Y‖ ≤ 15/2` for all `s' ∈ [t₀, s)` then also at `s`. -/
theorem psA_limit_good [T2Space N] {a T : ℝ} {Φ : ℝ → M → N} (hΦ : IsFlowAKM (n := n) A (Ioo a T) Φ)
    {σ : 𝔼 → M} (hσ : IsParam (ide n) (ball (0 : 𝔼) 6) σ) {pk : N} {Υ : 𝕎 → 𝕍}
    (hOK : NetChartOKS A r pk Υ) {t₀ s : ℝ} (hs : s ∈ Ioo a T) (hlt : t₀ < s) {y : 𝔼}
    (hy : y ∈ ball (0 : 𝔼) 6)
    (hbef : ∀ s' ∈ Ico t₀ s, (s', y) ∈ GoodSet (Ioo a T) (ball (0 : 𝔼) 6) Φ σ pk Υ ∧
      ‖Yfam Φ σ pk Υ (s', y)‖ ≤ 15 / 2) :
    (s, y) ∈ GoodSet (Ioo a T) (ball (0 : 𝔼) 6) Φ σ pk Υ ∧ ‖Yfam Φ σ pk Υ (s, y)‖ ≤ 15 / 2 := by
  have hb10 : closedBall (0 : 𝕎) (15 / 2) ⊆ ball (0 : 𝕎) 10 := closedBall_subset_ball (by norm_num)
  have hΥc : ContinuousOn Υ (closedBall (0 : 𝕎) (15 / 2)) := hOK.smooth.continuousOn.mono hb10
  have hK1 : IsCompact (Υ '' closedBall (0 : 𝕎) (15 / 2)) := (isCompact_closedBall _ _).image_of_continuousOn hΥc
  have himgT : Υ '' closedBall (0 : 𝕎) (15 / 2) ⊆ (chart (EuclideanSpace ℝ ι) pk).target := by
    rintro _ ⟨w, hw, rfl⟩
    exact hOK.maps_target w (hb10 hw)
  have hK2 : IsCompact ((chart (EuclideanSpace ℝ ι) pk).symm '' (Υ '' closedBall (0 : 𝕎) (15 / 2))) :=
    hK1.image_of_continuousOn ((continuousOn_extChartAt_symm (I := 𝓘(ℝ, EuclideanSpace ℝ ι)) pk).mono himgT)
  have hcl := hK2.isClosed
  have hcont : ContinuousAt (fun s' => Φ s' (σ y)) s := by
    have h1 : ContinuousAt (fun q : ℝ × M => Φ q.1 q.2) (s, σ y) :=
      hΦ.continuousOn.continuousAt ((hΦ.isOpen.prod isOpen_univ).mem_nhds ⟨hs, mem_univ _⟩)
    exact h1.comp (f := fun s' : ℝ => (s', σ y)) (continuous_id.prodMk continuous_const).continuousAt
  have hev : ∀ᶠ s' in nhdsWithin s (Iio s), Φ s' (σ y) ∈
      (chart (EuclideanSpace ℝ ι) pk).symm '' (Υ '' closedBall (0 : 𝕎) (15 / 2)) := by
    have : Ioo t₀ s ∈ nhdsWithin s (Iio s) := by
      have := Ioo_mem_nhdsLT hlt
      exact this
    filter_upwards [this] with s' hs'
    obtain ⟨hG, hn⟩ := hbef s' ⟨hs'.1.le, hs'.2⟩
    have hsp := psA_Y_spec hG
    refine ⟨Υ (Yfam Φ σ pk Υ (s', y)), ⟨_, mem_closedBall_zero_iff.2 hn, rfl⟩, hsp.2.2.2⟩
  have hmem : Φ s (σ y) ∈
      (chart (EuclideanSpace ℝ ι) pk).symm '' (Υ '' closedBall (0 : 𝕎) (15 / 2)) :=
    hcl.mem_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev
  obtain ⟨_, ⟨z, hz, rfl⟩, hq⟩ := hmem
  have hzb : z ∈ ball (0 : 𝕎) 10 := hb10 hz
  have hsrc : Φ s (σ y) ∈ (chart (EuclideanSpace ℝ ι) pk).source := by
    rw [← hq]; exact (chart (EuclideanSpace ℝ ι) pk).map_target (hOK.maps_target z hzb)
  have hchart : chart (EuclideanSpace ℝ ι) pk (Φ s (σ y)) = Υ z := by
    rw [← hq]; exact (chart (EuclideanSpace ℝ ι) pk).right_inv (hOK.maps_target z hzb)
  refine ⟨⟨⟨⟨hs, hy⟩, hsrc⟩, ⟨z, hzb, hchart.symm⟩⟩, ?_⟩
  have hYz : Yfam Φ σ pk Υ (s, y) = z := by
    show invFunOn Υ (ball (0 : 𝕎) 10) (chart (EuclideanSpace ℝ ι) pk (Φ s (σ y))) = z
    rw [hchart]
    exact invFunOn_apply_image hOK.injOn hzb
  rw [hYz]
  exact mem_closedBall_zero_iff.1 hz

/-- **Continuous induction**: as long as `C (s - t₀) ≤ 1/8`, a point `Y(s, y)` stays in `GoodSet` with norm `≤ 15/2`,
given the velocity bound valid in `GoodSet` for norms `≤ 8`. -/
theorem psA_bootstrap [T2Space N] {a T : ℝ} {Φ : ℝ → M → N}
    (hΦ : IsFlowAKM (n := n) A (Ioo a T) Φ) {σ : 𝔼 → M} (hσ : IsParam (ide n) (ball (0 : 𝔼) 6) σ)
    {pk : N} {Υ : 𝕎 → 𝕍} (hOK : NetChartOKS A r pk Υ) {C τ : ℝ} (hC : 0 < C) (hCτ : C * τ ≤ 1 / 8)
    (hvel : ∀ s ∈ Ioo a T, ∀ y ∈ ball (0 : 𝔼) 6,
      (s, y) ∈ GoodSet (Ioo a T) (ball (0 : 𝔼) 6) Φ σ pk Υ → ‖Yfam Φ σ pk Υ (s, y)‖ ≤ 8 →
      ‖fderiv ℝ (Yfam Φ σ pk Υ) (s, y) ((1 : ℝ), (0 : 𝔼))‖ ≤ C ∧
      ∀ v, ‖fderiv ℝ (fun y' => fderiv ℝ (Yfam Φ σ pk Υ) (s, y') ((1 : ℝ), (0 : 𝔼))) y v‖ ≤
        C * ‖fderiv ℝ (fun y' => Yfam Φ σ pk Υ (s, y')) y v‖)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a T) {y : 𝔼} (hy : y ∈ ball (0 : 𝔼) 6)
    (h0 : (t₀, y) ∈ GoodSet (Ioo a T) (ball (0 : 𝔼) 6) Φ σ pk Υ)
    (h0n : ‖Yfam Φ σ pk Υ (t₀, y)‖ ≤ 57 / 8) {t : ℝ} (ht : t₀ ≤ t) (htT : t < T) (htτ : t - t₀ < τ) :
    ∀ s ∈ Icc t₀ t, (s, y) ∈ GoodSet (Ioo a T) (ball (0 : 𝔼) 6) Φ σ pk Υ ∧
      ‖Yfam Φ σ pk Υ (s, y)‖ ≤ 15 / 2 := by
  classical
  set S := GoodSet (Ioo a T) (ball (0 : 𝔼) 6) Φ σ pk Υ with hSdef
  have hS : IsOpen S := isOpen_GoodSet hΦ hσ hOK
  have hYc : ContDiffOn ℝ ∞ (Yfam Φ σ pk Υ) S := cgf_contDiffOn_Y hΦ hσ hOK
  have hW1 : ∀ p ∈ S, HasDerivAt (fun s => Yfam Φ σ pk Υ (s, p.2))
      ((fun (s : ℝ) (y' : 𝔼) => fderiv ℝ (Yfam Φ σ pk Υ) (s, y') ((1 : ℝ), (0 : 𝔼))) p.1 p.2) p.1 :=
    fun p hp => by
      obtain ⟨s, y'⟩ := p
      exact psA_hasDerivAt_W hS hYc hp
  set P : Set ℝ := {s | ∀ s' ∈ Icc t₀ s, (s', y) ∈ S ∧ ‖Yfam Φ σ pk Υ (s', y)‖ ≤ 15 / 2} with hP
  have hsub : Icc t₀ t ⊆ P := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_ ?_
    · refine isClosed_of_closure_subset fun s hs => ?_
      have hsI : s ∈ Icc t₀ t :=
        (closure_mono inter_subset_right).trans isClosed_Icc.closure_subset hs
      refine ⟨?_, hsI⟩
      have hbef : ∀ s' ∈ Ico t₀ s, (s', y) ∈ S ∧ ‖Yfam Φ σ pk Υ (s', y)‖ ≤ 15 / 2 := by
        intro s' hs'
        obtain ⟨x, hx, hxP⟩ := mem_closure_iff.1 hs (Ioi s') isOpen_Ioi hs'.2
        exact hxP.1 s' ⟨hs'.1, hx.le⟩
      intro s' hs'
      rcases eq_or_lt_of_le hs'.2 with h | h
      · rw [h]
        rcases eq_or_lt_of_le hsI.1 with h2 | h2
        · rw [← h2]; exact ⟨h0, by linarith⟩
        · exact psA_limit_good hΦ hσ hOK ⟨ht₀.1.trans_le hsI.1, lt_of_le_of_lt hsI.2 htT⟩ h2 hy hbef
      · exact hbef s' ⟨hs'.1, h⟩
    · intro s' hs'
      have : s' = t₀ := le_antisymm hs'.2 hs'.1
      subst this
      exact ⟨h0, by linarith⟩
    · intro x hx
      obtain ⟨hxP, hxI⟩ := hx
      have hxm : x ∈ Ioo a T := ⟨ht₀.1.trans_le hxI.1, lt_trans hxI.2 htT⟩
      have hmemx : ∀ s ∈ Icc t₀ x, (s, y) ∈ S := fun s hs => (hxP s hs).1
      have hsm : ∀ s ∈ Icc t₀ x, s ∈ Ioo a T := fun s hs =>
        ⟨ht₀.1.trans_le hs.1, lt_of_le_of_lt hs.2 (lt_trans hxI.2 htT)⟩
      have hv : ∀ s ∈ Icc t₀ x, ‖fderiv ℝ (Yfam Φ σ pk Υ) (s, y) ((1 : ℝ), (0 : 𝔼))‖ ≤ C ∧
          ∀ v, ‖fderiv ℝ (fun y' => fderiv ℝ (Yfam Φ σ pk Υ) (s, y') ((1 : ℝ), (0 : 𝔼))) y v‖ ≤
            C * ‖fderiv ℝ (fun y' => Yfam Φ σ pk Υ (s, y')) y v‖ := fun s hs =>
        hvel s (hsm s hs) y hy (hmemx s hs) (le_trans (hxP s hs).2 (by norm_num : (15 / 2 : ℝ) ≤ 8))
      have hest := (psA_flow_estimates (Y := Yfam Φ σ pk Υ) (W := fun (s : ℝ) (y' : 𝔼) => fderiv ℝ (Yfam Φ σ pk Υ) (s, y') ((1 : ℝ), (0 : 𝔼))) hC hS hYc hW1 hxI.1 hmemx (fun s hs => (hv s hs).1)
        (fun s hs => (hv s hs).2)).1
      have hxn : ‖Yfam Φ σ pk Υ (x, y)‖ < 15 / 2 := by
        have h1 := norm_le_norm_add_norm_sub' (Yfam Φ σ pk Υ (x, y)) (Yfam Φ σ pk Υ (t₀, y))
        have h2 : C * (x - t₀) ≤ 1 / 8 := by
          have := mul_le_mul_of_nonneg_left (show x - t₀ ≤ τ by linarith [hxI.2]) hC.le
          linarith
        linarith
      have hcn : ContinuousAt (fun s' : ℝ => ‖Yfam Φ σ pk Υ (s', y)‖) x := by
        have h1 : ContinuousAt (Yfam Φ σ pk Υ) (x, y) := hYc.continuousOn.continuousAt (hS.mem_nhds (hmemx x ⟨hxI.1, le_rfl⟩))
        exact (h1.comp (f := fun s' : ℝ => (s', y)) (continuous_id.prodMk continuous_const).continuousAt).norm
      have hev1 := hcn.eventually (Iio_mem_nhds hxn)
      have hev2 : ∀ᶠ s' in nhds x, (s', y) ∈ S :=
        (hS.preimage (continuous_id.prodMk continuous_const)).mem_nhds (hmemx x ⟨hxI.1, le_rfl⟩)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hev1.and hev2)
      have hIoo : Ioo x (x + ε) ∈ nhdsWithin x (Ioi x) := Ioo_mem_nhdsGT (by linarith)
      filter_upwards [hIoo] with x' hx'
      intro s' hs'
      by_cases hle : s' ≤ x
      · exact hxP s' ⟨hs'.1, hle⟩
      · have hlt : x < s' := not_le.1 hle
        have : s' ∈ Metric.ball x ε := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [hx'.2, hs'.2]
        have h := hball this
        exact ⟨h.2, (le_of_lt h.1)⟩
  intro s hs
  exact hsub hs s ⟨hs.1, le_rfl⟩

end Boot

end CWFlow.AK
