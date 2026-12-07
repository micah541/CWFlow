import CWFlow.Tier3.ChartDensAK
import CWFlow.Tier3.IntAKFlow
import CWFlow.Tier3.GraphChartAK
import CWFlow.Tier3.ChartSupH
import CWFlow.Extension.EnergyCompare
import CWFlow.Extension.ChartBounds

/-!
# From the global energy to chart energies and chart jet bounds (P14 glue)

Almost Kähler analogue of `Extension/EnergyCompare.lean` (`integral_eSym_le_energyM`) and
`ChartBounds.lean` (`exists_const_energy3_le_energyM`):

* `cet_integral_densAtAK_le_energyAK`: for a parametrization `σ` of `ball 0 6` and `R < 6`,
  `∫_{ball 0 R} densAtAK (eDensH · l) F σ ≤ energyAK l F`;
* `cet_chart_energy_transfer`: in a graph chart of the net, translating by `h = hpart y₀` and extending
  globally, `∫_{ball 0 4} eSymH (D.data k) l (jp N ψ) ≤ r^(2l+2)/r^n · energyAK l F` for every `l`;
* `exists_const_chart_jet_boundAK`: from energy bounds `energyAK l F ≤ E l` (`l ≤ 6 + n`) and the jet-3 bound,
  `‖jet m φ 0‖ ≤ R` (`m ≤ 6`) for the normalized graph function of every graph chart in the net chart `k`
  (`R` depends only on the net chart, `c₀, δ, r, E`): the hypothesis of `exists_const_vel_boundAK`.
-/

open Set Function Metric MeasureTheory Filter
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Matrix Topology Manifold

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

section Transfer

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
  {A : AKMfd ι N} {r : ℝ} {F : M → N}

theorem cet_densAtAK_nonneg (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F)
    {B : Set (EuclideanSpace ℝ (Fin n))} {σ : EuclideanSpace ℝ (Fin n) → M} (hσ : IsParam (ide n) B σ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ B) (l : ℕ) :
    0 ≤ densAtAK A (fun d X => eDensH d X l) F σ x := by
  set p : N := F (σ x) with hp
  rw [densAtAK_eq_chart (isNatDensAK_eDensH l) hA hF hσ hx (mem_extChartAt_source p)]
  exact eDensH_nonneg (hA.isAK p) (ia_isLagH_param hF hσ p)
    (fun y hy => (chart (EuclideanSpace ℝ ι) p).map_source hy.2) ⟨hx, mem_extChartAt_source p⟩ l

/-- **A chart integral of the energy density is bounded by the global energy.** -/
theorem cet_integral_densAtAK_le_energyAK [T2Space M] [CompactSpace M]
    (atlas : IntAtlas (E := EuclideanSpace ℝ (Fin n)) M) (hA : IsAKMfd A)
    (hF : IsLagImmAK (n := n) A F) {σ : EuclideanSpace ℝ (Fin n) → M}
    (hσ : IsParam (ide n) (ball (0 : EuclideanSpace ℝ (Fin n)) 6) σ) {R : ℝ} (hR : R < 6) (l : ℕ) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, densAtAK A (fun d X => eDensH d X l) F σ x ≤
      energyAK atlas A l F (fun _ => 1) := by
  classical
  have hnd := isNatDensAK_eDensH (n := n) (ι := ι) l
  set R₀ : ℝ := max R 1 with hR₀
  have hR₀6 : R₀ < 6 := max_lt hR (by norm_num)
  have hR₀pos : 0 < R₀ := lt_max_of_lt_right one_pos
  set R₁ : ℝ := (R₀ + 6) / 2 with hR₁
  have h1 : R₀ < R₁ := by rw [hR₁]; linarith
  have h2 : R₁ < 6 := by rw [hR₁]; linarith
  let bump : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨R₀, R₁, hR₀pos, h1⟩
  set η : EuclideanSpace ℝ (Fin n) → ℝ := fun x => bump x with hηdef
  have hη : ContDiff ℝ ∞ η := bump.contDiff
  have hη0 : ∀ x, x ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) R₁ → η x = 0 := by
    intro x hx
    have : x ∉ Function.support η := by
      rw [hηdef, bump.support_eq]
      exact fun hm => hx (ball_subset_closedBall hm)
    simpa using this
  have hη1 : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀, η x = 1 :=
    fun x hx => bump.one_of_mem_closedBall hx
  have hηn : ∀ x, 0 ≤ η x := fun x => bump.nonneg
  have hηl : ∀ x, η x ≤ 1 := fun x => bump.le_one
  have hKB : closedBall (0 : EuclideanSpace ℝ (Fin n)) R₁ ⊆ ball 0 6 := closedBall_subset_ball h2
  obtain ⟨κ, hκc, hκ⟩ := hσ.inv
  set h : M → ℝ := ec_ext (ball 0 6) σ η κ with hh
  have hhs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ h :=
    ec_contMDiff_ext (ide n) hσ (isCompact_closedBall _ _) hKB hη hη0 hκc hκ
  have hσx : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6, h (σ x) = η x := by
    intro x hx
    rw [hh, ec_ext_of_mem ⟨x, hx, rfl⟩, hκ x hx]
  have hh0 : ∀ p, 0 ≤ h p := by
    intro p
    by_cases hp : p ∈ σ '' ball 0 6
    · rw [hh, ec_ext_of_mem hp]; exact hηn _
    · rw [hh, ec_ext_of_notMem hp]
  have hh1 : ∀ p, h p ≤ 1 := by
    intro p
    by_cases hp : p ∈ σ '' ball 0 6
    · rw [hh, ec_ext_of_mem hp]; exact hηl _
    · rw [hh, ec_ext_of_notMem hp]; exact zero_le_one
  have hsupp : tsupport h ⊆ σ '' ball 0 6 := by
    have hKc : IsClosed (σ '' closedBall (0 : EuclideanSpace ℝ (Fin n)) R₁) :=
      ((isCompact_closedBall _ _).image_of_continuousOn (hσ.cont.mono hKB)).isClosed
    have hsub : Function.support h ⊆ σ '' closedBall (0 : EuclideanSpace ℝ (Fin n)) R₁ := by
      intro p hp
      by_cases hpB : p ∈ σ '' ball 0 6
      · obtain ⟨x, hx, rfl⟩ := hpB
        refine ⟨x, ?_, rfl⟩
        by_contra hxK
        apply hp
        rw [hσx x hx]; exact hη0 x hxK
      · exact absurd (by rw [hh, ec_ext_of_notMem hpB]) (Function.mem_support.1 hp)
    exact (closure_minimal hsub hKc).trans (Set.image_mono hKB)
  have hcont : ContinuousOn (densAtAK A (fun d X => eDensH d X l) F σ) (ball 0 6) :=
    continuousOn_densAtAK hnd hA hF hσ
  have hfc : ContinuousOn (fun x => η x * densAtAK A (fun d X => eDensH d X l) F σ x) (ball 0 6) :=
    hη.continuous.continuousOn.mul hcont
  have hfi : IntegrableOn (fun x => η x * densAtAK A (fun d X => eDensH d X l) F σ x) (ball 0 6) :=
    im_integrableOn_of_vanish isOpen_ball hfc (isCompact_closedBall _ _) hKB
      (fun y _ hy => by rw [hη0 y hy, zero_mul])
  have hint : energyAK atlas A l F h =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 6, η x * densAtAK A (fun d X => eDensH d X l) F σ x := by
    unfold energyAK
    rw [intAK_eq_param atlas hnd hA hF hhs hσ hsupp]
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    rw [hσx x hx]
  have hmono : energyAK atlas A l F h ≤ energyAK atlas A l F (fun _ => 1) := by
    let g : Bool → M → ℝ := fun b => match b with
      | true => h
      | false => fun p => 1 - h p
    have hg : ∀ b ∈ (Finset.univ : Finset Bool),
        ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ (g b) := by
      intro b _
      cases b
      · exact contMDiff_const.sub hhs
      · exact hhs
    have hsum := intAK_densOf_sum atlas hnd hA hF (Finset.univ : Finset Bool) g hg
    have hfun : (fun p => ∑ b ∈ (Finset.univ : Finset Bool), g b p) = fun _ => (1 : ℝ) := by
      funext p
      simp [g, Fintype.sum_bool]
    rw [hfun] at hsum
    have hnn : 0 ≤ energyAK atlas A l F (fun p => 1 - h p) :=
      energyAK_nonneg atlas hA hF l fun p => sub_nonneg.2 (hh1 p)
    have : energyAK atlas A l F (fun _ => 1) = energyAK atlas A l F h +
        energyAK atlas A l F (fun p => 1 - h p) := by
      unfold energyAK
      rw [hsum]
      simp [g, Fintype.sum_bool]
    linarith
  have hballR : ball (0 : EuclideanSpace ℝ (Fin n)) R ⊆ ball 0 6 := ball_subset_ball hR.le
  calc ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, densAtAK A (fun d X => eDensH d X l) F σ x
      = ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, η x * densAtAK A (fun d X => eDensH d X l) F σ x := by
        refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
        have hxR : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀ :=
          ball_subset_closedBall (ball_subset_ball (le_max_left R 1) hx)
        rw [hη1 x hxR, one_mul]
    _ ≤ ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 6, η x * densAtAK A (fun d X => eDensH d X l) F σ x :=
        setIntegral_mono_set hfi
          ((ae_restrict_iff' measurableSet_ball).2 (Filter.Eventually.of_forall fun x hx =>
            mul_nonneg (hηn x) (cet_densAtAK_nonneg hA hF hσ hx l)))
          hballR.eventuallyLE
    _ = energyAK atlas A l F h := hint.symm
    _ ≤ energyAK atlas A l F (fun _ => 1) := hmono

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

/-! ### Small jet lemmas (copies from the other import world) -/

theorem cet_jet_shift_sub (ψ : 𝔼 → ℝ) (h : 𝔼) (m : ℕ) (u : 𝔼) :
    jet m (fun w => ψ (w - h)) (u + h) = jet m ψ u := by
  unfold jet
  rw [iteratedFDeriv_comp_sub' (n := m) (f := ψ) (a := h)]
  simp

theorem cet_jet_sub_const_at {g : 𝔼 → ℝ} {x : 𝔼} (hg : ContDiffAt ℝ ∞ g x) (c : ℝ) (j : ℕ) (hj : 1 ≤ j) :
    jet j (fun v => g v - c) x = jet j g x := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hgi : ContDiffAt ℝ ((i + 1 : ℕ) : WithTop ℕ∞) g x :=
    hg.of_le (by exact_mod_cast le_top)
  have hc : ContDiffAt ℝ ((i + 1 : ℕ) : WithTop ℕ∞) (fun _ : 𝔼 => c) x :=
    contDiffAt_const
  have h := iteratedFDeriv_sub_apply hgi hc
  unfold jet
  have h1 : (fun v => g v - c) = g - fun _ => c := rfl
  rw [h1, h, iteratedFDeriv_succ_const]
  simp

theorem cet_graphH_sub_const (f : 𝔼 → ℝ) (c : ℝ) (x : 𝔼) :
    graphH (fun x' => f x' - c) x = graphH f x := by
  unfold graphH
  simp only [fderiv_sub_const]

/-- Normalizing the graph function (`φ 0 = 0`) keeps a graph chart. -/
theorem cet_isGraphChartAK_sub_const {D : DarbouxNet n A r} {k : Fin D.K} {c₀ δ : ℝ} {p : M}
    {y₀ : 𝕎} {σ : 𝔼 → M} {φ : 𝔼 → ℝ} (h : IsGraphChartAK D k F c₀ δ p y₀ σ φ) :
    IsGraphChartAK D k F c₀ δ p y₀ σ (fun x => φ x - φ 0) where
  norm_lt := h.norm_lt
  hor := h.hor
  param := h.param
  center := h.center
  smooth := h.smooth.sub contDiffOn_const
  graph x hx := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.graph x hx
    have hcd : ContDiffAt ℝ ∞ φ x := h.smooth.contDiffAt (isOpen_ball.mem_nhds hx)
    have hg : graphH (fun x' => φ x' - φ 0) x = graphH φ x := cet_graphH_sub_const φ _ x
    refine ⟨h1, ?_, ?_, ?_, h5, ?_, ?_⟩
    · rw [hg]; exact h2
    · rw [hg]; exact h3
    · rw [hg]; exact h4
    · rw [cet_jet_sub_const_at hcd _ 2 (by norm_num)]; exact h6
    · have : gradE (fun x' => φ x' - φ 0) x = gradE φ x := by
        unfold gradE
        simp only [fderiv_sub_const]
      rw [this]; exact h7
  comp := h.comp

/-! ### The chart energy -/

/-- **Transfer of the global energy to a chart.** -/
theorem cet_chart_energy_transfer [T2Space M] [CompactSpace M] [T2Space N]
    (atlas : IntAtlas (E := 𝔼) M) (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A)
    (hF : IsLagImmAK (n := n) A F) (hr : 0 < r) (D : DarbouxNet n A r) {ε δ : ℝ}
    (hD : IsDarbouxNet D ε δ) {k : Fin D.K} {c₀ : ℝ} {p : M} {y₀ : 𝕎} {σ : 𝔼 → M} {φ : 𝔼 → ℝ}
    (hch : IsGraphChartAK D k F c₀ δ p y₀ σ φ) (hδ8 : δ ≤ 1 / 8) :
    ∃ ψ : 𝔼 → ℝ, ContDiff ℝ ∞ ψ ∧
      (∀ x ∈ ball (0 : 𝔼) 5, (fun w => φ (w - hpart y₀)) =ᶠ[𝓝 x] ψ) ∧
      ∀ l N'' : ℕ, l + 3 ≤ N'' →
        ∫ x in ball (0 : 𝔼) 4, eSymH (D.data k) l (jp N'' ψ x) ≤
          r ^ (2 * l + 2) / r ^ n * energyAK atlas A l F (fun _ => 1) := by
  have hh8 : ‖hpart y₀‖ ≤ 1 / 8 := (norm_hpart_le y₀).trans (hch.norm_lt.le.trans hδ8)
  have hsm : ContDiffOn ℝ ∞ (fun w => φ (w - hpart y₀)) (ball (hpart y₀) 6) := by
    refine hch.smooth.comp (contDiff_id.sub contDiff_const).contDiffOn (fun w hw => ?_)
    rw [mem_ball, dist_eq_norm] at hw
    simpa using hw
  have hsub : closedBall (0 : 𝔼) 5 ⊆ ball (hpart y₀) 6 := by
    intro w hw
    rw [mem_ball, dist_eq_norm]
    have : ‖w‖ ≤ 5 := by simpa using hw
    calc ‖w - hpart y₀‖ ≤ ‖w‖ + ‖hpart y₀‖ := norm_sub_le _ _
      _ < 6 := by linarith
  obtain ⟨R', hR', ψ, hψ, -, hψφ⟩ := exists_global_of_contDiffOn isOpen_ball (R := 5) (by norm_num) hsub hsm
  have hev : ∀ x ∈ ball (0 : 𝔼) 5, (fun w => φ (w - hpart y₀)) =ᶠ[𝓝 x] ψ := by
    intro x hx
    filter_upwards [isOpen_ball.mem_nhds (ball_subset_ball hR'.le hx)] with y hy using (hψφ y hy).symm
  refine ⟨ψ, hψ, hev, fun l N'' hN => ?_⟩
  have hr0 : r ≠ 0 := hr.ne'
  have hc0 : 0 ≤ r ^ (2 * l + 2) / r ^ n := by positivity
  have key : ∀ X : ℝ, r ^ (2 * l + 2) / r ^ n * (r ^ n / r ^ (2 * l + 2) * X) = X := fun X => by
    field_simp
  have hcongr : ∫ x in ball (0 : 𝔼) 4, eSymH (D.data k) l (jp N'' ψ x) =
      ∫ x in ball (0 : 𝔼) 4, eSymH (D.data k) l (jp N'' (fun w => φ (w - hpart y₀)) x) := by
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    rw [← cb_jp_congr N'' (hev x (ball_subset_ball (by norm_num) hx))]
  have htr : ∫ x in ball (0 : 𝔼) 4, eSymH (D.data k) l (jp N'' (fun w => φ (w - hpart y₀)) x) =
      ∫ x in (fun x : 𝔼 => x + hpart y₀) ⁻¹' ball (0 : 𝔼) 4,
        eSymH (D.data k) l (jp N'' (fun w => φ (w - hpart y₀)) (x + hpart y₀)) :=
    ((measurePreserving_add_right volume (hpart y₀)).setIntegral_preimage_emb
      (MeasurableEquiv.addRight (hpart y₀)).measurableEmbedding
      (fun y => eSymH (D.data k) l (jp N'' (fun w => φ (w - hpart y₀)) y)) (ball (0 : 𝔼) 4)).symm
  have hS : (fun x : 𝔼 => x + hpart y₀) ⁻¹' ball (0 : 𝔼) 4 ⊆ ball 0 5 := by
    intro x hx
    rw [mem_preimage, mem_ball_zero_iff] at hx
    rw [mem_ball_zero_iff]
    calc ‖x‖ = ‖x + hpart y₀ - hpart y₀‖ := by simp
      _ ≤ ‖x + hpart y₀‖ + ‖hpart y₀‖ := norm_sub_le _ _
      _ < 5 := by linarith
  have hpt : ∀ x ∈ ball (0 : 𝔼) 6, eSymH (D.data k) l
      (jp N'' (fun w => φ (w - hpart y₀)) (x + hpart y₀)) =
      r ^ (2 * l + 2) / r ^ n * densAtAK A (fun d X => eDensH d X l) F σ x := by
    intro x hx
    rw [densAtAK_graph_chart hdim hA hF hr D hD hch hN hx]
    exact (key _).symm
  have hIn : IntegrableOn (densAtAK A (fun d X => eDensH d X l) F σ) (ball (0 : 𝔼) 5) :=
    (((continuousOn_densAtAK (isNatDensAK_eDensH l) hA hF hch.param).mono
      (closedBall_subset_ball (by norm_num))).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  calc ∫ x in ball (0 : 𝔼) 4, eSymH (D.data k) l (jp N'' ψ x)
      = _ := hcongr
    _ = _ := htr
    _ = ∫ x in (fun x : 𝔼 => x + hpart y₀) ⁻¹' ball (0 : 𝔼) 4,
          r ^ (2 * l + 2) / r ^ n * densAtAK A (fun d X => eDensH d X l) F σ x :=
        setIntegral_congr_fun (measurableSet_ball.preimage (measurable_id.add_const _)) fun x hx =>
          hpt x (ball_subset_ball (by norm_num) (hS hx))
    _ = r ^ (2 * l + 2) / r ^ n *
          ∫ x in (fun x : 𝔼 => x + hpart y₀) ⁻¹' ball (0 : 𝔼) 4,
            densAtAK A (fun d X => eDensH d X l) F σ x := integral_const_mul _ _
    _ ≤ r ^ (2 * l + 2) / r ^ n *
          ∫ x in ball (0 : 𝔼) 5, densAtAK A (fun d X => eDensH d X l) F σ x := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hIn ?_ hS.eventuallyLE) hc0
        exact (ae_restrict_iff' measurableSet_ball).2 (Filter.Eventually.of_forall fun x hx =>
          cet_densAtAK_nonneg hA hF hch.param (ball_subset_ball (by norm_num) hx) l)
    _ ≤ r ^ (2 * l + 2) / r ^ n * energyAK atlas A l F (fun _ => 1) :=
        mul_le_mul_of_nonneg_left (cet_integral_densAtAK_le_energyAK atlas hA hF hch.param
          (by norm_num) l) hc0

end Transfer

/-! ### The compact set of admissible low jets -/

section Jets

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

/-- Low-order data with `‖x‖ ≤ 5`, `‖ζ₁‖, ‖ζ₂‖, ‖ζ₃‖ ≤ 1`. -/
def KcetH (n : ℕ) : Set (QH n) :=
  {q | ‖q.1‖ ≤ 5 ∧ ‖q.2.1‖ ≤ 1 ∧ ‖q.2.2.1‖ ≤ 1 ∧ ‖q.2.2.2‖ ≤ 1}

theorem isCompact_KcetH : IsCompact (KcetH n) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · refine IsClosed.inter (isClosed_le (continuous_norm.comp continuous_fst) continuous_const)
      (IsClosed.inter (isClosed_le (continuous_norm.comp (continuous_fst.comp continuous_snd))
        continuous_const) (IsClosed.inter (isClosed_le (continuous_norm.comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))) continuous_const)
        (isClosed_le (continuous_norm.comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd))) continuous_const)))
  · refine (Metric.isBounded_closedBall (x := (0 : QH n)) (r := 5)).subset ?_
    rintro q ⟨h1, h2, h3, h4⟩
    simp only [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    exact ⟨h1, h2.trans (by norm_num), h3.trans (by norm_num), h4.trans (by norm_num)⟩

theorem cet_norm_wPt_sq (q : QH n) : ‖wPt q‖ ^ 2 = ‖q.1‖ ^ 2 + ‖q.2.1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  congr 1
  simp only [wPt, PiLp.toLp_apply, Sum.elim_inl, Sum.elim_inr, Real.norm_eq_abs, sq_abs]
  rw [PiLp.norm_sq_eq_of_L2]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)).symm _ _ fun a => ?_
  have : (Equiv.funUnique (Fin 1) (Fin n)).symm a = ![a] := by
    funext i; fin_cases i; rfl
  rw [this]
  simp

theorem KcetH_subset_UH : KcetH n ⊆ UH n (ball (0 : 𝕎) 10) := by
  rintro q ⟨h1, h2, -, -⟩
  show wPt q ∈ ball (0 : 𝕎) 10
  rw [mem_ball_zero_iff]
  have := cet_norm_wPt_sq q
  nlinarith [norm_nonneg (wPt q), norm_nonneg q.1, norm_nonneg q.2.1]

end Jets

section Bound

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
  {A : AKMfd ι N} {r : ℝ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

/-- **Jet bounds of a normalized graph function from energy bounds** (the hypothesis of
`exists_const_vel_boundAK`).  `R` depends only on the net chart `k`, `c₀, δ, r` and the bounds `E`. -/
theorem exists_const_chart_jet_boundAK [T2Space M] [CompactSpace M] [T2Space N]
    (atlas : IntAtlas (E := 𝔼) M) (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) (hr : 0 < r)
    (D : DarbouxNet n A r) {ε δ c₀ : ℝ} (hD : IsDarbouxNet D ε δ) (hc₀1 : c₀ ≤ 1 / 100)
    (hδ8 : δ ≤ 1 / 8) (k : Fin D.K) (E : ℕ → ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {F : M → N}, IsLagImmAK (n := n) A F →
      (∀ l ≤ 6 + n, energyAK atlas A l F (fun _ => 1) ≤ E l) →
      ∀ {p : M} {y₀ : 𝕎} {σ : 𝔼 → M} {φ : 𝔼 → ℝ}, IsGraphChartAK D k F c₀ δ p y₀ σ φ → φ 0 = 0 →
      (∀ x ∈ ball (0 : 𝔼) 6, ‖jet 3 φ x‖ ≤ 1) → ∀ m ≤ 6, ‖jet m φ 0‖ ≤ R := by
  have hd : IsDarboux (D.data k) (ball (0 : 𝕎) 10) := hD.darboux k
  set Bn : ℕ → ℝ := fun l => r ^ (2 * l + 2) / r ^ n * E l with hBn
  have hex : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (m ≤ 6 → ∀ φ : 𝔼 → ℝ, ContDiff ℝ ∞ φ →
      (∀ x ∈ ball (0 : 𝔼) 5, jp (n + 9) φ x ∈ admSetH n (n + 9) (KcetH n) 4) →
      (∀ l ≤ m + n, ∫ x in ball (0 : 𝔼) 4, eSymH (D.data k) l (jp (n + 9) φ x) ≤ Bn l) →
      ∀ x ∈ ball (0 : 𝔼) 2, ‖jet m φ x‖ ≤ C) := by
    intro m
    by_cases hm : m ≤ 6
    · obtain ⟨C, hC⟩ := exists_const_chart_supH (N := n + 9) hd isCompact_KcetH KcetH_subset_UH 4 m Bn
        (by omega) (by omega)
      exact ⟨max C 0, le_max_right _ _, fun _ φ hφ hadm hE x hx => (hC φ hφ hadm hE x hx).trans
        (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun h => absurd h hm⟩
  choose C hC0 hC using hex
  refine ⟨∑ m ∈ Finset.range 7, C m, Finset.sum_nonneg fun m _ => hC0 m, ?_⟩
  intro F hF hE p y₀ σ φ hch hφ0 hK3 m hm
  obtain ⟨ψ, hψ, hev, hint⟩ := cet_chart_energy_transfer atlas hdim hA hF hr D hD hch hδ8
  have hh8 : ‖hpart y₀‖ ≤ 1 / 8 := (norm_hpart_le y₀).trans (hch.norm_lt.le.trans hδ8)
  have hh2 : hpart y₀ ∈ ball (0 : 𝔼) 2 := by
    rw [mem_ball_zero_iff]; linarith
  have hh5 : hpart y₀ ∈ ball (0 : 𝔼) 5 := ball_subset_ball (by norm_num) hh2
  have hadm : ∀ x ∈ ball (0 : 𝔼) 5, jp (n + 9) ψ x ∈ admSetH n (n + 9) (KcetH n) 4 := by
    intro x hx
    rw [← cb_jp_congr (n + 9) (hev x hx)]
    have hx5 : ‖x‖ < 5 := by simpa using hx
    have hz6 : x - hpart y₀ ∈ ball (0 : 𝔼) 6 := by
      rw [mem_ball_zero_iff]
      calc ‖x - hpart y₀‖ ≤ ‖x‖ + ‖hpart y₀‖ := norm_sub_le _ _
        _ < 6 := by linarith
    have hj : ∀ m', jet m' (fun w => φ (w - hpart y₀)) x = jet m' φ (x - hpart y₀) := fun m' => by
      have := cet_jet_shift_sub φ (hpart y₀) m' (x - hpart y₀)
      rwa [sub_add_cancel] at this
    obtain ⟨-, -, -, -, -, h2, h3⟩ := hch.graph _ hz6
    have hg1 : ‖jet 1 φ (x - hpart y₀)‖ ≤ 1 := by
      rw [cb_norm_jet_one]; linarith [hch.norm_lt, h3]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [lowH_jp_fst]; exact hx5.le
    · show ‖(lowH (jp (n + 9) (fun w => φ (w - hpart y₀)) x) : QH n).2.1‖ ≤ 1
      rw [lowH_jp_one (by omega), hj]; exact hg1
    · show ‖(lowH (jp (n + 9) (fun w => φ (w - hpart y₀)) x) : QH n).2.2.1‖ ≤ 1
      rw [lowH_jp_two (by omega), hj]; linarith
    · show ‖(lowH (jp (n + 9) (fun w => φ (w - hpart y₀)) x) : QH n).2.2.2‖ ≤ 1
      rw [lowH_jp_three (by omega), hj]; exact hK3 _ hz6
    · show ‖jet 0 (fun w => φ (w - hpart y₀)) x‖ ≤ 4
      rw [hj, norm_jet_zero, Real.norm_eq_abs]
      have hb : ∀ y ∈ closedBall (0 : 𝔼) (11 / 2), ‖fderiv ℝ φ y‖ ≤ 1 / 2 := by
        intro y hy
        have hy6 : y ∈ ball (0 : 𝔼) 6 := closedBall_subset_ball (by norm_num) hy
        obtain ⟨-, -, -, -, -, -, hy3⟩ := hch.graph y hy6
        calc ‖fderiv ℝ φ y‖ ≤ ‖gradE φ y‖ := cb_norm_fderiv_le _ _
          _ ≤ δ + 6 * c₀ := hy3
          _ ≤ 1 / 2 := by linarith [hch.norm_lt]
      have hd' : ∀ y ∈ closedBall (0 : 𝔼) (11 / 2), DifferentiableAt ℝ φ y := fun y hy =>
        ((hch.smooth.contDiffAt (isOpen_ball.mem_nhds
          (closedBall_subset_ball (by norm_num) hy))).differentiableAt (by simp))
      have hzc : x - hpart y₀ ∈ closedBall (0 : 𝔼) (11 / 2) := by
        rw [mem_closedBall_zero_iff]
        have := mem_ball_zero_iff.1 hz6
        calc ‖x - hpart y₀‖ ≤ ‖x‖ + ‖hpart y₀‖ := norm_sub_le _ _
          _ ≤ 11 / 2 := by linarith
      have := (convex_closedBall (0 : 𝔼) (11 / 2)).norm_image_sub_le_of_norm_fderiv_le hd' hb
        (mem_closedBall_self (by norm_num)) hzc
      rw [hφ0, sub_zero, sub_zero, Real.norm_eq_abs] at this
      have hzn : ‖x - hpart y₀‖ ≤ 11 / 2 := by simpa using hzc
      nlinarith [norm_nonneg (x - hpart y₀)]
  have henergy : ∀ l ≤ m + n, ∫ x in ball (0 : 𝔼) 4, eSymH (D.data k) l (jp (n + 9) ψ x) ≤ Bn l := by
    intro l hl
    exact (hint l (n + 9) (by omega)).trans
      (mul_le_mul_of_nonneg_left (hE l (by omega)) (by positivity))
  have hb := hC m hm ψ hψ hadm henergy (hpart y₀) hh2
  have hjm : jet m ψ (hpart y₀) = jet m φ 0 := by
    rw [← jet_congr_of_eventuallyEq (hev _ hh5) m]
    simpa using cet_jet_shift_sub φ (hpart y₀) m 0
  rw [hjm] at hb
  exact hb.trans (Finset.single_le_sum (f := C) (fun m _ => hC0 m) (Finset.mem_range.2 (by omega)))

/-- The same for an arbitrary (not normalized) graph chart: the normalized graph function
`φ − φ 0` is again a graph chart, with the jet-3 bound and the jet bounds of `exists_const_vel_boundAK`. -/
theorem exists_const_chart_jet_bound_normAK [T2Space M] [CompactSpace M] [T2Space N]
    (atlas : IntAtlas (E := 𝔼) M) (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) (hr : 0 < r)
    (D : DarbouxNet n A r) {ε δ c₀ : ℝ} (hD : IsDarbouxNet D ε δ) (hc₀1 : c₀ ≤ 1 / 100)
    (hδ8 : δ ≤ 1 / 8) (k : Fin D.K) (E : ℕ → ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {F : M → N}, IsLagImmAK (n := n) A F →
      (∀ l ≤ 6 + n, energyAK atlas A l F (fun _ => 1) ≤ E l) →
      ∀ {p : M} {y₀ : 𝕎} {σ : 𝔼 → M} {φ : 𝔼 → ℝ}, IsGraphChartAK D k F c₀ δ p y₀ σ φ →
      (∀ x ∈ ball (0 : 𝔼) 6, ‖jet 3 φ x‖ ≤ 1) →
      IsGraphChartAK D k F c₀ δ p y₀ σ (fun x => φ x - φ 0) ∧
      (∀ x ∈ ball (0 : 𝔼) 6, ‖jet 3 (fun x => φ x - φ 0) x‖ ≤ 1) ∧
      ∀ m ≤ 6, ‖jet m (fun x => φ x - φ 0) 0‖ ≤ R := by
  obtain ⟨R, hR0, hR⟩ := exists_const_chart_jet_boundAK atlas hdim hA hr D hD hc₀1 hδ8 k E
  refine ⟨R, hR0, fun {F} hF hE {p y₀ σ φ} hch hK3 => ?_⟩
  have hch' := cet_isGraphChartAK_sub_const hch
  have hK3' : ∀ x ∈ ball (0 : 𝔼) 6, ‖jet 3 (fun x => φ x - φ 0) x‖ ≤ 1 := by
    intro x hx
    rw [cet_jet_sub_const_at (hch.smooth.contDiffAt (isOpen_ball.mem_nhds hx)) _ 3 (by norm_num)]
    exact hK3 x hx
  exact ⟨hch', hK3', hR hF hE hch' (by simp) hK3'⟩

end Bound

end CWFlow.AK

/-- info: 'CWFlow.AK.cet_integral_densAtAK_le_energyAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.cet_integral_densAtAK_le_energyAK

/-- info: 'CWFlow.AK.cet_chart_energy_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.cet_chart_energy_transfer

/-- info: 'CWFlow.AK.exists_const_chart_jet_bound_normAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.exists_const_chart_jet_bound_normAK

