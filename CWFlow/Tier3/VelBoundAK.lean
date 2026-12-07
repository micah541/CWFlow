import CWFlow.Tier3.ChartGraphEvolAK
import CWFlow.Tier3.VelBoundH
import CWFlow.Extension.ChartBounds
import CWFlow.Extension.ChartDeriv

/-!
# A bound for the velocity of an immersion in a net chart (tier 3, P14j second half, part 3)

Almost Kähler version of `Extension/VelBound.lean` (`exists_const_vel_bound`). Let `F : M → N` be a Lagrangian
immersion, `σ'` a parametrization, and `(y₀, σ, φ)` a graph chart of `F` in the net chart `(pk, Υ)` centred at
`σ' y` (`GraphChartDataS`, `σ 0 = σ' y`). If the jets `jet m φ 0`, `m ≤ 6`, are bounded by `R` (this is what the
chart sup bound `exists_const_chart_supH`, fed with the chart energies, provides) then the velocity
`velH d X` of the chart expression `X = Υ⁻¹ ∘ chart pk ∘ F ∘ σ'` (`d = scPull (A.d pk) r Υ`) and its derivative are
bounded at `y`: `‖velH d X y‖ ≤ C`, `‖D (velH d X) y v‖ ≤ C ‖D X y v‖`, with `C` depending only on the chart,
`c₀, δ, K₃` and `R` (`exists_const_vel_boundAK`).

The proof is that of tier 1: `X` is, near `y`, a graph `graphH ψ̃` over `τ = hor ∘ X` (`vb_reparamH`), whose velocity
is bounded by `vb_graph_boundH`; the horizontal offset `y₀` is absorbed by translating the graph function,
`y₀ + graphH ψ x = graphH ψ(· − h) (x + h)`, so the constant does not depend on `y₀`.
-/

open Set Function Metric TopologicalSpace
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Matrix Topology Manifold RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

section VelBound

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
  {A : AKMfd ι N}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

theorem hpart_graphH_add {y₀ : 𝕎} (hy₀ : ∀ a, y₀ (Sum.inr a) = 0) (φ : 𝔼 → ℝ) (x : 𝔼) :
    hpartS (y₀ + graphH φ x) = x + hpartS y₀ := by
  ext a
  simp [hpartS, graphH, add_comm]

theorem horC_U0_zero (v : 𝕎) : horC U0 (0 : 𝕎) v = hpartS v := by
  ext a
  rw [horC_U0]
  simp [hpartS]

theorem exists_const_vel_boundAK [FiniteDimensional ℝ 𝕎] (hdim : Fintype.card ι = n + n)
    (hA : IsAKMfd A) {r : ℝ} (hr : 0 < r) {pk : N} {Υ : 𝕎 → 𝕍} (hOK : NetChartOKS A r pk Υ)
    {c₀ K₃ δ : ℝ} (hc₀ : c₀ ≤ 1 / 100) (hδ : δ ≤ 1 / 8) (hK₃ : K₃ ≤ 1) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : M → N}, IsLagImmAK (n := n) A F →
      ∀ {B' : Set 𝔼} {σ' : 𝔼 → M}, IsParam (ide n) B' σ' → ∀ {y : 𝔼}, y ∈ B' →
      ∀ {y₀ : 𝕎} {σ : 𝔼 → M} {φ : 𝔼 → ℝ}, GraphChartDataS pk Υ F c₀ δ y₀ σ φ → σ 0 = σ' y →
      (∀ x ∈ ball (0 : 𝔼) 6, ‖jet 3 φ x‖ ≤ K₃) → (∀ m ≤ 6, ‖jet m φ 0‖ ≤ R) →
      ‖velH (scPull (n := n) (A.d pk) r Υ)
          (fun y' => invFunOn Υ (ball (0 : 𝕎) 10) (chart (EuclideanSpace ℝ ι) pk (F (σ' y')))) y‖ ≤ C ∧
      ∀ v, ‖fderiv ℝ (velH (scPull (n := n) (A.d pk) r Υ)
          (fun y' => invFunOn Υ (ball (0 : 𝕎) 10) (chart (EuclideanSpace ℝ ι) pk (F (σ' y'))))) y v‖ ≤
        C * ‖fderiv ℝ (fun y' => invFunOn Υ (ball (0 : 𝕎) 10)
          (chart (EuclideanSpace ℝ ι) pk (F (σ' y')))) y v‖ := by
  classical
  set d := scPull (n := n) (A.d pk) r Υ with hddef
  have hd : IsDarboux d (ball (0 : 𝕎) 10) := hOK.darboux
  obtain ⟨Cg, hCg0, hCg⟩ := vb_graph_boundH (N := 5) hd le_rfl isCompact_KstdH KstdH_subset_UH
    (max R 1)
  refine ⟨Cg, hCg0, ?_⟩
  intro F hF B' σ' hσ' y hy y₀ σ φ hch hcen hK hjets
  set h := hpartS y₀ with hhdef
  have hy₀n : ‖y₀‖ ≤ 1 / 8 := hch.norm_lt.le.trans hδ
  have hh8 : ‖h‖ ≤ 1 / 8 := (norm_hpartS_le y₀).trans hy₀n
  set X : 𝔼 → 𝕎 := fun y' => invFunOn Υ (ball (0 : 𝕎) 10) (chart (EuclideanSpace ℝ ι) pk (F (σ' y')))
    with hXdef
  -- the global extension of the graph function near the centre
  have h0ball : (0 : 𝔼) ∈ ball (0 : 𝔼) 6 := mem_ball_self (by norm_num)
  obtain ⟨ψ, hψ, hev⟩ := cb_exists_global_eventually isOpen_ball hch.smooth h0ball
  set ψt : 𝔼 → ℝ := fun w => ψ (w - h) - φ 0 with hψt
  have hψtc : ContDiff ℝ ∞ ψt := (hψ.comp (contDiff_id.sub contDiff_const)).sub contDiff_const
  -- the open set where `X` is a Lagrangian immersion
  have hFσ : ContinuousOn (F ∘ σ') B' := hF.continuous.comp_continuousOn hσ'.cont
  have hopen : IsOpen (Υ '' ball (0 : 𝕎) 10) :=
    (exists_smooth_inverse isOpen_ball hOK.smooth hOK.bijective hOK.injOn).1
  have hpo : IsOpen (pieceSet (ι := ι) B' σ' F pk) := isOpen_pieceSet hF.continuous hσ' pk
  have hXc : ContinuousOn (fun y' => chart (EuclideanSpace ℝ ι) pk (F (σ' y')))
      (pieceSet (ι := ι) B' σ' F pk) := by
    refine (continuousOn_extChartAt pk).comp (hFσ.mono inter_subset_left) ?_
    intro z hz; exact hz.2
  set Ω : Set 𝔼 := pieceSet (ι := ι) B' σ' F pk ∩
    (fun y' => chart (EuclideanSpace ℝ ι) pk (F (σ' y'))) ⁻¹' (Υ '' ball (0 : 𝕎) 10) with hΩ
  have hΩo : IsOpen Ω := hXc.isOpen_inter_preimage hpo hopen
  have hX0 : IsLagH (A.d pk) (chart (EuclideanSpace ℝ ι) pk ∘ F ∘ σ') Ω :=
    ia_isLagH_mono (ia_isLagH_param hF hσ' pk) hΩo inter_subset_left
  have hXL : IsLagH d X Ω :=
    isLagH_comp_invS isOpen_ball hOK.smooth hOK.bijective hOK.injOn hX0 (fun z hz => hz.2)
  have hXO : ∀ z ∈ Ω, X z ∈ ball (0 : 𝕎) 10 := fun z hz => (invFunOn_pos hz.2).1
  -- the point `y` and the graph chart
  obtain ⟨hsrc0, hchart0, hball0, -, -⟩ := hch.graph 0 h0ball
  have hyΩ : y ∈ Ω := by
    have : F (σ' y) = F (σ 0) := by rw [hcen]
    refine ⟨⟨hy, ?_⟩, ?_⟩
    · show F (σ' y) ∈ (chart (EuclideanSpace ℝ ι) pk).source
      rw [this]; exact hsrc0
    · show chart (EuclideanSpace ℝ ι) pk (F (σ' y)) ∈ Υ '' ball (0 : 𝕎) 10
      rw [this, hchart0]; exact ⟨_, hball0, rfl⟩
  have hXy : X y = y₀ + graphH φ 0 := by
    show invFunOn Υ (ball (0 : 𝕎) 10) (chart (EuclideanSpace ℝ ι) pk (F (σ' y))) = _
    rw [show F (σ' y) = F (σ 0) by rw [hcen], hchart0]
    exact invFunOn_apply_image hOK.injOn hball0
  -- `X` is a graph over its horizontal part near `y`
  have hXcont : ContinuousAt X y := by
    have := hXL.smooth.continuousOn.continuousAt (hΩo.mem_nhds hyΩ)
    exact this
  have hτc : ContinuousAt (fun z => horC U0 y₀ (X z)) y :=
    (cd_contDiff_horC U0 y₀).continuous.continuousAt.comp hXcont
  have hτ0 : horC U0 y₀ (X y) = 0 := by rw [hXy]; exact horC_graphH _ _ _ |>.trans rfl
  have himg : ∀ᶠ z in 𝓝 y, σ' z ∈ σ '' ball (0 : 𝔼) 6 := by
    refine (hσ'.cont.continuousAt (hσ'.isOpen.mem_nhds hy)).eventually_mem ?_
    exact hch.param.isOpen_image.mem_nhds ⟨0, h0ball, hcen⟩
  have hg0 : ∀ᶠ x in 𝓝 (0 : 𝔼), graphH φ x = graphH ψ x := by
    filter_upwards [hev.eventually_nhds] with x hx using graphH_congr hx
  have hg2 : ∀ᶠ z in 𝓝 y, graphH φ (horC U0 y₀ (X z)) = graphH ψ (horC U0 y₀ (X z)) := by
    have := hτc.tendsto
    rw [hτ0] at this
    exact this.eventually hg0
  have hΩn : ∀ᶠ z in 𝓝 y, z ∈ Ω := hΩo.mem_nhds hyΩ
  have heq : ∀ᶠ z in 𝓝 y, X z = graphH ψt (horC U0 (0 : 𝕎) (X z)) := by
    filter_upwards [himg, hg2, hΩn] with z hz1 hz2 hzΩ
    obtain ⟨x, hx, hxz⟩ := hz1
    obtain ⟨-, hchart, hball, -, -⟩ := hch.graph x hx
    have hXz : X z = y₀ + graphH φ x := by
      show invFunOn Υ (ball (0 : 𝕎) 10) (chart (EuclideanSpace ℝ ι) pk (F (σ' z))) = _
      rw [← hxz, hchart]
      exact invFunOn_apply_image hOK.injOn hball
    have hhx : horC U0 y₀ (X z) = x := by rw [hXz]; exact horC_graphH _ _ _
    rw [hhx] at hz2
    calc X z = y₀ + graphH φ x := hXz
      _ = y₀ + graphH ψ x := by rw [hz2]
      _ = graphH (fun w => ψ (w - h)) (x + h) := graphH_shift hch.hor ψ x
      _ = graphH ψt (x + h) := (graphH_sub_const (fun w => ψ (w - h)) (φ 0) (x + h)).symm
      _ = graphH ψt (horC U0 (0 : 𝕎) (X z)) := by
          rw [hXz, horC_U0_zero, hpart_graphH_add hch.hor]
  -- the jets of the translated graph function at the centre
  have hjetψ : ∀ m : ℕ, 1 ≤ m → jet m ψt h = jet m φ 0 := by
    intro m hm
    have h1 : jet m ψt h = jet m (fun w => ψ (w - h)) h := by
      rw [hψt]
      exact jet_sub_const_at ((hψ.comp (contDiff_id.sub contDiff_const)).contDiffAt) (φ 0) m hm
    rw [h1]
    have := jet_shift_sub ψ h m 0
    rw [zero_add] at this
    rw [this]
    exact (jet_congr_of_eventuallyEq hev m).symm
  have hψ0 : ψt h = 0 := by
    have : ψ (h - h) = φ 0 := by rw [sub_self]; exact hev.eq_of_nhds.symm
    show ψ (h - h) - φ 0 = 0
    rw [this]; ring
  have hjet : ∀ m ≤ 5 + 1, ‖jet m ψt h‖ ≤ max R 1 := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0
      rw [norm_jet_zero, hψ0]
      simp
    · rw [hjetψ m (by omega)]
      exact (hjets m (by omega)).trans (le_max_left _ _)
  obtain ⟨-, -, -, hjetφ2, hgradφ⟩ := hch.graph 0 h0ball
  have hlow : lowH (jp 5 ψt h) ∈ KstdH n := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ‖h‖ ≤ 3
      linarith
    · show ‖(lowH (jp 5 ψt h) : QH n).2.1‖ ≤ 1
      rw [lowH_jp_one (by norm_num), hjetψ 1 le_rfl, cge_norm_jet_one]
      linarith
    · show ‖(lowH (jp 5 ψt h) : QH n).2.2.1‖ ≤ 1
      rw [lowH_jp_two (by norm_num), hjetψ 2 (by norm_num)]
      linarith
    · show ‖(lowH (jp 5 ψt h) : QH n).2.2.2‖ ≤ 2
      rw [lowH_jp_three (by norm_num), hjetψ 3 (by norm_num)]
      linarith [hK 0 h0ball]
  -- reparametrization onto the graph
  obtain ⟨hvel, hτd, hτn, -⟩ := vb_reparamH hd hψtc (X := X) hΩo hXL.smooth hXL.inj hXO hyΩ heq
  have hτy : horC U0 (0 : 𝕎) (X y) = h := by
    rw [hXy, horC_U0_zero, hpart_graphH_add hch.hor, zero_add]
  obtain ⟨hv0, hvd, hvD⟩ := hCg hψtc (x := horC U0 (0 : 𝕎) (X y)) (by rw [hτy]; exact hlow)
    (by rw [hτy]; exact hh8.trans (by have := le_max_right R 1; linarith)) (by rw [hτy]; exact hjet)
  have hvy : velH d X y = velH d (graphH ψt) (horC U0 (0 : 𝕎) (X y)) := hvel.eq_of_nhds
  refine ⟨?_, fun v => ?_⟩
  · rw [hvy]; exact hv0
  · have hfd : fderiv ℝ (velH d X) y = (fderiv ℝ (velH d (graphH ψt)) (horC U0 (0 : 𝕎) (X y))).comp
        (fderiv ℝ (fun z => horC U0 (0 : 𝕎) (X z)) y) := by
      rw [hvel.fderiv_eq]
      exact fderiv_comp y hvd hτd
    rw [hfd, ContinuousLinearMap.comp_apply]
    exact (hvD _).trans (mul_le_mul_of_nonneg_left (hτn v) hCg0)

end VelBound

/-- info: 'CWFlow.AK.exists_const_vel_boundAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_const_vel_boundAK

end CWFlow.AK
