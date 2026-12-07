import CWFlow.Tier3.PieceFlowAKAux

/-!
# The flow in a graph chart, on the whole persistence interval (tier 3, P14l part a)

Almost Kähler version of `Extension/PieceFlow.lean` (`exists_piece_flow`).  A flow `Φ` (`IsFlowAKM`) with a graph chart
`(k, y₀, σ, φ₀)` of `Φ t₀` whose lift `Y_t = Gmap (Φ t) (D.p k) (D.Υ k) ∘ σ` stays in the net chart
(`GoodSet`) with `horC U0 y₀ ∘ Y_t` `C¹`-close to the identity and small slope on `(t₀, T)` (the conclusion of
`exists_persistAK`) is described on all of `(t₀, T)` by one graph function `φ(t, ·)` over `ball 0 5`
(`exists_piece_flowAK`):

* `Y_t ∘ ξ_t = y₀ + graphH φ_t`, `σ ∘ ξ_t` is a parametrization of the piece of `M` over `ball 0 5`;
* `∂ₜφ = κ · potSymH (D.data k) (jp 4 (φ_t(· − h)) (· + h))`, `h = hpartS y₀`, `κ = ((r²)⁻¹)²`;
* `|∇φ| ≤ 1/2`, `|D²φ| ≤ 2c₀`;
* the horizontal coordinate obeys `∂ₜ χ = horCL U0 (κ • velH (D.data k) Y_t)`.
-/

open Set Function Metric TopologicalSpace
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Matrix Topology Manifold RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

section Main

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
  {A : AKMfd ι N} {r : ℝ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

theorem pfA_continuousOn_Gmap {F : M → N} (hF : Continuous F) {pk : N} {Υ : 𝕎 → 𝕍}
    (hOK : ChartOK (n := n) pk Υ) : ContinuousOn (Gmap F pk Υ) (Wset F pk Υ) := by
  have h1 : ContinuousOn (fun q => chart (EuclideanSpace ℝ ι) pk (F q)) (Wset F pk Υ) :=
    (continuousOn_extChartAt pk).comp hF.continuousOn (fun q hq => hq.1)
  exact hOK.smooth_inv.continuousOn.comp h1 (fun q hq => hq.2)

/-- **The flow in a graph chart on the whole persistence interval** (almost Kähler `exists_piece_flow`). -/
theorem exists_piece_flowAK (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) (hr : 0 < r)
    (D : DarbouxNet n A r) {ε δ c₀ : ℝ} (hD : IsDarbouxNet D ε δ)
    {a T : ℝ} {Φ : ℝ → M → N} (hΦ : IsFlowAKM (n := n) A (Ioo a T) Φ) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a T)
    {k : Fin D.K} {p : M} {y₀ : 𝕎} {σ : 𝔼 → M} {φ₀ : 𝔼 → ℝ}
    (hch : IsGraphChartAK D k (Φ t₀) c₀ δ p y₀ σ φ₀)
    (hgood : ∀ t ∈ Ioo t₀ T, ∀ y ∈ ball (0 : 𝔼) 6,
      (t, y) ∈ GoodSet (Ioo a T) (ball (0 : 𝔼) 6) Φ σ (D.p k) (D.Υ k))
    (hpers : ∀ t ∈ Ioo t₀ T, ∀ y ∈ ball (0 : 𝔼) (11 / 2),
      ‖fderiv ℝ (fun y' => horC U0 y₀ (Gmap (Φ t) (D.p k) (D.Υ k) (σ y'))) y -
        ContinuousLinearMap.id ℝ _‖ ≤ 1 / 8 ∧
      ‖horC U0 y₀ (Gmap (Φ t) (D.p k) (D.Υ k) (σ y)) - y‖ ≤ 1 / 8 ∧
      ‖verC J0 U0 y₀ (Gmap (Φ t) (D.p k) (D.Υ k) (σ y))‖ ≤ 1 / 2 ∧
      ‖slopeZ J0 U0 (fderiv ℝ (fun y' => Gmap (Φ t) (D.p k) (D.Υ k) (σ y')) y)‖ ≤ 2 * c₀) :
    ∃ (ξ : ℝ × 𝔼 → 𝔼) (φ : ℝ × 𝔼 → ℝ),
      ContDiffOn ℝ ∞ φ (Ioo t₀ T ×ˢ ball (0 : 𝔼) 5) ∧
      ∀ t ∈ Ioo t₀ T,
        IsParam (ide n) (ball (0 : 𝔼) 5) (fun x => σ (ξ (t, x))) ∧
        (∀ x ∈ ball (0 : 𝔼) 5,
          ξ (t, x) ∈ ball (0 : 𝔼) (11 / 2) ∧
          horC U0 y₀ (Gmap (Φ t) (D.p k) (D.Υ k) (σ (ξ (t, x)))) = x ∧
          Gmap (Φ t) (D.p k) (D.Υ k) (σ (ξ (t, x))) = y₀ + graphH (fun x' => φ (t, x')) x ∧
          HasDerivAt (fun s => φ (s, x))
            (((r ^ 2)⁻¹) ^ 2 * potSymH (D.data k)
              (jp 4 (fun w => φ (t, w - hpartS y₀)) (x + hpartS y₀))) t ∧
          ‖gradE (fun x' => φ (t, x')) x‖ ≤ 1 / 2 ∧
          ‖jet 2 (fun x' => φ (t, x')) x‖ ≤ 2 * c₀) ∧
        (∀ y ∈ ball (0 : 𝔼) (11 / 2),
          horC U0 y₀ (Gmap (Φ t) (D.p k) (D.Υ k) (σ y)) ∈ ball (0 : 𝔼) 5 →
          ξ (t, horC U0 y₀ (Gmap (Φ t) (D.p k) (D.Υ k) (σ y))) = y ∧
          ∀ c : Fin n, HasDerivAt (fun s => horC U0 y₀ (Gmap (Φ s) (D.p k) (D.Υ k) (σ y)) c)
            (horCL U0 (((r ^ 2)⁻¹) ^ 2 • velH (D.data k)
              (fun y' => Gmap (Φ t) (D.p k) (D.Υ k) (σ y')) y) c) t) := by
  classical
  have hOK := netChartOKS_of_isDarbouxNet D hD k
  have hOKc : ChartOK (n := n) (D.p k) (D.Υ k) := NetProps.chartOK hD k
  have hdar : IsDarboux (D.data k) (ball (0 : 𝕎) 10) := hD.darboux k
  have hT : t₀ < T := ht₀.2
  have hI : Ioo t₀ T ⊆ Ioo a T := Ioo_subset_Ioo_left ht₀.1.le
  have hS : IsOpen (GoodSet (Ioo a T) (ball (0 : 𝔼) 6) Φ σ (D.p k) (D.Υ k)) :=
    isOpen_GoodSet hΦ hch.param hOK
  have hYc : ContDiffOn ℝ ∞ (Yfam Φ σ (D.p k) (D.Υ k))
      (GoodSet (Ioo a T) (ball (0 : 𝔼) 6) Φ σ (D.p k) (D.Υ k)) := cgf_contDiffOn_Y hΦ hch.param hOK
  have hY6 : ContDiffOn ℝ ∞ (Yfam Φ σ (D.p k) (D.Υ k)) (Ioo t₀ T ×ˢ ball (0 : 𝔼) 6) :=
    hYc.mono fun q hq => hgood q.1 hq.1 q.2 hq.2
  have hX : ∀ t ∈ Ioo t₀ T, IsLagH (D.data k) (fun y => Yfam Φ σ (D.p k) (D.Υ k) (t, y))
      (ball (0 : 𝔼) 6) := fun t ht =>
    ia_isLagH_mono (cgf_isLagH_Y hA hΦ hch.param hOK (hI ht)) isOpen_ball
      (fun y hy => hgood t ht y hy)
  have hYO : ∀ t ∈ Ioo t₀ T, ∀ y ∈ ball (0 : 𝔼) 6,
      Yfam Φ σ (D.p k) (D.Υ k) (t, y) ∈ ball (0 : 𝕎) 10 :=
    fun t ht y hy => (psA_Y_spec (hgood t ht y hy)).2.1
  have hvel : ∀ t ∈ Ioo t₀ T, ∀ y ∈ ball (0 : 𝔼) 6,
      HasDerivAt (fun s => Yfam Φ σ (D.p k) (D.Υ k) (s, y))
        (((r ^ 2)⁻¹) ^ 2 • velH (D.data k) (fun y' => Yfam Φ σ (D.p k) (D.Υ k) (t, y')) y) t :=
    fun t ht y hy => cgf_hasDerivAt_Y hdim hA hΦ hch.param hr hOK (hI ht) (hgood t ht y hy)
  obtain ⟨ξ, φ, hξ, hφ, hper⟩ := exists_time_graph_unifH hdar (((r ^ 2)⁻¹) ^ 2) y₀ hT hY6 hX hYO hvel
    (fun t ht y hy => ⟨(hpers t ht y hy).1, (hpers t ht y hy).2.1⟩)
  refine ⟨ξ, φ, hφ, fun t ht => ?_⟩
  obtain ⟨hinj, hpos, hleft⟩ := hper t ht
  have hsm : ContDiffOn ℝ ∞ (fun y => Yfam Φ σ (D.p k) (D.Υ k) (t, y)) (ball (0 : 𝔼) 6) :=
    tg_slice hY6 ht
  have hξt : ContDiffOn ℝ ∞ (fun x => ξ (t, x)) (ball (0 : 𝔼) 5) := tg_slice hξ ht
  have hφt : ContDiffOn ℝ ∞ (fun x => φ (t, x)) (ball (0 : 𝔼) 5) := tg_slice hφ ht
  have h56 : ball (0 : 𝔼) (11 / 2) ⊆ ball (0 : 𝔼) 6 := ball_subset_ball (by norm_num)
  have hS' : PfSlice J0 U0 y₀ (fun y => Yfam Φ σ (D.p k) (D.Υ k) (t, y)) (fun x => ξ (t, x))
      (fun x => φ (t, x)) :=
    { hX := hsm
      hinj := fun y hy => (hX t ht).inj y hy
      hlag := fun y hy u w => lag_J0_of_isLagH hdar (hX t ht) (hYO t ht) hy u w
      hξ := hξt
      hφ := hφt
      pos := fun x hx => ⟨(hpos x hx).1, (hpos x hx).2.1, ((hpos x hx).2.2.1).trans (graphX_J0 y₀ _ x).symm⟩
      left := hleft
      bd := fun y hy => (hpers t ht y hy).1 }
  -- the parametrization
  have hτc : ContinuousOn (fun y => horC U0 y₀ (Yfam Φ σ (D.p k) (D.Υ k) (t, y))) (ball (0 : 𝔼) 6) :=
    (cd_contDiff_horC U0 y₀).continuous.comp_continuousOn hsm.continuousOn
  have hτd : ∀ y ∈ ball (0 : 𝔼) 6,
      DifferentiableAt ℝ (fun y => horC U0 y₀ (Yfam Φ σ (D.p k) (D.Υ k) (t, y))) y := fun y hy =>
    DifferentiableAt.comp (g := horC U0 y₀) (f := fun y => Yfam Φ σ (D.p k) (D.Υ k) (t, y)) y
      (hasFDerivAt_horC (U := U0) (y₀ := y₀) _).differentiableAt (ir_dX isOpen_ball hsm hy)
  have hκc : ContinuousOn (fun q => horC U0 y₀ (Gmap (Φ t) (D.p k) (D.Υ k) q))
      (σ '' ball (0 : 𝔼) 6) := by
    refine (cd_contDiff_horC U0 y₀).continuous.comp_continuousOn
      ((pfA_continuousOn_Gmap (hΦ.imm t (hI ht)).continuous hOKc).mono ?_)
    rintro _ ⟨y, hy, rfl⟩
    have h := hgood t ht y hy
    exact ⟨h.1.2, h.2⟩
  have hpar : IsParam (ide n) (ball (0 : 𝔼) 5) (fun x => σ (ξ (t, x))) :=
    pfA_isParam hch.param hτc hτd hκc (fun y hy => rfl) hξt
      (fun x hx => ⟨(hpos x hx).1, (hpos x hx).2.1⟩) hleft
  refine ⟨hpar, fun x hx => ?_, fun y hy hy5 => ⟨hleft y hy hy5, fun c => ?_⟩⟩
  · obtain ⟨hm, hh, hg, hd⟩ := hpos x hx
    have hmaps : ∀ z ∈ ball (0 : 𝔼) 5, ξ (t, z) ∈ ball (0 : 𝔼) 6 := fun z hz => h56 (hpos z hz).1
    -- the potential
    have e1 : potH (D.data k) (fun y => Yfam Φ σ (D.p k) (D.Υ k) (t, y)) (ξ (t, x)) =
        potH (D.data k) (fun z => y₀ + graphH (fun x' => φ (t, x')) z) x :=
      potH_slice_graphH hdar (hX t ht) (hYO t ht) hξt hmaps (fun z hz => (hpos z hz).2.1)
        (fun z hz => (hpos z hz).2.2.1) hx
    obtain ⟨ψ, hψ, hev⟩ := cb_exists_global_eventually isOpen_ball hφt hx
    have hz : y₀ + graphH ψ x ∈ ball (0 : 𝕎) 10 := by
      rw [← graphH_congr hev, ← hg]
      exact hYO t ht _ (h56 hm)
    have e2 : potH (D.data k) (fun z => y₀ + graphH (fun x' => φ (t, x')) z) x =
        potSymH (D.data k) (jp 4 (fun w => φ (t, w - hpartS y₀)) (x + hpartS y₀)) := by
      have e3 : potH (D.data k) (fun z => y₀ + graphH (fun x' => φ (t, x')) z) x =
          potH (D.data k) (fun z => y₀ + graphH ψ z) x := by
        refine potH_congr ?_
        filter_upwards [hev.eventually_nhds] with u hu
        rw [graphH_congr hu]
      rw [e3, potH_shift_graphH hdar hψ hch.hor (N := 4) le_rfl hz]
      congr 1
      refine cb_jp_congr 4 ?_
      have hT' : Filter.Tendsto (fun w : 𝔼 => w - hpartS y₀) (𝓝 (x + hpartS y₀)) (𝓝 x) := by
        have h0 : Filter.Tendsto (fun w : 𝔼 => w - hpartS y₀) (𝓝 (x + hpartS y₀))
            (𝓝 (x + hpartS y₀ - hpartS y₀)) :=
          (continuous_id.sub continuous_const).tendsto (x + hpartS y₀)
        rwa [add_sub_cancel_right] at h0
      exact hT'.eventually hev.symm
    have hgrad : gradE (fun x' => φ (t, x')) x =
        verC J0 U0 y₀ (Yfam Φ σ (D.p k) (D.Υ k) (t, ξ (t, x))) := by
      rw [hg, ← graphX_J0]
      exact (verC_graphX J0_inner J0_J0 isLagFrame_U0 _ x).symm
    refine ⟨hm, hh, hg, hd.congr_deriv (by rw [e1, e2]), ?_, ?_⟩
    · rw [hgrad]; exact (hpers t ht _ hm).2.2.1.trans (le_of_eq rfl)
    · rw [pf_jet2 J0_inner J0_J0 isLagFrame_U0 hS' hx]
      exact (hpers t ht _ hm).2.2.2
  · have hy6 : y ∈ ball (0 : 𝔼) 6 := h56 hy
    have hv := hvel t ht y hy6
    have h2 := (hasFDerivAt_horC (U := U0) (y₀ := y₀)
      (Yfam Φ σ (D.p k) (D.Υ k) (t, y))).comp_hasDerivAt t hv
    have h3 := (EuclideanSpace.proj c : 𝔼 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h2
    exact h3

end Main

end CWFlow.AK

/-- info: 'CWFlow.AK.exists_piece_flowAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.exists_piece_flowAK
