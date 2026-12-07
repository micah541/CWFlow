import CWFlow.Tier3.ChartGraphEvolAKFamily
import CWFlow.Tier3.GraphRadiusAKSlope

/-!
# A flow of Lagrangian immersions in an almost Kähler manifold, read in a graph chart, is a graph evolution
(tier 3, P14j second half, part 1)

Almost Kähler version of `Extension/ChartGraphEvol.lean`. A flow `Φ` (`IsFlowAKM`) is read in a graph chart taken
at time `t₀`: the net chart `(pk, Υ)` at scale `r` (`NetChartOKS`) and a graph chart `(y₀, σ, φ₀)` of `Φ t₀`
(`GraphChartDataS`: `chart pk (Φ t₀ (σ x)) = Υ (y₀ + graphH φ₀ x)` on `ball 0 6`, horizontal offset `y₀`, small
`‖jet 2 φ₀‖`, `‖∇φ₀‖`). For `t` near `t₀` the family `Y t = Υ⁻¹ ∘ chart pk ∘ Φ t ∘ σ` solves
`∂ₜ Y = κ • velH d Y` with `d = scPull (A.d pk) r Υ`, `κ = ((r²)⁻¹)²`, so (`cgeA_core`) it is a graph evolution:

* `exists_chart_graphEvolAK`: with `h = hpartS y₀`, the shifted and time rescaled graph function
  `(s, w) ↦ Ψ (t₀ + s/κ, w − h)` is a `GraphEvolH d N' (KstdH n) 4 3` (equation `∂ₛ = potSymH d (jp ·)`), the
  reparametrization `ξ` is smooth with `Y t (ξ t x) = y₀ + graphH Ψ_t x` on `ball 0 4`, etc.

Because of the `Jv` name clash between `AK/Decomp.lean` and `Tier3/LagFrame.lean` this file cannot import
`GraphChartAK`/`DarbouxNet`; `GraphChartDataS` and `NetChartOKS` are their fields for one chart
(`IsGraphChartAK ⇒ GraphChartDataS`, `IsDarbouxNet ⇒ NetChartOKS`, see `notes/PLAN.md`).
-/

open Set Function Metric TopologicalSpace
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Matrix Topology Manifold RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

section Rescale

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

theorem dt_eq_of_hasDerivAt {Φ : ℝ × 𝔼 → ℝ} {t : ℝ} {w : 𝔼} {v : ℝ}
    (hΦ : DifferentiableAt ℝ Φ (t, w)) (h : HasDerivAt (fun s => Φ (s, w)) v t) : dt Φ (t, w) = v :=
  (tf_hasDerivAt_slice_t hΦ.hasFDerivAt).unique h

/-- Time rescaling of a graph evolution with speed `κ`. -/
theorem graphEvolH_rescale {d : AKData (Fin n ⊕ Fin n)} {N : ℕ} {K : Set (QH n)} {B R : ℝ}
    {κ t₀ : ℝ} (hκ : 0 < κ) {T : Set ℝ} (hT : IsOpen T) {Ψ : ℝ × 𝔼 → ℝ}
    (hsm : ContDiffOn ℝ ∞ Ψ (T ×ˢ (univ : Set 𝔼)))
    (hadm : ∀ t ∈ T, ∀ w ∈ ball (0 : 𝔼) R, jp N (fun y => Ψ (t, y)) w ∈ admSetH n N K B)
    (heqn : ∀ t ∈ T, ∀ w ∈ ball (0 : 𝔼) R,
      dt Ψ (t, w) = κ * potSymH d (jp N (fun y => Ψ (t, y)) w)) :
    GraphEvolH d N K B R ((fun s => t₀ + s / κ) ⁻¹' T) (fun q => Ψ (t₀ + q.1 / κ, q.2)) := by
  have hcont : Continuous fun s : ℝ => t₀ + s / κ := by fun_prop
  have hlin : ContDiff ℝ ∞ fun s : ℝ => t₀ + s / κ := by fun_prop
  refine ⟨hT.preimage hcont, ?_, fun s hs w hw => hadm _ hs w hw, fun s hs w hw => ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × 𝔼 => ((t₀ + q.1 / κ, q.2) : ℝ × 𝔼))
        (((fun s => t₀ + s / κ) ⁻¹' T) ×ˢ (univ : Set 𝔼)) :=
      ((hlin.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
    exact hsm.comp h1 (fun q hq => ⟨hq.1, mem_univ _⟩)
  · have hsT : t₀ + s / κ ∈ T := hs
    have hdiff : DifferentiableAt ℝ Ψ (t₀ + s / κ, w) :=
      ((hsm.contDiffAt ((hT.prod isOpen_univ).mem_nhds ⟨hsT, mem_univ w⟩)).differentiableAt (by simp))
    have h1 : HasDerivAt (fun τ => Ψ (τ, w)) (dt Ψ (t₀ + s / κ, w)) (t₀ + s / κ) :=
      tf_hasDerivAt_slice_t hdiff.hasFDerivAt
    have hl : HasDerivAt (fun s' : ℝ => t₀ + s' / κ) (1 / κ) s := by
      have := ((hasDerivAt_id s).div_const κ).const_add t₀
      simpa using this
    have h2 := HasDerivAt.comp s h1 hl
    have hdiff' : DifferentiableAt ℝ (fun q : ℝ × 𝔼 => Ψ (t₀ + q.1 / κ, q.2)) (s, w) := by
      have hh : DifferentiableAt ℝ (fun q : ℝ × 𝔼 => ((t₀ + q.1 / κ, q.2) : ℝ × 𝔼)) (s, w) :=
        by fun_prop
      exact DifferentiableAt.comp (g := Ψ) (s, w) hdiff hh
    have h3 := dt_eq_of_hasDerivAt hdiff' h2
    have h4 := heqn _ hsT w hw
    show dt (fun q : ℝ × 𝔼 => Ψ (t₀ + q.1 / κ, q.2)) (s, w) = _
    rw [h3]
    rw [h4]
    field_simp

theorem dt_shift {Ψ : ℝ × 𝔼 → ℝ} {T : Set ℝ} (hT : IsOpen T) (hsm : ContDiffOn ℝ ∞ Ψ (T ×ˢ (univ : Set 𝔼)))
    (h : 𝔼) {t : ℝ} (ht : t ∈ T) (w : 𝔼) :
    dt (fun q : ℝ × 𝔼 => Ψ (q.1, q.2 - h)) (t, w) = dt Ψ (t, w - h) := by
  have hdiff : DifferentiableAt ℝ Ψ (t, w - h) :=
    ((hsm.contDiffAt ((hT.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)).differentiableAt (by simp))
  have h1 : HasDerivAt (fun s => Ψ (s, w - h)) (dt Ψ (t, w - h)) t :=
    tf_hasDerivAt_slice_t hdiff.hasFDerivAt
  have hh : DifferentiableAt ℝ (fun q : ℝ × 𝔼 => ((q.1, q.2 - h) : ℝ × 𝔼)) (t, w) :=
    by fun_prop
  have hdiff' : DifferentiableAt ℝ (fun q : ℝ × 𝔼 => Ψ (q.1, q.2 - h)) (t, w) :=
    DifferentiableAt.comp (g := Ψ) (t, w) hdiff hh
  exact dt_eq_of_hasDerivAt hdiff' h1

end Rescale

section Chart

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  {A : AKMfd ι N}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

/-- The fields of `IsGraphChartAK D k F c₀ δ p y₀ σ φ` used for the evolution, with `pk = D.p k`, `Υ = D.Υ k`. -/
structure GraphChartDataS (pk : N) (Υ : 𝕎 → 𝕍) (F : M → N) (c₀ δ : ℝ) (y₀ : 𝕎)
    (σ : 𝔼 → M) (φ : 𝔼 → ℝ) : Prop where
  norm_lt : ‖y₀‖ < δ
  hor : ∀ a, y₀ (Sum.inr a) = 0
  param : IsParam (ide n) (ball (0 : 𝔼) 6) σ
  smooth : ContDiffOn ℝ ∞ φ (ball (0 : 𝔼) 6)
  graph : ∀ x ∈ ball (0 : 𝔼) 6,
    F (σ x) ∈ (chart (EuclideanSpace ℝ ι) pk).source ∧
    chart (EuclideanSpace ℝ ι) pk (F (σ x)) = Υ (y₀ + graphH φ x) ∧
    y₀ + graphH φ x ∈ ball (0 : 𝕎) 10 ∧
    ‖jet 2 φ x‖ ≤ c₀ ∧ ‖gradE φ x‖ ≤ δ + 6 * c₀

theorem horC_graphH (y₀ : 𝕎) (φ : 𝔼 → ℝ) (x : 𝔼) : horC U0 y₀ (y₀ + graphH φ x) = x := by
  ext a
  rw [horC_U0]
  simp [graphH]

/-- **A flow read in a graph chart is a graph evolution.** -/
theorem exists_chart_graphEvolAK [FiniteDimensional ℝ 𝕎]
    (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) {r : ℝ} (hr : 0 < r) {pk : N} {Υ : 𝕎 → 𝕍}
    (hOK : NetChartOKS A r pk Υ) (N' : ℕ) (hN : 4 ≤ N')
    {c₀ K₃ δ : ℝ} (hc₀ : c₀ ≤ 1 / 100) (hδ : δ ≤ 1 / 8) (hK₃ : K₃ ≤ 1)
    {I : Set ℝ} {Φ : ℝ → M → N} (hΦ : IsFlowAKM (n := n) A I Φ) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    {y₀ : 𝕎} {σ : 𝔼 → M} {φ₀ : 𝔼 → ℝ} (hch : GraphChartDataS pk Υ (Φ t₀) c₀ δ y₀ σ φ₀)
    (hK : ∀ x ∈ ball (0 : 𝔼) 6, ‖jet 3 φ₀ x‖ ≤ K₃) :
    ∃ ε > 0, Ioo (t₀ - ε) (t₀ + ε) ⊆ I ∧
      (∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), ∀ y ∈ ball (0 : 𝔼) (23 / 4),
        (t, y) ∈ GoodSet I (ball (0 : 𝔼) 6) Φ σ pk Υ) ∧
      ∃ (ξ : ℝ × 𝔼 → 𝔼) (Ψ : ℝ × 𝔼 → ℝ),
        GraphEvolH (scPull (n := n) (A.d pk) r Υ) N' (KstdH n) 4 3
          ((fun s => t₀ + s / ((r ^ 2)⁻¹) ^ 2) ⁻¹' Ioo (t₀ - ε) (t₀ + ε))
          (fun q => Ψ (t₀ + q.1 / ((r ^ 2)⁻¹) ^ 2, q.2 - hpartS y₀)) ∧
        ContDiffOn ℝ ∞ Ψ (Ioo (t₀ - ε) (t₀ + ε) ×ˢ (univ : Set 𝔼)) ∧
        ContDiffOn ℝ ∞ ξ (Ioo (t₀ - ε) (t₀ + ε) ×ˢ ball (0 : 𝔼) 5) ∧
        (∀ x ∈ ball (0 : 𝔼) 4, Ψ (t₀, x) = φ₀ x - φ₀ 0) ∧
        (∀ x ∈ ball (0 : 𝔼) 5, ξ (t₀, x) = x) ∧
        ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
          InjOn (fun y => horC U0 y₀ (Yfam Φ σ pk Υ (t, y))) (ball (0 : 𝔼) (11 / 2)) ∧
          (∀ y ∈ ball (0 : 𝔼) (11 / 2),
            Function.Injective (fderiv ℝ (fun y' => horC U0 y₀ (Yfam Φ σ pk Υ (t, y'))) y) ∧
            ‖fderiv ℝ (fun y' => horC U0 y₀ (Yfam Φ σ pk Υ (t, y'))) y -
              ContinuousLinearMap.id ℝ 𝔼‖ ≤ 1 / 4) ∧
          (∀ x ∈ ball (0 : 𝔼) 5,
            ξ (t, x) ∈ ball (0 : 𝔼) (11 / 2) ∧
              horC U0 y₀ (Yfam Φ σ pk Υ (t, ξ (t, x))) = x) ∧
          (∀ x ∈ ball (0 : 𝔼) 4,
            Yfam Φ σ pk Υ (t, ξ (t, x)) = y₀ + graphH (fun x' => Ψ (t, x')) x) ∧
          (∀ y ∈ ball (0 : 𝔼) (11 / 2),
            horC U0 y₀ (Yfam Φ σ pk Υ (t, y)) ∈ ball (0 : 𝔼) 5 →
              ξ (t, horC U0 y₀ (Yfam Φ σ pk Υ (t, y))) = y) := by
  classical
  set κ : ℝ := ((r ^ 2)⁻¹) ^ 2 with hκdef
  have hκ : 0 < κ := by positivity
  have hGo := isOpen_GoodSet hΦ hch.param hOK (r := r) (p := pk) (Υ := Υ)
  -- the graph chart lies in the good set at `t₀`
  have hW0 : ({t₀} : Set ℝ) ×ˢ closedBall (0 : 𝔼) (23 / 4) ⊆ GoodSet I (ball (0 : 𝔼) 6) Φ σ pk Υ := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    have ht' : t = t₀ := ht
    subst ht'
    have hy6 : y ∈ ball (0 : 𝔼) 6 := closedBall_subset_ball (by norm_num) hy
    obtain ⟨hsrc, hchart, hball, -, -⟩ := hch.graph y hy6
    refine ⟨⟨⟨ht₀, hy6⟩, hsrc⟩, ?_⟩
    show chart (EuclideanSpace ℝ ι) pk (Φ t (σ y)) ∈ Υ '' ball (0 : 𝕎) 10
    rw [hchart]
    exact ⟨_, hball, rfl⟩
  obtain ⟨u, v, hu, hv, htu, hSv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := t₀))
    (isCompact_closedBall (0 : 𝔼) (23 / 4)) hGo hW0
  obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.1 hu t₀ (htu rfl)
  have hTu : Ioo (t₀ - ε) (t₀ + ε) ⊆ u := fun t ht =>
    hεu (by
      rw [Real.ball_eq_Ioo]
      exact ⟨ht.1, ht.2⟩)
  have hgood : ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), ∀ y ∈ ball (0 : 𝔼) (23 / 4),
      (t, y) ∈ GoodSet I (ball (0 : 𝔼) 6) Φ σ pk Υ := fun t ht y hy =>
    huv ⟨hTu ht, hSv (ball_subset_closedBall hy)⟩
  have hεI : Ioo (t₀ - ε) (t₀ + ε) ⊆ I := fun t ht =>
    (hgood t ht 0 (mem_ball_self (by norm_num))).1.1.1
  have ht₀ε : t₀ ∈ Ioo (t₀ - ε) (t₀ + ε) := ⟨by linarith, by linarith⟩
  -- the hypotheses of the flat core
  have hy₀n : ‖y₀‖ ≤ 1 / 8 := hch.norm_lt.le.trans hδ
  have hb236 : ball (0 : 𝔼) (23 / 4) ⊆ ball (0 : 𝔼) 6 := ball_subset_ball (by norm_num)
  have hY : ContDiffOn ℝ ∞ (Yfam Φ σ pk Υ) (Ioo (t₀ - ε) (t₀ + ε) ×ˢ ball (0 : 𝔼) (23 / 4)) :=
    (cgf_contDiffOn_Y hΦ hch.param hOK).mono fun q hq => hgood q.1 hq.1 q.2 hq.2
  have hX : ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
      IsLagH (scPull (n := n) (A.d pk) r Υ) (fun y => Yfam Φ σ pk Υ (t, y)) (ball (0 : 𝔼) (23 / 4)) :=
    fun t ht => ia_isLagH_mono (cgf_isLagH_Y hA hΦ hch.param hOK (hεI ht)) isOpen_ball
      (fun y hy => hgood t ht y hy)
  have hYO : ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), ∀ y ∈ ball (0 : 𝔼) (23 / 4),
      Yfam Φ σ pk Υ (t, y) ∈ ball (0 : 𝕎) 10 := fun t ht y hy =>
    (invFunOn_pos (hgood t ht y hy).2).1
  have hvel : ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), ∀ y ∈ ball (0 : 𝔼) (23 / 4),
      HasDerivAt (fun s => Yfam Φ σ pk Υ (s, y))
        (κ • velH (scPull (n := n) (A.d pk) r Υ) (fun y' => Yfam Φ σ pk Υ (t, y')) y) t :=
    fun t ht y hy => cgf_hasDerivAt_Y hdim hA hΦ hch.param hr hOK (hεI ht) (hgood t ht y hy)
  have hY0 : ∀ y ∈ ball (0 : 𝔼) 6, Yfam Φ σ pk Υ (t₀, y) = y₀ + graphH φ₀ y := by
    intro y hy
    obtain ⟨-, hchart, hball, -, -⟩ := hch.graph y hy
    show invFunOn Υ (ball (0 : 𝕎) 10) (chart (EuclideanSpace ℝ ι) pk (Φ t₀ (σ y))) = _
    rw [hchart]
    exact invFunOn_apply_image hOK.injOn hball
  obtain ⟨δ', hδ', hsub, ξ, Ψ, hΨ, hξ, hΨ0, hξ0, hadm, heqn, hper⟩ := cgeA_core
    (hOK.darboux) κ N' hN hch.hor hy₀n hc₀ hK₃ ht₀ε hY hX hYO hvel
    (fun y hy => by rw [hY0 y (hb236 hy)]; exact horC_graphH _ _ _)
    hch.smooth (fun x hx => hY0 x (hb236 hx))
    (fun x hx => ⟨(hch.graph x hx).2.2.2.1, by
      have := (hch.graph x hx).2.2.2.2
      linarith⟩) hK
  have hTT : Ioo (t₀ - δ') (t₀ + δ') ⊆ Ioo (t₀ - ε) (t₀ + ε) := hsub
  refine ⟨δ', hδ', (hTT.trans hεI), fun t ht y hy => hgood t (hTT ht) y hy, ξ, Ψ, ?_, hΨ, hξ, hΨ0, hξ0,
    fun t ht => ?_⟩
  · have hTo : IsOpen (Ioo (t₀ - δ') (t₀ + δ')) := isOpen_Ioo
    have hΨ' : ContDiffOn ℝ ∞ (fun q : ℝ × 𝔼 => Ψ (q.1, q.2 - hpartS y₀))
        (Ioo (t₀ - δ') (t₀ + δ') ×ˢ (univ : Set 𝔼)) :=
      hΨ.comp (contDiffOn_fst.prodMk (contDiffOn_snd.sub contDiffOn_const))
        (fun q hq => ⟨hq.1, mem_univ _⟩)
    have hh8 : ‖hpartS y₀‖ ≤ 1 / 8 := (norm_hpartS_le y₀).trans hy₀n
    refine graphEvolH_rescale hκ hTo hΨ' (fun t ht w hw => hadm t ht w (ball_subset_closedBall hw))
      (fun t ht w hw => ?_)
    rw [dt_shift hTo hΨ _ ht w]
    have hz : w - hpartS y₀ ∈ ball (0 : 𝔼) 4 := by
      rw [mem_ball_zero_iff] at hw ⊢
      calc ‖w - hpartS y₀‖ ≤ ‖w‖ + ‖hpartS y₀‖ := norm_sub_le _ _
        _ < 4 := by linarith
    have := heqn t ht _ hz
    rwa [sub_add_cancel] at this
  · exact hper t ht

end Chart

/-- info: 'CWFlow.AK.exists_chart_graphEvolAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_chart_graphEvolAK

end CWFlow.AK
