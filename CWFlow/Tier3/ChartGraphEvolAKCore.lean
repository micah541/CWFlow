import CWFlow.Tier3.ChartGraphEvolAKAux
import CWFlow.Tier3.TimeGraphFlowH

/-!
# A family of Lagrangian immersions in Darboux data, read as a graph evolution (tier 3, P14j second half)

Variable-metric version of `cge_core` of `Extension/ChartGraphEvol.lean`. Let `d` be Darboux data on `O` and
`Y (t, ·)` immersions `ball 0 (23/4) → O` (`IsLagH d`) moving with velocity `κ • velH d Y_t` and graphs over the
horizontal plane through the horizontal offset `y₀` at time `t₀`:
`Y (t₀, x) = y₀ + graphH φ₀ x`. For `t` near `t₀` there are a globally smooth `Ψ` and a reparametrization
`ξ` with `Y_t ∘ ξ_t = y₀ + graphH Ψ_t` on `ball 0 4`, `Ψ_{t₀} = φ₀ − φ₀(0)`, and, with `h = hpartS y₀` and
`Ψ̂_t = Ψ_t(· − h)`,
`∂ₜΨ(t, z) = κ · potSymH d (jp Ψ̂_t (z + h))` for `z ∈ ball 0 4`, while the jets of `Ψ̂_t` at points of
`closedBall 0 3` are `admSetH n N (KstdH n) 4` (`cgeA_core`). The shift `h` moves the base point of the jets so
that the constants only depend on `d`, not on `y₀`.
-/

open Set Metric MeasureTheory
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

theorem graphH_inr_eq (f : 𝔼 → ℝ) (x : 𝔼) (a : Fin n) :
    graphH f x (Sum.inr a) = gradE f x a := by
  simp [graphH, gradE, ebn, eb]

theorem graphH_congr {f g : 𝔼 → ℝ} {x : 𝔼} (h : f =ᶠ[𝓝 x] g) : graphH f x = graphH g x := by
  unfold graphH
  rw [h.fderiv_eq]

theorem graphH_sub_const (f : 𝔼 → ℝ) (c : ℝ) (x : 𝔼) :
    graphH (fun x' => f x' - c) x = graphH f x := by
  unfold graphH
  simp only [fderiv_sub_const]

theorem gradE_eq_of_graphH {f g : 𝔼 → ℝ} {x : 𝔼} (h : graphH f x = graphH g x) :
    gradE f x = gradE g x := by
  ext a
  rw [← graphH_inr_eq, ← graphH_inr_eq, h]

theorem cgeA_core [FiniteDimensional ℝ 𝕎] {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} (hd : IsDarboux d O) (κ : ℝ)
    (N : ℕ) (hN : 4 ≤ N) {y₀ : 𝕎} (hy₀ : ∀ a, y₀ (Sum.inr a) = 0) (hy₀n : ‖y₀‖ ≤ 1 / 8)
    {c₀ K₃ : ℝ} (hc₀ : c₀ ≤ 1 / 100) (hK₃ : K₃ ≤ 1)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) {Y : ℝ × 𝔼 → 𝕎}
    (hY : ContDiffOn ℝ ∞ Y (Ioo a b ×ˢ ball (0 : 𝔼) (23 / 4)))
    (hX : ∀ t ∈ Ioo a b, IsLagH d (fun y => Y (t, y)) (ball (0 : 𝔼) (23 / 4)))
    (hYO : ∀ t ∈ Ioo a b, ∀ y ∈ ball (0 : 𝔼) (23 / 4), Y (t, y) ∈ O)
    (hvel : ∀ t ∈ Ioo a b, ∀ y ∈ ball (0 : 𝔼) (23 / 4),
      HasDerivAt (fun s => Y (s, y)) (κ • velH d (fun y' => Y (t, y')) y) t)
    (hgraph : ∀ y ∈ ball (0 : 𝔼) (23 / 4), horC U0 y₀ (Y (t₀, y)) = y)
    {φ₀ : 𝔼 → ℝ} (hφ₀ : ContDiffOn ℝ ∞ φ₀ (ball (0 : 𝔼) 6))
    (hgr1 : ∀ x ∈ ball (0 : 𝔼) (23 / 4), Y (t₀, x) = y₀ + graphH φ₀ x)
    (hgr2 : ∀ x ∈ ball (0 : 𝔼) 6, ‖jet 2 φ₀ x‖ ≤ c₀ ∧ ‖gradE φ₀ x‖ ≤ 1 / 2)
    (hK : ∀ x ∈ ball (0 : 𝔼) 6, ‖jet 3 φ₀ x‖ ≤ K₃) :
    ∃ δ > 0, Ioo (t₀ - δ) (t₀ + δ) ⊆ Ioo a b ∧
      ∃ (ξ : ℝ × 𝔼 → 𝔼) (Ψ : ℝ × 𝔼 → ℝ),
        ContDiffOn ℝ ∞ Ψ (Ioo (t₀ - δ) (t₀ + δ) ×ˢ (univ : Set 𝔼)) ∧
        ContDiffOn ℝ ∞ ξ (Ioo (t₀ - δ) (t₀ + δ) ×ˢ ball (0 : 𝔼) 5) ∧
        (∀ x ∈ ball (0 : 𝔼) 4, Ψ (t₀, x) = φ₀ x - φ₀ 0) ∧
        (∀ x ∈ ball (0 : 𝔼) 5, ξ (t₀, x) = x) ∧
        (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ w ∈ closedBall (0 : 𝔼) 3,
          jp N (fun y => Ψ (t, y - hpartS y₀)) w ∈ admSetH n N (KstdH n) 4) ∧
        (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ z ∈ ball (0 : 𝔼) 4,
          dt Ψ (t, z) = κ * potSymH d (jp N (fun y => Ψ (t, y - hpartS y₀)) (z + hpartS y₀))) ∧
        ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
          InjOn (fun y => horC U0 y₀ (Y (t, y))) (ball (0 : 𝔼) (11 / 2)) ∧
          (∀ y ∈ ball (0 : 𝔼) (11 / 2),
            Function.Injective (fderiv ℝ (fun y' => horC U0 y₀ (Y (t, y'))) y) ∧
            ‖fderiv ℝ (fun y' => horC U0 y₀ (Y (t, y'))) y - ContinuousLinearMap.id ℝ 𝔼‖ ≤ 1 / 4) ∧
          (∀ x ∈ ball (0 : 𝔼) 5,
            ξ (t, x) ∈ ball (0 : 𝔼) (11 / 2) ∧ horC U0 y₀ (Y (t, ξ (t, x))) = x) ∧
          (∀ x ∈ ball (0 : 𝔼) 4,
            Y (t, ξ (t, x)) = y₀ + graphH (fun x' => Ψ (t, x')) x) ∧
          (∀ y ∈ ball (0 : 𝔼) (11 / 2),
            horC U0 y₀ (Y (t, y)) ∈ ball (0 : 𝔼) 5 → ξ (t, horC U0 y₀ (Y (t, y))) = y) := by
  classical
  obtain ⟨δ₁, hδ₁, hsub, ξ, φ, hξ, hφ, hper⟩ := exists_time_graph_flowH hd κ y₀ ht₀ hY hX hYO hvel
    hgraph (r := 5) (R' := 11 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hT₁o : IsOpen (Ioo (t₀ - δ₁) (t₀ + δ₁)) := isOpen_Ioo
  have ht₀T : t₀ ∈ Ioo (t₀ - δ₁) (t₀ + δ₁) := ⟨by linarith, by linarith⟩
  have hb45 : ball (0 : 𝔼) 4 ⊆ ball (0 : 𝔼) 5 := ball_subset_ball (by norm_num)
  have hb56 : ball (0 : 𝔼) 5 ⊆ ball (0 : 𝔼) 6 := ball_subset_ball (by norm_num)
  have hb5R : ball (0 : 𝔼) 5 ⊆ ball (0 : 𝔼) (23 / 4) := ball_subset_ball (by norm_num)
  have hbR'R : ball (0 : 𝔼) (11 / 2) ⊆ ball (0 : 𝔼) (23 / 4) := ball_subset_ball (by norm_num)
  have hbR6 : ball (0 : 𝔼) (23 / 4) ⊆ ball (0 : 𝔼) 6 := ball_subset_ball (by norm_num)
  -- the relation at `t₀`
  have hξ0 : ∀ x ∈ ball (0 : 𝔼) 5, ξ (t₀, x) = x := by
    intro x hx
    obtain ⟨hmem, hh, -, -⟩ := (hper t₀ ht₀T).2.2.1 x hx
    have := hgraph (ξ (t₀, x)) (hbR'R hmem)
    exact (hh.symm.trans this).symm
  have hgrad0 : ∀ x ∈ ball (0 : 𝔼) 5, gradE (fun x' => φ (t₀, x')) x = gradE φ₀ x := by
    intro x hx
    have h1 := ((hper t₀ ht₀T).2.2.1 x hx).2.2.1
    rw [hξ0 x hx, hgr1 x (hb5R hx)] at h1
    exact gradE_eq_of_graphH (add_left_cancel h1.symm)
  have hφs : ContDiffOn ℝ ∞ (fun x' => φ (t₀, x')) (ball (0 : 𝔼) 5) := tg_slice hφ ht₀T
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = φ (t₀, 0) := ⟨_, rfl⟩
  have heq : ∀ x ∈ ball (0 : 𝔼) 5, φ (t₀, x) = φ₀ x + (c - φ₀ 0) := by
    have := eqOn_ball_of_fderiv_eq (x₀ := (0 : 𝔼)) (R := 5) (φ := fun x' => φ (t₀, x'))
      (ψ := fun x => φ₀ x + (c - φ₀ 0)) (hφs.differentiableOn (by simp))
      (((hφ₀.mono hb56).differentiableOn (by simp)).add_const _)
      (fun x hx => by
        rw [fderiv_add_const]
        exact gr_fderiv_eq_of_gradE (hgrad0 x hx))
      (by show φ (t₀, 0) = φ₀ 0 + (c - φ₀ 0); rw [← hc]; ring)
    exact fun x hx => this hx
  -- the globalized graph function
  obtain ⟨ψ, hψ, hψ1, hψs⟩ := cge_exists_cutoff (n := n)
  have hφ'S : ContDiffOn ℝ ∞ (fun q : ℝ × 𝔼 => φ q - c)
      (Ioo (t₀ - δ₁) (t₀ + δ₁) ×ˢ ball (0 : 𝔼) 5) := hφ.sub contDiffOn_const
  have hΨ : ContDiffOn ℝ ∞ (cge_glue ψ fun q : ℝ × 𝔼 => φ q - c)
      (Ioo (t₀ - δ₁) (t₀ + δ₁) ×ˢ (univ : Set 𝔼)) := cge_contDiffOn_glue hT₁o hψ hψs hφ'S
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : ℝ × 𝔼 → ℝ, Ψ = cge_glue ψ fun q : ℝ × 𝔼 => φ q - c := ⟨_, rfl⟩
  rw [← hΨdef] at hΨ
  have hΨeq : ∀ q : ℝ × 𝔼, q.2 ∈ closedBall (0 : 𝔼) 4 → Ψ q = φ q - c := fun q hq => by
    rw [hΨdef]; exact cge_glue_eq hψ1 hq
  have hΨ0 : ∀ x ∈ ball (0 : 𝔼) 4, Ψ (t₀, x) = φ₀ x - φ₀ 0 := by
    intro x hx
    rw [hΨeq (t₀, x) (ball_subset_closedBall hx), heq x (hb45 hx)]
    ring
  have hΨslice : ∀ t ∈ Ioo (t₀ - δ₁) (t₀ + δ₁), ContDiff ℝ ∞ (fun y => Ψ (t, y)) := fun t ht =>
    contDiff_slice hT₁o hΨ ht
  have hgerm : ∀ t ∈ Ioo (t₀ - δ₁) (t₀ + δ₁), ∀ x ∈ ball (0 : 𝔼) 4,
      (fun y => Ψ (t, y)) =ᶠ[𝓝 x] (fun y => φ (t, y) - c) := by
    intro t ht x hx
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy using
      hΨeq (t, y) (ball_subset_closedBall hy)
  have hgrid : ∀ t ∈ Ioo (t₀ - δ₁) (t₀ + δ₁), ∀ x ∈ ball (0 : 𝔼) 4,
      Y (t, ξ (t, x)) = y₀ + graphH (fun x' => Ψ (t, x')) x := by
    intro t ht x hx
    rw [((hper t ht).2.2.1 x (hb45 hx)).2.2.1, graphH_congr (hgerm t ht x hx),
      graphH_sub_const (fun x' => φ (t, x')) c x]
  -- the time derivative
  have hdt : ∀ t ∈ Ioo (t₀ - δ₁) (t₀ + δ₁), ∀ x ∈ ball (0 : 𝔼) 4,
      dt Ψ (t, x) = κ * potH d (fun y => Y (t, y)) (ξ (t, x)) := by
    intro t ht x hx
    have hdiff : DifferentiableAt ℝ Ψ (t, x) :=
      (hΨ.contDiffAt ((hT₁o.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).differentiableAt
        (by simp)
    have h1 : HasDerivAt (fun s => Ψ (s, x)) (dt Ψ (t, x)) t :=
      tf_hasDerivAt_slice_t hdiff.hasFDerivAt
    have h2 : HasDerivAt (fun s => Ψ (s, x)) (κ * potH d (fun y => Y (t, y)) (ξ (t, x))) t := by
      refine (((hper t ht).2.2.1 x (hb45 hx)).2.2.2.sub_const c).congr_of_eventuallyEq ?_
      filter_upwards [hT₁o.mem_nhds ht] with s hs
      exact hΨeq (s, x) (ball_subset_closedBall hx)
    exact h1.unique h2
  -- the equation
  have heqn : ∀ t ∈ Ioo (t₀ - δ₁) (t₀ + δ₁), ∀ z ∈ ball (0 : 𝔼) 4,
      dt Ψ (t, z) = κ * potSymH d (jp N (fun y => Ψ (t, y - hpartS y₀)) (z + hpartS y₀)) := by
    intro t ht z hz
    have htab : t ∈ Ioo a b := hsub ht
    have hz5 : z ∈ ball (0 : 𝔼) 5 := hb45 hz
    rw [hdt t ht z hz]
    congr 1
    have h1 := potH_slice_graphH hd (hX t htab) (hYO t htab) (tg_slice hξ ht)
      (fun w hw => hbR'R ((hper t ht).2.2.1 w hw).1) (y₀ := y₀)
      (fun w hw => ((hper t ht).2.2.1 w hw).2.1) (φ := fun x' => φ (t, x'))
      (fun w hw => ((hper t ht).2.2.1 w hw).2.2.1) hz5
    rw [h1]
    have h2 : potH d (fun u => y₀ + graphH (fun x' => φ (t, x')) u) z =
        potH d (fun u => y₀ + graphH (fun x' => Ψ (t, x')) u) z := by
      refine potH_congr ?_
      filter_upwards [isOpen_ball.mem_nhds hz] with u hu
      rw [graphH_congr (hgerm t ht u hu), graphH_sub_const (fun x' => φ (t, x')) c u]
    rw [h2]
    refine potH_shift_graphH hd (hΨslice t ht) hy₀ hN ?_
    rw [← hgrid t ht z hz]
    exact hYO t htab _ (hbR'R ((hper t ht).2.2.1 z hz5).1)
  -- admissibility near `t₀`
  have hΨ' : ContDiffOn ℝ ∞ (fun q : ℝ × 𝔼 => Ψ (q.1, q.2 - hpartS y₀))
      (Ioo (t₀ - δ₁) (t₀ + δ₁) ×ˢ (univ : Set 𝔼)) :=
    hΨ.comp (contDiffOn_fst.prodMk (contDiffOn_snd.sub contDiffOn_const)) (fun q hq => ⟨hq.1, mem_univ _⟩)
  have hAopen := isOpen_symbol_slice_dom (N := N) (isOpen_AstdP (n := n) (N := N)) hT₁o hΨ'
  have hh8 : ‖hpartS y₀‖ ≤ 1 / 8 := (norm_hpartS_le y₀).trans hy₀n
  have hW0 : ({t₀} : Set ℝ) ×ˢ closedBall (0 : 𝔼) 3 ⊆
      {q : ℝ × 𝔼 | q ∈ Ioo (t₀ - δ₁) (t₀ + δ₁) ×ˢ (univ : Set 𝔼) ∧
        jp N (fun y => (fun q : ℝ × 𝔼 => Ψ (q.1, q.2 - hpartS y₀)) (q.1, y)) q.2 ∈ AstdP n N} := by
    rintro ⟨t, w⟩ ⟨ht, hw⟩
    have ht' : t = t₀ := ht
    subst ht'
    refine ⟨⟨ht₀T, mem_univ _⟩, ?_⟩
    have hw3 : ‖w‖ ≤ 3 := by simpa using hw
    have hz4 : w - hpartS y₀ ∈ ball (0 : 𝔼) 4 := by
      rw [mem_ball_zero_iff]
      calc ‖w - hpartS y₀‖ ≤ ‖w‖ + ‖hpartS y₀‖ := norm_sub_le _ _
        _ < 4 := by linarith
    have hz4' : w - hpartS y₀ ∈ closedBall (0 : 𝔼) 4 := ball_subset_closedBall hz4
    have hev : (fun y => Ψ (t, y)) =ᶠ[𝓝 (w - hpartS y₀)] (fun v => φ₀ v - φ₀ 0) := by
      filter_upwards [isOpen_ball.mem_nhds hz4] with y hy using hΨ0 y hy
    have hjet : ∀ m : ℕ, jet m (fun y => Ψ (t, y - hpartS y₀)) w =
        jet m (fun v => φ₀ v - φ₀ 0) (w - hpartS y₀) := by
      intro m
      have := jet_shift_sub (fun y => Ψ (t, y)) (hpartS y₀) m (w - hpartS y₀)
      rw [sub_add_cancel] at this
      rw [this]
      exact jet_congr_of_eventuallyEq hev m
    have hb := cgeA_jet_bounds hc₀ hK₃ hφ₀ hgr2 hK (w - hpartS y₀) hz4'
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ‖(lowH (jp N (fun y => Ψ (t, y - hpartS y₀)) w) : QH n).2.1‖ < 1
      rw [lowH_jp_one (by omega), hjet]; exact hb.2.1
    · show ‖(lowH (jp N (fun y => Ψ (t, y - hpartS y₀)) w) : QH n).2.2.1‖ < 1
      rw [lowH_jp_two (by omega), hjet]; exact hb.2.2.1
    · show ‖(lowH (jp N (fun y => Ψ (t, y - hpartS y₀)) w) : QH n).2.2.2‖ < 2
      rw [lowH_jp_three (by omega), hjet]; exact hb.2.2.2
    · show ‖jet 0 (fun y => Ψ (t, y - hpartS y₀)) w‖ < 4
      rw [hjet]; exact hb.1
  obtain ⟨u, v, hu, hv, htu, hSv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := t₀))
    (isCompact_closedBall (0 : 𝔼) 3) hAopen hW0
  obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.1 hu t₀ (htu rfl)
  have hδpos : 0 < min ε δ₁ := lt_min hε hδ₁
  have hTu : Ioo (t₀ - min ε δ₁) (t₀ + min ε δ₁) ⊆ u := fun t ht =>
    hεu (by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [min_le_left ε δ₁, ht.1], by linarith [min_le_left ε δ₁, ht.2]⟩)
  have hTT₁ : Ioo (t₀ - min ε δ₁) (t₀ + min ε δ₁) ⊆ Ioo (t₀ - δ₁) (t₀ + δ₁) :=
    Ioo_subset_Ioo (by linarith [min_le_right ε δ₁]) (by linarith [min_le_right ε δ₁])
  refine ⟨min ε δ₁, hδpos, hTT₁.trans hsub, ξ, Ψ, hΨ.mono (prod_mono hTT₁ subset_rfl),
    hξ.mono (prod_mono hTT₁ subset_rfl), hΨ0, hξ0, fun t ht w hw => ?_,
    fun t ht z hz => heqn t (hTT₁ ht) z hz, fun t ht => ?_⟩
  · have hmem : (t, w) ∈ u ×ˢ v := ⟨hTu ht, hSv hw⟩
    have := (huv hmem).2
    exact AstdP_subset_adm this (by show ‖w‖ ≤ 3; simpa using hw)
  · obtain ⟨hinj', hder, hpos, hleft⟩ := hper t (hTT₁ ht)
    exact ⟨hinj', hder, fun x hx => ⟨(hpos x hx).1, (hpos x hx).2.1⟩,
      fun x hx => hgrid t (hTT₁ ht) x hx, hleft⟩

end CWFlow.AK
