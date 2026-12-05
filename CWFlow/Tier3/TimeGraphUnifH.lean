import CWFlow.Tier3.TimeGraphFlowH
import CWFlow.Extension.TimeGraphUnif

/-!
# A uniform version of the time graph construction in Darboux data (tier 3, P14j)

Variable-`h` version of `Extension/TimeGraphUnif.lean`. A smooth family `Y_t`, `t ∈ (c, b)`, of Lagrangian
immersions (`IsLagH d`) of the ball of radius `6` into Darboux data, moving by `∂ₜY = κ • velH d Y_t`, whose
horizontal maps `χ_t = horC U0 y₀ ∘ Y_t` are `C¹`-close to the identity on `B_{11/2}` (`‖Dχ − 1‖ ≤ 1/8`,
`‖χ − id‖ ≤ 1/8`) is on all of `(c, b)` the graph over `B_5`: `Y_t ∘ ξ_t = y₀ + graphH φ_t` with
`∂ₜφ = κ * potH d Y_t ∘ ξ_t` (`exists_time_graph_unifH`).
-/

open Set Metric
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Topology RealInnerProductSpace

namespace CWFlow.AK

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

theorem exists_time_graph_unifH [FiniteDimensional ℝ 𝕎] {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎}
    (hd : IsDarboux d O) (κ : ℝ) (y₀ : 𝕎)
    {c b : ℝ} (hcb : c < b) {Y : ℝ × 𝔼 → 𝕎}
    (hY : ContDiffOn ℝ ∞ Y (Ioo c b ×ˢ ball (0 : 𝔼) 6))
    (hX : ∀ t ∈ Ioo c b, IsLagH d (fun y => Y (t, y)) (ball (0 : 𝔼) 6))
    (hYO : ∀ t ∈ Ioo c b, ∀ y ∈ ball (0 : 𝔼) 6, Y (t, y) ∈ O)
    (hvel : ∀ t ∈ Ioo c b, ∀ y ∈ ball (0 : 𝔼) 6,
      HasDerivAt (fun s => Y (s, y)) (κ • velH d (fun y' => Y (t, y')) y) t)
    (hχ : ∀ t ∈ Ioo c b, ∀ y ∈ ball (0 : 𝔼) (11 / 2),
      ‖fderiv ℝ (fun y' => horC U0 y₀ (Y (t, y'))) y - ContinuousLinearMap.id ℝ _‖ ≤ 1 / 8 ∧
      ‖horC U0 y₀ (Y (t, y)) - y‖ ≤ 1 / 8) :
    ∃ (ξ : ℝ × 𝔼 → 𝔼) (φ : ℝ × 𝔼 → ℝ),
      ContDiffOn ℝ ∞ ξ (Ioo c b ×ˢ ball (0 : 𝔼) 5) ∧
      ContDiffOn ℝ ∞ φ (Ioo c b ×ˢ ball (0 : 𝔼) 5) ∧
      ∀ t ∈ Ioo c b,
        InjOn (fun y => horC U0 y₀ (Y (t, y))) (ball (0 : 𝔼) (11 / 2)) ∧
        (∀ x ∈ ball (0 : 𝔼) 5,
          ξ (t, x) ∈ ball (0 : 𝔼) (11 / 2) ∧ horC U0 y₀ (Y (t, ξ (t, x))) = x ∧
          Y (t, ξ (t, x)) = y₀ + graphH (fun x' => φ (t, x')) x ∧
          HasDerivAt (fun s => φ (s, x)) (κ * potH d (fun y => Y (t, y)) (ξ (t, x))) t) ∧
        (∀ y ∈ ball (0 : 𝔼) (11 / 2),
          horC U0 y₀ (Y (t, y)) ∈ ball (0 : 𝔼) 5 → ξ (t, horC U0 y₀ (Y (t, y))) = y) := by
  classical
  have hlag : ∀ t ∈ Ioo c b, ∀ y ∈ ball (0 : 𝔼) 6, ∀ u w,
      ⟪J0 (fderiv ℝ (fun y' => Y (t, y')) y u), fderiv ℝ (fun y' => Y (t, y')) y w⟫ = 0 :=
    fun t ht y hy u w => lag_J0_of_isLagH hd (hX t ht) (hYO t ht) hy u w
  have hhor : ContDiff ℝ ∞ (horC U0 y₀) := by
    have : ContDiff ℝ ∞ (fun v : 𝕎 => horCL U0 (v - y₀)) :=
      (horCL U0).contDiff.comp (contDiff_id.sub contDiff_const)
    exact this
  have hver : ContDiff ℝ ∞ (verC J0 U0 y₀) := by
    have : ContDiff ℝ ∞ (fun v : 𝕎 => verCL J0 U0 (v - y₀)) :=
      (verCL J0 U0).contDiff.comp (contDiff_id.sub contDiff_const)
    exact this
  have hχ' : ContDiffOn ℝ ∞ (fun p : ℝ × 𝔼 => horC U0 y₀ (Y p))
      (Ioo c b ×ˢ ball (0 : 𝔼) 6) := hhor.comp_contDiffOn hY
  obtain ⟨ξ, hξ, hper⟩ := tu_inverse (fun p : ℝ × 𝔼 => horC U0 y₀ (Y p)) hχ' hχ
  have h56 : ball (0 : 𝔼) (11 / 2) ⊆ ball (0 : 𝔼) 6 := ball_subset_ball (by norm_num)
  set S : Set (ℝ × 𝔼) := Ioo c b ×ˢ ball (0 : 𝔼) 5 with hS
  have hSo : IsOpen S := isOpen_Ioo.prod isOpen_ball
  have hmaps : MapsTo (fun p : ℝ × 𝔼 => (p.1, ξ p)) S (Ioo c b ×ˢ ball (0 : 𝔼) 6) := by
    intro p hp
    exact ⟨hp.1, h56 ((hper p.1 hp.1).2.1 p.2 hp.2).1⟩
  set v : ℝ × 𝔼 → 𝔼 := fun p => verC J0 U0 y₀ (Y (p.1, ξ p)) with hv
  have hvC : ContDiffOn ℝ ∞ v S :=
    hver.comp_contDiffOn (hY.comp (contDiffOn_fst.prodMk hξ) hmaps)
  have hdec : ∀ t ∈ Ioo c b, ∀ x ∈ ball (0 : 𝔼) 5,
      Y (t, ξ (t, x)) = y₀ + U0 x + J0 (U0 (v (t, x))) := by
    intro t ht x hx
    have h := decomp_horC_verC (y₀ := y₀) J0_inner J0_J0 isLagFrame_U0 finrank_W (Y (t, ξ (t, x)))
    have h2 : horC U0 y₀ (Y (t, ξ (t, x))) = x := ((hper t ht).2.1 x hx).2
    rw [h2] at h
    exact h
  set φ₀ : ℝ × 𝔼 → ℝ := fun q => ∫ σ in (0 : ℝ)..1, ⟪v (q.1, σ • q.2), q.2⟫ with hφ
  have hφC : ContDiffOn ℝ ∞ φ₀ S := tg_pot_smooth isOpen_Ioo (convex_Ioo _ _) hvC
  have hgrad_all : ∀ t ∈ Ioo c b, ∀ x ∈ ball (0 : 𝔼) 5,
      Y (t, ξ (t, x)) = graphX J0 U0 y₀ (fun x' => φ₀ (t, x')) x := by
    intro t ht x hx
    have hpos := (hper t ht).2.1
    have hvt : ContDiffOn ℝ ∞ (fun x => v (t, x)) (ball (0 : 𝔼) 5) := tg_slice hvC ht
    have hξt : ContDiffOn ℝ ∞ (fun x => ξ (t, x)) (ball (0 : 𝔼) 5) := tg_slice hξ ht
    have hYt : ContDiffOn ℝ ∞ (fun y => Y (t, y)) (ball (0 : 𝔼) 6) := tg_slice hY ht
    have hsym : ∀ x ∈ ball (0 : 𝔼) 5, ∀ a b : 𝔼,
        inner ℝ (fderiv ℝ (fun x => v (t, x)) x a) b =
          inner ℝ a (fderiv ℝ (fun x => v (t, x)) x b) := by
      intro x hx
      have hxi := (hpos x hx).1
      refine tg_symm J0_inner J0_J0 isLagFrame_U0 (y₀ := y₀) (X := fun y => Y (t, y)) (s := fun x => ξ (t, x))
        ?_ ?_ ?_ ?_ ?_
      · exact (hYt.contDiffAt (isOpen_ball.mem_nhds (h56 hxi))).differentiableAt (by simp)
      · exact (hξt.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
      · exact (hvt.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
      · filter_upwards [isOpen_ball.mem_nhds hx] with z hz using hdec t ht z hz
      · exact hlag t ht _ (h56 hxi)
    have hφt : ∀ x ∈ ball (0 : 𝔼) 5,
        HasFDerivAt (fun y => φ₀ (t, y)) (innerSL ℝ (v (t, x))) x := by
      intro x hx
      have := bp_hasFDerivAt_pot (x₀ := (0 : 𝔼)) hvt hsym hx
      have e : (fun y => φ₀ (t, y)) =
          fun y => ∫ σ in (0 : ℝ)..1, inner ℝ (v (t, 0 + σ • (y - 0))) (y - 0) := by
        funext y
        simp [hφ]
      rw [e]
      exact this
    have hgrad : ∀ x ∈ ball (0 : 𝔼) 5, gradE (fun x' => φ₀ (t, x')) x = v (t, x) := by
      intro x hx
      ext c
      show fderiv ℝ (fun x' => φ₀ (t, x')) x (eb c) = v (t, x) c
      rw [(hφt x hx).fderiv]
      simp [eb, EuclideanSpace.inner_single_right]
    rw [hdec t ht x hx]
    simp [graphX, hgrad x hx]
  have hξR : ∀ t ∈ Ioo c b, ∀ x ∈ ball (0 : 𝔼) 5, ξ (t, x) ∈ ball (0 : 𝔼) 6 :=
    fun t ht x hx => h56 ((hper t ht).2.1 x hx).1
  have h0 : ∀ t ∈ Ioo c b, φ₀ (t, 0) = 0 := by
    intro t _
    simp [hφ]
  have hO : IsOpen (Ioo c b ×ˢ ball (0 : 𝔼) 6) := isOpen_Ioo.prod isOpen_ball
  have hPf := tfh_contDiffOn_potH_family hd.toIsAK hO hY
    (fun p hp => ⟨ball (0 : 𝔼) 6, hX p.1 hp.1, hYO p.1 hp.1, hp.2⟩)
  have hPt : ∀ t ∈ Ioo c b, ContDiffOn ℝ ∞
      (fun z => κ * potH d (fun y => Y (t, y)) (ξ (t, z))) (ball (0 : 𝔼) 5) := by
    intro t ht
    have h1 : ContDiffOn ℝ ∞ (fun x => potH d (fun y => Y (t, y)) x) (ball (0 : 𝔼) 6) :=
      tg_slice hPf ht
    exact contDiffOn_const.mul (h1.comp (tg_slice hξ ht) fun z hz => hξR t ht z hz)
  have hdt := tfh_dt_phi (isOpen_Ioo (a := c) (b := b)) hφC hPt
    (fun t ht z hz i => tfh_step1 hd κ hY hX hYO hvel isOpen_Ioo (Subset.refl _) hξ hξR hφC
      hgrad_all ht hz i) h0 (by norm_num : (0 : ℝ) < 5)
  -- the time-dependent constant
  have hp0 : ContDiffOn ℝ ∞ (fun s => κ * potH d (fun y => Y (s, y)) (ξ (s, 0))) (Ioo c b) := by
    have h1a : ContDiffOn ℝ ∞ (fun s : ℝ => ((s, (0 : 𝔼)) : ℝ × 𝔼)) (Ioo c b) :=
      contDiffOn_id.prodMk (contDiffOn_const (c := (0 : 𝔼)))
    have h1b : ContDiffOn ℝ ∞ (fun s : ℝ => ξ (s, 0)) (Ioo c b) :=
      hξ.comp h1a (fun s hs => ⟨hs, mem_ball_self (by norm_num)⟩)
    have h1 : ContDiffOn ℝ ∞ (fun s : ℝ => ((s, ξ (s, 0)) : ℝ × 𝔼)) (Ioo c b) :=
      contDiffOn_id.prodMk h1b
    have hmaps' : MapsTo (fun s : ℝ => ((s, ξ (s, 0)) : ℝ × 𝔼)) (Ioo c b)
        (Ioo c b ×ˢ ball (0 : 𝔼) 6) :=
      fun s hs => ⟨hs, hξR s hs 0 (mem_ball_self (by norm_num))⟩
    have hc := hPf.comp h1 hmaps'
    have hc' : ContDiffOn ℝ ∞ (fun s => potH d (fun y => Y (s, y)) (ξ (s, 0))) (Ioo c b) :=
      hc.congr fun s hs => by simp only [Function.comp_apply]
    exact contDiffOn_const.mul hc'
  have ht₀ : (c + b) / 2 ∈ Ioo c b := ⟨by linarith, by linarith⟩
  obtain ⟨hcd, hcC⟩ := tf_primitive ht₀ hp0
  refine ⟨ξ, fun q => φ₀ q + ∫ s in (c + b) / 2..q.1, κ * potH d (fun y => Y (s, y)) (ξ (s, 0)),
    hξ, ?_, ?_⟩
  · exact hφC.add (hcC.comp contDiffOn_fst (fun q hq => hq.1))
  intro t ht
  obtain ⟨hinj', hpos, hleft⟩ := hper t ht
  refine ⟨hinj', fun x hx => ⟨(hpos x hx).1, (hpos x hx).2, ?_, ?_⟩, hleft⟩
  · rw [hgrad_all t ht x hx, graphX_J0_U0]
    simp only [graphH, fderiv_add_const]
  · have h1 := hdt t ht x hx
    have h2 := h1.add (hcd t ht)
    exact h2.congr_deriv (by ring)

/-- info: 'CWFlow.AK.exists_time_graph_unifH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_time_graph_unifH

end CWFlow.AK
