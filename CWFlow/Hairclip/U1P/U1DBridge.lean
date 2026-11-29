import CWFlow.Hairclip.U1P.U1D
import CWFlow.Hairclip.SAD1.HypT

/-!
# WP-19d: U-1 (d) → `SAHypT.smooth` (the ray-chart regularity field of Proposition A:prop:level, true reading)

Records `writeup/lean_wp/WP19d/`. `SAHypT.smooth` asks `(τ, s) ↦ f(τ, e^s)` jointly `C^∞` on
`[τ₁, τ′] × [ln 14, ln 700]`, where `f = B.f` is the slope of the `BSData` ray chart `B.h` within `[14, Ymax(τ)]`.

* `isCharts_restrict`: WP-9 `IsCharts` on `[14, Ymax]` restricts to `[14, Y]`, `14 < Y ≤ Ymax`.
* `sa_smooth_of_U1d`: if the bootstrap members GS and G hold along the path (`MemGS`, `MemG` of `BSMembers.lean`) for a
  `BSData` whose frame path is the U-1 path, and `700 ≤ Ymax(τ)` (i.e. `λ(τ) ≤ λ₁`), then `SAHypT.smooth` holds.
  On the rectangle `B.f τ y = ∂_y H(τ, y)` for the U-1 (d) chart `H` (`f_eq_pθH`).
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.U1P

open CWFlow.Curve CWFlow.Hairclip Step3 U1

theorem derivWithin_Icc_restrict {g : ℝ → ℝ} {a b c y : ℝ} (hg : DifferentiableOn ℝ g (Icc a b)) (hac : a < c)
    (hcb : c ≤ b) (hy : y ∈ Icc a c) : derivWithin g (Icc a c) y = derivWithin g (Icc a b) y :=
  ((hg y ⟨hy.1, hy.2.trans hcb⟩).hasDerivWithinAt.mono (Icc_subset_Icc_right hcb)).derivWithin
    (uniqueDiffOn_Icc hac y hy)

/-- `IsCharts` on `[14, Ymax]` restricts to `[14, Y]`. -/
theorem isCharts_restrict {S : Shrinker} {c : ℝ → ℂ} {θ₀ Ymax Y : ℝ} {u θ h ϑ : ℝ → ℝ}
    (hc : IsCharts S c θ₀ Ymax u θ h ϑ) (hY : yG0 < Y) (hYm : Y ≤ Ymax) : IsCharts S c θ₀ Y u θ h ϑ := by
  have hsub : Icc yG0 Y ⊆ Icc yG0 Ymax := Icc_subset_Icc_right hYm
  have hr := hc.ray
  have hY0 : yG0 ∈ Icc yG0 Ymax := ⟨le_rfl, hY.le.trans hYm⟩
  have hY1 : Y ∈ Icc yG0 Ymax := ⟨hY.le, hYm⟩
  have hYm1 : Ymax ∈ Icc yG0 Ymax := ⟨hY.le.trans hYm, le_rfl⟩
  refine ⟨hc.tip, hc.tip0, ⟨hr.h_contDiffOn.mono hsub, hr.ϑ_contDiffOn.mono hsub, hr.ϑ_injOn.mono hsub,
    fun y hy => ?_, fun y hy => hr.graph y (hsub hy)⟩, hc.link, ?_⟩
  · rw [derivWithin_Icc_restrict (hr.ϑ_contDiffOn.differentiableOn (by norm_num)) hY hYm hy]
    exact hr.ϑ_deriv_ne y (hsub hy)
  · have hd := hc.dir
    rcases hr.ϑ_contDiffOn.continuousOn.strictMonoOn_of_injOn_Icc' (hY.le.trans hYm) hr.ϑ_injOn with hm | ha
    · have h1 : ϑ yG0 < ϑ Y := hm hY0 hY1 hY
      have h2 : ϑ yG0 < ϑ Ymax := hm hY0 hYm1 (hY.trans_le hYm)
      have : 0 ≤ θ XS - θ 0 := by
        by_contra hn; push Not at hn; nlinarith
      exact mul_nonneg this (by linarith)
    · have h1 : ϑ Y < ϑ yG0 := ha hY0 hY1 hY
      have h2 : ϑ Ymax < ϑ yG0 := ha hY0 hYm1 (hY.trans_le hYm)
      have : θ XS - θ 0 ≤ 0 := by
        by_contra hn; push Not at hn; nlinarith
      exact mul_nonneg_of_nonpos_of_nonpos this (by linarith)

/-- The bootstrap members GS, G at `τ` give the (G)-witness `GRayAt` on `[14, 700]` (if `700 ≤ Ymax(τ)`). -/
theorem gRayAt_of_mem {S : Shrinker} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} {B : BSData} {τ : ℝ}
    (hGS : MemGS S γ θtip B τ) (hG : MemG S γ θtip B τ) (hY : 700 ≤ B.Ymax τ) :
    GRayAt S ((B.P τ).curve γ) θtip 700 (B.uAt τ) (fun x => B.θ (τ, x)) (fun y => B.h (τ, y))
      (fun y => B.ϑ (τ, y)) :=
  ⟨isCharts_restrict hG.1 (by norm_num [yG0]) hY, fun x hx => (hGS.2.2.1 x hx).trans_lt (by norm_num),
    fun x hx => (hGS.2.2.2 x hx).trans_lt (by norm_num)⟩

/-- **Bridge: U-1 (d) ⇒ `SAHypT.smooth`.** -/
theorem sa_smooth_of_U1d {S : Shrinker} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} {t lam xi α : ℝ → ℝ} {τ₁ τ' : ℝ}
    {W : Set (ℝ × ℝ)} {Θr H : ℝ × ℝ → ℝ} (hU : U1dConcl S γ θtip t lam xi α τ₁ τ' 700 W Θr H)
    {B : BSData} (hτ₁ : B.τ₁ = τ₁) (hP : ∀ τ ∈ Icc τ₁ τ', B.P τ = ⟨t τ, lam τ, xi τ, α τ⟩)
    (hY : ∀ τ ∈ Icc τ₁ τ', 700 ≤ B.Ymax τ)
    (hmem : ∀ τ ∈ Icc τ₁ τ', MemGS S γ θtip B τ ∧ MemG S γ θtip B τ) :
    (∀ τ ∈ Icc τ₁ τ', ∀ y ∈ Icc yG0 700, B.f τ y = pθ H (τ, y)) ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2))
        (Icc B.τ₁ τ' ×ˢ Icc (Real.log 14) (Real.log 700)) := by
  have hfeq : ∀ τ ∈ Icc τ₁ τ', ∀ y ∈ Icc yG0 700, B.f τ y = pθ H (τ, y) := by
    intro τ hτ y hy
    have hg := gRayAt_of_mem (hmem τ hτ).1 (hmem τ hτ).2 (hY τ hτ)
    rw [hP τ hτ] at hg
    have huniq := hU.unique τ hτ _ _ _ _ hg
    have hC1 := (hmem τ hτ).2.1.ray.h_contDiffOn
    show derivWithin (fun y => B.h (τ, y)) (Icc yG0 (B.Ymax τ)) y = _
    rw [← derivWithin_Icc_restrict (hC1.differentiableOn (by norm_num)) (by norm_num [yG0]) (hY τ hτ) hy]
    have hW : (τ, y) ∈ W := hU.rect_sub ⟨hτ, hy⟩
    have hd : DifferentiableAt ℝ H (τ, y) :=
      (hU.H_smooth.contDiffAt (hU.W_open.mem_nhds hW)).differentiableAt (by simp)
    have h1 : HasDerivWithinAt (fun z => B.h (τ, z)) (pθ H (τ, y)) (Icc yG0 700) y :=
      (hasDerivAt_pθ hd).hasDerivWithinAt.congr_of_mem (fun z hz => (huniq z hz).1) hy
    exact h1.derivWithin (uniqueDiffOn_Icc (by norm_num [yG0]) y hy)
  refine ⟨hfeq, ?_⟩
  rw [hτ₁]
  have hmaps : MapsTo (fun q : ℝ × ℝ => ((q.1, Real.exp q.2) : ℝ × ℝ))
      (Icc τ₁ τ' ×ˢ Icc (Real.log 14) (Real.log 700)) (Icc τ₁ τ' ×ˢ Icc yG0 700) := by
    rintro ⟨τ, s⟩ ⟨hτ, hs⟩
    refine ⟨hτ, ?_, ?_⟩
    · have := Real.exp_le_exp.2 hs.1; rwa [Real.exp_log (by norm_num)] at this
    · have := Real.exp_le_exp.2 hs.2; rwa [Real.exp_log (by norm_num)] at this
  have hsm : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => pθ H (q.1, Real.exp q.2))
      (Icc τ₁ τ' ×ˢ Icc (Real.log 14) (Real.log 700)) :=
    (contDiffOn_pθ hU.W_open hU.H_smooth).comp (contDiff_fst.prodMk (Real.contDiff_exp.comp contDiff_snd)).contDiffOn
      (fun q hq => hU.rect_sub (hmaps hq))
  exact hsm.congr fun q hq => hfeq q.1 (hmaps hq).1 _ (hmaps hq).2

/-- info: 'CWFlow.Hairclip.U1P.isCharts_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isCharts_restrict

/-- info: 'CWFlow.Hairclip.U1P.sa_smooth_of_U1d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sa_smooth_of_U1d

end CWFlow.Hairclip.U1P
