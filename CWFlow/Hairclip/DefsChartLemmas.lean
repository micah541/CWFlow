import CWFlow.Hairclip.DefsChart

/-!
# WP-8: restriction of the tip chart to a smaller range

The hand-off certificate GS-1 is on `|x| ≤ 60¼` (`GS_lemma_v44.tex:63–67`,
`/home/claude/s1spec/writeup/lemmaU/bulk/fix27_texts_v44/`), while (GS) is posed on `|x| ≤ 60`
(`GS_lemma_v44.tex:34`: "At `τ₁` it is certified on `|x| ≤ 60¼` anyway, so either convention holds at the hand-off").
`GSWith.restrict` is that remark: a tip chart on `|x| ≤ X` restricts to `|x| ≤ X′` for `0 < X′ ≤ X`, with the same
bounds. `GS.of_handoff` applies it to the certified values `6.52·10⁻³`, `0.0542`.
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip

namespace Step3

/-- The one-sided derivative on a smaller interval is the one on the larger interval. -/
theorem derivWithin_Icc_restrict {f : ℝ → ℝ} {X X' : ℝ} (hf : ContDiffOn ℝ 1 f (Icc (-X) X)) (h0 : 0 < X')
    (hX : X' ≤ X) {x : ℝ} (hx : x ∈ Icc (-X') X') :
    derivWithin f (Icc (-X') X') x = derivWithin f (Icc (-X) X) x := by
  have hsub : Icc (-X') X' ⊆ Icc (-X) X := Icc_subset_Icc (by linarith) hX
  have hd : DifferentiableWithinAt ℝ f (Icc (-X) X) x := (hf.differentiableOn (by simp)) x (hsub hx)
  exact (hd.hasDerivWithinAt.mono hsub).derivWithin (uniqueDiffOn_Icc (by linarith) x hx)

theorem IsTipChart.restrict {S : Shrinker} {c : ℝ → ℂ} {X X' : ℝ} {u θ : ℝ → ℝ} (h : IsTipChart S c X u θ)
    (h0 : 0 < X') (hX : X' ≤ X) : IsTipChart S c X' u θ := by
  have hsub : Icc (-X') X' ⊆ Icc (-X) X := Icc_subset_Icc (by linarith) hX
  refine ⟨h.u_contDiffOn.mono hsub, h.θ_contDiffOn.mono hsub, h.θ_injOn.mono hsub, fun x hx => ?_,
    fun x hx => h.graph x (hsub hx)⟩
  rw [derivWithin_Icc_restrict h.θ_contDiffOn h0 hX hx]
  exact h.θ_deriv_ne x (hsub hx)

/-- (GS) on a larger range implies (GS) on a smaller one, with the same bounds (`GS_lemma_v44.tex:34`). -/
theorem GSWith.restrict {S : Shrinker} {c : ℝ → ℂ} {θ₀ X X' c₁ c₂ : ℝ} (h : GSWith S c θ₀ X c₁ c₂)
    (h0 : 0 < X') (hX : X' ≤ X) : GSWith S c θ₀ X' c₁ c₂ := by
  obtain ⟨u, θ, hc, hθ, hk, hu⟩ := h
  have hsub : Icc (-X') X' ⊆ Icc (-X) X := Icc_subset_Icc (by linarith) hX
  refine ⟨u, θ, hc.restrict h0 hX, hθ, fun x hx => hk x (hsub hx), fun x hx => ?_⟩
  rw [derivWithin_Icc_restrict hc.u_contDiffOn h0 hX hx]
  exact hu x (hsub hx)

/-- The hand-off certificate GS-1 (`|x| ≤ 60¼`, `sup |k u| ≤ 6.52·10⁻³`, `sup |u′| ≤ 0.0542`;
`GS_lemma_v44.tex:63–67`, `step3_v44_main.tex:51`) implies (GS). -/
theorem GS.of_handoff {S : Shrinker} {c : ℝ → ℂ} {θ₀ : ℝ} (h : GSWith S c θ₀ 60.25 6.52e-3 0.0542) :
    GS S c θ₀ :=
  (h.restrict (X' := XS) (by norm_num [XS]) (by norm_num [XS])).mono (by norm_num) (by norm_num)

end Step3

end CWFlow.Hairclip
