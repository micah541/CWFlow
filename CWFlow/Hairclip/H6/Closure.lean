import CWFlow.Hairclip.H6.Numbers
import CWFlow.Hairclip.H6.TwoArcs

/-!
# WP-7: the H6 closure (D5b), v44 — assembly and headline results

`h6Closure : h6Closure_statement` (`H6/Defs.lean`): under B4 on `[t₁, t]`, (H5), the horizon, the U-fine input
`UFineStrip` and the geometric steps `H6Geom`, every member of the v44 families satisfies, on its whole base,
cone `(0.1016, 0.0707, 0.0718)`, far `(0.0876, 0.1313, 0.1614)`, strictly below `(¼, 0.18, 0.18)` and
`(¼, 0.3, 0.3)` (`h6_strict`). What is proved here: step 1 (Lemma O in every member, arc by arc, at the horizon:
`memberDev_cone/far`) and step 7's arithmetic (`h6_numbers`, `h6_strict`); steps 2–6 are the hypothesis `H6Geom`.

Also: `OBounds.oApriori` (the improved bounds give member B4 back, with a uniform gap) and the
`AI` §2 results `lemmaOArc` (Proposition O3), `lemmaO4_mem`, `lemmaO4_meet`, `noEndMeet_of_faces` (Lemma O4,
Remark Ogap), `arcAt_unique`.
-/

open Set Real MeasureTheory CWFlow.Curve

noncomputable section

namespace CWFlow.Hairclip.H6

open Gauge (Cyl GraphArc graphFn)
open LemmaO (dx HypA)
open Step3

/-- Weakening the constants of `OBounds`. -/
theorem OBounds.mono {F : OFamily} {γ : ℝ × ℝ → ℂ} {t₁ lam1 t σ κ2 κ3 σ' κ2' κ3' : ℝ} {Θ : Set ℝ}
    (h : OBounds F γ t₁ lam1 Θ t σ κ2 κ3) (hσ : σ ≤ σ') (h2 : κ2 ≤ κ2') (h30 : 0 ≤ κ3) (h3 : κ3 ≤ κ3') :
    OBounds F γ t₁ lam1 Θ t σ' κ2' κ3' := by
  intro θc hθ C hC
  obtain ⟨um, up, hJ, hθJ, hb⟩ := h θc hθ C hC
  refine ⟨um, up, hJ, hθJ, fun τ hτ => ?_⟩
  obtain ⟨hp, hi⟩ := hb τ hτ
  exact ⟨fun x hx => ⟨(hp x hx).1.trans hσ, (hp x hx).2.trans h2⟩,
    hi.trans (pow_le_pow_left₀ h30 h3 2)⟩

/-- Bounds with `σ ≤ ¼`, `κ₂, κ₃ ≤ K` give member B4 of the family (the a-priori bounds (A) of Lemma O). -/
theorem OBounds.oApriori {F : OFamily} {γ : ℝ × ℝ → ℂ} {t₁ lam1 t σ κ2 κ3 : ℝ} {Θ : Set ℝ}
    (h : OBounds F γ t₁ lam1 Θ t σ κ2 κ3) (hσ : σ ≤ 1 / 4) (h2 : κ2 ≤ F.K) (h30 : 0 ≤ κ3) (h3 : κ3 ≤ F.K) :
    OApriori F γ t₁ lam1 Θ t := by
  intro θc hθ C hC
  obtain ⟨um, up, hJ, hθJ, hb⟩ := h θc hθ C hC
  refine ⟨um, up, hJ, hθJ, ⟨fun τ hτ x hx => ((hb τ hτ).1 x hx).1.trans hσ,
    fun τ hτ x hx => ((hb τ hτ).1 x hx).2.trans h2, fun τ hτ => (hb τ hτ).2.trans ?_⟩⟩
  exact pow_le_pow_left₀ h30 h3 2

/-- **The H6 closure (D5b), v44.** -/
theorem h6Closure : h6Closure_statement := by
  intro I γ t₁ lam1 abar ϑ₁ θend t strip hγ hsub htt hH h5 hB hU hG
  have dc := memberDev_cone hγ hsub htt hH h5.1 hB.1
  have df := memberDev_far hγ hsub htt hH h5.2 hB.2
  obtain ⟨hc, hf⟩ := hG devC devF 0.10151 0.047685 0.054146 (by norm_num [devC]) (by norm_num [devC])
    (by norm_num [devC]) (by norm_num [devF]) (by norm_num [devF]) (by norm_num [devF]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [devC]) (by norm_num [devF]) h5 dc df hU
  obtain ⟨⟨c1, c2, c3⟩, ⟨f1, f2, f3⟩⟩ := h6_numbers
  exact ⟨hc.mono c1 c2 (Real.sqrt_nonneg _) c3, hf.mono f1 f2 (Real.sqrt_nonneg _) f3⟩

/-- **Strictness with a uniform gap** (step 7, `lemmaO_v32.tex:87`): the constants of `h6Closure` are fixed
numbers strictly below the a-priori constants; margins `×2.46, ×2.54, ×2.50` (cone), `×2.85, ×2.28, ×1.85` (far). -/
theorem h6_strict :
    (0.1016 : ℝ) * 2.46 ≤ 1 / 4 ∧ (0.0707 : ℝ) * 2.54 ≤ coneFam.K ∧ (0.0718 : ℝ) * 2.50 ≤ coneFam.K ∧
      (0.0876 : ℝ) * 2.85 ≤ 1 / 4 ∧ (0.1313 : ℝ) * 2.28 ≤ farFam.K ∧ (0.1614 : ℝ) * 1.85 ≤ farFam.K := by
  norm_num [coneFam, farFam]

/-- The H6 closure returns member B4 (both families) on `[t₁, t]`: the implication step of the bootstrap for B4
(`bootstrap_v44.tex:94`: "U-crude, U-fine, D5a, D5b give B3U, B4 strictly"). -/
theorem h6Closure_B4 {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {t₁ lam1 abar : ℝ} {ϑ₁ : ℝ → ℝ} {θend t : ℝ} {strip : Set ℂ}
    (hγ : IsCDF I γ) (hsub : Icc t₁ t ⊆ I) (htt : t₁ ≤ t) (hH : Horizon lam1 abar t₁ t)
    (h5 : H5 γ t₁ lam1 ϑ₁ θend) (hB : B4 γ t₁ lam1 ϑ₁ θend t)
    (hU : UFineStrip γ t₁ lam1 ϑ₁ t strip 0.10151 0.047685 0.054146) (hG : H6Geom γ t₁ lam1 ϑ₁ θend t strip) :
    B4 γ t₁ lam1 ϑ₁ θend t := by
  obtain ⟨hc, hf⟩ := h6Closure I γ t₁ lam1 abar ϑ₁ θend t strip hγ hsub htt hH h5 hB hU hG
  exact ⟨hc.oApriori (by norm_num) (by norm_num [coneFam]) (by norm_num) (by norm_num [coneFam]),
    hf.oApriori (by norm_num) (by norm_num [farFam]) (by norm_num) (by norm_num [farFam])⟩

end CWFlow.Hairclip.H6

/-- info: 'CWFlow.Hairclip.H6.h6Closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.H6.h6Closure
/-- info: 'CWFlow.Hairclip.H6.h6Closure_B4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.H6.h6Closure_B4
/-- info: 'CWFlow.Hairclip.H6.h6_numbers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.H6.h6_numbers
/-- info: 'CWFlow.Hairclip.H6.h6_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.H6.h6_strict
/-- info: 'CWFlow.Hairclip.H6.lemmaOArc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.H6.lemmaOArc
/-- info: 'CWFlow.Hairclip.H6.memberDev_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.H6.memberDev_cone
/-- info: 'CWFlow.Hairclip.H6.memberDev_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.H6.memberDev_far
/-- info: 'CWFlow.Hairclip.H6.arcAt_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.H6.arcAt_unique
/-- info: 'CWFlow.Hairclip.H6.lemmaO4_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.H6.lemmaO4_mem
/-- info: 'CWFlow.Hairclip.H6.lemmaO4_meet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.H6.lemmaO4_meet
/-- info: 'CWFlow.Hairclip.H6.noEndMeet_of_faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.H6.noEndMeet_of_faces
/-- info: 'CWFlow.Hairclip.H6.OBounds.oApriori' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.H6.OBounds.oApriori
