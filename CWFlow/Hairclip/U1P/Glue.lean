import CWFlow.Hairclip.U1P.Misc
import CWFlow.Hairclip.U1P.U1Main

/-!
# WP-19: glue (P2′) → U-1 (review R_WP19 F-2 (b))

Records `writeup/lean_wp/WP19/`.

* `U1_along_modulation`: along a solution `P` of the modulation ODE in `𝒪` on `[τ₁, τ′]` (one-sided within `Ici τ₁`,
  as (P2′)(b) gives it), Theorem U-1 (stronger form `U1ConclX`) holds for the components `(t, λ, ξ, α)` of `P` and
  `(Aa, Ab, Aβ) = 𝒜`. The hypotheses "`𝒜` `C^∞` on an open set", "path ODE on `[τ₁, τ′]`", "`t ∈ I`, `λ > 0`" and
  "(GS°) at `P(τ)`" of U-1 are **all discharged** ((GS°) because `𝒪 ⊆ 𝒪_GS`).
* `U1_along_maximal`: the same for the maximal solution of (P2′)(b) on every `[τ₁, τ′]`, `τ′ < τ_mod`.
* `maximal_noExt`: the non-extension hypothesis of (P2′)(c) holds for the maximal solution of (P2′)(b).
* `BmodSet_alpha`: `|α| ≤ 5·10⁻⁴` on `𝔅_mod` (the `alphaBound` of `ContSet`, from the validity box).
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.U1P

open CWFlow.Curve CWFlow.Hairclip Step3 U1

/-- **U-1 along a modulation solution** (all U-1 path hypotheses discharged). -/
theorem U1_along_modulation (S : Shrinker) (D : SlowData6) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ)
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) (P : ℝ → P4) (τ₁ τ' : ℝ)
    (hlt : τ₁ < τ')
    (hsol : ∀ τ ∈ Icc τ₁ τ', P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ) :
    ∃ (W : Set (ℝ × ℝ)) (uC : ℝ × ℝ → ℝ), U1ConclX S D.toSlowData5 γ θtip
      (fun Q => AMod S D.toSlowData γ θtip Q 0) (fun Q => AMod S D.toSlowData γ θtip Q 1)
      (fun Q => AMod S D.toSlowData γ θtip Q 2) (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1)
      (fun τ => (P τ).2.2.2) τ₁ τ' W uC := by
  have hf3 := D.f3_cont
  refine U1X_holds S D.toSlowData5 I γ θtip hγ hsym htip (OMod S D.toSlowData I γ θtip) _ _ _
    (OMod_open S D.toSlowData hγ hsym htip hf3) (AMod_smooth S D.toSlowData hγ hsym htip hf3 0)
    (AMod_smooth S D.toSlowData hγ hsym htip hf3 1) (AMod_smooth S D.toSlowData hγ hsym htip hf3 2) _ _ _ _
    τ₁ τ' hlt (fun τ hτ => ?_) (fun τ hτ => (hsol τ hτ).1.1.2.2)
  obtain ⟨hO, hd⟩ := hsol τ hτ
  have hd' : HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Icc τ₁ τ') τ :=
    hd.mono fun z hz => hz.1
  have e1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd'
  have hd2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd'
  have e2 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd2
  have hd3 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd2
  have e3 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ hd3
  have e4 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ hd3
  exact ⟨hO, hO.1.1, hO.1.2.1, e1, e2, e3, e4⟩

/-- **U-1 along the maximal modulation solution** of (P2′)(b), on every `[τ₁, τ′]` with `τ′ < τ_mod`. -/
theorem U1_along_maximal (S : Shrinker) (D : SlowData6) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ)
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) (P : ℝ → P4) (τ₁ : ℝ) (τm : EReal)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm → P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (τ' : ℝ) (hlt : τ₁ < τ') (hτ' : (τ' : EReal) < τm) :
    ∃ (W : Set (ℝ × ℝ)) (uC : ℝ × ℝ → ℝ), U1ConclX S D.toSlowData5 γ θtip
      (fun Q => AMod S D.toSlowData γ θtip Q 0) (fun Q => AMod S D.toSlowData γ θtip Q 1)
      (fun Q => AMod S D.toSlowData γ θtip Q 2) (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1)
      (fun τ => (P τ).2.2.2) τ₁ τ' W uC :=
  U1_along_modulation S D I γ θtip hγ hsym htip P τ₁ τ' hlt fun τ hτ =>
    hsol τ hτ.1 (lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hτ.2) hτ')

/-- **The non-extension hypothesis of (P2′)(c)** for a maximal solution (maximality clause of (P2′)(b)). -/
theorem maximal_noExt {S : Shrinker} {D : Step3.SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    {τ₁ : ℝ} {P₁ : P4} {τm : EReal} {P : ℝ → P4}
    (hmax : ∀ (T : ℝ) (Q : ℝ → P4), τ₁ < T → Q τ₁ = P₁ →
      (∀ τ ∈ Ico τ₁ T, Q τ ∈ OMod S D I γ θtip ∧
        HasDerivWithinAt Q (modField S D γ θtip (Q τ)) (Ici τ₁) τ) →
        (T : EReal) ≤ τm ∧ ∀ τ ∈ Ico τ₁ T, Q τ = P τ)
    {τr : ℝ} (hr : τm = (τr : EReal)) (hlt : τ₁ < τr) (hP1 : P τ₁ = P₁) :
    ¬ ∃ (T : ℝ) (Q : ℝ → P4), τr < T ∧ SolvesOn S D I γ θtip Q τ₁ T ∧ ∀ τ ∈ Ico τ₁ τr, Q τ = P τ := by
  rintro ⟨T, Q, hT, hQ, hQP⟩
  have hQ1 : Q τ₁ = P₁ := (hQP τ₁ ⟨le_rfl, hlt⟩).trans hP1
  have h := (hmax T Q (hlt.trans hT) hQ1 hQ).1
  rw [hr, EReal.coe_le_coe_iff] at h
  linarith

/-- `|α| ≤ 5·10⁻⁴` on `𝔅_mod` (`ContSet.alphaBound`). -/
theorem BmodSet_alpha {S : Shrinker} {D : Step3.SlowData} {γ : ℝ × ℝ → ℂ} {θtip Λbar : ℝ} {P : P4}
    (h : P ∈ BmodSet S D γ θtip Λbar) : |P.2.2.2| ≤ 5e-4 := h.2.1.alpha

/-- info: 'CWFlow.Hairclip.U1P.U1_along_maximal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms U1_along_maximal

/-- info: 'CWFlow.Hairclip.U1P.maximal_noExt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms maximal_noExt

end CWFlow.Hairclip.U1P
