import CWFlow.Hairclip.DefsEnergy
import CWFlow.Hairclip.GSUnique

/-!
# WP-8: `w`, `E`, `E_I`, `Λ` are functions of the curve

`bootstrap_v44.tex:36` (`/home/claude/s1spec/writeup/lemmaU/bulk/fix27_texts_v44/`): "The verifier's
`w = u − α ψ̂₃ − α² ĥ₂` is defined through" the graph function `u` of (GS). (GS) provides `u` on `[−60, 60]` only,
while the energies of `DefsEnergy.lean` take a function on `ℝ`. This file closes that gap
(`writeup/lean_wp/WP8/DEFS_DESIGN.md`, ambiguity A9):

* `Lam_congr`: `Λ` depends only on `w` on the open interval `(−60, 60)` (the `ρ`-integrals live on
  `[0, 32 − σ_tip] ⊂ (−60, 60)`; `v = ζ w′` vanishes for `x ≥ 60` whatever `w` is);
* `LamOf_unique`: two (GS°) witnesses for the same curve and tip parameter give the same `Λ` (by `tipChart_unique`).

The hypothesis `−28 < σ_tip ≤ 32` is implied by the certified enclosure `σ_tip ∈ [−2.2490776515195, −2.2490776505754]`
(a `Numerics` field).
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip

namespace Step3

/-- If `w₁ = w₂` on `(−60, 60)` then `v₁ = v₂` near every `x > −60` (for `x ≥ 60` both vanish). -/
theorem vOf_eventuallyEq {w₁ w₂ : ℝ → ℝ} (h : ∀ x ∈ Ioo (-60 : ℝ) 60, w₁ x = w₂ x) {x : ℝ} (hx : -60 < x) :
    vOf w₁ =ᶠ[𝓝 x] vOf w₂ := by
  filter_upwards [Ioi_mem_nhds hx] with y hy
  rcases lt_or_ge y 60 with h60 | h60
  · have he : w₁ =ᶠ[𝓝 y] w₂ := by
      filter_upwards [Ioo_mem_nhds (show (-60 : ℝ) < y from hy) h60] with z hz
      exact h z hz
    simp only [vOf, he.deriv_eq]
  · rw [vOf_of_ge w₁ h60, vOf_of_ge w₂ h60]

theorem VSq_congr {w₁ w₂ : ℝ → ℝ} (h : ∀ x ∈ Ioo (-60 : ℝ) 60, w₁ x = w₂ x) (j : ℕ) :
    VSq w₁ j = VSq w₂ j := by
  unfold VSq
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le (by norm_num [xIR0, xOR1])] at hx
  have hx' : (-60 : ℝ) < x := by
    have := hx.1
    unfold xIR0 at this
    linarith
  show wW x * iteratedDeriv j (vOf w₁) x ^ 2 = wW x * iteratedDeriv j (vOf w₂) x ^ 2
  rw [(vOf_eventuallyEq h hx').iteratedDeriv_eq j]

theorem shapeRhoSq_congr (S : Shrinker) (h1 : -28 < S.sigmaTip) (h2 : S.sigmaTip ≤ 32) {w₁ w₂ : ℝ → ℝ}
    (h : ∀ x ∈ Ioo (-60 : ℝ) 60, w₁ x = w₂ x) (j : ℕ) : shapeRhoSq S w₁ j = shapeRhoSq S w₂ j := by
  unfold shapeRhoSq normRhoSq
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le (by unfold Shrinker.xChi1; linarith)] at hx
  have hxI : x ∈ Ioo (-60 : ℝ) 60 := by
    have a := hx.1
    have b := hx.2
    unfold Shrinker.xChi1 at b
    exact ⟨by linarith, by linarith⟩
  have he : wTilde S w₁ =ᶠ[𝓝 x] wTilde S w₂ := by
    filter_upwards [Ioo_mem_nhds hxI.1 hxI.2] with z hz
    simp only [wTilde, h z hz]
  show rho x * iteratedDeriv j (wTilde S w₁) x ^ 2 = rho x * iteratedDeriv j (wTilde S w₂) x ^ 2
  rw [he.iteratedDeriv_eq j]

/-- **`Λ` depends only on `w` on `(−60, 60)`.** -/
theorem Lam_congr (S : Shrinker) (h1 : -28 < S.sigmaTip) (h2 : S.sigmaTip ≤ 32) {w₁ w₂ : ℝ → ℝ}
    (h : ∀ x ∈ Ioo (-60 : ℝ) 60, w₁ x = w₂ x) : Lam S w₁ = Lam S w₂ := by
  simp only [Lam, energyE, energyEI, shapeRhoSq_congr S h1 h2 h, VSq_congr h]

/-- **`Λ` is determined by the curve.** Two tip charts of the same curve on `|x| ≤ 60` with the same tip parameter,
one of them with `|k u| < 1` (so: any two witnesses of (GS°) or of (GS)), give the same `Λ` at every amplitude `α`. -/
theorem LamOf_unique (S : Shrinker) (h1 : -28 < S.sigmaTip) (h2 : S.sigmaTip ≤ 32) (D : SlowData) (α : ℝ)
    {c : ℝ → ℂ} {θ₀ : ℝ} {u₁ θ₁ u₂ θ₂ : ℝ → ℝ}
    (hc₁ : IsTipChart S c XS u₁ θ₁) (h₁0 : θ₁ 0 = θ₀) (hk : ∀ x ∈ Icc (-XS) XS, |S.k x * u₁ x| < 1)
    (hc₂ : IsTipChart S c XS u₂ θ₂) (h₂0 : θ₂ 0 = θ₀) :
    LamOf S D α u₁ = LamOf S D α u₂ := by
  refine Lam_congr S h1 h2 fun x hx => ?_
  have hxI : x ∈ Icc (-XS) XS := by
    unfold XS
    exact ⟨hx.1.le, hx.2.le⟩
  simp only [wOf, GSo_unique hc₁ h₁0 hk hc₂ h₂0 x hxI]

/-- info: 'CWFlow.Hairclip.Step3.LamOf_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LamOf_unique

end Step3

end CWFlow.Hairclip
