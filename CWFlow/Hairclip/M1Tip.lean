import CWFlow.Hairclip.M1TipArc
import CWFlow.Hairclip.RescaledFrame

/-!
# WP-11 (b): the tip arc with the paper's numbers, in physical variables

`author_items/author_items.tex` Theorem 9 (b) (`:194`) and inputs (S2), (S3) (`:203–205`); `M1_REPORT_v2.md` F-2,
F-7. Numbers: the turning `6.782 = 6.8642 − 0.0819`, the length `20.53 ≥ 2·10.2491·1.00138`, the radius `13.2`.

* `Hairclip.Num.TipS S`: the certified facts about `S₁` used here, as fields about `Shrinker` data (the WP-13
  structure `Num.Tip` has the same four numbers as bare reals; this one links them to `S`, PLAN §4 rule 5).
* `tipArc_hairclip`: for a rescaled slice `c` with (GS-2) (`GSWith S c θ₀ 60 5.40·10⁻⁴ 0.0410`, the strict improvement
  of member GS, `GS_lemma_v44.tex:81–85`, certified `5.3903·10⁻⁴`, `0.040936` in
  `lemmaU/bulk/fix15_review/c/GS_boot_v4c.json`) and one point at distance `≥ 34`: an arc `[a, b]`, `b − a ≤ 2π`,
  of length `≤ 20.53`, turning `≥ 6.782`, inside the disc of radius `13.2`.
* `exists_far_of_GRay`: the far point, from the ray part of member G (`|c(ϑ(Y₁))| ≥ Y₁`).
* `tip_phys`: the same in physical variables `γ = ξ + λΓ`, in the form of `TrappedCoreL.tip`
  (`Θ = 6.782`, `ℓ = 20.53`, `ρ_tip = 13.2`).
-/

open Set Function Filter MeasureTheory
open scoped Topology Real ContDiff

noncomputable section

namespace Hairclip.Num

/-- **Tip arc inputs about `S₁`** (`author_items.tex:205`, input (S3)), as statements about the profile `S`. -/
structure TipS (S : CWFlow.Hairclip.Shrinker) : Prop where
  /-- turning of the tangent angle of `S₁` between the tip and `x = X₀`, `|∫_0^{X₀} k| ≥ 3.4321`.
  @cert s1_tight/prof/prof_tight.txt key=hull of the angle on the last box, in [-3.43242,-3.43211] value=3.4321 kind=c (sha256 c55625ae...; author_items.tex:205) -/
  turning_ge : (3.4321 : ℝ) ≤ |S.turning S.X0|
  /-- `X₀ = 8 − σ_tip ≤ 10.2491`.
  @cert s1_tight/prof/prof_tight.txt key=X0 value=10.2491 kind=c (author_items.tex:205) -/
  X0_le : S.X0 ≤ 10.2491
  /-- `X₀ ≥ 0`, i.e. `σ_tip ≤ 8` (certified `X₀ ≈ 10.249`).
  @cert s1_tight/prof/prof_tight.txt key=X0 value=10.2491 kind=c (lower side: sigma_tip ≈ -2.249) -/
  X0_nonneg : 0 ≤ S.X0
  /-- `k(0) ≥ 1.5398`.
  @cert s1_tight/README.md key=k(0) in [1.53982063762, 1.53982063822] value=1.5398 kind=c -/
  k0_ge : (1.5398 : ℝ) ≤ S.k 0
  /-- `D = |S₁(0)| ≤ 2.5009`.
  @cert s1_tight/README.md key=D in [2.50080627654, 2.50080627668] value=2.5009 kind=c -/
  D_le : S.D ≤ 2.5009

end Hairclip.Num

namespace CWFlow.Hairclip.M1

open CWFlow.Curve CWFlow.Hairclip.Step3

/-- **WP-11 (b), the paper's numbers** (`author_items.tex` Thm 9 (b) proof): (GS-2) and the turning of `S₁` give
an arc of parameter length `≤ 2π`, length `≤ 20.53`, turning `≥ 6.782`, in the disc `|c| ≤ 13.2`. -/
theorem tipArc_hairclip (S : Shrinker) (hN : Hairclip.Num.TipS S) {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c)
    (hreg : ∀ θ, deriv c θ ≠ 0) (hper : Periodic c (2 * π)) {θ₀ : ℝ}
    (hGS2 : GSWith S c θ₀ XS 5.40e-4 0.0410) (hfar : ∃ θ, 34 ≤ ‖c θ‖) :
    ∃ a b : ℝ, a ≤ b ∧ b - a ≤ 2 * π ∧ (∫ θ in a..b, ‖deriv c θ‖) ≤ 20.53 ∧
      6.782 ≤ |∫ θ in a..b, curv c θ * ‖deriv c θ‖| ∧ ∀ θ ∈ Icc a b, ‖c θ‖ ≤ 13.2 := by
  have hk0 : 0 < S.k 0 := lt_of_lt_of_le (by norm_num) hN.k0_ge
  have hX := hN.X0_le
  have hX0 := hN.X0_nonneg
  have hq : 5.40e-4 / S.k 0 ≤ 5.40e-4 / 1.5398 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN.k0_ge
  have hrad : S.D + S.X0 + 5.40e-4 / S.k 0 + 0.0410 * S.X0 ≤ 13.2 := by
    have := hN.D_le; nlinarith
  have hlen : 2 * S.X0 * 1.00138 ≤ 20.53 := by nlinarith
  obtain ⟨θs, hθs⟩ := hfar
  obtain ⟨a, b, hab, h2π, hL, hT, hP⟩ := tipArc_of_GS S hc hreg hper (X := S.X0) (M := 1.00138) hGS2
    (by norm_num) hX0 (by linarith) (by norm_num) (by norm_num) hk0 ⟨θs, by linarith⟩
  refine ⟨a, b, hab, h2π, hL.trans hlen, le_trans ?_ hT, fun θ hθ => (hP θ hθ).trans hrad⟩
  have := hN.turning_ge
  have h : (0.0410 : ℝ) / (1 - 5.40e-4) ≤ 0.04103 := by norm_num
  linarith

/-- **The far point from member G**: on the ray part `y ∈ [Y₀, Y₁]` the point `c(ϑ(Y₁)) = e^{iθ_∞}(Y₁ + i h)` has
`|c| ≥ Y₁`. -/
theorem exists_far_of_GRay {S : Shrinker} {c : ℝ → ℂ} {θ₀ Y₀ Y₁ M : ℝ} (h : GRayWith S c θ₀ Y₀ Y₁ M)
    (hY : Y₀ ≤ Y₁) : ∃ θ, Y₁ ≤ ‖c θ‖ := by
  obtain ⟨_, _, hh, ϑ, _, _, hr, _⟩ := h
  refine ⟨ϑ Y₁, ?_⟩
  rw [hr.graph Y₁ ⟨hY, le_rfl⟩, Shrinker.rayPt, norm_mul, S.norm_rayDir, one_mul]
  have := Complex.abs_re_le_norm ((Y₁ : ℂ) + (hh Y₁ : ℂ) * Complex.I)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_zero, add_zero, zero_mul] at this
  exact (le_abs_self _).trans this

/-! ### Physical variables -/

section phys

variable {c0 : ℝ → ℂ} {ξ ℓ : ℝ}

/-- The rescaled curve `(c₀ − ξ)/ℓ` is smooth, regular and periodic with `c₀`. -/
theorem rescale_slice (hc : ContDiff ℝ ∞ c0) (hreg : ∀ θ, deriv c0 θ ≠ 0) (hper : Periodic c0 (2 * π))
    (hℓ : 0 < ℓ) :
    ContDiff ℝ ∞ (fun θ => (c0 θ - (ξ : ℂ)) / (ℓ : ℂ)) ∧
      (∀ θ, deriv (fun θ => (c0 θ - (ξ : ℂ)) / (ℓ : ℂ)) θ ≠ 0) ∧
      Periodic (fun θ => (c0 θ - (ξ : ℂ)) / (ℓ : ℂ)) (2 * π) := by
  have hl : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
  refine ⟨(hc.sub contDiff_const).div_const _, fun θ => ?_, fun θ => by simp only [hper θ]⟩
  rw [deriv_rescale]; exact div_ne_zero (hreg θ) hl

/-- **WP-11 (b) in physical variables** (the field `tip` of `TrappedCoreL`): if the rescaled slice
`Γ = (c₀ − ξ)/λ` has (GS-2) and a point at distance `≥ 34`, then `c₀` has an arc `[a, b]`, `b − a ≤ 2π`, of length
`≤ 20.53 λ` and turning `≥ 6.782`, within `13.2 λ` of `ξ`. -/
theorem tip_phys (S : Shrinker) (hN : Hairclip.Num.TipS S) (hc : ContDiff ℝ ∞ c0)
    (hreg : ∀ θ, deriv c0 θ ≠ 0) (hper : Periodic c0 (2 * π)) (hℓ : 0 < ℓ) {θ₀ : ℝ}
    (hGS2 : GSWith S (fun θ => (c0 θ - (ξ : ℂ)) / (ℓ : ℂ)) θ₀ XS 5.40e-4 0.0410)
    (hfar : ∃ θ, 34 ≤ ‖(c0 θ - (ξ : ℂ)) / (ℓ : ℂ)‖) :
    ∃ a b : ℝ, a ≤ b ∧ b - a ≤ 2 * π ∧ (∫ θ in a..b, ‖deriv c0 θ‖) ≤ 20.53 * ℓ ∧
      6.782 ≤ |∫ θ in a..b, curv c0 θ * ‖deriv c0 θ‖| ∧ ∀ θ ∈ Icc a b, ‖c0 θ - (ξ : ℂ)‖ ≤ 13.2 * ℓ := by
  obtain ⟨hc', hreg', hper'⟩ := rescale_slice (ξ := ξ) hc hreg hper hℓ
  obtain ⟨a, b, hab, h2π, hL, hT, hP⟩ := tipArc_hairclip S hN hc' hreg' hper' hGS2 hfar
  have hnorm : ∀ θ, ‖deriv (fun θ => (c0 θ - (ξ : ℂ)) / (ℓ : ℂ)) θ‖ = ‖deriv c0 θ‖ / ℓ :=
    norm_deriv_rescale c0 ξ hℓ
  have hcurv := curv_rescale c0 ξ hℓ
  refine ⟨a, b, hab, h2π, ?_, ?_, fun θ hθ => ?_⟩
  · simp only [hnorm, intervalIntegral.integral_div] at hL
    rwa [div_le_iff₀ hℓ] at hL
  · have e : (fun θ => curv (fun θ => (c0 θ - (ξ : ℂ)) / (ℓ : ℂ)) θ *
        ‖deriv (fun θ => (c0 θ - (ξ : ℂ)) / (ℓ : ℂ)) θ‖) = fun θ => curv c0 θ * ‖deriv c0 θ‖ := by
      funext θ; rw [hcurv, hnorm]; field_simp
    rw [e] at hT; exact hT
  · have := hP θ hθ
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hℓ.le, div_le_iff₀ hℓ] at this
    exact this

end phys

/-! ## Axiom audit -/

/-- info: 'CWFlow.Hairclip.M1.tipArc_hairclip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tipArc_hairclip
/-- info: 'CWFlow.Hairclip.M1.exists_far_of_GRay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_far_of_GRay
/-- info: 'CWFlow.Hairclip.M1.tip_phys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tip_phys

end CWFlow.Hairclip.M1
