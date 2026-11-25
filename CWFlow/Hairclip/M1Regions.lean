import CWFlow.Hairclip.M1Tip

/-!
# WP-11 (c), (d): far-field curvature and the energy bound, from region-wise hypotheses

`writeup/lean_plan/PLAN.md`, WP-11 (c), (d); `author_items.tex` Theorem 9, inputs (S4), (S5) and proof of (c)
(`:207–208`, `:222`); `v44/continuation_v44.tex` §3 table (`:57–68`) and the proof of Proposition C:prop:global
(`:94–99`, regions (i), (ii)).

**(c) Far field** (`far_phys`, the field `far` of `TrappedCoreL`). The hypothesis `FarCover` at one time says, for
the rescaled slice `Γ = (γ − ξ)/λ`:

* the ray part: a graph `y ↦ e^{iθ_∞}(y + i h(y))`, `y ∈ [Y₀, Y₁]`, `Y₀ ≥ 0`, slope `|h′| ≤ ½` (member G,
  `continuation_v44.tex:38`), anchored at the tip arc, `|h(Y₀)| ≤ 65` (`|Γ| ≤ 65` on the tip arc, `author_items.tex`
  Thm 9 (b) proof);
* the covering (S4)+(S5): every point with `|Γ| ≥ R` is either on the ray part at some `y`, where
  `|κ_Γ| ≤ C_ray/y` (the conversion `(f, y f_y) → κ` of `continuation_v44.tex:68` from B2′, B3U(b), Z1), or in the
  middle third of a Lemma O graph arc, where the physical curvature is `≤ K_far = 0.3/(50 λ₁)` (B4, `(S5)`).

Proved: for `R ≥ 130`, `|κ| ≤ 3 C_ray/|γ − ξ| + K_far` at every point with `|γ − ξ| ≥ R λ`. The distance comparison
(`|Γ| ≤ 1.5 y + 65` on the ray part, so `y ≥ |Γ|/3`) is proved, not assumed (the `R ≈ 66` of `REVIEW_M1.md` §5).

**(d) Energy** (`energy_of_regions`, the field `energy` of `TrappedCoreL`). The hypothesis `EnergyRegions` at one
time is the split of `continuation_v44.tex:96–97`: an arc `[a, b]`, `b ≤ a + 2π`, carrying `∫ κ² ds ≤ E_tip/λ`
(region (i), from B1), the pointwise bound `|κ| ≤ C_rest/λ + K_far` on the rest of a period (region (ii)), and the
length bound `L(t) ≤ L₁` (`CDF decreases length`, `:89`). Proved: `∫ κ² ds ≤ E_tip/δ + (C_rest/δ + K_far)² L₁` when
`λ ≥ δ`.
-/

open Set Function Filter MeasureTheory
open scoped Topology Real ContDiff

noncomputable section

namespace CWFlow.Hairclip.M1

open CWFlow.Curve CWFlow.Hairclip.Step3

/-! ### (c) Far field -/

/-- **(S4) + (S5) at one time** (see the module doc). `c` is the rescaled slice, `cphys` the physical one. -/
structure FarCover (S : Shrinker) (c cphys : ℝ → ℂ) (h : ℝ → ℝ) (Y₀ Y₁ R Cray Kfar : ℝ) : Prop where
  Y₀_nonneg : 0 ≤ Y₀
  h_contDiffOn : ContDiffOn ℝ 1 h (Icc Y₀ Y₁)
  slope : ∀ y ∈ Icc Y₀ Y₁, |derivWithin h (Icc Y₀ Y₁) y| ≤ 1 / 2
  anchor : |h Y₀| ≤ 65
  cover : ∀ θ, R ≤ ‖c θ‖ →
    (∃ y ∈ Icc Y₀ Y₁, c θ = S.rayPt y (h y) ∧ |curv c θ| ≤ Cray / y) ∨ |curv cphys θ| ≤ Kfar

/-- On the ray part `|Γ| ≤ 1.5 y + 65`. -/
theorem FarCover.norm_rayPt_le {S : Shrinker} {c cphys : ℝ → ℂ} {h : ℝ → ℝ} {Y₀ Y₁ R Cray Kfar : ℝ}
    (H : FarCover S c cphys h Y₀ Y₁ R Cray Kfar) {y : ℝ} (hy : y ∈ Icc Y₀ Y₁) :
    ‖S.rayPt y (h y)‖ ≤ 3 / 2 * y + 65 := by
  have hY := H.Y₀_nonneg
  have hmvt := (convex_Icc Y₀ Y₁).norm_image_sub_le_of_norm_derivWithin_le
    (H.h_contDiffOn.differentiableOn one_ne_zero) (fun z hz => by rw [Real.norm_eq_abs]; exact H.slope z hz)
    ⟨le_rfl, hy.1.trans hy.2⟩ hy
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hy.1)] at hmvt
  have h1 : |h y| ≤ 65 + 1 / 2 * (y - Y₀) := by
    have := abs_sub_abs_le_abs_sub (h y) (h Y₀); linarith [H.anchor]
  rw [Shrinker.rayPt, norm_mul, S.norm_rayDir, one_mul]
  calc ‖(y : ℂ) + (h y : ℂ) * Complex.I‖ ≤ ‖(y : ℂ)‖ + ‖(h y : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |y| + |h y| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ _ := by rw [abs_of_nonneg (by linarith [hy.1])]; linarith

/-- **WP-11 (c): far-field curvature** (`author_items.tex` Thm 9 proof of (c), `:222`; the field `far` of
`TrappedCoreL` with `R ≥ 130`, `C_far = 3 C_ray`). -/
theorem far_phys {S : Shrinker} {c0 : ℝ → ℂ} {ξ ℓ : ℝ} {h : ℝ → ℝ} {Y₀ Y₁ R Cray Kfar : ℝ} (hℓ : 0 < ℓ)
    (H : FarCover S (fun θ => (c0 θ - (ξ : ℂ)) / (ℓ : ℂ)) c0 h Y₀ Y₁ R Cray Kfar) (hR : 130 ≤ R)
    (hC : 0 ≤ Cray) (hK : 0 ≤ Kfar) :
    ∀ θ, R * ℓ ≤ ‖c0 θ - (ξ : ℂ)‖ → |curv c0 θ| ≤ 3 * Cray / ‖c0 θ - (ξ : ℂ)‖ + Kfar := by
  intro θ hθ
  set d := ‖c0 θ - (ξ : ℂ)‖ with hd
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hθ
  have hn_eq : ‖(c0 θ - (ξ : ℂ)) / (ℓ : ℂ)‖ = d / ℓ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hℓ.le]
  have hRn : R ≤ d / ℓ := by rw [le_div_iff₀ hℓ]; exact hθ
  have h3 : 0 ≤ 3 * Cray / d := div_nonneg (by linarith) hd0.le
  rcases H.cover θ (by rw [hn_eq]; exact hRn) with ⟨y, hy, hpt, hκ⟩ | hκ
  · have hb := H.norm_rayPt_le hy
    rw [← hpt, hn_eq] at hb
    have hy3 : d / ℓ / 3 ≤ y := by linarith
    have hpos : 0 < d / ℓ / 3 := by positivity
    have hk : |curv (fun θ => (c0 θ - (ξ : ℂ)) / (ℓ : ℂ)) θ| ≤ 3 * Cray / (d / ℓ) :=
      hκ.trans ((div_le_div_of_nonneg_left hC hpos hy3).trans_eq (by field_simp))
    rw [curv_rescale c0 ξ hℓ, abs_mul, abs_of_pos hℓ] at hk
    have e : 3 * Cray / (d / ℓ) = ℓ * (3 * Cray / d) := by field_simp
    rw [e] at hk
    linarith [le_of_mul_le_mul_left hk hℓ]
  · linarith

/-! ### (d) Energy -/

theorem periodic_deriv {f : ℝ → ℂ} {T : ℝ} (hf : Periodic f T) : Periodic (deriv f) T := fun x => by
  have h1 : (fun y => f (y + T)) = f := funext hf
  have := deriv_comp_add_const (f := f) T (x := x)
  rw [h1] at this
  exact this.symm

theorem periodic_curv {c : ℝ → ℂ} {T : ℝ} (hc : Periodic c T) : Periodic (curv c) T := fun x => by
  have h1 := periodic_deriv hc
  have h2 := periodic_deriv h1
  simp only [curv, h1 x, h2 x]

/-- **Region split of the bending energy**: an arc `[a, b]` with `∫ κ² |c′| ≤ E` and `|κ| ≤ M` on the rest
`[b, a + 2π]` of a period give `∫_0^{2π} κ² |c′| ≤ E + M² L` if `∫_0^{2π} |c′| ≤ L`. -/
theorem bendingEnergy_le_of_split {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (hreg : ∀ θ, deriv c θ ≠ 0)
    (hper : Periodic c (2 * π)) {a b E M L : ℝ} (hab : a ≤ b) (hb : b ≤ a + 2 * π)
    (htip : (∫ θ in a..b, curv c θ ^ 2 * ‖deriv c θ‖) ≤ E) (hrest : ∀ θ ∈ Icc b (a + 2 * π), |curv c θ| ≤ M)
    (hL : (∫ θ in (0 : ℝ)..2 * π, ‖deriv c θ‖) ≤ L) : bendingEnergy c ≤ E + M ^ 2 * L := by
  have hd : Continuous (deriv c) := hc.continuous_deriv (by simp)
  have hn : Continuous fun θ => ‖deriv c θ‖ := hd.norm
  have hk : Continuous (curv c) := (contDiff_curv hc hreg).continuous
  have hF : Continuous fun θ => curv c θ ^ 2 * ‖deriv c θ‖ := (hk.pow 2).mul hn
  have hFp : Periodic (fun θ => curv c θ ^ 2 * ‖deriv c θ‖) (2 * π) := fun θ => by
    simp only [periodic_curv hper θ, periodic_deriv hper θ]
  have hnp : Periodic (fun θ => ‖deriv c θ‖) (2 * π) := fun θ => by simp only [periodic_deriv hper θ]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hrest b ⟨le_rfl, hb⟩)
  have e1 : bendingEnergy c = ∫ θ in a..a + 2 * π, curv c θ ^ 2 * ‖deriv c θ‖ := by
    rw [bendingEnergy, hFp.intervalIntegral_add_eq a 0, zero_add]
  have e2 : (∫ θ in a..a + 2 * π, curv c θ ^ 2 * ‖deriv c θ‖) =
      (∫ θ in a..b, curv c θ ^ 2 * ‖deriv c θ‖) + ∫ θ in b..a + 2 * π, curv c θ ^ 2 * ‖deriv c θ‖ :=
    (intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ _)
      (hF.intervalIntegrable _ _)).symm
  have h3 : (∫ θ in b..a + 2 * π, curv c θ ^ 2 * ‖deriv c θ‖) ≤ ∫ θ in b..a + 2 * π, M ^ 2 * ‖deriv c θ‖ :=
    intervalIntegral.integral_mono_on hb (hF.intervalIntegrable _ _)
      ((continuous_const.mul hn).intervalIntegrable _ _) fun θ hθ => by
        have h := hrest θ hθ
        have : curv c θ ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
        exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  have h4 : (∫ θ in b..a + 2 * π, ‖deriv c θ‖) ≤ ∫ θ in a..a + 2 * π, ‖deriv c θ‖ :=
    intervalIntegral.integral_mono_interval hab hb le_rfl (Eventually.of_forall fun _ => norm_nonneg _)
      (hn.intervalIntegrable _ _)
  have h5 : (∫ θ in a..a + 2 * π, ‖deriv c θ‖) = ∫ θ in (0 : ℝ)..2 * π, ‖deriv c θ‖ := by
    rw [hnp.intervalIntegral_add_eq a 0, zero_add]
  rw [e1, e2]
  rw [intervalIntegral.integral_const_mul] at h3
  have := mul_le_mul_of_nonneg_left (h4.trans (h5 ▸ hL)) (sq_nonneg M)
  linarith

/-- **The energy split at one time** (`continuation_v44.tex:94–97`, regions (i) and (ii)): physical slice `c0`, scale
`ℓ = λ(t)`. -/
def EnergyRegions (c0 : ℝ → ℂ) (ℓ Etip Crest Kfar L₁ : ℝ) : Prop :=
  ∃ a b : ℝ, a ≤ b ∧ b ≤ a + 2 * π ∧ (∫ θ in a..b, curv c0 θ ^ 2 * ‖deriv c0 θ‖) ≤ Etip / ℓ ∧
    (∀ θ ∈ Icc b (a + 2 * π), |curv c0 θ| ≤ Crest / ℓ + Kfar) ∧ (∫ θ in (0 : ℝ)..2 * π, ‖deriv c0 θ‖) ≤ L₁

/-- **WP-11 (d): energy bound depending only on the scale** (the field `energy` of `TrappedCoreL`): if
`λ ≥ δ > 0`, then `∫ κ² ds ≤ E_tip/δ + (C_rest/δ + K_far)² L₁`. -/
theorem energy_of_regions {c0 : ℝ → ℂ} (hc : ContDiff ℝ ∞ c0) (hreg : ∀ θ, deriv c0 θ ≠ 0)
    (hper : Periodic c0 (2 * π)) {ℓ δ Etip Crest Kfar L₁ : ℝ} (hδ : 0 < δ) (hℓ : δ ≤ ℓ) (hE : 0 ≤ Etip)
    (hCr : 0 ≤ Crest) (hK : 0 ≤ Kfar) (H : EnergyRegions c0 ℓ Etip Crest Kfar L₁) :
    bendingEnergy c0 ≤ Etip / δ + (Crest / δ + Kfar) ^ 2 * L₁ := by
  obtain ⟨a, b, hab, hb, htip, hrest, hL⟩ := H
  have hℓ0 : 0 < ℓ := hδ.trans_le hℓ
  have h1 := bendingEnergy_le_of_split hc hreg hper hab hb htip hrest le_rfl
  have hL0 : 0 ≤ ∫ θ in (0 : ℝ)..2 * π, ‖deriv c0 θ‖ :=
    intervalIntegral.integral_nonneg (by positivity) fun _ _ => norm_nonneg _
  have hq1 : Etip / ℓ ≤ Etip / δ := div_le_div_of_nonneg_left hE hδ hℓ
  have hq2 : Crest / ℓ ≤ Crest / δ := div_le_div_of_nonneg_left hCr hδ hℓ
  have hq3 : (Crest / ℓ + Kfar) ^ 2 ≤ (Crest / δ + Kfar) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hq4 : (Crest / ℓ + Kfar) ^ 2 * (∫ θ in (0 : ℝ)..2 * π, ‖deriv c0 θ‖) ≤ (Crest / δ + Kfar) ^ 2 * L₁ :=
    mul_le_mul hq3 hL hL0 (sq_nonneg _)
  linarith

/-! ## Axiom audit -/

/-- info: 'CWFlow.Hairclip.M1.far_phys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms far_phys
/-- info: 'CWFlow.Hairclip.M1.energy_of_regions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms energy_of_regions

end CWFlow.Hairclip.M1
