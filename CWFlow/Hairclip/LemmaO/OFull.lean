import CWFlow.Hairclip.LemmaO.OCoreHolds
import CWFlow.Hairclip.LemmaO.Mean

/-!
# Theorem O, full statement (WP-4)

`lemmaO_holds : lemmaO_statement` (WP-1's statement, unchanged): the core part (`lemmaO_core_holds`) plus the
`C₀` conjunct `|h − h₀| ≤ C₀√t` on `[-1, 1]` (`lemmaO.tex` l.153–155; v2 l.24):
for `|x| ≤ 1` and `y ∈ supp θ ⊂ [-1-w, 1+w]`, `|g(x) − g(y)| ≤ |x−y|^{1/2} ‖g₁‖ ≤ √(2+w) √E₁`; averaging against
`θ = ζ_p` (`∫θ ≥ 2`) and Lemma 4 (`mean_holds`) give `|g(x)| ≤ ½‖θ′‖Γ t + √(2+w)√Λ₁ √t`, and `t ≤ √t₁ √t`.

`C₀` is the only constant depending on `t₁`; step 3 does not use this conjunct (R1 items 2.1, 2.3).
-/

open Set Real MeasureTheory intervalIntegral
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.LemmaO

open Interp

/-- `|g(q) − g(p)| ≤ √(q − p) ‖g′‖_{L²(α,β)}` for `α ≤ p ≤ q ≤ β`. -/
theorem abs_sub_le_sqrt_l2 {α β p q : ℝ} {g g1 : ℝ → ℝ} (hg : C1On α β g g1) (hp : α ≤ p) (hpq : p ≤ q)
    (hq : q ≤ β) : |g q - g p| ≤ √(q - p) * l2 α β g1 := by
  have hsub : Icc p q ⊆ Icc α β := Icc_subset_Icc hp hq
  have hF : ∫ y in p..q, g1 y = g q - g p :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq (hg.cont.mono hsub)
      (fun y hy => hg.hasDeriv y ⟨hp.trans_lt hy.1, hy.2.trans_le hq⟩)
      ((hg.cont'.mono hsub).intervalIntegrable_of_Icc hpq)
  rw [← hF]
  have c1 : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Icc p q) := continuousOn_const
  calc |∫ y in p..q, g1 y| ≤ ∫ y in p..q, |g1 y| := intervalIntegral.abs_integral_le_integral_abs hpq
    _ = ∫ y in p..q, |(fun _ => (1 : ℝ)) y * g1 y| := by simp
    _ ≤ l2 p q (fun _ => 1) * l2 p q g1 := integral_abs_mul_le_l2 hpq c1 (hg.cont'.mono hsub)
    _ = √(q - p) * l2 p q g1 := by rw [l2_const_one hpq]
    _ ≤ √(q - p) * l2 α β g1 :=
        mul_le_mul_of_nonneg_left (l2_mono_interval hg.cont' hp hpq hq) (Real.sqrt_nonneg _)

/-- The `C₀` bound of Theorem O (`lemmaO.tex` l.153–155, v2 l.24). -/
theorem C0_bound {P : Params} {t₁ : ℝ} {h : ℝ × ℝ → ℝ} (hO : OHyp P t₁ h) {t : ℝ} (ht : t ∈ Icc 0 t₁)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : |h (t, x) - h (0, x)| ≤ P.C0 t₁ * √t := by
  obtain ⟨hX1, hw, hw2, hK3⟩ := hO.adm
  rcases eq_or_lt_of_le ht.1 with h0 | htpos
  · subst h0; simp
  have hX : -P.X < P.X := by linarith
  have h0I : (0 : ℝ) ∈ Icc 0 t₁ := ⟨le_rfl, ht.1.trans ht.2⟩
  have hsm := hO.cdf.smooth
  set a := 1 + P.w with ha
  set rE := 1 + 2 * P.w with hrE
  set g : ℝ → ℝ := fun y => h (t, y) - h (0, y)
  set g1 : ℝ → ℝ := fun y => dx P.X h 1 t y - dx P.X h 1 0 y
  have cg : C1On (-P.X) P.X g g1 := by
    have := c1On_diff_slice hX hsm ht h0I 0
    have e : (fun x => dx P.X h 0 t x - dx P.X h 0 0 x) = g := by funext x; simp [dx, g]
    rw [e] at this; exact this
  -- `X₁ ≤ √Λ₁ √t`
  set X1 := l2 (-rE) rE g1
  have hE1 := E1_holds P t₁ h hO t ht
  have hΛ : 0 ≤ P.Lam1 := by
    have h0 : 0 ≤ ∫ x in (-P.X)..P.X, zetaE P.X P.w x ^ 2 * (dx P.X h 1 t x - dx P.X h 1 0 x) ^ 2 :=
      intervalIntegral.integral_nonneg hX.le fun x _ => by positivity
    by_contra hneg; push Not at hneg; nlinarith
  have hρE : 0 < rE := by linarith
  have hWE : 0 < wE P.X P.w := by unfold wE; linarith
  have hX1b : X1 ≤ √P.Lam1 * √t := by
    have hw' := integral_sq_le_weighted (φ := fun x => zetaE P.X P.w x ^ 2) (by linarith : -P.X ≤ -rE) (by linarith : -rE ≤ rE)
      (by linarith : rE ≤ P.X) ((contDiff_cutoff hρE hWE).continuous.continuousOn.pow 2) cg.cont'
      (fun x => sq_nonneg _)
      (fun x hx => by rw [zetaE_eq_one hw2 (abs_le.2 ⟨hx.1, hx.2⟩), one_pow])
    calc X1 = √(∫ x in (-rE)..rE, g1 x ^ 2) := rfl
      _ ≤ √(P.Lam1 * t) := Real.sqrt_le_sqrt (hw'.trans hE1)
      _ = √P.Lam1 * √t := Real.sqrt_mul hΛ t
  -- oscillation on `supp (cutoff 1 P.w)`
  set D := √(2 + P.w) * X1
  have hosc : ∀ y ∈ Icc (-a) a, |g x - g y| ≤ D := by
    intro y hy
    have cgE := c1On_restrict cg (by linarith : -P.X ≤ -rE) (by linarith : rE ≤ P.X)
    rcases le_total y x with hyx | hxy
    · refine (abs_sub_le_sqrt_l2 cgE (by linarith [hy.1]) hyx (by linarith [hx.2])).trans ?_
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [hy.1, hx.2])) (l2_nonneg _)
    · rw [abs_sub_comm]
      refine (abs_sub_le_sqrt_l2 cgE (by linarith [hx.1]) hxy (by linarith [hy.2])).trans ?_
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [hy.2, hx.1])) (l2_nonneg _)
  have hD0 : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) (l2_nonneg _)
  -- averaging against `(cutoff 1 P.w) = ζ_p`
  have cθ : Continuous (cutoff 1 P.w) := (contDiff_cutoff one_pos hw).continuous
  have cgt : ContinuousOn g (Icc (-P.X) P.X) := cg.cont
  set I := ∫ y in (-P.X)..P.X, (cutoff 1 P.w) y
  have hI : 2 ≤ I := by
    have e : ∫ y in (-1 : ℝ)..1, (cutoff 1 P.w) y = 2 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun y hy => by
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
        exact cutoff_eq_one hw (abs_le.2 ⟨hy.1, hy.2⟩)]
      norm_num
    rw [← e]
    exact intervalIntegral.integral_mono_interval (by linarith) (by norm_num) (by linarith)
      (Filter.Eventually.of_forall fun y => cutoff_nonneg y) (cθ.intervalIntegrable _ _)
  have hsplit : g x * I = (∫ y in (-P.X)..P.X, (cutoff 1 P.w) y * g y) + ∫ y in (-P.X)..P.X, (cutoff 1 P.w) y * (g x - g y) := by
    rw [← intervalIntegral.integral_add (f := fun y => cutoff 1 P.w y * g y)
      (g := fun y => cutoff 1 P.w y * (g x - g y)) ((cθ.continuousOn.mul cgt).intervalIntegrable_of_Icc hX.le)
      ((cθ.continuousOn.mul (continuousOn_const.sub cgt)).intervalIntegrable_of_Icc hX.le),
      ← intervalIntegral.integral_const_mul]
    congr 1; funext y; ring
  have hrest : |∫ y in (-P.X)..P.X, (cutoff 1 P.w) y * (g x - g y)| ≤ D * I := by
    refine (intervalIntegral.abs_integral_le_integral_abs hX.le).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hX.le
      ((cθ.continuousOn.mul (continuousOn_const.sub cgt)).abs.intervalIntegrable_of_Icc hX.le)
      (cθ.intervalIntegrable _ _ |>.const_mul D) fun y hy => ?_
    rw [abs_mul, abs_of_nonneg (cutoff_nonneg y), mul_comm D]
    by_cases hθ : (cutoff 1 P.w) y = 0
    · simp [hθ]
    · have hya : y ∈ Icc (-a) a := by
        by_contra hn
        apply hθ
        refine cutoff_eq_zero hw ?_
        rw [mem_Icc, not_and_or, not_le, not_le] at hn
        rcases hn with hn | hn
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact mul_le_mul_of_nonneg_left (hosc y hya) (cutoff_nonneg y)
  have hmean := mean_holds P t₁ h hO t ht
  set A := |∫ y in (-P.X)..P.X, (cutoff 1 P.w) y * g y|
  have hA0 : 0 ≤ A := abs_nonneg _
  have hgI : |g x| * I ≤ A + D * I := by
    have := congrArg abs hsplit
    rw [abs_mul, abs_of_pos (by linarith : 0 < I)] at this
    rw [this]; exact (abs_add_le _ _).trans (add_le_add le_rfl hrest)
  have hgx : |g x| ≤ A / 2 + D := by
    rcases le_or_gt (|g x|) D with hle | hlt
    · linarith
    · nlinarith
  -- constants
  have hΓ : 0 ≤ P.Gam := by unfold Params.Gam Params.lam B0 rr; positivity
  have hst : t ≤ √t₁ * √t := by
    calc t = √t * √t := (Real.mul_self_sqrt ht.1).symm
      _ ≤ √t₁ * √t := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht.2) (Real.sqrt_nonneg _)
  have hA : A ≤ t * √(2 * S11 / P.w) * P.Gam := hmean
  have hn : 0 ≤ √(2 * S11 / P.w) * P.Gam := mul_nonneg (Real.sqrt_nonneg _) hΓ
  calc |h (t, x) - h (0, x)| = |g x| := rfl
    _ ≤ A / 2 + D := hgx
    _ ≤ (t * √(2 * S11 / P.w) * P.Gam) / 2 + √(2 + P.w) * (√P.Lam1 * √t) :=
        add_le_add (by linarith [hA]) (mul_le_mul_of_nonneg_left hX1b (Real.sqrt_nonneg _))
    _ ≤ (√t₁ * √t * √(2 * S11 / P.w) * P.Gam) / 2 + √(2 + P.w) * (√P.Lam1 * √t) := by
        have := mul_le_mul_of_nonneg_right hst hn
        nlinarith
    _ = P.C0 t₁ * √t := by unfold Params.C0; ring

/-- **Theorem O** (`lemmaO.tex` Theorem 1 l.29–33; cylinder form `lemmaO_v2.tex` l.18–24; `κ` of
`lemmaO_v32.tex` l.11): WP-1's `lemmaO_statement`, all four conclusions. -/
theorem lemmaO_holds : lemmaO_statement := by
  intro P t₁ Cs h hO hCs t ht
  obtain ⟨hpt, hint⟩ := lemmaO_core_holds P t₁ Cs h hO hCs t ht
  exact ⟨fun x hx => ⟨C0_bound hO ht hx, (hpt x hx).1, (hpt x hx).2⟩, hint⟩

end CWFlow.Hairclip.LemmaO
