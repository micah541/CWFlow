import CWFlow.Hairclip.EIS.Defs

/-!
# WP-21a: `|d₀₀₀| ≤ A₀|w| + A₁|w′|` (the mean value step of `ei:44`)

`ei_lemma_v4c_v44.tex:44` (`ei`): "`|d₀₀₀| ≤ A₀|w| + A₁|w′|`", with `A₀`, `A₁` the certified sups of
`∂_{U₀}F − c₀` and `∂_{U₁}F + (5km + q/4)` over the zone box (`pb_nlin.py:20–21`; `EIS.A0C`, `EIS.A1C`).
`d₀₀₀ = G(u₀ + w, a₁ + w′) − G(u₀, a₁) − c₀w + (5km + q/4)w′` (`GraphOp.d000`) is split into a step in `U₀` at
`U₁ = a₁ + w′` and a step in `U₁` at `U₀ = u₀`; each is the one-variable mean value inequality
(`Convex.norm_image_sub_le_of_norm_deriv_le`) on a segment where `1 − kU₀ ≠ 0`. So the bound needs `A₀` on the box
points `(ω₀, ω₁) = (s, w′)`, `|s| ≤ |w|`, and `A₁` on `(0, s)`, `|s| ≤ |w′|`: both lie in every zone box that contains
`(w, w′)` and `0` (the boxes of `c2_t3d.py:144–149` are products of symmetric intervals).

The slices of the graph operator `F` are differentiable where `1 − kU₀ ≠ 0` (`fun_prop`, the nonvanishing of `al`,
`4al`, `J² = al² + U₁²` and `J` as side conditions).
-/

open Set

noncomputable section

namespace CWFlow.Hairclip.EI

open CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS

/-- The `U₀`-slice of `F` is differentiable where `1 − kU₀ ≠ 0`. -/
theorem differentiableAt_Fgr_U0 {k m p q U0 U1 a2 a3 a4 : ℝ} (h : 1 - k * U0 ≠ 0) :
    DifferentiableAt ℝ (fun t => Fgr k m p q t U1 a2 a3 a4) U0 := by
  have hQ : (1 - k * U0) ^ 2 + U1 ^ 2 ≠ 0 := by positivity
  have hs : √((1 - k * U0) ^ 2 + U1 ^ 2) ≠ 0 := by
    rw [Real.sqrt_ne_zero']; positivity
  have h4 : 4 * (1 - k * U0) ≠ 0 := mul_ne_zero (by norm_num) h
  unfold Fgr Fcurv Fcore Fquar c000 c100 c010 c001 c110 c200 c300 Jinv Jg alG
  fun_prop (disch := assumption)

/-- The `U₁`-slice of `F` is differentiable where `1 − kU₀ ≠ 0`. -/
theorem differentiableAt_Fgr_U1 {k m p q U0 U1 a2 a3 a4 : ℝ} (h : 1 - k * U0 ≠ 0) :
    DifferentiableAt ℝ (fun t => Fgr k m p q U0 t a2 a3 a4) U1 := by
  have hQ : (1 - k * U0) ^ 2 + U1 ^ 2 ≠ 0 := by positivity
  have hs : √((1 - k * U0) ^ 2 + U1 ^ 2) ≠ 0 := by
    rw [Real.sqrt_ne_zero']; positivity
  have h4 : 4 * (1 - k * U0) ≠ 0 := mul_ne_zero (by norm_num) h
  unfold Fgr Fcurv Fcore Fquar c000 c100 c010 c001 c110 c200 c300 Jinv Jg alG
  fun_prop (disch := assumption)

/-- **`|d₀₀₀| ≤ A₀|w| + A₁|w′|`** (`ei:44`): if `1 − k(u₀ + s) ≠ 0` for `|s| ≤ |w₀|`, `|A₀| ≤ A₀ᵇ` at the points
`(u₀ + s, a₁ + w₁)`, `|s| ≤ |w₀|`, and `|A₁| ≤ A₁ᵇ` at `(u₀, a₁ + s)`, `|s| ≤ |w₁|`. -/
theorem abs_d000_le {k m p q u0 a1 a2 a3 a4 w0 w1 A0b A1b : ℝ}
    (hk : ∀ s : ℝ, |s| ≤ |w0| → 1 - k * (u0 + s) ≠ 0)
    (hA0 : ∀ s : ℝ, |s| ≤ |w0| → |A0C k m p q (u0 + s) (a1 + w1) a2 a3 a4| ≤ A0b)
    (hA1 : ∀ s : ℝ, |s| ≤ |w1| → |A1C k m p q u0 (a1 + s) a2 a3 a4| ≤ A1b) :
    |d000 k m p q u0 a1 a2 a3 a4 w0 w1| ≤ A0b * |w0| + A1b * |w1| := by
  -- step in `U₀`
  set f1 : ℝ → ℝ := fun t => Fgr k m p q t (a1 + w1) a2 a3 a4 - c0 k m p * t with hf1
  have hk' : ∀ t ∈ uIcc u0 (u0 + w0), 1 - k * t ≠ 0 := by
    intro t ht
    have hs : |t - u0| ≤ |w0| := by
      have := abs_sub_left_of_mem_uIcc ht; rwa [add_sub_cancel_left] at this
    have := hk (t - u0) hs; rwa [add_sub_cancel] at this
  have d1 : ∀ t ∈ uIcc u0 (u0 + w0),
      HasDerivAt f1 (deriv (fun t => Fgr k m p q t (a1 + w1) a2 a3 a4) t - c0 k m p) t := by
    intro t ht
    have h := (differentiableAt_Fgr_U0 (m := m) (p := p) (q := q) (U1 := a1 + w1) (a2 := a2) (a3 := a3)
      (a4 := a4) (hk' t ht)).hasDerivAt
    have h2 := (hasDerivAt_id' t).const_mul (c0 k m p)
    have h3 := h.sub h2; rw [mul_one] at h3; exact h3
  have b1 : ‖f1 (u0 + w0) - f1 u0‖ ≤ A0b * ‖(u0 + w0) - u0‖ := by
    refine Convex.norm_image_sub_le_of_norm_deriv_le (fun t ht => (d1 t ht).differentiableAt) ?_
      (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
    intro t ht
    rw [(d1 t ht).deriv, Real.norm_eq_abs]
    have hs : |t - u0| ≤ |w0| := by
      have := abs_sub_left_of_mem_uIcc ht; rwa [add_sub_cancel_left] at this
    have := hA0 (t - u0) hs
    rwa [add_sub_cancel] at this
  -- step in `U₁`
  set f2 : ℝ → ℝ := fun t => Fgr k m p q u0 t a2 a3 a4 + l1 k m q * t with hf2
  have hk0 : 1 - k * u0 ≠ 0 := by have := hk 0 (by simp); rwa [add_zero] at this
  have d2 : ∀ t, HasDerivAt f2 (deriv (fun t => Fgr k m p q u0 t a2 a3 a4) t + l1 k m q) t := by
    intro t
    have h := (differentiableAt_Fgr_U1 (m := m) (p := p) (q := q) (U1 := t) (a2 := a2) (a3 := a3)
      (a4 := a4) hk0).hasDerivAt
    have h2 := (hasDerivAt_id' t).const_mul (l1 k m q)
    have h3 := h.add h2; rw [mul_one] at h3; exact h3
  have b2 : ‖f2 (a1 + w1) - f2 a1‖ ≤ A1b * ‖(a1 + w1) - a1‖ := by
    refine Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ => (d2 t).differentiableAt) ?_
      (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
    intro t ht
    rw [(d2 t).deriv, Real.norm_eq_abs]
    have hs : |t - a1| ≤ |w1| := by
      have := abs_sub_left_of_mem_uIcc ht; rwa [add_sub_cancel_left] at this
    have := hA1 (t - a1) hs
    rwa [add_sub_cancel] at this
  have e : d000 k m p q u0 a1 a2 a3 a4 w0 w1 = (f1 (u0 + w0) - f1 u0) + (f2 (a1 + w1) - f2 a1) := by
    simp only [hf1, hf2, d000]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at b1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at b2
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add b1 b2)

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.EI.abs_d000_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abs_d000_le

end CWFlow.Hairclip.EI
