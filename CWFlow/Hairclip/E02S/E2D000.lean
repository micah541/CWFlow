import CWFlow.Hairclip.EIS.Defs
import CWFlow.Hairclip.GraphOpDefs

/-!
# WP20R, E2_nl unit E3: the mean-value form of `d₀₀₀`

`GraphOp.d000 = G(u₀+w₀, a₁+w₁) − G(u₀, a₁) − c₀w₀ + l₁w₁` with `G(V₀, V₁) = Fgr(V₀, V₁, a₂, a₃, a₄)`.
`FV` is `G` as a function on `ℝ × ℝ`; it is differentiable where `al = 1 − kV₀ ≠ 0` (`FV_diff`, `fun_prop`), so along the
segment `t ↦ (u₀ + tw₀, a₁ + tw₁)` the derivative of `G − tc₀w₀ + tl₁w₁` is `A0C·w₀ + A1C·w₁` (`EIS.A0C`, `A1C`:
the partials of `Fgr` corrected by `c₀`, `l₁`), and the mean value theorem gives

  `d000 = A0C(u₀+cw₀, a₁+cw₁)·w₀ + A1C(u₀+cw₀, a₁+cw₁)·w₁` for some `c ∈ (0, 1)`   (**`d000_mvt`**),

hence `|d000| ≤ K₀|w₀| + K₁|w₁|` when `|A0C|, |A1C| ≤ K₀, K₁` on the segment (**`d000_bound`**).
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.E02S.E2N

open CWFlow.Hairclip CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS

/-- `G = Fgr(·, ·, a₂, a₃, a₄)` on `ℝ × ℝ`. -/
def FV (k m p q a2 a3 a4 : ℝ) (v : ℝ × ℝ) : ℝ := Fgr k m p q v.1 v.2 a2 a3 a4

variable {k m p q a2 a3 a4 : ℝ}

theorem FV_diff {v : ℝ × ℝ} (hal : 1 - k * v.1 ≠ 0) : DifferentiableAt ℝ (FV k m p q a2 a3 a4) v := by
  have hE : (1 - k * v.1) ^ 2 + v.2 ^ 2 ≠ 0 := by positivity
  have hs : Real.sqrt ((1 - k * v.1) ^ 2 + v.2 ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h4 : 4 * (1 - k * v.1) ≠ 0 := mul_ne_zero (by norm_num) hal
  show DifferentiableAt ℝ (fun v : ℝ × ℝ => Fgr k m p q v.1 v.2 a2 a3 a4) v
  simp only [Fgr, Fcurv, Fcore, c000, c100, c010, c001, c110, c200, c300, Jinv, Jg, alG, Fquar]
  fun_prop (disch := first | assumption | (apply pow_ne_zero; assumption) | (apply inv_ne_zero; assumption))

/-- The partial derivatives are `fderiv` on the axes. -/
theorem deriv_fst {v : ℝ × ℝ} (hal : 1 - k * v.1 ≠ 0) :
    deriv (fun t => Fgr k m p q t v.2 a2 a3 a4) v.1 = fderiv ℝ (FV k m p q a2 a3 a4) v (1, 0) := by
  have hl : HasDerivAt (fun t : ℝ => (t, v.2)) ((1 : ℝ), (0 : ℝ)) v.1 :=
    (hasDerivAt_id v.1).prodMk (hasDerivAt_const v.1 v.2)
  have h := (FV_diff (m := m) (p := p) (q := q) (a2 := a2) (a3 := a3) (a4 := a4) hal).hasFDerivAt
  have hc : HasDerivAt (fun t : ℝ => FV k m p q a2 a3 a4 (t, v.2)) (fderiv ℝ (FV k m p q a2 a3 a4) v (1, 0)) v.1 := by
    exact h.comp_hasDerivAt (x := v.1) (f := fun t : ℝ => (t, v.2)) (by simpa using hl)
  exact hc.deriv

theorem deriv_snd {v : ℝ × ℝ} (hal : 1 - k * v.1 ≠ 0) :
    deriv (fun t => Fgr k m p q v.1 t a2 a3 a4) v.2 = fderiv ℝ (FV k m p q a2 a3 a4) v (0, 1) := by
  have hl : HasDerivAt (fun t : ℝ => (v.1, t)) ((0 : ℝ), (1 : ℝ)) v.2 :=
    (hasDerivAt_const v.2 v.1).prodMk (hasDerivAt_id v.2)
  have h := (FV_diff (m := m) (p := p) (q := q) (a2 := a2) (a3 := a3) (a4 := a4) hal).hasFDerivAt
  have hc : HasDerivAt (fun t : ℝ => FV k m p q a2 a3 a4 (v.1, t)) (fderiv ℝ (FV k m p q a2 a3 a4) v (0, 1)) v.2 := by
    exact h.comp_hasDerivAt (x := v.2) (f := fun t : ℝ => (v.1, t)) (by simpa using hl)
  exact hc.deriv

/-- The derivative along the segment. -/
theorem hasDerivAt_seg {u0 a1 w0 w1 t : ℝ} (hal : 1 - k * (u0 + t * w0) ≠ 0) :
    HasDerivAt (fun s => Fgr k m p q (u0 + s * w0) (a1 + s * w1) a2 a3 a4 - s * (c0 k m p * w0) + s * (l1 k m q * w1))
      (A0C k m p q (u0 + t * w0) (a1 + t * w1) a2 a3 a4 * w0 + A1C k m p q (u0 + t * w0) (a1 + t * w1) a2 a3 a4 * w1) t := by
  set v : ℝ × ℝ := (u0 + t * w0, a1 + t * w1)
  have hal' : 1 - k * v.1 ≠ 0 := hal
  have hl : HasDerivAt (fun s : ℝ => ((u0 + s * w0, a1 + s * w1) : ℝ × ℝ)) ((w0, w1) : ℝ × ℝ) t := by
    have h1 : HasDerivAt (fun s : ℝ => u0 + s * w0) w0 t := by
      simpa using ((hasDerivAt_id t).mul_const w0).const_add u0
    have h2 : HasDerivAt (fun s : ℝ => a1 + s * w1) w1 t := by
      simpa using ((hasDerivAt_id t).mul_const w1).const_add a1
    exact h1.prodMk h2
  have hF := (FV_diff (m := m) (p := p) (q := q) (a2 := a2) (a3 := a3) (a4 := a4) hal').hasFDerivAt.comp_hasDerivAt t hl
  have hlin : fderiv ℝ (FV k m p q a2 a3 a4) v (w0, w1)
      = w0 * fderiv ℝ (FV k m p q a2 a3 a4) v (1, 0) + w1 * fderiv ℝ (FV k m p q a2 a3 a4) v (0, 1) := by
    have e : ((w0, w1) : ℝ × ℝ) = w0 • ((1 : ℝ), (0 : ℝ)) + w1 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h := (hF.sub ((hasDerivAt_id t).mul_const (c0 k m p * w0))).add ((hasDerivAt_id t).mul_const (l1 k m q * w1))
  refine h.congr_deriv ?_
  simp only [Function.comp_def, id, one_mul]
  have d1 := deriv_fst (m := m) (p := p) (q := q) (a2 := a2) (a3 := a3) (a4 := a4) hal'
  have d2 := deriv_snd (m := m) (p := p) (q := q) (a2 := a2) (a3 := a3) (a4 := a4) hal'
  unfold A0C A1C
  rw [d1, d2]
  show fderiv ℝ (FV k m p q a2 a3 a4) v (w0, w1) - c0 k m p * w0 + l1 k m q * w1 = _
  rw [hlin]; ring

/-- **`d₀₀₀` by the mean value theorem.** -/
theorem d000_mvt {u0 a1 w0 w1 : ℝ} (hal : ∀ t ∈ Icc (0 : ℝ) 1, 1 - k * (u0 + t * w0) ≠ 0) :
    ∃ c ∈ Ioo (0 : ℝ) 1, d000 k m p q u0 a1 a2 a3 a4 w0 w1
      = A0C k m p q (u0 + c * w0) (a1 + c * w1) a2 a3 a4 * w0 + A1C k m p q (u0 + c * w0) (a1 + c * w1) a2 a3 a4 * w1 := by
  set g := fun s => Fgr k m p q (u0 + s * w0) (a1 + s * w1) a2 a3 a4 - s * (c0 k m p * w0) + s * (l1 k m q * w1)
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (A0C k m p q (u0 + t * w0) (a1 + t * w1) a2 a3 a4 * w0
      + A1C k m p q (u0 + t * w0) (a1 + t * w1) a2 a3 a4 * w1) t := fun t ht => hasDerivAt_seg (hal t ht)
  have hc : ContinuousOn g (Icc 0 1) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope g _ (by norm_num : (0 : ℝ) < 1) hc
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  refine ⟨c, hc1, ?_⟩
  rw [hc2]
  simp only [g, d000]; ring

/-- **The bound.** -/
theorem d000_bound {u0 a1 w0 w1 K0 K1 : ℝ} (hal : ∀ t ∈ Icc (0 : ℝ) 1, 1 - k * (u0 + t * w0) ≠ 0)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, |A0C k m p q (u0 + t * w0) (a1 + t * w1) a2 a3 a4| ≤ K0 ∧
      |A1C k m p q (u0 + t * w0) (a1 + t * w1) a2 a3 a4| ≤ K1) :
    |d000 k m p q u0 a1 a2 a3 a4 w0 w1| ≤ K0 * |w0| + K1 * |w1| := by
  obtain ⟨c, hc, e⟩ := d000_mvt (m := m) (p := p) (q := q) (a2 := a2) (a3 := a3) (a4 := a4) (a1 := a1) (w1 := w1) hal
  obtain ⟨b0, b1⟩ := hA c (Ioo_subset_Icc_self hc)
  rw [e]
  calc _ ≤ |A0C k m p q (u0 + c * w0) (a1 + c * w1) a2 a3 a4 * w0|
        + |A1C k m p q (u0 + c * w0) (a1 + c * w1) a2 a3 a4 * w1| := abs_add_le _ _
    _ ≤ K0 * |w0| + K1 * |w1| := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right b0 (abs_nonneg _)) (mul_le_mul_of_nonneg_right b1 (abs_nonneg _))

/-- info: 'CWFlow.Hairclip.E02S.E2N.d000_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms d000_bound

end CWFlow.Hairclip.E02S.E2N
