import CWFlow.Hairclip.K6.EIStatement

/-!
# K6: proof of `T3_level0_statement` (`ei_lemma_v4c_v44.tex:131`, identity (I1) and bound)

Identity (I1) by the flux `R = W c v v‴ − W c v′v″ + W c ψ′ v v″` (sympy: `K6/tools/flux_check.py`, "T3 flux residual: 0"):
`⟨v, (c v‴)′⟩_W = ∫W c v″² + ∫W(c′ − 2ψ′c)v′v″ − ∫W((ψ′c)′ − ψ′²c) v v″`; then pointwise coefficient bounds and the
weighted Cauchy–Schwarz inequality.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.K6

theorem abs_mul_le_of_le {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- (I1) as an identity of integrals. -/
theorem T3_identity {a b : ℝ} {B : Finset ℝ} {W P1 P2 c c' v0 v1 v2 v3 v4 : ℝ → ℝ} (hab : a ≤ b)
    (hW : WJet2 a b W P1 P2) (hc : C1J a b c c') (hv : Jet4 a b B v0 v1 v2 v3 v4)
    (h0a : v0 a = 0) (h1a : v1 a = 0) (h0b : v0 b = 0) (h1b : v1 b = 0) :
    ∫ x in a..b, W x * v0 x * (c' x * v3 x + c x * v4 x)
      = ∫ x in a..b, (W x * c x * v2 x ^ 2 + W x * (c' x - 2 * P1 x * c x) * v1 x * v2 x
          + W x * (-(c' x * P1 x + c x * P2 x - P1 x ^ 2 * c x)) * v0 x * v2 x) := by
  have cW := hW.cW; have cP1 := hW.p1.c; have cP2 := hW.p1.c'; have cc := hc.c; have cc' := hc.c'
  have c0 := hv.c0; have c1 := hv.c1; have c2 := hv.c2; have c3 := hv.c3
  refine integral_eq_of_flux hab B (R := fun x => W x * c x * v0 x * v3 x - W x * c x * v1 x * v2 x
      + W x * c x * P1 x * v0 x * v2 x) (by fun_prop) (by simp [h0a, h1a]) (by simp [h0b, h1b]) ?_ ?_ ?_
  · intro x hx hxB
    have h := ((((hW.dW x hx).mul (hc.d x hx)).mul (hv.d0 x hx)).mul (hv.d3 x hx hxB)).sub
      ((((hW.dW x hx).mul (hc.d x hx)).mul (hv.d1 x hx)).mul (hv.d2 x hx)) |>.add
      (((((hW.dW x hx).mul (hc.d x hx)).mul (hW.p1.d x hx)).mul (hv.d0 x hx)).mul (hv.d2 x hx))
    refine h.congr_deriv ?_
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.pow_apply]
    ring
  · have h1 : IntervalIntegrable (fun x => W x * v0 x * c' x * v3 x) volume a b :=
      ContinuousOn.intervalIntegrable_of_Icc hab (by fun_prop)
    have h2 : IntervalIntegrable (fun x => (W x * v0 x * c x) * v4 x) volume a b :=
      hv.i4.continuousOn_mul (by rw [uIcc_of_le hab]; fun_prop)
    convert h1.add h2 using 1
    funext x; (try simp only [Pi.add_apply]); ring
  · exact ContinuousOn.intervalIntegrable_of_Icc hab (by fun_prop)

theorem t3_level0 : T3_level0_statement := by
  intro a b B W P1 P2 c c' v0 v1 v2 v3 v4 cbar C1 Psi1 Psi2 hab hW hc hv h0a h1a h0b h1b hcb hc'b hP1 hP2
  have cW := hW.cW; have cP1 := hW.p1.c; have cP2 := hW.p1.c'; have cc := hc.c; have cc' := hc.c'
  have c0 := hv.c0; have c1 := hv.c1; have c2 := hv.c2
  have hW0 : ∀ x ∈ Icc a b, 0 ≤ W x := fun x hx => (hW.pos x hx).le
  rw [T3_identity hab hW hc hv h0a h1a h0b h1b]
  have ii : ∀ {h : ℝ → ℝ}, ContinuousOn h (Icc a b) → IntervalIntegrable h volume a b :=
    fun hh => hh.intervalIntegrable_of_Icc hab
  have i1 : IntervalIntegrable (fun x => W x * c x * v2 x ^ 2) volume a b := ii (by fun_prop)
  have i2 : IntervalIntegrable (fun x => W x * (c' x - 2 * P1 x * c x) * v1 x * v2 x) volume a b := ii (by fun_prop)
  have i3 : IntervalIntegrable (fun x => W x * (-(c' x * P1 x + c x * P2 x - P1 x ^ 2 * c x)) * v0 x * v2 x)
      volume a b := ii (by fun_prop)
  rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2]
  -- the three terms
  have e1 : ∫ x in a..b, W x * c x * v2 x ^ 2 ≤ cbar * wl2 W a b v2 ^ 2 := by
    rw [wl2_sq hab hW0, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab i1 (ii (by fun_prop)) fun x hx => ?_
    have := (le_abs_self (c x)).trans (hcb x hx)
    have hw := mul_nonneg (hW0 x hx) (sq_nonneg (v2 x))
    nlinarith
  have e2 : ∫ x in a..b, W x * (c' x - 2 * P1 x * c x) * v1 x * v2 x
      ≤ (C1 + 2 * Psi1 * cbar) * (wl2 W a b v1 * wl2 W a b v2) := by
    refine integral_W_coef_mul_le hab hW0 cW (by fun_prop) c1 c2 fun x hx => ?_
    have hp : |P1 x| ≤ Psi1 := by rw [abs_of_nonneg (hP1 x hx).1]; exact (hP1 x hx).2
    have h2 : |2 * P1 x * c x| ≤ 2 * Psi1 * cbar := by
      rw [mul_assoc, mul_assoc 2 Psi1]
      rw [abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (abs_mul_le_of_le hp (hcb x hx)) (by norm_num)
    exact (abs_sub _ _).trans (add_le_add (hc'b x hx) h2)
  have e3 : ∫ x in a..b, W x * (-(c' x * P1 x + c x * P2 x - P1 x ^ 2 * c x)) * v0 x * v2 x
      ≤ (Psi1 * C1 + Psi2 * cbar) * (wl2 W a b v0 * wl2 W a b v2) := by
    refine integral_W_coef_mul_le hab hW0 cW (by fun_prop) c0 c2 fun x hx => ?_
    have hp : |P1 x| ≤ Psi1 := by rw [abs_of_nonneg (hP1 x hx).1]; exact (hP1 x hx).2
    have hk : -(c' x * P1 x + c x * P2 x - P1 x ^ 2 * c x) = -(P1 x * c' x) + c x * (P1 x ^ 2 - P2 x) := by ring
    rw [hk]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_neg]; exact abs_mul_le_of_le hp (hc'b x hx)
    · rw [mul_comm Psi2]; exact abs_mul_le_of_le (hcb x hx) (hP2 x hx)
  linarith

/-- info: 'CWFlow.Hairclip.K6.t3_level0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t3_level0

end CWFlow.Hairclip.K6
