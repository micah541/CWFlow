import CWFlow.Hairclip.E02S.Drho
import CWFlow.Hairclip.EI2.T1
import CWFlow.Hairclip.K6.HairT13
import CWFlow.Hairclip.EI.SupsInterp
import CWFlow.Hairclip.M1Angle

/-!
# WP20Q: level-2 Gårding on the half line `[0, x_χ₁]` (`garding2_statement`) and `E2_lin`

Route (b) of `WP20P_REPORT.md` §5 item 1: a half-line version of `EI2.t1_level2` in which the end conditions
`v″ = v‴ = 0` are replaced by the vanishing of the flux `W·QT1` itself. At `x = 0` this holds for the test class
`SpecClass` (`v′(0) = v‴(0) = 0` by evenness) because of four point facts only:
`φ′(0) = 0`, `φ‴(0) = 0` (`φ″` is even), `a₁(0) = −(5km + q/4)(0) = 0` and `a₀′(0) = (−(5/2)mp + k²q)(0) = 0`,
from `m(0) = 0` (`k` even, `Shrinker.k_neg`) and `q(0) = 0` (`Shrinker.sym`, `tip_tangent`). At `x = x_χ₁`,
`v″ = v‴ = 0` since `v = 0` on `[x_χ₁, ∞)` and `v` is `C³` there. No parity of `m, p, q, φ′` on an interval and no
symmetric extension are needed.

Operator `L = −∂⁴ + a₂∂² + a₁∂ + a₀` (`GraphOp.Lop`): `a₂ = −k²`, `a₁ = −(5km + q/4)`, `a₀ = ¼ − 3m² − kp`, with
`a₁′ = −5m² − (3/2)kp − ¼`, `a₁″ = −4mp + (3/2)k²q`, `a₀′ = −(5/2)mp + k²q`, `a₀″ = e₀` (profile ODE
`k′ = m, m′ = p/4, p′ = −kq, q′ = 1 + kp`); then `c̃₁ = 2a₂′ + a₁`, `c̃₁′ = 2a₂″ + a₁′`, `c̃₀ = a₂″ + 2a₁′ + a₀`,
`e₁ = a₁″ + 2a₀′`, `e₀ = a₀″` are exactly the `Gard.lean` coefficients (`ring`).
-/

open Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.E02S

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.EI CWFlow.Hairclip.K6
  CWFlow.Hairclip.EI2

/-! ### The generic identity with a vanishing flux at the ends -/

section Generic
variable {a b : ℝ} {B : Finset ℝ}
  {W P1 P2 P3 P4 a2 a2' a2'' a1 a1' a1'' a0 a0' a0'' v0 v1 v2 v3 v4 : ℝ → ℝ}

/-- `EI2.T1L2_identity` with the end conditions replaced by `W·QT1 = 0` at both ends. -/
theorem T1L2_identity_flux (hab : a ≤ b) (hW : WJet4 a b W P1 P2 P3 P4) (ha2 : C1J a b a2 a2')
    (ha2' : C1J a b a2' a2'') (ha1 : C1J a b a1 a1') (ha1' : C1J a b a1' a1'') (ha0 : C1J a b a0 a0')
    (ha0' : C1J a b a0' a0'') (hv : Jet4 a b B v0 v1 v2 v3 v4)
    (hRa : W a * QT1 (P1 a) (P2 a) (P3 a) (a2 a) (a1 a) (a1' a) (a0 a) (a0' a) (v0 a) (v1 a) (v2 a) (v3 a) = 0)
    (hRb : W b * QT1 (P1 b) (P2 b) (P3 b) (a2 b) (a1 b) (a1' b) (a0 b) (a0' b) (v0 b) (v1 b) (v2 b) (v3 b) = 0)
    (h44 : IntervalIntegrable (fun x => W x * v4 x ^ 2) volume a b) :
    ∫ x in a..b, W x * D2f (P1 x) (P2 x) (v2 x) (v3 x) (v4 x)
        * (-v4 x + a2 x * v2 x + a1 x * v1 x + a0 x * v0 x)
      = ∫ x in a..b, (-(1 / 2) * (W x * v4 x ^ 2)
          - W x * mu1Form (P1 x) (P2 x) (P3 x) (P4 x) (a2 x) (a2' x) (a2'' x) (2 * a2' x + a1 x)
              (2 * a2'' x + a1' x) (a2'' x + 2 * a1' x + a0 x) * v2 x ^ 2
          + W x * v2 x * ((a1'' x + 2 * a0' x) * v1 x + a0'' x * v0 x)
          - (1 / 2) * (W x * (v4 x + (2 * (P1 x ^ 2 - P2 x) - a2 x) * v2 x) ^ 2)) := by
  have cW := hW.cW; have cP1 := hW.p1.c; have cP2 := hW.p1.c'; have cP3 := hW.p2.c'; have cP4 := hW.p3.c'
  have ca2 := ha2.c; have ca2' := ha2.c'; have ca2'' := ha2'.c'; have ca1 := ha1.c; have ca1' := ha1.c'
  have ca1'' := ha1'.c'; have ca0 := ha0.c; have ca0' := ha0.c'; have ca0'' := ha0'.c'
  have c0 := hv.c0; have c1 := hv.c1; have c2 := hv.c2; have c3 := hv.c3
  have uI : uIcc a b = Icc a b := uIcc_of_le hab
  refine integral_eq_of_flux hab B
    (R := fun x => W x * QT1 (P1 x) (P2 x) (P3 x) (a2 x) (a1 x) (a1' x) (a0 x) (a0' x) (v0 x) (v1 x) (v2 x) (v3 x))
    (by unfold QT1; fun_prop) hRa hRb ?_ ?_ ?_
  · intro x hx hxB
    have dW := hW.dW x hx; have dP1 := hW.p1.d x hx; have dP2 := hW.p2.d x hx; have dP3 := hW.p3.d x hx
    have da2 := ha2.d x hx; have da1 := ha1.d x hx; have da1' := ha1'.d x hx
    have da0 := ha0.d x hx; have da0' := ha0'.d x hx
    have d0 := hv.d0 x hx; have d1 := hv.d1 x hx; have d2 := hv.d2 x hx; have d3 := hv.d3 x hx hxB
    have dcf := (((((dP1.pow 3).div_const 2).sub ((dP1.mul dP2).const_mul (3 / 2 : ℝ))).sub (dP1.mul da2)).add
      (dP3.div_const 2)).sub (da1.div_const 2)
    have hin := ((((((dP1.mul (d3.mul d3)).add (da0.mul (d0.mul d3))).add (da1.mul (d1.mul d3))).sub
      (((dP1.mul da0).add da0').mul (d0.mul d2))).sub ((((dP1.mul da1).add da0).add da1').mul (d1.mul d2))).add
      (dcf.mul (d2.mul d2))).add (((dP1.pow 2).sub dP2).mul (d2.mul d3))
    refine (dW.mul hin).congr_deriv ?_
    simp only [mu1Form, D2f, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
    push_cast
    ring
  · have i1 : IntervalIntegrable (fun x => W x * D2f (P1 x) (P2 x) (v2 x) (v3 x) 0
        * (a2 x * v2 x + a1 x * v1 x + a0 x * v0 x)) volume a b :=
      ContinuousOn.intervalIntegrable_of_Icc hab (by unfold D2f; fun_prop)
    have i2 : IntervalIntegrable (fun x => (W x * (a2 x * v2 x + a1 x * v1 x + a0 x * v0 x)
        - W x * D2f (P1 x) (P2 x) (v2 x) (v3 x) 0) * v4 x) volume a b :=
      hv.i4.continuousOn_mul (by rw [uI]; unfold D2f; fun_prop)
    convert (i1.add i2).sub h44 using 1
    funext x; simp only [D2f]; ring
  · have i1 : IntervalIntegrable (fun x => -(1 / 2 + 1 / 2) * (W x * v4 x ^ 2)) volume a b := h44.const_mul _
    have i2 : IntervalIntegrable (fun x => (-(W x * (2 * (P1 x ^ 2 - P2 x) - a2 x) * v2 x)) * v4 x) volume a b :=
      hv.i4.continuousOn_mul (by rw [uI]; fun_prop)
    have i3 : IntervalIntegrable (fun x => -W x * mu1Form (P1 x) (P2 x) (P3 x) (P4 x) (a2 x) (a2' x) (a2'' x)
        (2 * a2' x + a1 x) (2 * a2'' x + a1' x) (a2'' x + 2 * a1' x + a0 x) * v2 x ^ 2
        + W x * v2 x * ((a1'' x + 2 * a0' x) * v1 x + a0'' x * v0 x)
        - (1 / 2) * (W x * ((2 * (P1 x ^ 2 - P2 x) - a2 x) * v2 x) ^ 2)) volume a b :=
      ContinuousOn.intervalIntegrable_of_Icc hab (by simp only [mu1Form]; fun_prop)
    convert (i1.add i2).add i3 using 1
    funext x; ring

/-- **`T₁`, level 2, with vanishing end flux** (the inequality of `EI2.t1_level2` under `W·QT1 = 0` at the ends). -/
theorem t1_level2_flux (hab : a ≤ b) (hW : WJet4 a b W P1 P2 P3 P4) (ha2 : C1J a b a2 a2')
    (ha2' : C1J a b a2' a2'') (ha1 : C1J a b a1 a1') (ha1' : C1J a b a1' a1'') (ha0 : C1J a b a0 a0')
    (ha0' : C1J a b a0' a0'') (hv : Jet4 a b B v0 v1 v2 v3 v4)
    (hRa : W a * QT1 (P1 a) (P2 a) (P3 a) (a2 a) (a1 a) (a1' a) (a0 a) (a0' a) (v0 a) (v1 a) (v2 a) (v3 a) = 0)
    (hRb : W b * QT1 (P1 b) (P2 b) (P3 b) (a2 b) (a1 b) (a1' b) (a0 b) (a0' b) (v0 b) (v1 b) (v2 b) (v3 b) = 0)
    (h44 : IntervalIntegrable (fun x => W x * v4 x ^ 2) volume a b) :
    ∫ x in a..b, W x * D2f (P1 x) (P2 x) (v2 x) (v3 x) (v4 x)
        * (-v4 x + a2 x * v2 x + a1 x * v1 x + a0 x * v0 x)
      ≤ -(1 / 2) * (∫ x in a..b, W x * v4 x ^ 2)
        - (∫ x in a..b, W x * mu1Form (P1 x) (P2 x) (P3 x) (P4 x) (a2 x) (a2' x) (a2'' x) (2 * a2' x + a1 x)
            (2 * a2'' x + a1' x) (a2'' x + 2 * a1' x + a0 x) * v2 x ^ 2)
        + ∫ x in a..b, W x * v2 x * ((a1'' x + 2 * a0' x) * v1 x + a0'' x * v0 x) := by
  rw [T1L2_identity_flux hab hW ha2 ha2' ha1 ha1' ha0 ha0' hv hRa hRb h44]
  have cW := hW.cW; have cP1 := hW.p1.c; have cP2 := hW.p1.c'; have cP3 := hW.p2.c'; have cP4 := hW.p3.c'
  have ca2 := ha2.c; have ca2' := ha2.c'; have ca2'' := ha2'.c'; have ca1 := ha1.c; have ca1' := ha1.c'
  have ca1'' := ha1'.c'; have ca0 := ha0.c; have ca0' := ha0.c'; have ca0'' := ha0'.c'
  have c0 := hv.c0; have c1 := hv.c1; have c2 := hv.c2
  have uI : uIcc a b = Icc a b := uIcc_of_le hab
  have ii : ∀ {h : ℝ → ℝ}, ContinuousOn h (Icc a b) → IntervalIntegrable h volume a b :=
    fun hh => hh.intervalIntegrable_of_Icc hab
  have iM : IntervalIntegrable (fun x => W x * mu1Form (P1 x) (P2 x) (P3 x) (P4 x) (a2 x) (a2' x) (a2'' x)
      (2 * a2' x + a1 x) (2 * a2'' x + a1' x) (a2'' x + 2 * a1' x + a0 x) * v2 x ^ 2) volume a b :=
    ii (by simp only [mu1Form]; fun_prop)
  have iE : IntervalIntegrable (fun x => W x * v2 x * ((a1'' x + 2 * a0' x) * v1 x + a0'' x * v0 x)) volume a b :=
    ii (by fun_prop)
  have iS : IntervalIntegrable (fun x => (1 / 2) * (W x * (v4 x + (2 * (P1 x ^ 2 - P2 x) - a2 x) * v2 x) ^ 2))
      volume a b := by
    have j1 : IntervalIntegrable (fun x => (2 * (W x * (2 * (P1 x ^ 2 - P2 x) - a2 x) * v2 x)) * v4 x) volume a b :=
      hv.i4.continuousOn_mul (by rw [uI]; fun_prop)
    have j2 : IntervalIntegrable (fun x => W x * ((2 * (P1 x ^ 2 - P2 x) - a2 x) * v2 x) ^ 2) volume a b :=
      ii (by fun_prop)
    convert ((h44.add j1).add j2).const_mul (1 / 2 : ℝ) using 1
    funext x; ring
  have iA : IntervalIntegrable (fun x => -(1 / 2) * (W x * v4 x ^ 2)
      - W x * mu1Form (P1 x) (P2 x) (P3 x) (P4 x) (a2 x) (a2' x) (a2'' x) (2 * a2' x + a1 x)
          (2 * a2'' x + a1' x) (a2'' x + 2 * a1' x + a0 x) * v2 x ^ 2
      + W x * v2 x * ((a1'' x + 2 * a0' x) * v1 x + a0'' x * v0 x)) volume a b :=
    ((h44.const_mul _).sub iM).add iE
  calc _ ≤ ∫ x in a..b, (-(1 / 2) * (W x * v4 x ^ 2)
          - W x * mu1Form (P1 x) (P2 x) (P3 x) (P4 x) (a2 x) (a2' x) (a2'' x) (2 * a2' x + a1 x)
              (2 * a2'' x + a1' x) (a2'' x + 2 * a1' x + a0 x) * v2 x ^ 2
          + W x * v2 x * ((a1'' x + 2 * a0' x) * v1 x + a0'' x * v0 x)) := by
        refine intervalIntegral.integral_mono_on hab (iA.sub iS) iA fun x hx => ?_
        have := mul_nonneg (hW.pos x hx).le (sq_nonneg (v4 x + (2 * (P1 x ^ 2 - P2 x) - a2 x) * v2 x))
        linarith
    _ = _ := by
        rw [intervalIntegral.integral_add ((h44.const_mul _).sub iM) iE,
          intervalIntegral.integral_sub (h44.const_mul _) iM, intervalIntegral.integral_const_mul]

end Generic

/-! ### The coefficients of `L` and their jets -/

/-- `a₁ = −(5km + q/4) = −l₁`. -/
def a1R (S : Shrinker) (x : ℝ) : ℝ := -(5 * S.k x * S.m x + S.q x / 4)
/-- `a₁′ = −5m² − (3/2)kp − ¼`. -/
def a1R' (S : Shrinker) (x : ℝ) : ℝ := -(5 * S.m x ^ 2) - 3 / 2 * (S.k x * S.p x) - 1 / 4
/-- `a₁″ = −4mp + (3/2)k²q`. -/
def a1R'' (S : Shrinker) (x : ℝ) : ℝ := -(4 * (S.m x * S.p x)) + 3 / 2 * (S.k x ^ 2 * S.q x)
/-- `a₀ = ¼ − 3m² − kp = c₀`. -/
def a0R (S : Shrinker) (x : ℝ) : ℝ := 1 / 4 - 3 * S.m x ^ 2 - S.k x * S.p x
/-- `a₀′ = −(5/2)mp + k²q`. -/
def a0R' (S : Shrinker) (x : ℝ) : ℝ := -(5 / 2) * (S.m x * S.p x) + S.k x ^ 2 * S.q x

section Coef
variable (S : Shrinker) (a b : ℝ)

theorem c1j_a1R : C1J a b (a1R S) (a1R' S) := by
  have := K6.continuous_k S; have := K6.continuous_m S; have := K6.continuous_p S; have := K6.continuous_q S
  refine ⟨by unfold a1R; fun_prop, by unfold a1R'; fun_prop, fun x _ => ?_⟩
  exact ((((GraphOp.Fr.hasDerivAt_k S x).const_mul 5).mul (GraphOp.Fr.hasDerivAt_m S x)).add
    ((GraphOp.Fr.hasDerivAt_q S x).div_const 4)).neg.congr_deriv (by unfold a1R'; ring)

theorem c1j_a1R' : C1J a b (a1R' S) (a1R'' S) := by
  have := K6.continuous_k S; have := K6.continuous_m S; have := K6.continuous_p S; have := K6.continuous_q S
  refine ⟨by unfold a1R'; fun_prop, by unfold a1R''; fun_prop, fun x _ => ?_⟩
  exact (((((GraphOp.Fr.hasDerivAt_m S x).pow 2).const_mul 5).neg.sub
    (((GraphOp.Fr.hasDerivAt_k S x).mul (GraphOp.Fr.hasDerivAt_p S x)).const_mul (3 / 2 : ℝ))).sub_const
    (1 / 4 : ℝ)).congr_deriv (by unfold a1R''; push_cast; ring)

theorem c1j_a0R : C1J a b (a0R S) (a0R' S) := by
  have := K6.continuous_k S; have := K6.continuous_m S; have := K6.continuous_p S; have := K6.continuous_q S
  refine ⟨by unfold a0R; fun_prop, by unfold a0R'; fun_prop, fun x _ => ?_⟩
  exact ((((GraphOp.Fr.hasDerivAt_m S x).pow 2).const_mul 3).const_sub (1 / 4 : ℝ) |>.sub
    ((GraphOp.Fr.hasDerivAt_k S x).mul (GraphOp.Fr.hasDerivAt_p S x))).congr_deriv
    (by unfold a0R'; push_cast; ring)

theorem c1j_a0R' : C1J a b (a0R' S) (e0R S) := by
  have := K6.continuous_k S; have := K6.continuous_m S; have := K6.continuous_p S; have := K6.continuous_q S
  refine ⟨by unfold a0R'; fun_prop, by unfold e0R; fun_prop, fun x _ => ?_⟩
  exact ((((GraphOp.Fr.hasDerivAt_m S x).mul (GraphOp.Fr.hasDerivAt_p S x)).const_mul (-(5 / 2) : ℝ)).add
    (((GraphOp.Fr.hasDerivAt_k S x).pow 2).mul (GraphOp.Fr.hasDerivAt_q S x))).congr_deriv
    (by simp only [Pi.pow_apply]; unfold e0R; push_cast; ring)

end Coef

theorem mu2R_eq (S : Shrinker) (x : ℝ) :
    mu2R S x = mu1Form (dphi x) (dphi2 x) (iteratedDeriv 2 dphi x) (iteratedDeriv 3 dphi x) (a2H S x) (a2H' S x)
      (a2H'' S x) (2 * a2H' S x + a1R S x) (2 * a2H'' S x + a1R' S x) (a2H'' S x + 2 * a1R' S x + a0R S x) := by
  have e1 : c1tR S x = 2 * a2H' S x + a1R S x := by unfold c1tR a2H' a1R; ring
  have e2 : c1tR' S x = 2 * a2H'' S x + a1R' S x := by unfold c1tR' a2H'' a1R'; ring
  have e3 : c0tR S x = a2H'' S x + 2 * a1R' S x + a0R S x := by unfold c0tR a2H'' a1R' a0R; ring
  unfold mu2R; rw [e1, e2, e3]; rfl

theorem e1R_eq (S : Shrinker) (x : ℝ) : e1R S x = a1R'' S x + 2 * a0R' S x := by
  unfold e1R a1R'' a0R'; ring

/-! ### The weight `ρ` to fourth order -/

theorem rho_wJet4 (a b : ℝ) : WJet4 a b rho dphi dphi2 (iteratedDeriv 2 dphi) (iteratedDeriv 3 dphi) where
  toWJet2 := rho_wJet2 a b
  p2 := by
    have hd := contDiff_dphi.differentiable_iteratedDeriv 1 (by norm_num)
    refine ⟨(contDiff_dphi.continuous_deriv (by norm_num)).continuousOn,
      (contDiff_dphi.continuous_iteratedDeriv 2 (by norm_num)).continuousOn, fun x _ => ?_⟩
    have h := (hd x).hasDerivAt
    rw [← iteratedDeriv_succ, iteratedDeriv_one] at h
    exact h
  p3 := by
    have hd := contDiff_dphi.differentiable_iteratedDeriv 2 (by norm_num)
    refine ⟨(contDiff_dphi.continuous_iteratedDeriv 2 (by norm_num)).continuousOn,
      (contDiff_dphi.continuous_iteratedDeriv 3 (by norm_num)).continuousOn, fun x _ => ?_⟩
    have h := (hd x).hasDerivAt
    rw [← iteratedDeriv_succ] at h
    exact h

/-! ### Point facts at the tip -/

/-- The derivative at `0` of an even function vanishes. -/
theorem deriv_zero_of_even {f : ℝ → ℝ} {d : ℝ} (he : ∀ x, f (-x) = f x) (hd : HasDerivAt f d 0) : d = 0 := by
  have h1 : HasDerivAt (fun x => f (-x)) (-d) 0 := by
    have hg : HasDerivAt (Neg.neg : ℝ → ℝ) (-1) 0 := hasDerivAt_neg 0
    have hd' : HasDerivAt f d (-(0 : ℝ)) := by rwa [neg_zero]
    have := hd'.scomp (0 : ℝ) hg
    simpa [Function.comp_def] using this
  have e : (fun x => f (-x)) = f := funext he
  rw [e] at h1
  have := hd.unique h1
  linarith

theorem m_zero (S : Shrinker) : S.m 0 = 0 :=
  deriv_zero_of_even S.k_neg (GraphOp.Fr.hasDerivAt_k S 0)

theorem q_zero (S : Shrinker) : S.q 0 = 0 := by
  have hs := S.sym 0
  rw [neg_zero] at hs
  have him : (S.Γ 0).im = 0 := by
    have := congrArg Complex.im hs
    rw [Complex.conj_im] at this
    linarith
  simp only [Shrinker.q, Shrinker.T, S.tip_tangent, Complex.inner, Complex.mul_re, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, him]
  ring

theorem dphi2_even (x : ℝ) : dphi2 (-x) = dphi2 x := by
  rw [dphi2_eq, dphi2_eq, neg_sq]

theorem P3_zero : iteratedDeriv 2 dphi 0 = 0 :=
  deriv_zero_of_even dphi2_even ((rho_wJet4 (-1) 1).p2.d 0 ⟨by norm_num, by norm_num⟩)

theorem a1R_zero (S : Shrinker) : a1R S 0 = 0 := by
  unfold a1R; rw [m_zero, q_zero]; ring

theorem a0R'_zero (S : Shrinker) : a0R' S 0 = 0 := by
  unfold a0R'; rw [m_zero, q_zero]; ring

/-! ### Jets of the test class -/

/-- Odd derivatives of a function even on `(−1, 1)` vanish at `0`. -/
theorem iteratedDeriv_odd_zero {v : ℝ → ℝ} (hev : ∀ x ∈ Ioo (-1 : ℝ) 1, v (-x) = v x) (n : ℕ)
    (hn : (-1 : ℝ) ^ n = -1) : iteratedDeriv n v 0 = 0 := by
  have he : (fun x => v (-x)) =ᶠ[𝓝 0] v := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with x hx
    exact hev x hx
  have h := he.iteratedDeriv_eq n
  rw [iteratedDeriv_comp_neg, neg_zero, hn, smul_eq_mul] at h
  linarith

/-- Derivatives up to order `n` vanish at the left end `b` of a half line `[b, ∞)` on which `v = 0`. -/
theorem iteratedDeriv_zero_of_zero_right {n : ℕ} {v : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O) (hv : ContDiffOn ℝ n v O)
    {b : ℝ} (hb : b ∈ O) (hz : ∀ x, b ≤ x → v x = 0) {j : ℕ} (hj : j ≤ n) : iteratedDeriv j v b = 0 := by
  have hc : ContinuousAt (iteratedDeriv j v) b :=
    (continuousOn_iteratedDeriv_of hO hv hj).continuousAt (hO.mem_nhds hb)
  have h0 : ∀ x, b < x → iteratedDeriv j v x = 0 := by
    intro x hx
    have he : v =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact hz y (le_of_lt hy)
    rw [he.iteratedDeriv_eq j]
    simp
  have ht : Tendsto (iteratedDeriv j v) (𝓝[>] b) (𝓝 (iteratedDeriv j v b)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  have ht0 : Tendsto (iteratedDeriv j v) (𝓝[>] b) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (h0 x hx).symm
  exact tendsto_nhds_unique ht ht0

section Jet
variable {S : Shrinker} {v : ℝ → ℝ}

theorem specClass_jet4 (hv : SpecClass S v) {Bv : Finset ℝ}
    (hBv : ∀ x ∈ Ioo (-1 : ℝ) (S.xChi1 + 1), x ∉ Bv → ContDiffAt ℝ 4 v x)
    {M : ℝ} (hM : ∀ x ∈ Icc (0 : ℝ) S.xChi1, x ∉ Bv → |iteratedDeriv 4 v x| ≤ M) (hb0 : 0 ≤ S.xChi1) :
    Jet4 0 S.xChi1 Bv v (deriv v) (iteratedDeriv 2 v) (iteratedDeriv 3 v) (iteratedDeriv 4 v) := by
  have hsub : Icc (0 : ℝ) S.xChi1 ⊆ Ioo (-1) (S.xChi1 + 1) := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsub' : Ioo (0 : ℝ) S.xChi1 ⊆ Ioo (-1) (S.xChi1 + 1) := fun x hx => hsub (Ioo_subset_Icc_self hx)
  have cj : ∀ j ≤ 3, ContinuousOn (iteratedDeriv j v) (Icc 0 S.xChi1) := fun j hj =>
    (continuousOn_iteratedDeriv_of isOpen_Ioo hv.c3 (by exact_mod_cast hj)).mono hsub
  have dj : ∀ j < 3, ∀ x ∈ Ioo (0 : ℝ) S.xChi1, HasDerivAt (iteratedDeriv j v) (iteratedDeriv (j + 1) v x) x :=
    fun j hj x hx => hasDerivAt_iteratedDeriv_of isOpen_Ioo hv.c3 (hsub' hx) (by exact_mod_cast hj)
  refine ⟨?_, ?_, cj 2 (by norm_num), cj 3 (by norm_num), fun x hx => ?_, fun x hx => ?_,
    fun x hx => dj 2 (by norm_num) x hx, fun x hx hxB => ?_, ?_⟩
  · simpa using cj 0 (by norm_num)
  · simpa [iteratedDeriv_one] using cj 1 (by norm_num)
  · simpa [iteratedDeriv_one] using dj 0 (by norm_num) x hx
  · simpa [iteratedDeriv_one] using dj 1 (by norm_num) x hx
  · exact hasDerivAt_iteratedDeriv_of_contDiffAt (hBv x (hsub' hx) hxB) (by norm_num)
  · exact intervalIntegrable_of_bdd_off hb0 (measurable_iteratedDeriv_succ v 3) Bv hM

end Jet

/-! ### Level-2 Gårding -/

/-- **Level-2 Gårding on the half line** (`garding2_statement`, `E2_AUDIT.md` §1 T1). -/
theorem garding2 : garding2_statement := by
  intro S C hG hlo hhi v hv
  obtain ⟨Bv, hBv, M4, hM4⟩ := hv.c4
  have hb0 : 0 ≤ S.xChi1 := by unfold Shrinker.xChi1; linarith
  have hJ := specClass_jet4 hv hBv hM4 hb0
  set b := S.xChi1 with hbdef
  -- the flux vanishes at both ends
  have hv1 : deriv v 0 = 0 := by
    rw [← iteratedDeriv_one]; exact iteratedDeriv_odd_zero hv.even 1 (by norm_num)
  have hv3 : iteratedDeriv 3 v 0 = 0 := iteratedDeriv_odd_zero hv.even 3 (by norm_num)
  have hbO : b ∈ Ioo (-1 : ℝ) (b + 1) := ⟨by linarith, by linarith⟩
  have hz : ∀ x, b ≤ x → v x = 0 := hv.supp
  have hv2b : iteratedDeriv 2 v b = 0 := iteratedDeriv_zero_of_zero_right isOpen_Ioo hv.c3 hbO hz (by norm_num)
  have hv3b : iteratedDeriv 3 v b = 0 := iteratedDeriv_zero_of_zero_right isOpen_Ioo hv.c3 hbO hz (by norm_num)
  have hRa : rho 0 * QT1 (dphi 0) (dphi2 0) (iteratedDeriv 2 dphi 0) (a2H S 0) (a1R S 0) (a1R' S 0) (a0R S 0)
      (a0R' S 0) (v 0) (deriv v 0) (iteratedDeriv 2 v 0) (iteratedDeriv 3 v 0) = 0 := by
    rw [dphi_zero, P3_zero, a1R_zero, a0R'_zero, hv1, hv3]; unfold QT1; ring
  have hRb : rho b * QT1 (dphi b) (dphi2 b) (iteratedDeriv 2 dphi b) (a2H S b) (a1R S b) (a1R' S b) (a0R S b)
      (a0R' S b) (v b) (deriv v b) (iteratedDeriv 2 v b) (iteratedDeriv 3 v b) = 0 := by
    rw [hv2b, hv3b]; unfold QT1; ring
  -- integrability of `ρ v⁗²`
  have b4 : BM b Bv (iteratedDeriv 4 v) := ⟨measurable_iteratedDeriv_succ v 3, M4, hM4⟩
  have br : BM b Bv rho := BM.of_cont continuous_rhoE.continuousOn continuous_rhoE.measurable
  have h44 : IntervalIntegrable (fun x => rho x * iteratedDeriv 4 v x ^ 2) volume 0 b := (br.mul b4.sq).ii hb0
  have h := t1_level2_flux hb0 (rho_wJet4 0 b) (c1j_a2 S 0 b) (c1j_a2' S 0 b) (c1j_a1R S 0 b) (c1j_a1R' S 0 b)
    (c1j_a0R S 0 b) (c1j_a0R' S 0 b) hJ hRa hRb h44
  -- continuity
  have hW0 : ∀ x ∈ Icc (0 : ℝ) b, 0 ≤ rho x := fun x _ => (rho_pos x).le
  have cW := continuous_rhoE.continuousOn (s := Icc 0 b)
  have j0 := hJ.c0; have j1 := hJ.c1; have j2 := hJ.c2
  have := K6.continuous_k S; have := K6.continuous_m S; have := K6.continuous_p S; have := K6.continuous_q S
  have ce1 : ContinuousOn (e1R S) (Icc 0 b) := by unfold e1R; fun_prop
  have ce0 : ContinuousOn (e0R S) (Icc 0 b) := by unfold e0R; fun_prop
  have cmu : ContinuousOn (fun x => mu1Form (dphi x) (dphi2 x) (iteratedDeriv 2 dphi x) (iteratedDeriv 3 dphi x)
        (a2H S x) (a2H' S x) (a2H'' S x) (2 * a2H' S x + a1R S x) (2 * a2H'' S x + a1R' S x)
        (a2H'' S x + 2 * a1R' S x + a0R S x)) (Icc 0 b) := by
    have cw := rho_wJet4 0 b
    have cP1 := cw.p1.c; have cP2 := cw.p1.c'; have cP3 := cw.p2.c'; have cP4 := cw.p3.c'
    have ca2 := (c1j_a2 S 0 b).c; have ca2' := (c1j_a2 S 0 b).c'
    have ca2'' := (c1j_a2' S 0 b).c'; have ca1 := (c1j_a1R S 0 b).c
    have ca1' := (c1j_a1R S 0 b).c'; have ca0 := (c1j_a0R S 0 b).c
    simp only [mu1Form]; fun_prop
  -- the left side
  have hLHS : ipRho S (LAt S v) (Drho v)
      = ∫ x in (0 : ℝ)..b, rho x * D2f (dphi x) (dphi2 x) (iteratedDeriv 2 v x) (iteratedDeriv 3 v x)
          (iteratedDeriv 4 v x) * (-iteratedDeriv 4 v x + a2H S x * iteratedDeriv 2 v x
          + a1R S x * deriv v x + a0R S x * v x) := by
    unfold ipRho
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [LAt, Lop, l1, GraphOp.c0, Drho, D2f, a2H, a1R, a0R]
    ring
  -- the `μ₂` term
  have hmu : -(∫ x in (0 : ℝ)..b, rho x * mu1Form (dphi x) (dphi2 x) (iteratedDeriv 2 dphi x)
        (iteratedDeriv 3 dphi x) (a2H S x) (a2H' S x) (a2H'' S x) (2 * a2H' S x + a1R S x)
        (2 * a2H'' S x + a1R' S x) (a2H'' S x + 2 * a1R' S x + a0R S x) * iteratedDeriv 2 v x ^ 2)
      ≤ C.R143 * normRhoSq S (iteratedDeriv 2 v) := by
    unfold normRhoSq
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on hb0
      ((ContinuousOn.intervalIntegrable_of_Icc hb0 ((cW.mul cmu).mul (j2.pow 2))).neg)
      (ContinuousOn.intervalIntegrable_of_Icc hb0 ((cW.mul (j2.pow 2)).const_smul C.R143)) fun x hx => ?_
    have hg := (hG.gard x hx).1
    have := mul_le_mul_of_nonneg_right hg (mul_nonneg (hW0 x hx) (sq_nonneg (iteratedDeriv 2 v x)))
    rw [mu2R_eq] at this
    linarith
  -- the `e₁`, `e₀` terms
  have he : ∫ x in (0 : ℝ)..b, rho x * iteratedDeriv 2 v x * ((a1R'' S x + 2 * a0R' S x) * deriv v x
        + e0R S x * v x)
      = (∫ x in (0 : ℝ)..b, rho x * e1R S x * deriv v x * iteratedDeriv 2 v x)
        + ∫ x in (0 : ℝ)..b, rho x * e0R S x * v x * iteratedDeriv 2 v x := by
    rw [← intervalIntegral.integral_add (ContinuousOn.intervalIntegrable_of_Icc hb0 (by fun_prop))
      (ContinuousOn.intervalIntegrable_of_Icc hb0 (by fun_prop))]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [e1R_eq]; ring
  have b1 := integral_W_coef_mul_le hb0 hW0 cW ce1 j1 j2 fun x hx => (hG.gard x hx).2.1
  have b0 := integral_W_coef_mul_le hb0 hW0 cW ce0 j0 j2 fun x hx => (hG.gard x hx).2.2
  have n1 : nrm S (iteratedDeriv 1 v) = wl2 rho 0 b (deriv v) := by
    rw [iteratedDeriv_one]; rfl
  have n0 : nrm S v = wl2 rho 0 b v := rfl
  have n2 : nrm S (iteratedDeriv 2 v) = wl2 rho 0 b (iteratedDeriv 2 v) := rfl
  rw [hLHS, n1, n0, n2]
  rw [he] at h
  have e4 : normRhoSq S (iteratedDeriv 4 v) = ∫ x in (0 : ℝ)..b, rho x * iteratedDeriv 4 v x ^ 2 := rfl
  rw [e4]
  linarith

/-- **E2 `lin`**, proved outright (`E2_lin_of_garding2` with `garding2`). -/
theorem E2_lin : E2_lin_statement := E2_lin_of_garding2 garding2

/-- info: 'CWFlow.Hairclip.E02S.garding2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms garding2
/-- info: 'CWFlow.Hairclip.E02S.E2_lin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms E2_lin

end CWFlow.Hairclip.E02S
