import CWFlow.Hairclip.EI2.Statement
import CWFlow.Hairclip.K6.T1

/-!
# WP-21c: proofs of `T1_level2_statement` and `T8_level2_identity_statement` (one flux identity each)

`T₁`, level 2 (RC3 §4, the form route): with `h = P₁² − P₂`, `A = 2h − a₂`, `c₁ = 2a₂′ + a₁`, `c₀ = a₂″ + 2a₁′ + a₀`,
the flux `R = W·Q`,
`Q = P₁v‴² + a₀vv‴ + a₁v′v‴ − (P₁a₀ + a₀′)vv″ − (P₁a₁ + a₀ + a₁′)v′v″ + (P₁³/2 − 3P₁P₂/2 − P₁a₂ + P₃/2 − a₁/2)v″²
  + (P₁² − P₂)v″v‴`
(`WP21c/tools/d4_flux.py`: `Q = (R_A + R_B)/W` of `RC3/tools/rc3_d4_form.py`, residual 0) satisfies, off `B`,
`R′ = W D₂v L₁v − (−½Wv⁗² − Wμ₂v″² + Wv″(e₁v′ + e₀v) − ½W(v⁗ + Av″)²)`. `Q` contains `v … v‴` only and vanishes where
`v″ = v‴ = 0`. Dropping `−½W(v⁗ + Av″)² ≤ 0` gives the statement.

`T₈`, level 2: the flux `R = W((v‴ − P₁v″)(Av′ + Bv) − v″(A′v′ + Av″ + Bv′) + Av″²/2)` (`WP21c/tools/t8_flux.py`).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EI2

open CWFlow.Hairclip.K6

/-- The flux of the level-2 Gårding identity, divided by `W`. -/
def QT1 (P1 P2 P3 a2 a1 a1' a0 a0' v0 v1 v2 v3 : ℝ) : ℝ :=
  P1 * (v3 * v3) + a0 * (v0 * v3) + a1 * (v1 * v3) - (P1 * a0 + a0') * (v0 * v2)
    - (P1 * a1 + a0 + a1') * (v1 * v2)
    + (P1 ^ 3 / 2 - 3 / 2 * (P1 * P2) - P1 * a2 + P3 / 2 - a1 / 2) * (v2 * v2) + (P1 ^ 2 - P2) * (v2 * v3)

section
variable {a b : ℝ} {B : Finset ℝ}
  {W P1 P2 P3 P4 a2 a2' a2'' a1 a1' a1'' a0 a0' a0'' v0 v1 v2 v3 v4 : ℝ → ℝ}

theorem T1L2_identity (hab : a ≤ b) (hW : WJet4 a b W P1 P2 P3 P4) (ha2 : C1J a b a2 a2')
    (ha2' : C1J a b a2' a2'') (ha1 : C1J a b a1 a1') (ha1' : C1J a b a1' a1'') (ha0 : C1J a b a0 a0')
    (ha0' : C1J a b a0' a0'') (hv : Jet4 a b B v0 v1 v2 v3 v4)
    (h2a : v2 a = 0) (h3a : v3 a = 0) (h2b : v2 b = 0) (h3b : v3 b = 0)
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
    (by unfold QT1; fun_prop) (by simp [QT1, h2a, h3a]) (by simp [QT1, h2b, h3b]) ?_ ?_ ?_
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

theorem t1_level2 : T1_level2_statement := by
  intro a b B W P1 P2 P3 P4 a2 a2' a2'' a1 a1' a1'' a0 a0' a0'' v0 v1 v2 v3 v4 hab hW ha2 ha2' ha1 ha1' ha0 ha0'
    hv h2a h3a h2b h3b h44
  rw [T1L2_identity hab hW ha2 ha2' ha1 ha1' ha0 ha0' hv h2a h3a h2b h3b h44]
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

theorem t8_level2_identity : T8_level2_identity_statement := by
  intro a b B W P1 P2 A A' A'' Bc Bc' v0 v1 v2 v3 v4 hab hW hA hA' hB hv h2a h3a h2b h3b
  have cW := hW.cW; have cP1 := hW.p1.c; have cP2 := hW.p1.c'
  have cA := hA.c; have cA' := hA.c'; have cA'' := hA'.c'; have cB := hB.c; have cB' := hB.c'
  have c0 := hv.c0; have c1 := hv.c1; have c2 := hv.c2; have c3 := hv.c3
  have uI : uIcc a b = Icc a b := uIcc_of_le hab
  refine integral_eq_of_flux hab B
    (R := fun x => W x * ((v3 x - P1 x * v2 x) * (A x * v1 x + Bc x * v0 x)
      - v2 x * (A' x * v1 x + A x * v2 x + Bc x * v1 x) + A x * v2 x ^ 2 / 2))
    (by fun_prop) (by simp [h2a, h3a]) (by simp [h2b, h3b]) ?_ ?_ ?_
  · intro x hx hxB
    have dW := hW.dW x hx; have dP1 := hW.p1.d x hx
    have dA := hA.d x hx; have dA' := hA'.d x hx; have dB := hB.d x hx
    have d0 := hv.d0 x hx; have d1 := hv.d1 x hx; have d2 := hv.d2 x hx; have d3 := hv.d3 x hx hxB
    have hin := (((d3.sub (dP1.mul d2)).mul ((dA.mul d1).add (dB.mul d0))).sub
      (d2.mul (((dA'.mul d1).add (dA.mul d2)).add (dB.mul d1)))).add ((dA.mul (d2.pow 2)).div_const 2)
    refine (dW.mul hin).congr_deriv ?_
    simp only [D2f, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
    push_cast
    ring
  · have i1 : IntervalIntegrable (fun x => W x * D2f (P1 x) (P2 x) (v2 x) (v3 x) 0 * (A x * v1 x + Bc x * v0 x))
        volume a b := ContinuousOn.intervalIntegrable_of_Icc hab (by unfold D2f; fun_prop)
    have i2 : IntervalIntegrable (fun x => (W x * (A x * v1 x + Bc x * v0 x)) * v4 x) volume a b :=
      hv.i4.continuousOn_mul (by rw [uI]; fun_prop)
    convert i1.add i2 using 1
    funext x; simp only [D2f]; ring
  · exact ContinuousOn.intervalIntegrable_of_Icc hab (by fun_prop)

end

/-- info: 'CWFlow.Hairclip.EI2.t1_level2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t1_level2
/-- info: 'CWFlow.Hairclip.EI2.t8_level2_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t8_level2_identity

end CWFlow.Hairclip.EI2
