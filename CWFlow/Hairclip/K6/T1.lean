import CWFlow.Hairclip.K6.EIStatement

/-!
# K6: proof of `T1_level0_statement` (`ei_lemma_v4c_v44.tex:129`, item (i), level 0)

The Gårding computation behind `μ₁` (`step3nl_v4c/agent_int/v2/int_garding.py`, `forms(a2, a1, a0)`), done as one flux
identity: with `h = ψ′² − ψ″`, `A = 2h − a₂`,
`R = W(−v v‴ + v′v″ − ψ′ v v″ + ψ′ v′² + h v v′ + ½(ψ′h − h′ + a₁) v²)` (vanishes where `v = v′ = 0`) satisfies
`R′ = W v (−v⁗ + a₂v″ + a₁v′ + a₀v) − (−½Wv″² − Wμv² − ½W(v″ + A v)²)` off `B`
(sympy: `K6/tools/flux_check.py`, "T1 compact flux residual: 0"). Dropping `−½W(v″ + Av)² ≤ 0` (Young) gives the
statement. The coefficient `a₂` enters `μ` only through `A²` (its derivatives cancel), so `R` contains no `a₂`.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.K6

theorem T1_identity {a b : ℝ} {B : Finset ℝ} {W P1 P2 P3 P4 a2 a2' a2'' a1 a1' a0 v0 v1 v2 v3 v4 : ℝ → ℝ}
    (hab : a ≤ b) (hW : WJet4 a b W P1 P2 P3 P4) (ha2 : C1J a b a2 a2') (ha2' : C1J a b a2' a2'')
    (ha1 : C1J a b a1 a1') (ha0 : ContinuousOn a0 (Icc a b)) (hv : Jet4 a b B v0 v1 v2 v3 v4)
    (h0a : v0 a = 0) (h1a : v1 a = 0) (h0b : v0 b = 0) (h1b : v1 b = 0) :
    ∫ x in a..b, W x * v0 x * (-v4 x + a2 x * v2 x + a1 x * v1 x + a0 x * v0 x)
      = ∫ x in a..b, (-(1 / 2) * (W x * v2 x ^ 2)
          - W x * mu1Form (P1 x) (P2 x) (P3 x) (P4 x) (a2 x) (a2' x) (a2'' x) (a1 x) (a1' x) (a0 x) * v0 x ^ 2
          - (1 / 2) * (W x * (v2 x + (2 * (P1 x ^ 2 - P2 x) - a2 x) * v0 x) ^ 2)) := by
  have cW := hW.cW; have cP1 := hW.p1.c; have cP2 := hW.p1.c'; have cP3 := hW.p2.c'; have cP4 := hW.p3.c'
  have ca2 := ha2.c; have ca2' := ha2.c'; have ca2'' := ha2'.c'; have ca1 := ha1.c; have ca1' := ha1.c'
  have c0 := hv.c0; have c1 := hv.c1; have c2 := hv.c2; have c3 := hv.c3
  refine integral_eq_of_flux hab B
    (R := fun x => W x * (-(v0 x * v3 x) + v1 x * v2 x - P1 x * (v0 x * v2 x) + P1 x * (v1 x * v1 x)
      + (P1 x ^ 2 - P2 x) * (v0 x * v1 x)
      + 1 / 2 * (P1 x * (P1 x ^ 2 - P2 x) - (2 * P1 x * P2 x - P3 x) + a1 x) * (v0 x * v0 x)))
    (by fun_prop) (by simp [h0a, h1a]) (by simp [h0b, h1b]) ?_ ?_ ?_
  · intro x hx hxB
    have dW := hW.dW x hx; have dP1 := hW.p1.d x hx; have dP2 := hW.p2.d x hx; have dP3 := hW.p3.d x hx
    have da1 := ha1.d x hx
    have d0 := hv.d0 x hx; have d1 := hv.d1 x hx; have d2 := hv.d2 x hx; have d3 := hv.d3 x hx hxB
    have dh := (dP1.pow 2).sub dP2
    have dh' := ((dP1.const_mul 2).mul dP2).sub dP3
    have dk := (((dP1.mul dh).sub dh').add da1).const_mul (1 / 2 : ℝ)
    have hin := (((((d0.mul d3).neg.add (d1.mul d2)).sub (dP1.mul (d0.mul d2))).add (dP1.mul (d1.mul d1))).add
      (dh.mul (d0.mul d1))).add (dk.mul (d0.mul d0))
    refine (dW.mul hin).congr_deriv ?_
    simp only [mu1Form, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.pow_apply]
    ring
  · have h1 : IntervalIntegrable (fun x => W x * v0 x * (a2 x * v2 x + a1 x * v1 x + a0 x * v0 x)) volume a b :=
      ContinuousOn.intervalIntegrable_of_Icc hab (by fun_prop)
    have h2 : IntervalIntegrable (fun x => (-(W x * v0 x)) * v4 x) volume a b :=
      hv.i4.continuousOn_mul (by rw [uIcc_of_le hab]; fun_prop)
    convert h1.add h2 using 1
    funext x; (try simp only [Pi.add_apply]); ring
  · refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
    simp only [mu1Form]
    fun_prop

theorem t1_level0 : T1_level0_statement := by
  intro a b B W P1 P2 P3 P4 a2 a2' a2'' a1 a1' a0 v0 v1 v2 v3 v4 hab hW ha2 ha2' ha1 ha0 hv h0a h1a h0b h1b
  rw [T1_identity hab hW ha2 ha2' ha1 ha0 hv h0a h1a h0b h1b]
  have cW := hW.cW; have cP1 := hW.p1.c; have cP2 := hW.p1.c'; have cP3 := hW.p2.c'; have cP4 := hW.p3.c'
  have ca2 := ha2.c; have ca2' := ha2.c'; have ca2'' := ha2'.c'; have ca1 := ha1.c; have ca1' := ha1.c'
  have c0 := hv.c0; have c2 := hv.c2
  have ii : ∀ {h : ℝ → ℝ}, ContinuousOn h (Icc a b) → IntervalIntegrable h volume a b :=
    fun hh => hh.intervalIntegrable_of_Icc hab
  have i1 : IntervalIntegrable (fun x => W x * v2 x ^ 2) volume a b := ii (by fun_prop)
  have i2 : IntervalIntegrable (fun x => W x * mu1Form (P1 x) (P2 x) (P3 x) (P4 x) (a2 x) (a2' x) (a2'' x) (a1 x)
      (a1' x) (a0 x) * v0 x ^ 2) volume a b := ii (by simp only [mu1Form]; fun_prop)
  have i3 : IntervalIntegrable (fun x => -(1 / 2) * (W x * v2 x ^ 2)
      - W x * mu1Form (P1 x) (P2 x) (P3 x) (P4 x) (a2 x) (a2' x) (a2'' x) (a1 x) (a1' x) (a0 x) * v0 x ^ 2
      - (1 / 2) * (W x * (v2 x + (2 * (P1 x ^ 2 - P2 x) - a2 x) * v0 x) ^ 2)) volume a b :=
    ii (by simp only [mu1Form]; fun_prop)
  calc _ ≤ ∫ x in a..b, (-(1 / 2) * (W x * v2 x ^ 2)
          - W x * mu1Form (P1 x) (P2 x) (P3 x) (P4 x) (a2 x) (a2' x) (a2'' x) (a1 x) (a1' x) (a0 x) * v0 x ^ 2) := by
        refine intervalIntegral.integral_mono_on hab i3 ((i1.const_mul _).sub i2) fun x hx => ?_
        have := mul_nonneg (hW.pos x hx).le (sq_nonneg (v2 x + (2 * (P1 x ^ 2 - P2 x) - a2 x) * v0 x))
        linarith
    _ = _ := by rw [intervalIntegral.integral_sub (i1.const_mul _) i2, intervalIntegral.integral_const_mul]

/-- `T₁` level 0 with the certified lower bound `μ ≥ MU` on `[a, b]`: `⟨v, L₁v⟩_W ≤ −MU·V₀² − ½V₂²`
(`ei:95`, `ei:129`; verifier `rhs_iv.py:365`, `I0n = MU1·V0² + ½V2²`). -/
theorem t1_level0_mu {a b MU : ℝ} {B : Finset ℝ} {W P1 P2 P3 P4 a2 a2' a2'' a1 a1' a0 v0 v1 v2 v3 v4 : ℝ → ℝ}
    (hab : a ≤ b) (hW : WJet4 a b W P1 P2 P3 P4) (ha2 : C1J a b a2 a2') (ha2' : C1J a b a2' a2'')
    (ha1 : C1J a b a1 a1') (ha0 : ContinuousOn a0 (Icc a b)) (hv : Jet4 a b B v0 v1 v2 v3 v4)
    (h0a : v0 a = 0) (h1a : v1 a = 0) (h0b : v0 b = 0) (h1b : v1 b = 0)
    (hmu : ∀ x ∈ Icc a b,
      MU ≤ mu1Form (P1 x) (P2 x) (P3 x) (P4 x) (a2 x) (a2' x) (a2'' x) (a1 x) (a1' x) (a0 x)) :
    ∫ x in a..b, W x * v0 x * (-v4 x + a2 x * v2 x + a1 x * v1 x + a0 x * v0 x)
      ≤ -MU * wl2 W a b v0 ^ 2 - (1 / 2) * wl2 W a b v2 ^ 2 := by
  have h := t1_level0 a b B W P1 P2 P3 P4 a2 a2' a2'' a1 a1' a0 v0 v1 v2 v3 v4 hab hW ha2 ha2' ha1 ha0 hv
    h0a h1a h0b h1b
  have hW0 : ∀ x ∈ Icc a b, 0 ≤ W x := fun x hx => (hW.pos x hx).le
  have cW := hW.cW; have cP1 := hW.p1.c; have cP2 := hW.p1.c'; have cP3 := hW.p2.c'; have cP4 := hW.p3.c'
  have ca2 := ha2.c; have ca2' := ha2.c'; have ca2'' := ha2'.c'; have ca1 := ha1.c; have ca1' := ha1.c'
  have c0 := hv.c0
  have ii : ∀ {h : ℝ → ℝ}, ContinuousOn h (Icc a b) → IntervalIntegrable h volume a b :=
    fun hh => hh.intervalIntegrable_of_Icc hab
  have hm : MU * ∫ x in a..b, W x * v0 x ^ 2 ≤ ∫ x in a..b, W x * mu1Form (P1 x) (P2 x) (P3 x) (P4 x) (a2 x)
      (a2' x) (a2'' x) (a1 x) (a1' x) (a0 x) * v0 x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab (ii (by fun_prop)) (ii (by simp only [mu1Form]; fun_prop)) fun x hx => ?_
    have := mul_le_mul_of_nonneg_right (hmu x hx) (mul_nonneg (hW0 x hx) (sq_nonneg (v0 x)))
    linarith
  rw [wl2_sq hab hW0, wl2_sq hab hW0]
  linarith

/-- info: 'CWFlow.Hairclip.K6.t1_level0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t1_level0

/-- info: 'CWFlow.Hairclip.K6.t1_level0_mu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t1_level0_mu

end CWFlow.Hairclip.K6
