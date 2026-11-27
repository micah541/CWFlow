import CWFlow.Hairclip.EI2.Statement
import CWFlow.Hairclip.EnergyV0

/-!
# WP-21c: proof of `energyV2_identity_statement` (`ei:74`, second identity; RC3 §6 item 2)

1. WP-17 (`energyV0_identity`) with `ζ = 1`, `g = v″`, `g_τ = q₂`: `V₂²` has derivative `2∫W v″ q₂` within
   `[τ_a, τ_b]`, continuous (`U:lem:leib` of `U1_regularity_v44.tex`).
2. At each `τ`, one flux identity (`U:lem:ibp`): `R = W v″ q₁ − W(v‴ − P₁v″) q` has `R′ = W v″ q₂ − W D₂v q` off `B`
   (`(Wv″)″ = W D₂v`; `WP21c/tools/t8_flux.py`, "energy V2 residual: 0"), and `R = 0` at each end where `q = q₁ = 0`
   or `v″ = v‴ = 0`. So `∫W v″ q₂ = ⟨D₂v, q⟩_W`.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EI2

open CWFlow.Hairclip.K6

theorem flux_v2q {W P1 P2 : ℝ → ℝ} {B : Finset ℝ} {u0 u1 u2 u3 u4 Q Q1 Q2 : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hW : WJet2 a b W P1 P2) (hv : Jet4 a b B u0 u1 u2 u3 u4)
    (hq : C1J a b Q Q1) (hq1 : C1J a b Q1 Q2)
    (ha : (Q a = 0 ∧ Q1 a = 0) ∨ (u2 a = 0 ∧ u3 a = 0)) (hb : (Q b = 0 ∧ Q1 b = 0) ∨ (u2 b = 0 ∧ u3 b = 0)) :
    ∫ x in a..b, W x * u2 x * Q2 x = ∫ x in a..b, W x * D2f (P1 x) (P2 x) (u2 x) (u3 x) (u4 x) * Q x := by
  have cW := hW.cW; have cP1 := hW.p1.c; have cP2 := hW.p1.c'
  have c2 := hv.c2; have c3 := hv.c3; have cq := hq.c; have cq1 := hq.c'; have cq2 := hq1.c'
  have uI : uIcc a b = Icc a b := uIcc_of_le hab
  refine integral_eq_of_flux hab B
    (R := fun x => W x * u2 x * Q1 x - W x * (u3 x - P1 x * u2 x) * Q x)
    (by fun_prop) ?_ ?_ ?_ ?_ ?_
  · rcases ha with h | h <;> simp [h.1, h.2]
  · rcases hb with h | h <;> simp [h.1, h.2]
  · intro x hx hxB
    have dW := hW.dW x hx; have dP1 := hW.p1.d x hx
    have d2 := hv.d2 x hx; have d3 := hv.d3 x hx hxB; have dq := hq.d x hx; have dq1 := hq1.d x hx
    refine (((dW.mul d2).mul dq1).sub ((dW.mul (d3.sub (dP1.mul d2))).mul dq)).congr_deriv ?_
    simp only [D2f, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    ring
  · exact ContinuousOn.intervalIntegrable_of_Icc hab (by fun_prop)
  · have i1 : IntervalIntegrable (fun x => W x * D2f (P1 x) (P2 x) (u2 x) (u3 x) 0 * Q x)
        volume a b := ContinuousOn.intervalIntegrable_of_Icc hab (by unfold D2f; fun_prop)
    have i2 : IntervalIntegrable (fun x => (W x * Q x) * u4 x) volume a b :=
      hv.i4.continuousOn_mul (by rw [uI]; fun_prop)
    convert i1.add i2 using 1
    funext x; simp only [D2f]; ring

theorem energyV2_identity : energyV2_identity_statement := by
  intro W P1 P2 B v0 v1 v2 v3 v4 q q1 q2 a b τa τb hab hW hv hq hv2 hq2 hd ha hb
  have h := energyV0_identity W (fun _ => 1) v2 q2 a b τa τb hab hW.cW continuousOn_const hv2 hq2 hd
  have hsq : V0sq W (fun _ => 1) v2 a b = V2sq W v2 a b := by
    funext τ; unfold V0sq V2sq; simp only [one_mul]
  have hpair : ∀ τ ∈ Icc τa τb, V0pair W (fun _ => 1) v2 q2 a b τ = V2pair W P1 P2 v2 v3 v4 q a b τ :=
    fun τ hτ => by
      have := flux_v2q hab hW (hv τ hτ) (hq τ hτ).1 (hq τ hτ).2 (ha τ hτ) (hb τ hτ)
      unfold V0pair V2pair; simpa only [one_mul] using this
  rw [hsq] at h
  refine ⟨fun τ hτ => ?_, h.2.congr fun τ hτ => (hpair τ hτ).symm⟩
  rw [← hpair τ hτ]
  exact h.1 τ hτ

/-- info: 'CWFlow.Hairclip.EI2.energyV2_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms energyV2_identity

end CWFlow.Hairclip.EI2
