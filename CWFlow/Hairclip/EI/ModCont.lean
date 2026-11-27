import CWFlow.Hairclip.EI.ModDecomp

/-!
# WP-21b, part 4: continuity of the pieces `t8 … t12` on `[10.25, 60]`

Every piece is continuous on `I = [10.25, 60]` (so every integral below is a true integral, no junk value): the
profile is smooth, `u₀ ∈ C⁴`, `w ∈ C⁴` on `(−1, 61)` (`EIReg`), `ζ ∈ C³`, and the denominators `1 − ku`, `1 − ku₀`
do not vanish on `I` (`al_ne`, `al0_ne`). The table derivatives are continuous through their closed forms.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EIMod

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS

/-- The interval of the `E_I` energies. -/
abbrev II : Set ℝ := Icc xIR0 xOR1

section cont

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : EIC} {α : ℝ} {w : ℝ → ℝ}

theorem cI {f : ℝ → ℝ} (hf : Continuous f) : ContinuousOn f II := hf.continuousOn

theorem cOw {f : ℝ → ℝ} (hf : ContinuousOn f Ow) : ContinuousOn f II := hf.mono Icc_sub_Ow

theorem contOn_inv_al (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (hr : EIReg D B w) :
    ContinuousOn (fun x => (1 - S.k x * (u0 D α x + w x))⁻¹) II := by
  have hc : ContinuousOn (fun x => 1 - S.k x * (u0 D α x + w x)) II :=
    continuousOn_const.sub ((cI (continuous_k S)).mul ((cI (continuous_u0j D α 0 (by norm_num))).add
      (cOw (w_contOn hr))))
  exact hc.inv₀ fun x hx => al_ne hT hA hb hx

theorem contOn_inv_al0 (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) :
    ContinuousOn (fun x => (1 - S.k x * u0 D α x)⁻¹) II := by
  have hc : ContinuousOn (fun x => 1 - S.k x * u0 D α x) II :=
    continuousOn_const.sub ((cI (continuous_k S)).mul (cI (continuous_u0j D α 0 (by norm_num))))
  exact hc.inv₀ fun x hx => al0_ne (w := w) hT hA hb hx

theorem continuous_u0 (D : SlowData) (α : ℝ) : Continuous (u0 D α) := (u0_contDiff D α).continuous

theorem continuous_u02 (D : SlowData) (α : ℝ) : Continuous (iteratedDeriv 2 (u0 D α)) :=
  continuous_u0j D α 2 (by norm_num)

/-- The test: a rational expression in the jets, with `fun_prop` and a non-vanishing discharger. -/
theorem contOn_A1u0' (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) :
    ContinuousOn (deriv (A1u0 S D α)) II := by
  have hal0 : ∀ x ∈ II, 1 - S.k x * u0 D α x ≠ 0 := fun x hx => al0_ne (w := w) hT hA hb hx
  have e : ∀ x ∈ II, deriv (A1u0 S D α) x
      = A1d (S.k x) (S.m x) (S.p x) (S.q x) (u0 D α x) (deriv (u0 D α) x) (iteratedDeriv 2 (u0 D α) x) :=
    fun x hx => (hasDerivAt_A1u0 S D α (hal0 x hx)).deriv
  refine ContinuousOn.congr ?_ e
  have := continuous_k S; have := continuous_m S; have := continuous_p S; have := continuous_q S
  have := continuous_u0 D α; have := continuous_u01 D α; have := continuous_u02 D α
  unfold A1d
  fun_prop (disch := (intro x hx; apply_rules [pow_ne_zero, mul_ne_zero]))

theorem contOn_B1u0' (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) :
    ContinuousOn (deriv (B1u0 S D α)) II := by
  have hal0 : ∀ x ∈ II, 1 - S.k x * u0 D α x ≠ 0 := fun x hx => al0_ne (w := w) hT hA hb hx
  have e : ∀ x ∈ II, deriv (B1u0 S D α) x
      = B1d (S.k x) (S.m x) (cosTh S x) (sinTh S x) (u0 D α x) (deriv (u0 D α) x) (iteratedDeriv 2 (u0 D α) x) :=
    fun x hx => (hasDerivAt_B1u0 S D α (hal0 x hx)).deriv
  refine ContinuousOn.congr ?_ e
  have := continuous_k S; have := continuous_m S; have := continuous_cosTh S; have := continuous_sinTh S
  have := continuous_u0 D α; have := continuous_u01 D α; have := continuous_u02 D α
  unfold B1d
  fun_prop (disch := (intro x hx; apply_rules [pow_ne_zero, mul_ne_zero]))

theorem contOn_t8 (hr : EIReg D B w) (a b : ℝ) : ContinuousOn (t8 S a b w) II := by
  have := cOw (v_contOn hr); have := cOw (v1_contOn hr)
  have := continuous_k S; have := continuous_p S; have := continuous_q S
  have := continuous_cosTh S; have := continuous_sinTh S
  unfold t8 T8f
  fun_prop

theorem contOn_t9 (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (hr : EIReg D B w) (a b : ℝ) :
    ContinuousOn (t9 S D α a b w) II := by
  have hal : ∀ x ∈ II, 1 - S.k x * (u0 D α x + w x) ≠ 0 := fun x hx => al_ne hT hA hb hx
  have := cOw (w_contOn hr); have := cOw (w1_contOn hr); have := continuous_zj1
  have := continuous_k S; have := continuous_q S; have := continuous_cosTh S; have := continuous_u0 D α
  unfold t9 T9f uOf
  fun_prop (disch := (intro x hx; apply_rules [pow_ne_zero, mul_ne_zero]))

theorem contOn_t10 (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (a b : ℝ) :
    ContinuousOn (t10 S D α a b) II := by
  have := contOn_A1u0' hT hA hb; have := contOn_B1u0' hT hA hb; have := contDiff_zeta.continuous
  unfold t10
  fun_prop

theorem continuous_dpsi3 (D : SlowData) : Continuous (deriv D.psi3) :=
  D.psi3_contDiff.continuous_deriv (by norm_num)

theorem continuous_dh2 (D : SlowData) : Continuous (deriv D.h2) :=
  D.h2_contDiff.continuous_deriv (by norm_num)

theorem continuous_dp (S : Shrinker) : Continuous (deriv S.p) := by
  have e : deriv S.p = fun x => -(S.k x * S.q x) := funext fun x => (Fr.hasDerivAt_p S x).deriv
  rw [e]; have := continuous_k S; have := continuous_q S; fun_prop

theorem continuous_dpsi2 (S : Shrinker) : Continuous (deriv (psi2 S)) := by
  have e : deriv (psi2 S) = fun x => -(S.k x * cosTh S x) := funext fun x => (hasDerivAt_psi2 S x).deriv
  rw [e]; have := continuous_k S; have := continuous_cosTh S; fun_prop

theorem contOn_t11 (a b β : ℝ) : ContinuousOn (t11 S D α a b β) II := by
  have := continuous_dpsi3 D; have := continuous_dh2 D; have := continuous_dp S; have := continuous_dpsi2 S
  have := contDiff_zeta.continuous
  unfold t11
  fun_prop

theorem contOn_dQ1x (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (hr : EIReg D B w) :
    ContinuousOn (dQ1x S D α w) II := by
  have hal : ∀ x ∈ II, 1 - S.k x * (u0 D α x + w x) ≠ 0 := fun x hx => al_ne hT hA hb hx
  refine ContinuousOn.congr (f := fun x => DdQc (S.k x) (S.m x) (S.p x) (S.q x) (U0x D α w x) (U1x D α w x)) ?_
    (fun x hx => DdQ_eq (hal x hx))
  have := cOw (w_contOn hr); have := cOw (w1_contOn hr)
  have := continuous_k S; have := continuous_m S; have := continuous_p S; have := continuous_q S
  have := continuous_u0 D α; have := continuous_u01 D α
  unfold DdQc U0x U1x
  fun_prop (disch := (intro x hx; apply_rules [pow_ne_zero, mul_ne_zero]))

theorem contOn_dC1x (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (hr : EIReg D B w) :
    ContinuousOn (dC1x S D α w) II := by
  have hal : ∀ x ∈ II, 1 - S.k x * (u0 D α x + w x) ≠ 0 := fun x hx => al_ne hT hA hb hx
  refine ContinuousOn.congr
    (f := fun x => DdCc (S.k x) (S.m x) (cosTh S x) (sinTh S x) (U0x D α w x) (U1x D α w x)) ?_
    (fun x hx => DdC_eq (hal x hx))
  have := cOw (w_contOn hr); have := cOw (w1_contOn hr)
  have := continuous_k S; have := continuous_m S; have := continuous_cosTh S; have := continuous_sinTh S
  have := continuous_u0 D α; have := continuous_u01 D α
  unfold DdCc U0x U1x
  fun_prop (disch := (intro x hx; apply_rules [pow_ne_zero, mul_ne_zero]))

theorem contOn_EA1x (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (hr : EIReg D B w) :
    ContinuousOn (EA1x S D α w) II := by
  have hal : ∀ x ∈ II, 1 - S.k x * (u0 D α x + w x) ≠ 0 := fun x hx => al_ne hT hA hb hx
  have hal0 : ∀ x ∈ II, 1 - S.k x * u0 D α x ≠ 0 := fun x hx => al0_ne (w := w) hT hA hb hx
  refine ContinuousOn.congr (f := fun x => DEAc (deriv (u0 D α) x) (iteratedDeriv 2 (u0 D α) x) (S.k x) (S.m x)
    (S.p x) (S.q x) (U0x D α w x) (U1x D α w x) (u0 D α x)) ?_ (fun x hx => DEA_eq (hal x hx) (hal0 x hx))
  have := cOw (w_contOn hr); have := cOw (w1_contOn hr)
  have := continuous_k S; have := continuous_m S; have := continuous_p S; have := continuous_q S
  have := continuous_u0 D α; have := continuous_u01 D α; have := continuous_u02 D α
  unfold DEAc U0x U1x
  fun_prop (disch := (intro x hx; apply_rules [pow_ne_zero, mul_ne_zero]))

theorem contOn_EB1x (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (hr : EIReg D B w) :
    ContinuousOn (EB1x S D α w) II := by
  have hal : ∀ x ∈ II, 1 - S.k x * (u0 D α x + w x) ≠ 0 := fun x hx => al_ne hT hA hb hx
  have hal0 : ∀ x ∈ II, 1 - S.k x * u0 D α x ≠ 0 := fun x hx => al0_ne (w := w) hT hA hb hx
  refine ContinuousOn.congr (f := fun x => DEBc (deriv (u0 D α) x) (iteratedDeriv 2 (u0 D α) x) (S.k x) (S.m x)
    (cosTh S x) (sinTh S x) (U0x D α w x) (U1x D α w x) (u0 D α x)) ?_ (fun x hx => DEB_eq (hal x hx) (hal0 x hx))
  have := cOw (w_contOn hr); have := cOw (w1_contOn hr)
  have := continuous_k S; have := continuous_m S; have := continuous_cosTh S; have := continuous_sinTh S
  have := continuous_u0 D α; have := continuous_u01 D α; have := continuous_u02 D α
  unfold DEBc U0x U1x
  fun_prop (disch := (intro x hx; apply_rules [pow_ne_zero, mul_ne_zero]))

theorem contOn_dQf (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (hr : EIReg D B w) :
    ContinuousOn (fun x => dQf (S.k x) (S.q x) (U0x D α w x)) II := by
  have hal : ∀ x ∈ II, 1 - S.k x * (u0 D α x + w x) ≠ 0 := fun x hx => al_ne hT hA hb hx
  have := cOw (w_contOn hr); have := continuous_k S; have := continuous_q S; have := continuous_u0 D α
  unfold dQf U0x
  fun_prop (disch := (intro x hx; apply_rules [pow_ne_zero, mul_ne_zero]))

theorem contOn_dCf (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (hr : EIReg D B w) :
    ContinuousOn (fun x => dCf (S.k x) (cosTh S x) (U0x D α w x)) II := by
  have hal : ∀ x ∈ II, 1 - S.k x * (u0 D α x + w x) ≠ 0 := fun x hx => al_ne hT hA hb hx
  have := cOw (w_contOn hr); have := continuous_k S; have := continuous_cosTh S; have := continuous_u0 D α
  unfold dCf U0x
  fun_prop (disch := (intro x hx; apply_rules [pow_ne_zero, mul_ne_zero]))

theorem contOn_EAf (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (hr : EIReg D B w) :
    ContinuousOn (fun x => EAf (deriv (u0 D α) x) (S.q x) (S.k x) (U0x D α w x) (u0 D α x)) II := by
  have hal : ∀ x ∈ II, 1 - S.k x * (u0 D α x + w x) ≠ 0 := fun x hx => al_ne hT hA hb hx
  have hal0 : ∀ x ∈ II, 1 - S.k x * u0 D α x ≠ 0 := fun x hx => al0_ne (w := w) hT hA hb hx
  have := cOw (w_contOn hr); have := continuous_k S; have := continuous_q S; have := continuous_u0 D α
  have := continuous_u01 D α
  unfold EAf U0x
  fun_prop (disch := (intro x hx; apply_rules [pow_ne_zero, mul_ne_zero]))

theorem contOn_EBf (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (hr : EIReg D B w) :
    ContinuousOn (fun x => EBf (deriv (u0 D α) x) (cosTh S x) (S.k x) (U0x D α w x) (u0 D α x)) II := by
  have hal : ∀ x ∈ II, 1 - S.k x * (u0 D α x + w x) ≠ 0 := fun x hx => al_ne hT hA hb hx
  have hal0 : ∀ x ∈ II, 1 - S.k x * u0 D α x ≠ 0 := fun x hx => al0_ne (w := w) hT hA hb hx
  have := cOw (w_contOn hr); have := continuous_k S; have := continuous_cosTh S; have := continuous_u0 D α
  have := continuous_u01 D α
  unfold EBf U0x
  fun_prop (disch := (intro x hx; apply_rules [pow_ne_zero, mul_ne_zero]))

theorem contOn_t12 (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (hr : EIReg D B w) (a b : ℝ) :
    ContinuousOn (t12 S D α a b w) II := by
  have := contOn_dQ1x hT hA hb hr; have := contOn_dC1x hT hA hb hr
  have := contOn_EA1x hT hA hb hr; have := contOn_EB1x hT hA hb hr
  have := contOn_dQf hT hA hb hr; have := contOn_dCf hT hA hb hr
  have := contOn_EAf hT hA hb hr; have := contOn_EBf hT hA hb hr
  have := cOw (v_contOn hr); have := cOw (v1_contOn hr); have := cOw (w_contOn hr)
  have := contDiff_zeta.continuous
  unfold t12
  fun_prop

end cont

end CWFlow.Hairclip.EIMod
