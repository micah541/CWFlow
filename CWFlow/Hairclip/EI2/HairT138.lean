import CWFlow.Hairclip.EI2.Common

/-!
# WP-21c: `T₁`, `T₃`, `T₈` at level 2 for the hair clip, at a general `C : EIC`

* `T₁` (`ei:129` (i), level 2; `rhs_iv.py:180` line "4.1"; `I2n = ½V₄² + MU2·V₂²`): the generic `t1_level2` with
  `a₂ = −k²`, `a₁ = −(7km + q/4)`, `a₀ = e₀ = −8m² − (5/2)kp` and their derivatives along the profile ODE; the generic
  `μ₂`, `e₁ = a₁″ + 2a₀′`, `e₀ = a₀″` are `EIS.mu2Hair`, `e1Hair`, `e0Hair2` (`int_garding.py:24–27`: `c1t = 2D(a₂) + a₁`,
  `c0t = D²(a₂) + 2D(a₁) + a₀`), so the fields `NumEIW.MU2`, `E1`, `E0` apply:
  `⟨D₂v, L₁v⟩_W ≤ −½V₄² − MU2·V₂² + E1·V₁V₂ + E0·V₀V₂`.
* `T₃` (`ei:131`, level 2; line "4.3"): `⟨D₂v, c′v‴ + cv⁗⟩_W ≤ c̄V₄𝒟_V + C₁V₃𝒟_V`, `|c| ≤ c̄`, `|c′| ≤ C₁` as in
  `EIJoin.t3_C`.
* `T₈` (`ei:137`, level 2; line "4.9 T8"): the identity `t8_level2_identity` with `A = aq + b cos θ`,
  `B = a·kp − b·k sin θ`, then `|aX + bY| ≤ |(a, b)|·T₂`, `|a q″ + b(cos θ)″| ≤ |(a, b)|·Q_{2B}`:
  `⟨D₂v, T₈⟩_W ≤ |(a, b)|(T₂V₂² + 2Q_{2B}V₁V₂ + Q_{2B}V₀(V₃ + Ψ₁V₂))`.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EI2

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.Toolkit
  CWFlow.Hairclip.EI

/-! ### Hair coefficients beyond K6 -/

/-- `a₁″ = −(11/2)mp + 2k²q`. -/
def a1H'' (S : Shrinker) (x : ℝ) : ℝ := -(11 / 2) * (S.m x * S.p x) + 2 * (S.k x ^ 2 * S.q x)
/-- `e₀′ = −(13/2)mp + (5/2)k²q`. -/
def e0H' (S : Shrinker) (x : ℝ) : ℝ := -(13 / 2) * (S.m x * S.p x) + 5 / 2 * (S.k x ^ 2 * S.q x)

section Coef
variable (S : Shrinker) (a b : ℝ)

theorem c1j_a1' : C1J a b (a1H' S) (a1H'' S) := by
  have := K6.continuous_k S; have := K6.continuous_m S; have := K6.continuous_p S; have := K6.continuous_q S
  refine ⟨by unfold a1H'; fun_prop, by unfold a1H''; fun_prop, fun x _ => ?_⟩
  exact ((((Fr.hasDerivAt_m S x).pow 2).const_mul 7).add (((Fr.hasDerivAt_k S x).const_mul 2).mul
    (Fr.hasDerivAt_p S x)) |>.add_const (1 / 4 : ℝ)).neg.congr_deriv
    (by unfold a1H''; push_cast; ring)

theorem c1j_e0 : C1J a b (e0H S) (e0H' S) := by
  have := K6.continuous_k S; have := K6.continuous_m S; have := K6.continuous_p S; have := K6.continuous_q S
  refine ⟨by unfold e0H; fun_prop, by unfold e0H'; fun_prop, fun x _ => ?_⟩
  exact ((((Fr.hasDerivAt_m S x).pow 2).const_mul (-8)).sub (((Fr.hasDerivAt_k S x).mul
    (Fr.hasDerivAt_p S x)).const_mul (5 / 2 : ℝ))).congr_deriv
    (by unfold e0H'; push_cast; ring)

theorem c1j_e0' : C1J a b (e0H' S) (e0Hair2 S) := by
  have := K6.continuous_k S; have := K6.continuous_m S; have := K6.continuous_p S; have := K6.continuous_q S
  refine ⟨by unfold e0H'; fun_prop, by unfold e0Hair2; fun_prop, fun x _ => ?_⟩
  exact ((((Fr.hasDerivAt_m S x).mul (Fr.hasDerivAt_p S x)).const_mul (-(13 / 2) : ℝ)).add
    ((((Fr.hasDerivAt_k S x).pow 2).mul (Fr.hasDerivAt_q S x)).const_mul (5 / 2 : ℝ))).congr_deriv
    (by simp only [Pi.pow_apply]; unfold e0Hair2; push_cast; ring)

end Coef

theorem mu2Hair_eq (S : Shrinker) (x : ℝ) :
    mu2Hair S x = mu1Form (dpsi x) (psiP2 x) (psiP3 x) (psiP4 x) (a2H S x) (a2H' S x) (a2H'' S x)
      (2 * a2H' S x + a1H S x) (2 * a2H'' S x + a1H' S x) (a2H'' S x + 2 * a1H' S x + e0H S x) := by
  have e1 : c1t S x = 2 * a2H' S x + a1H S x := by unfold c1t a2H' a1H ccH; ring
  have e2 : c1t' S x = 2 * a2H'' S x + a1H' S x := by unfold c1t' a2H'' a1H'; ring
  have e3 : c0t S x = a2H'' S x + 2 * a1H' S x + e0H S x := by unfold c0t a2H'' a1H' e0H; ring
  unfold mu2Hair; rw [e1, e2, e3]

theorem e1Hair_eq (S : Shrinker) (x : ℝ) : e1Hair S x = a1H'' S x + 2 * e0H' S x := by
  unfold e1Hair a1H'' e0H'; ring

/-! ### `T₁` -/

section T1

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : EIC} {w : ℝ → ℝ}

theorem wl2_nonneg' (f : ℝ → ℝ) : 0 ≤ wl2 wW xIR0 xOR1 f := wl2_nonneg _ _ _ _

theorem t1L2_C (hW : NumEIW S C) (hr : EIReg D B w) :
    ∫ x in xIR0..xOR1, wW x * D2v w x * L1Hair S x (iteratedDeriv 0 (vOf w) x)
        (iteratedDeriv 1 (vOf w) x) (iteratedDeriv 2 (vOf w) x) (iteratedDeriv 4 (vOf w) x)
      ≤ -(1 / 2 * (normsOf S w).V4 ^ 2) - C.MU2 * (normsOf S w).V2 ^ 2
        + (C.E1 * ((normsOf S w).V1 * (normsOf S w).V2) + C.E0 * ((normsOf S w).V0 * (normsOf S w).V2)) := by
  have hv := reg_jet4_v hr
  have h := t1_level2 xIR0 xOR1 B wW dpsi psiP2 psiP3 psiP4 (a2H S) (a2H' S) (a2H'' S) (a1H S) (a1H' S)
    (a1H'' S) (e0H S) (e0H' S) (e0Hair2 S) _ _ _ _ _ hab0 (wJet4_wW _ _) (c1j_a2 S _ _) (c1j_a2' S _ _)
    (c1j_a1 S _ _) (c1j_a1' S _ _) (c1j_e0 S _ _) (c1j_e0' S _ _) hv (v_jet_zero_left hr (by norm_num))
    (v_jet_zero_left hr (by norm_num)) (v_jet_zero_right hr (by norm_num)) (v_jet_zero_right hr (by norm_num))
    (reg_W_v4_sq hr)
  have hW0 := wW_nonneg'
  have cW := continuous_wW.continuousOn (s := Icc xIR0 xOR1)
  have c0 := hv.c0; have c1 := hv.c1; have c2 := hv.c2
  have := K6.continuous_k S; have := K6.continuous_m S; have := K6.continuous_p S; have := K6.continuous_q S
  have ce1 : ContinuousOn (e1Hair S) (Icc xIR0 xOR1) := by unfold e1Hair; fun_prop
  have ce0 : ContinuousOn (e0Hair2 S) (Icc xIR0 xOR1) := by unfold e0Hair2; fun_prop
  have cmu : ContinuousOn (fun x => mu1Form (dpsi x) (psiP2 x) (psiP3 x) (psiP4 x) (a2H S x) (a2H' S x)
      (a2H'' S x) (2 * a2H' S x + a1H S x) (2 * a2H'' S x + a1H' S x) (a2H'' S x + 2 * a1H' S x + e0H S x))
      (Icc xIR0 xOR1) := by
    have cw := (wJet4_wW xIR0 xOR1)
    have cP1 := cw.p1.c; have cP2 := cw.p1.c'; have cP3 := cw.p2.c'; have cP4 := cw.p3.c'
    have ca2 := (c1j_a2 S xIR0 xOR1).c; have ca2' := (c1j_a2 S xIR0 xOR1).c'
    have ca2'' := (c1j_a2' S xIR0 xOR1).c'; have ca1 := (c1j_a1 S xIR0 xOR1).c
    have ca1' := (c1j_a1 S xIR0 xOR1).c'; have ce := continuousOn_e0 S xIR0 xOR1
    simp only [mu1Form]; fun_prop
  -- the μ₂ term
  have hmu : C.MU2 * ∫ x in xIR0..xOR1, wW x * iteratedDeriv 2 (vOf w) x ^ 2
      ≤ ∫ x in xIR0..xOR1, wW x * mu1Form (dpsi x) (psiP2 x) (psiP3 x) (psiP4 x) (a2H S x) (a2H' S x)
          (a2H'' S x) (2 * a2H' S x + a1H S x) (2 * a2H'' S x + a1H' S x) (a2H'' S x + 2 * a1H' S x + e0H S x)
          * iteratedDeriv 2 (vOf w) x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab0 (ii_W_sq_of_continuousOn hab0 cW c2 |>.const_mul _)
      (ContinuousOn.intervalIntegrable_of_Icc hab0 ((cW.mul cmu).mul (c2.pow 2))) fun x hx => ?_
    have := mul_le_mul_of_nonneg_right (hW.MU2 x hx) (mul_nonneg (hW0 x hx) (sq_nonneg (iteratedDeriv 2 (vOf w) x)))
    rw [mu2Hair_eq] at this; linarith
  -- the e₁, e₀ terms
  have he : ∫ x in xIR0..xOR1, wW x * iteratedDeriv 2 (vOf w) x * ((a1H'' S x + 2 * e0H' S x)
        * iteratedDeriv 1 (vOf w) x + e0Hair2 S x * iteratedDeriv 0 (vOf w) x)
      = (∫ x in xIR0..xOR1, wW x * e1Hair S x * iteratedDeriv 1 (vOf w) x * iteratedDeriv 2 (vOf w) x)
        + ∫ x in xIR0..xOR1, wW x * e0Hair2 S x * iteratedDeriv 0 (vOf w) x * iteratedDeriv 2 (vOf w) x := by
    rw [← intervalIntegral.integral_add (ContinuousOn.intervalIntegrable_of_Icc hab0 (by fun_prop))
      (ContinuousOn.intervalIntegrable_of_Icc hab0 (by fun_prop))]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [e1Hair_eq]; ring
  have b1 := integral_W_coef_mul_le hab0 hW0 cW ce1 c1 c2 hW.E1
  have b0 := integral_W_coef_mul_le hab0 hW0 cW ce0 c0 c2 hW.E0
  have h4 := wl2_sq hab0 hW0 (iteratedDeriv 4 (vOf w))
  have h2 := wl2_sq hab0 hW0 (iteratedDeriv 2 (vOf w))
  have hLHS : (∫ x in xIR0..xOR1, wW x * D2v w x * L1Hair S x (iteratedDeriv 0 (vOf w) x)
        (iteratedDeriv 1 (vOf w) x) (iteratedDeriv 2 (vOf w) x) (iteratedDeriv 4 (vOf w) x))
      = ∫ x in xIR0..xOR1, wW x * D2f (dpsi x) (psiP2 x) (iteratedDeriv 2 (vOf w) x) (iteratedDeriv 3 (vOf w) x)
          (iteratedDeriv 4 (vOf w) x) * (-iteratedDeriv 4 (vOf w) x + a2H S x * iteratedDeriv 2 (vOf w) x
          + a1H S x * iteratedDeriv 1 (vOf w) x + e0H S x * iteratedDeriv 0 (vOf w) x) := rfl
  rw [hLHS, V0_eq', V1_eq', V2_eq', V4_eq, h4, h2]
  rw [he] at h
  linarith

end T1

/-! ### Two-majorant pairing -/

section two

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : EIC} {w : ℝ → ℝ}

/-- `|F| ≤ G₁ + G₂` with `W G₁², W G₂², W G₁G₂` integrable on the zone: `∫ W D₂v F ≤ 𝒟_V(‖G₁‖ + ‖G₂‖)`. -/
theorem pairD2_two (hW : NumEIW S C) (hA : EIArith C) (hr : EIReg D B w) {p q : ℝ} (hp : xIR0 ≤ p)
    (hpq : p ≤ q) (hq : q ≤ xOR1) {F G1 G2 : ℝ → ℝ}
    (h1 : IntervalIntegrable (fun x => wW x * G1 x ^ 2) volume p q)
    (h2 : IntervalIntegrable (fun x => wW x * G2 x ^ 2) volume p q)
    (h12 : IntervalIntegrable (fun x => wW x * G1 x * G2 x) volume p q)
    (hpt : ∀ x ∈ Icc p q, |F x| ≤ G1 x + G2 x) :
    ∫ x in p..q, wW x * D2v w x * F x ≤ DV C (normsOf S w) * (wl2 wW p q G1 + wl2 wW p q G2) := by
  have hG : IntervalIntegrable (fun x => wW x * (G1 x + G2 x) ^ 2) volume p q := by
    convert (h1.add (h12.const_mul 2)).add h2 using 1; funext x; ring
  have h := pairD2_W hW hA hr hp hpq hq (G := fun x => G1 x + G2 x) hG hpt
  have hm := wl2_add_le hpq (fun x _ => (wW_pos x).le) h1 h2 h12
  have hDV : 0 ≤ DV C (normsOf S w) := (wl2_nonneg _ _ _ _).trans (wl2_D2v_le hW hA hr)
  exact h.trans (mul_le_mul_of_nonneg_left hm hDV)

end two

/-! ### `T₃` -/

section T3

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : EIC} {α : ℝ} {w : ℝ → ℝ} {P : EISup}

theorem t3L2_C (hW : NumEIW S C) (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (hr : EIReg D B w)
    (hP : SupHyp w P) (hBe : BeBox C w) :
    ∫ x in xIR0..xOR1, wW x * D2v w x
        * (EIJoin.cS' S D α w x * iteratedDeriv 3 (vOf w) x + cAt S D α w x * iteratedDeriv 4 (vOf w) x)
      ≤ cbar C * (normsOf S w).V4 * DV C (normsOf S w) + C1 C P * (normsOf S w).V3 * DV C (normsOf S w) := by
  have hg := (EI.sups_tier3 S D B C w P hW hr hP hBe).2.2.1
  have hc'b : ∀ x ∈ Icc xIR0 xOR1, |EIJoin.cS' S D α w x| ≤ C1 C P := by
    intro x hx
    obtain ⟨-, -, h2, h3⟩ := EIJoin.coefC hT hA hb hx
    unfold EIJoin.cS' C1
    refine (abs_add_le _ _).trans (add_le_add h2 ?_)
    rw [abs_mul]
    exact mul_le_mul h3 (hg x hx) (abs_nonneg _) ((abs_nonneg _).trans h3)
  have hcb : ∀ x ∈ Icc xIR0 xOR1, |cAt S D α w x| ≤ cbar C := fun x hx => by
    rw [K6.cAt_eq]; exact (EIJoin.coefC hT hA hb hx).2.1
  have hc0 := EIJoin.cbar_nonneg hT hA hb
  have hC10 : 0 ≤ C1 C P := (abs_nonneg _).trans (hc'b xIR0 ⟨le_rfl, hab0⟩)
  have hv := reg_jet4_v hr
  have c3 := hv.c3
  have cW := continuous_wW.continuousOn (s := Icc xIR0 xOR1)
  have i44 := reg_W_v4_sq hr
  have h1 : IntervalIntegrable (fun x => wW x * (C1 C P * |iteratedDeriv 3 (vOf w) x|) ^ 2) volume xIR0 xOR1 :=
    ii_W_sq_of_continuousOn hab0 cW (by fun_prop)
  have h2 : IntervalIntegrable (fun x => wW x * (cbar C * |iteratedDeriv 4 (vOf w) x|) ^ 2) volume xIR0 xOR1 := by
    convert i44.const_mul (cbar C ^ 2) using 1; funext x; rw [mul_pow, sq_abs]; ring
  have h12 : IntervalIntegrable (fun x => wW x * (C1 C P * |iteratedDeriv 3 (vOf w) x|)
      * (cbar C * |iteratedDeriv 4 (vOf w) x|)) volume xIR0 xOR1 := by
    have := hv.i4.abs.continuousOn_mul (g := fun x => wW x * (C1 C P * |iteratedDeriv 3 (vOf w) x|) * cbar C)
      (by rw [uIcc_of_le hab0]; fun_prop)
    convert this using 1; funext x; ring
  have h := pairD2_two hW hA hr le_rfl hab0 le_rfl h1 h2 h12 (F := fun x =>
    EIJoin.cS' S D α w x * iteratedDeriv 3 (vOf w) x + cAt S D α w x * iteratedDeriv 4 (vOf w) x)
    (fun x hx => by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
      · exact mul_le_mul_of_nonneg_right (hc'b x hx) (abs_nonneg _)
      · exact mul_le_mul_of_nonneg_right (hcb x hx) (abs_nonneg _))
  rw [wl2_cabs hC10, wl2_cabs hc0, ← V3_eq S w, ← V4_eq S w] at h
  linarith

end T3

/-! ### `T₈` -/

section T8

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : EIC} {w : ℝ → ℝ}

/-- `A = aq + b cos θ`. -/
def A8 (S : Shrinker) (a b x : ℝ) : ℝ := a * S.q x + b * cosTh S x
def A8' (S : Shrinker) (a b x : ℝ) : ℝ := a * (1 + S.k x * S.p x) - b * (S.k x * sinTh S x)
/-- `A″ = B′ = a(mp − k²q) + b(−m sin θ − k² cos θ)`. -/
def E8 (S : Shrinker) (a b x : ℝ) : ℝ :=
  a * (S.m x * S.p x - S.k x ^ 2 * S.q x) + b * (-(S.m x * sinTh S x) - S.k x ^ 2 * cosTh S x)
/-- `B = a·kp − b·k sin θ`. -/
def B8 (S : Shrinker) (a b x : ℝ) : ℝ := a * (S.k x * S.p x) - b * (S.k x * sinTh S x)

theorem t8L2_identity (hr : EIReg D B w) (a b : ℝ) :
    ∫ x in xIR0..xOR1, wW x * D2v w x * EIMod.t8 S a b w x
      = ∫ x in xIR0..xOR1, wW x * ((3 / 2 * A8' S a b x + dpsi x * A8 S a b x / 2 + B8 S a b x)
          * iteratedDeriv 2 (vOf w) x ^ 2 + (E8 S a b x + E8 S a b x) * (iteratedDeriv 1 (vOf w) x
          * iteratedDeriv 2 (vOf w) x) - E8 S a b x * (iteratedDeriv 0 (vOf w) x * iteratedDeriv 3 (vOf w) x)
          + E8 S a b x * dpsi x * (iteratedDeriv 0 (vOf w) x * iteratedDeriv 2 (vOf w) x)) := by
  have hk := K6.continuous_k S; have hm := K6.continuous_m S; have hp := K6.continuous_p S
  have hq := K6.continuous_q S; have hc := EIMod.continuous_cosTh S; have hs := EIMod.continuous_sinTh S
  have hA : C1J xIR0 xOR1 (A8 S a b) (A8' S a b) := by
    refine ⟨by unfold A8; fun_prop, by unfold A8'; fun_prop, fun x _ => ?_⟩
    show HasDerivAt (A8 S a b) (A8' S a b x) x
    exact (((Fr.hasDerivAt_q S x).const_mul a).add ((EIMod.hasDerivAt_cosTh S x).const_mul b)).congr_deriv
      (by unfold A8'; ring)
  have hA' : C1J xIR0 xOR1 (A8' S a b) (E8 S a b) := by
    refine ⟨by unfold A8'; fun_prop, by unfold E8; fun_prop, fun x _ => ?_⟩
    show HasDerivAt (A8' S a b) (E8 S a b x) x
    exact ((((Fr.hasDerivAt_k S x).mul (Fr.hasDerivAt_p S x)).const_add 1 |>.const_mul a).sub
      (((Fr.hasDerivAt_k S x).mul (EIMod.hasDerivAt_sinTh S x)).const_mul b)).congr_deriv
      (by unfold E8; ring)
  have hB : C1J xIR0 xOR1 (B8 S a b) (E8 S a b) := by
    refine ⟨by unfold B8; fun_prop, by unfold E8; fun_prop, fun x _ => ?_⟩
    show HasDerivAt (B8 S a b) (E8 S a b x) x
    exact ((((Fr.hasDerivAt_k S x).mul (Fr.hasDerivAt_p S x)).const_mul a).sub
      (((Fr.hasDerivAt_k S x).mul (EIMod.hasDerivAt_sinTh S x)).const_mul b)).congr_deriv
      (by unfold E8; ring)
  have h := t8_level2_identity xIR0 xOR1 B wW dpsi psiP2 (A8 S a b) (A8' S a b) (E8 S a b) (B8 S a b) (E8 S a b)
    _ _ _ _ _ hab0 (wJet4_wW _ _).toWJet2 hA hA' hB (reg_jet4_v hr) (v_jet_zero_left hr (by norm_num))
    (v_jet_zero_left hr (by norm_num)) (v_jet_zero_right hr (by norm_num)) (v_jet_zero_right hr (by norm_num))
  rw [← h]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [EIMod.t8, EIMod.T8f, D2v, D2f, A8, B8, iteratedDeriv_zero, iteratedDeriv_one]
  ring

theorem t8L2_bound (hW : NumEIW S C) (hr : EIReg D B w) (a b : ℝ) :
    ∫ x in xIR0..xOR1, wW x * D2v w x * EIMod.t8 S a b w x
      ≤ √(a ^ 2 + b ^ 2) * (C.T2 * (normsOf S w).V2 ^ 2 + 2 * C.Q2B * ((normsOf S w).V1 * (normsOf S w).V2)
          + C.Q2B * (normsOf S w).V0 * ((normsOf S w).V3 + C.PSI1 * (normsOf S w).V2)) := by
  rw [t8L2_identity hr a b]
  set s := √(a ^ 2 + b ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hv := reg_jet4_v hr
  have c0 := hv.c0; have c1 := hv.c1; have c2 := hv.c2; have c3 := hv.c3
  have hW0 := wW_nonneg'
  have cW := continuous_wW.continuousOn (s := Icc xIR0 xOR1)
  have hk := K6.continuous_k S; have hm := K6.continuous_m S; have hp := K6.continuous_p S
  have hq := K6.continuous_q S; have hc := EIMod.continuous_cosTh S; have hsn := EIMod.continuous_sinTh S
  have cd := continuous_dpsi
  have cX : ContinuousOn (fun x => 3 / 2 * A8' S a b x + dpsi x * A8 S a b x / 2 + B8 S a b x) (Icc xIR0 xOR1) := by
    unfold A8' A8 B8; fun_prop
  have cE : ContinuousOn (E8 S a b) (Icc xIR0 xOR1) := by unfold E8; fun_prop
  -- pointwise bounds
  have hX : ∀ x ∈ Icc xIR0 xOR1, |3 / 2 * A8' S a b x + dpsi x * A8 S a b x / 2 + B8 S a b x| ≤ s * C.T2 := by
    intro x hx
    have hp0 : 0 ≤ dpsi x := (dpsi_bounds hW hx).1
    set X := dpsi x * S.q x / 2 + 5 * (1 + S.k x * S.p x) / 2 - 1
    set Y := dpsi x * cosTh S x / 2 - 5 / 2 * (S.k x * sinTh S x)
    have e : 3 / 2 * A8' S a b x + dpsi x * A8 S a b x / 2 + B8 S a b x = a * X + b * Y := by
      simp only [X, Y, A8', A8, B8]; ring
    have hY : |Y| ≤ dpsi x / 2 + 5 * |S.k x| / 2 := by
      have h1 : |dpsi x * cosTh S x| ≤ dpsi x := by
        rw [abs_mul, abs_of_nonneg hp0]; exact mul_le_of_le_one_right hp0 (EIMod.abs_cosTh_le S x)
      have h2 : |S.k x * sinTh S x| ≤ |S.k x| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (EIMod.abs_sinTh_le S x)
      have e1 : |dpsi x * cosTh S x / 2| = |dpsi x * cosTh S x| / 2 := by rw [abs_div, abs_two]
      have e2 : |5 / 2 * (S.k x * sinTh S x)| = 5 / 2 * |S.k x * sinTh S x| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)]
      calc |Y| ≤ |dpsi x * cosTh S x / 2| + |5 / 2 * (S.k x * sinTh S x)| := abs_sub _ _
        _ ≤ dpsi x / 2 + 5 * |S.k x| / 2 := by rw [e1, e2]; linarith
    have hT : √(X ^ 2 + Y ^ 2) ≤ C.T2 := by
      refine le_trans (Real.sqrt_le_sqrt ?_) (hW.T2 x hx)
      have : Y ^ 2 ≤ (dpsi x / 2 + 5 * |S.k x| / 2) ^ 2 := by
        rw [← sq_abs Y]; exact pow_le_pow_left₀ (abs_nonneg _) hY 2
      simp only [X] at this ⊢; linarith
    rw [e]
    exact (EIMod.abs_dot_le a b X Y).trans (mul_le_mul_of_nonneg_left hT hs0)
  have hE : ∀ x ∈ Icc xIR0 xOR1, |E8 S a b x| ≤ s * C.Q2B := fun x hx =>
    (EIMod.abs_dot_le a b _ _).trans (mul_le_mul_of_nonneg_left (hW.Q2B x hx) hs0)
  have hE2 : ∀ x ∈ Icc xIR0 xOR1, |E8 S a b x + E8 S a b x| ≤ 2 * (s * C.Q2B) := fun x hx => by
    rw [← two_mul, abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left (hE x hx) (by norm_num)
  have hEn : ∀ x ∈ Icc xIR0 xOR1, |-E8 S a b x| ≤ s * C.Q2B := fun x hx => by rw [abs_neg]; exact hE x hx
  have hEP : ∀ x ∈ Icc xIR0 xOR1, |E8 S a b x * dpsi x| ≤ s * C.Q2B * C.PSI1 := fun x hx => by
    obtain ⟨p0, p1⟩ := dpsi_bounds hW hx
    rw [abs_mul, abs_of_nonneg p0]
    exact mul_le_mul (hE x hx) p1 p0 ((abs_nonneg _).trans (hE x hx))
  -- the four integrals
  have ii : ∀ {h : ℝ → ℝ}, ContinuousOn h (Icc xIR0 xOR1) → IntervalIntegrable h volume xIR0 xOR1 :=
    fun hh => hh.intervalIntegrable_of_Icc hab0
  have e : (∫ x in xIR0..xOR1, wW x * ((3 / 2 * A8' S a b x + dpsi x * A8 S a b x / 2 + B8 S a b x)
          * iteratedDeriv 2 (vOf w) x ^ 2 + (E8 S a b x + E8 S a b x) * (iteratedDeriv 1 (vOf w) x
          * iteratedDeriv 2 (vOf w) x) - E8 S a b x * (iteratedDeriv 0 (vOf w) x * iteratedDeriv 3 (vOf w) x)
          + E8 S a b x * dpsi x * (iteratedDeriv 0 (vOf w) x * iteratedDeriv 2 (vOf w) x)))
      = (∫ x in xIR0..xOR1, wW x * (3 / 2 * A8' S a b x + dpsi x * A8 S a b x / 2 + B8 S a b x)
            * iteratedDeriv 2 (vOf w) x * iteratedDeriv 2 (vOf w) x)
        + (∫ x in xIR0..xOR1, wW x * (E8 S a b x + E8 S a b x) * iteratedDeriv 1 (vOf w) x
            * iteratedDeriv 2 (vOf w) x)
        + (∫ x in xIR0..xOR1, wW x * (-E8 S a b x) * iteratedDeriv 0 (vOf w) x * iteratedDeriv 3 (vOf w) x)
        + ∫ x in xIR0..xOR1, wW x * (E8 S a b x * dpsi x) * iteratedDeriv 0 (vOf w) x
            * iteratedDeriv 2 (vOf w) x := by
    rw [← intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),
      ← intervalIntegral.integral_add (by exact ii (by fun_prop)) (ii (by fun_prop)),
      ← intervalIntegral.integral_add (by exact ii (by fun_prop)) (ii (by fun_prop))]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  rw [e]
  have b1 := integral_W_coef_mul_le hab0 hW0 cW cX c2 c2 hX
  have b2 := integral_W_coef_mul_le (κ := fun x => E8 S a b x + E8 S a b x) hab0 hW0 cW (cE.add cE) c1 c2 hE2
  have b3 := integral_W_coef_mul_le (κ := fun x => -E8 S a b x) hab0 hW0 cW cE.neg c0 c3 hEn
  have b4 := integral_W_coef_mul_le (κ := fun x => E8 S a b x * dpsi x) hab0 hW0 cW (cE.mul cd.continuousOn) c0 c2 hEP
  calc _ ≤ s * C.T2 * (wl2 wW xIR0 xOR1 (iteratedDeriv 2 (vOf w)) * wl2 wW xIR0 xOR1 (iteratedDeriv 2 (vOf w)))
        + 2 * (s * C.Q2B) * (wl2 wW xIR0 xOR1 (iteratedDeriv 1 (vOf w)) * wl2 wW xIR0 xOR1 (iteratedDeriv 2 (vOf w)))
        + s * C.Q2B * (wl2 wW xIR0 xOR1 (iteratedDeriv 0 (vOf w)) * wl2 wW xIR0 xOR1 (iteratedDeriv 3 (vOf w)))
        + s * C.Q2B * C.PSI1 * (wl2 wW xIR0 xOR1 (iteratedDeriv 0 (vOf w))
            * wl2 wW xIR0 xOR1 (iteratedDeriv 2 (vOf w))) := by linarith
    _ = _ := by rw [V0_eq', V1_eq', V2_eq', V3_eq]; ring

end T8

/-- info: 'CWFlow.Hairclip.EI2.t1L2_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t1L2_C
/-- info: 'CWFlow.Hairclip.EI2.t3L2_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t3L2_C
/-- info: 'CWFlow.Hairclip.EI2.t8L2_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t8L2_bound

end CWFlow.Hairclip.EI2
