import CWFlow.Hairclip.EI2.ModL2

/-!
# WP-21c: modulation at level 2, part 2: `κ_Dw` on `Z₁` (Hardy), the OR remainder, and the assembly `mod_level2`
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EIMod.L2

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.Toolkit
  CWFlow.Hairclip.EI2

section

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : EIC} {α : ℝ} {w : ℝ → ℝ} {P : EISup}

/-- `‖κ_D w‖_{W,Z₁} ≤ |(a,b)|(h_{EA1}s_{w16} + H_{EA1}V₀)` (the Hardy pair `hd_EA1`). -/
theorem wl2_kD_Z1 (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (hr : EIReg D B w) (hs : SupHyp w P)
    (a b : ℝ) :
    wl2 wW xIR1 xOR0 (fun x => EIMod.kD S D α w a b x * w x)
      ≤ √(a ^ 2 + b ^ 2) * C.hEA1 * P.sw16 + √(a ^ 2 + b ^ 2) * C.HEA1 * (normsOf S w).V0 := by
  set s := √(a ^ 2 + b ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hab := EIMod.xIR0_le_xOR1'
  have h1 := EIMod.xIR0_le_xIR1; have h2 := EIMod.xIR1_le_xOR0; have h3 := EIMod.xOR0_le_xOR1
  have sZ : Icc xIR1 xOR0 ⊆ EIMod.II := Icc_subset_Icc h1 h3
  have cv := EIMod.cOw (EIMod.v_contOn hr); have cw := EIMod.cOw (EIMod.w_contOn hr)
  have cW := EIMod.contOn_wW
  have cD : ContinuousOn (EIMod.kD S D α w a b) EIMod.II := by
    have := EIMod.contOn_EA1x hT hA hb hr; have := EIMod.contOn_EB1x hT hA hb hr
    have := EIMod.contDiff_zeta.continuous
    unfold EIMod.kD; fun_prop
  have iV : IntervalIntegrable (fun x => wW x * vOf w x ^ 2) volume xIR0 xOR1 :=
    ii_W_sq_of_continuousOn hab cW cv
  have hD : ∀ x ∈ EIMod.II, |EIMod.kD S D α w a b x| ≤ s * atEA1 S D α x (w x) (deriv w x) := by
    intro x hx
    unfold EIMod.kD
    rw [abs_mul, EIMod.atEA1_eq]
    calc |zeta x| * |a * EIMod.EA1x S D α w x + b * EIMod.EB1x S D α w x|
          ≤ 1 * (s * √(EIMod.EA1x S D α w x ^ 2 + EIMod.EB1x S D α w x ^ 2)) :=
            mul_le_mul (EIMod.abs_zeta_le x) (EIMod.abs_dot_le _ _ _ _) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  obtain ⟨f, hf, ifW, -, hh, hH⟩ := hT.hd_EA1
  have hhE := hA.2.2.2.2.2.2.2.2.2.1; have hHE := hA.2.2.2.2.2.2.2.2.2.2
  have cWZ := cW.mono sZ
  have cvZ := cv.mono sZ; have cwZ := cw.mono sZ
  have cFZ : ContinuousOn (fun x => EIMod.kD S D α w a b x * w x) (Icc xIR1 xOR0) := (cD.mono sZ).mul cwZ
  have hfZ : ∀ x ∈ Icc xIR1 xOR0, atEA1 S D α x (w x) (deriv w x) ≤ f x := fun x hx =>
    hf x hx α _ _ (EIMod.boxF_of hb ⟨hx.1, hx.2.trans h3⟩)
  have hv : wl2 wW xIR1 xOR0 (vOf w) ≤ (normsOf S w).V0 := by
    rw [EIMod.V0_eq]; exact wl2_mono_interval h1 h2 h3 EIMod.wW_nonneg_on iV
  have hHardy := wl2_le_hardy (W := wW) (w := w) (g := deriv w) (A := fun x => s * f x)
    (F := fun x => EIMod.kD S D α w a b x * w x) h2 (fun t _ => wW_pos t) cWZ cwZ
    ((EIMod.w1_contOn hr).mono (sZ.trans EIMod.Icc_sub_Ow))
    (fun t ht => EIMod.w_hasDerivAt hr (EIMod.Icc_sub_Ow (sZ (Ioo_subset_Icc_self ht))))
    (fun t ht => mul_nonneg hs0 ((Real.sqrt_nonneg _).trans ((EIMod.atEA1_eq S D α w t).symm.le.trans (hfZ t ht))))
    (fun t ht => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((hD t (sZ ht)).trans (mul_le_mul_of_nonneg_left (hfZ t ht) hs0))
        (abs_nonneg _))
    (by have := ifW.const_mul (s ^ 2); convert this using 1; funext t; ring)
    (ii_W_sq_of_continuousOn h2 cWZ cFZ) (mul_nonneg hs0 hhE) (mul_nonneg hs0 hHE)
    (by
      calc (∫ t in xIR1..xOR0, wW t * (s * f t) ^ 2) = s ^ 2 * ∫ t in xIR1..xOR0, wW t * f t ^ 2 := by
            rw [← intervalIntegral.integral_const_mul]; congr 1; funext t; ring
        _ ≤ s ^ 2 * C.hEA1 ^ 2 := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
        _ = (s * C.hEA1) ^ 2 := by ring)
    (by
      have eΦ : ∀ t, hardyPhi wW xIR1 t = PhiH t := fun t => by simp [hardyPhi, PhiH, one_div]
      simp only [eΦ]
      calc (∫ t in xIR1..xOR0, wW t * (s * f t) ^ 2 * PhiH t)
            = s ^ 2 * ∫ t in xIR1..xOR0, wW t * f t ^ 2 * PhiH t := by
            rw [← intervalIntegral.integral_const_mul]; congr 1; funext t; ring
        _ ≤ s ^ 2 * C.HEA1 ^ 2 := mul_le_mul_of_nonneg_left hH (sq_nonneg _)
        _ = (s * C.HEA1) ^ 2 := by ring)
  have hgv : wl2 wW xIR1 xOR0 (deriv w) = wl2 wW xIR1 xOR0 (vOf w) := by
    unfold wl2
    congr 1
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le h2] at hx
    have hx' : x ∈ Icc (16.25 : ℝ) 57 :=
      ⟨by have := hx.1; norm_num [xIR1] at this ⊢; linarith, by have := hx.2; norm_num [xOR0] at this ⊢; linarith⟩
    simp only [vOf_Z1 w hx']
  rw [hgv] at hHardy
  have hw16 : |w xIR1| ≤ P.sw16 := hs.sw16
  refine hHardy.trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left hw16 (mul_nonneg hs0 hhE))
    (mul_le_mul_of_nonneg_left hv (mul_nonneg hs0 hHE))

/-- On OR, `T₉ + κ_D w = orMod` (as in `EIMod.or_kept_eq`, pointwise). -/
theorem t9kD_eq_orMod (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (hr : EIReg D B w) (a b : ℝ)
    {x : ℝ} (hx : x ∈ Icc xIR0 xOR1) :
    EIMod.t9 S D α a b w x + EIMod.kD S D α w a b x * w x = EIMod.orMod S D α a b w x := by
  have hO := EIMod.Icc_sub_Ow hx
  have hal := EIMod.al_ne hT hA hb hx
  have hal0 := EIMod.al0_ne (w := w) hT hA hb hx
  rw [EIMod.orMod, (EIMod.hasDerivAt_EAx hr hO hal hal0).deriv, (EIMod.hasDerivAt_EBx hr hO hal hal0).deriv]
  unfold EIMod.t9 EIMod.T9f EIMod.kD Qu Cu gj
  rw [zero_add, iteratedDeriv_one]

/-- On `Z₁`, `T₉ = 0`. -/
theorem t9_Z1 (a b : ℝ) {x : ℝ} (hx : x ∈ Icc xIR1 xOR0) : EIMod.t9 S D α a b w x = 0 := by
  have hx' : x ∈ Icc (16.25 : ℝ) 57 :=
    ⟨by have := hx.1; norm_num [xIR1] at this ⊢; linarith, by have := hx.2; norm_num [xOR0] at this ⊢; linarith⟩
  simp [EIMod.t9, EIMod.T9f, EIMod.zj1_Z1 hx']

/-- **`T₇–T₁₂`, level 2, assembled** (`ei:136–137`): with `|(a, b)| ≤ AB`, `|β| ≤ BT_x + BT_c`,
`⟨D₂v, ζΦ_F′⟩_W + ⟨D₂v, ζM′⟩_W ≤ I2modB + L₂ + ∫_{57}^{60} W D₂v·orMod`. -/
theorem mod_level2 (hW : NumEIW S C) (hT : NumEIT S D B C) (hA : EIArith C)
    (hσ0 : -2.25 ≤ S.sigmaTip) (hσ1 : S.sigmaTip ≤ -2.249) (a b β : ℝ)
    (hr : EIReg D B w) (hs : SupHyp w P) (hb : EIBox S α w)
    (hM : ModBounds C α a b β (normsOf S w) P) :
    (∫ x in xIR0..xOR1, wW x * D2v w x * (zeta x * deriv (PhiF S D α) x))
        + (∫ x in xIR0..xOR1, wW x * D2v w x * (zeta x * deriv (MAt S D α a b β (uOf D α w)) x))
      ≤ I2modB C |α| (normsOf S w) P + L2 C |α| (normsOf S w)
        + ∫ x in xOR0..xOR1, wW x * D2v w x * EIMod.orMod S D α a b w x := by
  have hab := EIMod.xIR0_le_xOR1'
  have h1 := EIMod.xIR0_le_xIR1; have h2 := EIMod.xIR1_le_xOR0; have h3 := EIMod.xOR0_le_xOR1
  have c8 := EIMod.contOn_t8 (S := S) hr a b; have c9 := EIMod.contOn_t9 hT hA hb hr a b
  have c10 := EIMod.contOn_t10 (w := w) hT hA hb a b; have c11 := EIMod.contOn_t11 (S := S) (D := D) (α := α) a b β
  have cv := EIMod.cOw (EIMod.v_contOn hr); have cv1 := EIMod.cOw (EIMod.v1_contOn hr)
  have cw := EIMod.cOw (EIMod.w_contOn hr)
  have cA : ContinuousOn (EIMod.kA S D α w a b) EIMod.II := by
    have := EIMod.contOn_dQ1x hT hA hb hr; have := EIMod.contOn_dC1x hT hA hb hr; unfold EIMod.kA; fun_prop
  have cB : ContinuousOn (EIMod.kB S D α w a b) EIMod.II := by
    have := EIMod.contOn_dQf hT hA hb hr; have := EIMod.contOn_dCf hT hA hb hr; unfold EIMod.kB; fun_prop
  have cC : ContinuousOn (EIMod.kC S D α w a b) EIMod.II := by
    have := EIMod.contOn_EAf hT hA hb hr; have := EIMod.contOn_EBf hT hA hb hr; unfold EIMod.kC; fun_prop
  have cD : ContinuousOn (EIMod.kD S D α w a b) EIMod.II := by
    have := EIMod.contOn_EA1x hT hA hb hr; have := EIMod.contOn_EB1x hT hA hb hr
    have := EIMod.contDiff_zeta.continuous
    unfold EIMod.kD; fun_prop
  have cG : ContinuousOn (fun x => EIMod.t10 S D α a b x + EIMod.t11 S D α a b β x + g12 S D α w a b x)
      EIMod.II := by unfold g12; fun_prop
  have cR : ContinuousOn (fun x => EIMod.t9 S D α a b w x + EIMod.kD S D α w a b x * w x) EIMod.II := by
    fun_prop
  -- the split of `ζM′`
  have i8 := ii_D2v_mul hr le_rfl hab le_rfl c8
  have iG := ii_D2v_mul hr le_rfl hab le_rfl cG
  have iR := ii_D2v_mul hr le_rfl hab le_rfl cR
  have hsplit : (∫ x in xIR0..xOR1, wW x * D2v w x * (zeta x * deriv (MAt S D α a b β (uOf D α w)) x))
      = (∫ x in xIR0..xOR1, wW x * D2v w x * EIMod.t8 S a b w x)
        + (∫ x in xIR0..xOR1, wW x * D2v w x
            * (EIMod.t10 S D α a b x + EIMod.t11 S D α a b β x + g12 S D α w a b x))
        + ((∫ x in xIR0..xIR1, wW x * D2v w x * (EIMod.t9 S D α a b w x + EIMod.kD S D α w a b x * w x))
          + (∫ x in xIR1..xOR0, wW x * D2v w x * (EIMod.t9 S D α a b w x + EIMod.kD S D α w a b x * w x))
          + ∫ x in xOR0..xOR1, wW x * D2v w x * (EIMod.t9 S D α a b w x + EIMod.kD S D α w a b x * w x)) := by
    rw [← EIJoin.split3 iR, ← intervalIntegral.integral_add i8 iG, ← intervalIntegral.integral_add (i8.add iG) iR]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    rw [EIMod.mod_split hr hT hA hb a b β hx, EIMod.t12_eq]
    unfold g12; ring
  set s := √(a ^ 2 + b ^ 2) with hs_def
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set N := normsOf S w
  have hDV : 0 ≤ DV C N := (wl2_nonneg _ _ _ _).trans (wl2_D2v_le hW hA hr)
  -- the bounds
  have b7 := t7L2 hW hT hA hb hr
  have b8 := t8L2_bound (D := D) (B := B) hW hr a b
  have bG : (∫ x in xIR0..xOR1, wW x * D2v w x
        * (EIMod.t10 S D α a b x + EIMod.t11 S D α a b β x + g12 S D α w a b x))
      ≤ DV C N * (s * (C.NAB * |α|) + (|β| * (C.NP3 + 2 * |α| * C.NH2) + s * C.NP12)
          + (s * max (max C.ZA_DQ1 C.ZB_DQ1) C.IR_DQ1 * N.V0 + s * max (max C.ZA_DQ0 C.ZB_DQ0) C.IR_DQ0 * N.V1
            + s * max (max C.ZA_EA0 C.ZB_EA0) C.IR_EA0 * N.V0)) := by
    have h := pairD2_W hW hA hr le_rfl hab le_rfl (G := fun x => |EIMod.t10 S D α a b x + EIMod.t11 S D α a b β x
        + g12 S D α w a b x|) (ii_W_sq_of_continuousOn hab EIMod.contOn_wW cG.abs) (fun x _ => le_refl _)
    rw [EI.wl2_abs] at h
    have cg12 : ContinuousOn (g12 S D α w a b) EIMod.II := by unfold g12; fun_prop
    have m1 := EI.wl2_add_le_c (f := fun x => EIMod.t10 S D α a b x + EIMod.t11 S D α a b β x)
      (g := g12 S D α w a b) hab EIMod.wW_nonneg_on EIMod.contOn_wW (by fun_prop) cg12
    have m2 := EI.wl2_add_le_c (f := EIMod.t10 S D α a b) (g := EIMod.t11 S D α a b β) hab EIMod.wW_nonneg_on
      EIMod.contOn_wW c10 c11
    have n10 := wl2_t10 hT hA hb a b
    have n11 := wl2_t11 (α := α) hT a b β
    have n12 := wl2_g12 hT hA hb hr a b
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hDV)
    linarith
  have bIR := t9kD_IR hW hT hA hb hr hσ0 hσ1 a b
  have bZ : (∫ x in xIR1..xOR0, wW x * D2v w x * (EIMod.t9 S D α a b w x + EIMod.kD S D α w a b x * w x))
      ≤ DV C N * (s * C.hEA1 * P.sw16 + s * C.HEA1 * N.V0) := by
    have sZ : Icc xIR1 xOR0 ⊆ EIMod.II := Icc_subset_Icc h1 h3
    have h := pairD2_W hW hA hr h1 h2 h3 (F := fun x => EIMod.t9 S D α a b w x + EIMod.kD S D α w a b x * w x)
      (G := fun x => |EIMod.kD S D α w a b x * w x|)
      (ii_W_sq_of_continuousOn h2 (EIMod.contOn_wW.mono sZ) ((cD.mul cw).abs.mono sZ))
      (fun x hx => by rw [t9_Z1 a b hx, zero_add])
    rw [EI.wl2_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left (wl2_kD_Z1 hT hA hb hr hs a b) hDV)
  have bOR : (∫ x in xOR0..xOR1, wW x * D2v w x * (EIMod.t9 S D α a b w x + EIMod.kD S D α w a b x * w x))
      = ∫ x in xOR0..xOR1, wW x * D2v w x * EIMod.orMod S D α a b w x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le h3] at hx
    rw [t9kD_eq_orMod hT hA hb hr a b ⟨le_trans (by norm_num [xIR0, xOR0]) hx.1, hx.2⟩]
  -- signs
  have hkU := hA.2.1; have hQUF := hA.2.2.1; have hhEA1 := hA.2.2.2.2.2.2.2.2.2.1
  have hHEA1 := hA.2.2.2.2.2.2.2.2.2.2
  have hx0 : xIR0 ∈ Icc xIR0 xOR1 := ⟨le_rfl, hab⟩
  have hx0' : xIR0 ∈ Icc xIR0 xIR1 := ⟨le_rfl, h1⟩
  have hT2 : 0 ≤ C.T2 := (Real.sqrt_nonneg _).trans (hW.T2 xIR0 hx0)
  have hQ2B : 0 ≤ C.Q2B := (Real.sqrt_nonneg _).trans (hW.Q2B xIR0 hx0)
  have hPS1 : 0 ≤ C.PSI1 := (dpsi_bounds hW hx0).1.trans (dpsi_bounds hW hx0).2
  have hTC2 : 0 ≤ C.TC2 :=
    le_trans (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (Real.sqrt_nonneg _)) (hW.TC2 xIR0 hx0')
  have hQ : 0 ≤ C.QUF := (inv_pos.2 (sub_pos.2 hkU)).le.trans hQUF
  have hNAB : 0 ≤ C.NAB := by
    have h := (Real.sqrt_nonneg _).trans (hT.NAB 1e-3 (by norm_num [abs_of_pos]))
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1e-3)] at h
    linarith
  have hNP3 : 0 ≤ C.NP3 := (Real.sqrt_nonneg _).trans hT.NP3
  have hNH2 : 0 ≤ C.NH2 := (Real.sqrt_nonneg _).trans hT.NH2
  have hNP12 : 0 ≤ C.NP12 := (Real.sqrt_nonneg _).trans hT.NP12
  have hbox : BoxIR 0 0 0 := by unfold BoxIR; norm_num
  have hDQ0 : 0 ≤ max (max C.ZA_DQ0 C.ZB_DQ0) C.IR_DQ0 :=
    le_max_of_le_right ((Real.sqrt_nonneg _).trans (hT.IR_DQ0 xIR0 hx0' 0 0 0 hbox))
  have hDQ1 : 0 ≤ max (max C.ZA_DQ1 C.ZB_DQ1) C.IR_DQ1 :=
    le_max_of_le_right ((Real.sqrt_nonneg _).trans (hT.IR_DQ1 xIR0 hx0' 0 0 0 hbox))
  have hEA0 : 0 ≤ max (max C.ZA_EA0 C.ZB_EA0) C.IR_EA0 :=
    le_max_of_le_right ((Real.sqrt_nonneg _).trans (hT.IR_EA0 xIR0 hx0' 0 0 0 hbox))
  have hEA1 : 0 ≤ C.IR_EA1 := (Real.sqrt_nonneg _).trans (hT.IR_EA1 xIR0 hx0' 0 0 0 hbox)
  have hRWR : 0 ≤ C.RWR := (Real.sqrt_nonneg _).trans (hW.RWR xIR0 hx0')
  have hsw : 0 ≤ P.sw16 := (abs_nonneg _).trans hs.sw16
  have hV0 : 0 ≤ N.V0 := Real.sqrt_nonneg _
  have hV1 : 0 ≤ N.V1 := Real.sqrt_nonneg _
  have hV2 : 0 ≤ N.V2 := Real.sqrt_nonneg _
  have hV3 : 0 ≤ N.V3 := Real.sqrt_nonneg _
  have hA0 : 0 ≤ N.A := Real.sqrt_nonneg _
  have hW1 : 0 ≤ N.W1 := Real.sqrt_nonneg _
  set al := |α|
  have hal : 0 ≤ al := abs_nonneg _
  set X8 := C.T2 * N.V2 ^ 2 + 2 * C.Q2B * (N.V1 * N.V2) + C.Q2B * N.V0 * (N.V3 + C.PSI1 * N.V2) with hX8
  set Y := X8 + C.TC2 * C.QUF * N.W1 * DV C N + al * C.NAB * DV C N + C.NP12 * DV C N
      + (max (max C.ZA_DQ0 C.ZB_DQ0) C.IR_DQ0 * N.V1 + max (max C.ZA_DQ1 C.ZB_DQ1) C.IR_DQ1 * N.V0) * DV C N
      + EAt C N P * DV C N with hY
  have hEAt : 0 ≤ EAt C N P := by
    unfold EAt
    have := mul_nonneg hhEA1 hsw
    have := mul_nonneg hRWR hEA1
    positivity
  have hY0 : 0 ≤ Y := by rw [hY, hX8]; positivity
  have hnp : 0 ≤ np3 C al * DV C N := mul_nonneg (by unfold np3; positivity) hDV
  have hk1 : 0 ≤ (AB C al N P - s) * Y := mul_nonneg (sub_nonneg.2 hM.1) hY0
  have hk2 : 0 ≤ (BTx C al N P + BTc C al - |β|) * (np3 C al * DV C N) := mul_nonneg (sub_nonneg.2 hM.2) hnp
  have e : (I2modB C al N P + L2 C al N + ∫ x in xOR0..xOR1, wW x * D2v w x * EIMod.orMod S D α a b w x)
      - (DV C N * FnWd C al + s * X8
          + DV C N * (s * (C.NAB * al) + (|β| * (C.NP3 + 2 * al * C.NH2) + s * C.NP12)
            + (s * max (max C.ZA_DQ1 C.ZB_DQ1) C.IR_DQ1 * N.V0 + s * max (max C.ZA_DQ0 C.ZB_DQ0) C.IR_DQ0 * N.V1
              + s * max (max C.ZA_EA0 C.ZB_EA0) C.IR_EA0 * N.V0))
          + (DV C N * (s * C.TC2 * C.QUF * N.W1 + C.RWR * (s * C.IR_EA1) * N.A)
            + DV C N * (s * C.hEA1 * P.sw16 + s * C.HEA1 * N.V0)
            + ∫ x in xOR0..xOR1, wW x * D2v w x * EIMod.orMod S D α a b w x))
      = (AB C al N P - s) * Y + (BTx C al N P + BTc C al - |β|) * (np3 C al * DV C N) := by
    rw [hY, hX8]
    unfold I2modB L2 AB EAt np3
    ring
  rw [hsplit, ← bOR] at *
  rw [bOR] at e
  linarith [b7, b8, bG, bIR, bZ, e, hk1, hk2]

end

end CWFlow.Hairclip.EIMod.L2
