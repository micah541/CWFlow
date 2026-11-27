import CWFlow.Hairclip.EI.ModBoundsB

/-!
# WP-21b, part 8: level-0 bound for `T₁₂`

`ei_lemma_v4c_v44.tex:137`: `T₁₂` level 0 `≤ AB(D_{Q0}^G V₀V₁ + D_{Q1}^G V₀²) + AB·V₀E_{At}`,
`E_{At} = E_{A0}^G V₀ + r_{Wρ}E_{A1}^{IR}A + h_{EA1}s_{w16} + H_{EA1}V₀`, plus the OR part of `ζ(aE_A′ + bE_B′)w`
(a term of `K₀^OR`). Here with `|(a, b)| = √(a² + b²)` in place of `AB`.

`T₁₂ = κ_A v + κ_B v′ + κ_C v + κ_D w` with `κ_A = a(δQ)′ + b(δC)′`, `κ_B = aδQ + bδC`, `κ_C = aE_A + bE_B`,
`κ_D = ζ(aE_A′ + bE_B′)`; `|κ_•| ≤ |(a, b)|·(zone-table sup)` by Cauchy–Schwarz in `ℝ²` and the fields
`DQ1`, `DQ0`, `EA0` (`G` = max over IR, ZA, ZB), `IR_EA1`, `hd_EA1` (`c2_t3d.py:62–66, 108–126`; `c4_hardy.py`).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EIMod

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS
  CWFlow.Hairclip.Toolkit

section t12

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : EIC} {α : ℝ} {w : ℝ → ℝ} {P : EISup}

variable (S D α w) in
/-- `κ_A = a(δQ)′ + b(δC)′`. -/
def kA (a b x : ℝ) : ℝ := a * dQ1x S D α w x + b * dC1x S D α w x
variable (S D α w) in
/-- `κ_B = aδQ + bδC`. -/
def kB (a b x : ℝ) : ℝ := a * dQf (S.k x) (S.q x) (U0x D α w x) + b * dCf (S.k x) (cosTh S x) (U0x D α w x)
variable (S D α w) in
/-- `κ_C = aE_A + bE_B`. -/
def kC (a b x : ℝ) : ℝ :=
  a * EAf (deriv (u0 D α) x) (S.q x) (S.k x) (U0x D α w x) (u0 D α x)
    + b * EBf (deriv (u0 D α) x) (cosTh S x) (S.k x) (U0x D α w x) (u0 D α x)
variable (S D α w) in
/-- `κ_D = ζ(aE_A′ + bE_B′)`. -/
def kD (a b x : ℝ) : ℝ := zeta x * (a * EA1x S D α w x + b * EB1x S D α w x)

theorem t12_eq (a b x : ℝ) : t12 S D α a b w x
    = kA S D α w a b x * vOf w x + kB S D α w a b x * deriv (vOf w) x + kC S D α w a b x * vOf w x
      + kD S D α w a b x * w x := by
  unfold t12 kA kB kC kD; ring

theorem abs_ab_le {a b f g G : ℝ} (h : √(f ^ 2 + g ^ 2) ≤ G) : |a * f + b * g| ≤ √(a ^ 2 + b ^ 2) * G :=
  (abs_dot_le a b f g).trans (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))

/-- **`T₁₂`, level 0** (`ei:137`), with the OR part of `κ_D w` kept. -/
theorem t12_bound (hT : NumEIT S D B C) (hW : NumEIW S C) (hA : EIArith C) (hb : EIBox S α w)
    (hr : EIReg D B w) (hs : SupHyp w P) (hσ0 : -2.25 ≤ S.sigmaTip) (hσ1 : S.sigmaTip ≤ -2.249) (a b : ℝ) :
    ∫ x in xIR0..xOR1, wW x * vOf w x * t12 S D α a b w x
      ≤ √(a ^ 2 + b ^ 2) * max (max C.ZA_DQ1 C.ZB_DQ1) C.IR_DQ1 * (wl2 wW xIR0 xOR1 (vOf w) * wl2 wW xIR0 xOR1 (vOf w))
        + √(a ^ 2 + b ^ 2) * max (max C.ZA_DQ0 C.ZB_DQ0) C.IR_DQ0
            * (wl2 wW xIR0 xOR1 (vOf w) * wl2 wW xIR0 xOR1 (deriv (vOf w)))
        + √(a ^ 2 + b ^ 2) * max (max C.ZA_EA0 C.ZB_EA0) C.IR_EA0
            * (wl2 wW xIR0 xOR1 (vOf w) * wl2 wW xIR0 xOR1 (vOf w))
        + wl2 wW xIR0 xOR1 (vOf w) * (√(a ^ 2 + b ^ 2) * C.IR_EA1 * (C.RWR * (normsOf S w).A))
        + wl2 wW xIR0 xOR1 (vOf w) * (√(a ^ 2 + b ^ 2) * C.hEA1 * P.sw16
            + √(a ^ 2 + b ^ 2) * C.HEA1 * wl2 wW xIR0 xOR1 (vOf w))
        + ∫ x in xOR0..xOR1, wW x * vOf w x * (kD S D α w a b x * w x) := by
  have hab := xIR0_le_xOR1'
  set s := √(a ^ 2 + b ^ 2) with hs_def
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set V0 := wl2 wW xIR0 xOR1 (vOf w)
  have cv := cOw (v_contOn hr); have cv1 := cOw (v1_contOn hr); have cw := cOw (w_contOn hr)
  have cW := contOn_wW
  have cA : ContinuousOn (kA S D α w a b) II := by
    have := contOn_dQ1x hT hA hb hr; have := contOn_dC1x hT hA hb hr; unfold kA; fun_prop
  have cB : ContinuousOn (kB S D α w a b) II := by
    have := contOn_dQf hT hA hb hr; have := contOn_dCf hT hA hb hr; unfold kB; fun_prop
  have cC : ContinuousOn (kC S D α w a b) II := by
    have := contOn_EAf hT hA hb hr; have := contOn_EBf hT hA hb hr; unfold kC; fun_prop
  have cD : ContinuousOn (kD S D α w a b) II := by
    have := contOn_EA1x hT hA hb hr; have := contOn_EB1x hT hA hb hr; have := contDiff_zeta.continuous
    unfold kD; fun_prop
  have ii : ∀ {h : ℝ → ℝ}, ContinuousOn h II → IntervalIntegrable h volume xIR0 xOR1 :=
    fun hh => hh.intervalIntegrable_of_Icc hab
  -- the split
  have e : (∫ x in xIR0..xOR1, wW x * vOf w x * t12 S D α a b w x)
      = (∫ x in xIR0..xOR1, wW x * kA S D α w a b x * vOf w x * vOf w x)
        + (∫ x in xIR0..xOR1, wW x * kB S D α w a b x * vOf w x * deriv (vOf w) x)
        + (∫ x in xIR0..xOR1, wW x * kC S D α w a b x * vOf w x * vOf w x)
        + ∫ x in xIR0..xOR1, wW x * vOf w x * (kD S D α w a b x * w x) := by
    rw [← intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),
      ← intervalIntegral.integral_add (by exact ii (by fun_prop)) (ii (by fun_prop)),
      ← intervalIntegral.integral_add (by exact ii (by fun_prop)) (ii (by fun_prop))]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [t12_eq]; ring
  rw [e]
  -- (a), (b), (c): zone-table sups
  have hA1 : ∀ x ∈ II, |kA S D α w a b x| ≤ s * max (max C.ZA_DQ1 C.ZB_DQ1) C.IR_DQ1 := by
    intro x hx
    refine abs_ab_le ?_
    rw [← atDQ1_eq]
    refine zoneG (X := fun x => atDQ1 S D α x (w x) (deriv w x))
      (fun x hx => hT.IR_DQ1 x hx α _ _ (boxIR_of hb hx))
      (fun x hx => hT.ZA_DQ1 x hx α _ _ (boxF_of hb ⟨hx.1, hx.2.trans (by norm_num [xOR1])⟩))
      (fun x hx => hT.ZB_DQ1 x hx α _ _ (boxF_of hb ⟨(by norm_num [xIR1] : xIR1 ≤ 34.25).trans hx.1, hx.2⟩)) x hx
  have hB1 : ∀ x ∈ II, |kB S D α w a b x| ≤ s * max (max C.ZA_DQ0 C.ZB_DQ0) C.IR_DQ0 := by
    intro x hx
    refine abs_ab_le ?_
    rw [← atDQ0_eq]
    refine zoneG (X := fun x => atDQ0 S D α x (w x))
      (fun x hx => hT.IR_DQ0 x hx α _ _ (boxIR_of hb hx))
      (fun x hx => hT.ZA_DQ0 x hx α _ _ (boxF_of hb ⟨hx.1, hx.2.trans (by norm_num [xOR1])⟩))
      (fun x hx => hT.ZB_DQ0 x hx α _ _ (boxF_of hb ⟨(by norm_num [xIR1] : xIR1 ≤ 34.25).trans hx.1, hx.2⟩)) x hx
  have hC1 : ∀ x ∈ II, |kC S D α w a b x| ≤ s * max (max C.ZA_EA0 C.ZB_EA0) C.IR_EA0 := by
    intro x hx
    refine abs_ab_le ?_
    rw [← atEA0_eq]
    refine zoneG (X := fun x => atEA0 S D α x (w x))
      (fun x hx => hT.IR_EA0 x hx α _ _ (boxIR_of hb hx))
      (fun x hx => hT.ZA_EA0 x hx α _ _ (boxF_of hb ⟨hx.1, hx.2.trans (by norm_num [xOR1])⟩))
      (fun x hx => hT.ZB_EA0 x hx α _ _ (boxF_of hb ⟨(by norm_num [xIR1] : xIR1 ≤ 34.25).trans hx.1, hx.2⟩)) x hx
  have ba := integral_W_coef_mul_le hab wW_nonneg_on cW cA cv cv hA1
  have bb := integral_W_coef_mul_le hab wW_nonneg_on cW cB cv cv1 hB1
  have bc := integral_W_coef_mul_le hab wW_nonneg_on cW cC cv cv hC1
  -- (d): IR + Z₁ + OR
  have cF : ContinuousOn (fun x => wW x * vOf w x * (kD S D α w a b x * w x)) II := by fun_prop
  rw [split3 cF]
  have h1 := xIR0_le_xIR1; have h2 := xIR1_le_xOR0; have h3 := xOR0_le_xOR1
  have sIR : Icc xIR0 xIR1 ⊆ II := Icc_subset_Icc le_rfl (h2.trans h3)
  have sZ : Icc xIR1 xOR0 ⊆ II := Icc_subset_Icc h1 h3
  have iV : IntervalIntegrable (fun x => wW x * vOf w x ^ 2) volume xIR0 xOR1 :=
    ii_W_sq_of_continuousOn hab cW cv
  have hD : ∀ x ∈ II, |kD S D α w a b x| ≤ s * atEA1 S D α x (w x) (deriv w x) := by
    intro x hx
    unfold kD
    rw [abs_mul, atEA1_eq]
    calc |zeta x| * |a * EA1x S D α w x + b * EB1x S D α w x|
          ≤ 1 * (s * √(EA1x S D α w x ^ 2 + EB1x S D α w x ^ 2)) :=
            mul_le_mul (abs_zeta_le x) (abs_dot_le _ _ _ _) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  -- IR
  have hIR : (∫ x in xIR0..xIR1, wW x * vOf w x * (kD S D α w a b x * w x))
      ≤ V0 * (s * C.IR_EA1 * (C.RWR * (normsOf S w).A)) := by
    have hEA : 0 ≤ C.IR_EA1 :=
      (Real.sqrt_nonneg _).trans ((atEA1_eq S D α w xIR0).symm.le.trans
        (hT.IR_EA1 xIR0 ⟨le_rfl, h1⟩ α _ _ (boxIR_of hb ⟨le_rfl, h1⟩)))
    have hRWR : 0 ≤ C.RWR := (Real.sqrt_nonneg _).trans (hW.RWR xIR0 ⟨le_rfl, h1⟩)
    have hW0 : ∀ x ∈ Icc xIR0 xIR1, 0 ≤ wW x := fun x _ => (wW_pos x).le
    have cWI := cW.mono sIR
    have cvI := cv.mono sIR; have cwI := cw.mono sIR
    have cFI : ContinuousOn (fun x => kD S D α w a b x * w x) (Icc xIR0 xIR1) := (cD.mono sIR).mul cwI
    have hpair := abs_integral_W_mul_le h1 hW0 (ii_W_sq_of_continuousOn h1 cWI cvI)
      (ii_W_sq_of_continuousOn h1 cWI cFI) ((cF.mono sIR).intervalIntegrable_of_Icc h1)
    have hv : wl2 wW xIR0 xIR1 (vOf w) ≤ V0 := wl2_mono_interval le_rfl h1 (h2.trans h3) wW_nonneg_on iV
    have hF : wl2 wW xIR0 xIR1 (fun x => kD S D α w a b x * w x) ≤ s * C.IR_EA1 * wl2 wW xIR0 xIR1 w := by
      refine wl2_le_mul_of_abs_le h1 hW0 (mul_nonneg hs0 hEA) (fun x hx => ?_)
        (ii_W_sq_of_continuousOn h1 cWI cFI) (ii_W_sq_of_continuousOn h1 cWI cwI)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((hD x (sIR hx)).trans
        (mul_le_mul_of_nonneg_left (hT.IR_EA1 x hx α _ _ (boxIR_of hb hx)) hs0)) (abs_nonneg _)
    have hR : wl2 wW xIR0 xIR1 w ≤ C.RWR * wl2 rho xIR0 xIR1 w := by
      refine wl2_le_ratio h1 (fun x _ => (rho_pos x).le) hRWR (fun x hx => ?_)
        (ii_W_sq_of_continuousOn h1 cWI cwI)
        (ii_W_sq_of_continuousOn h1 continuous_rho.continuousOn cwI)
      have h := hW.RWR x hx
      unfold sqWR at h
      have hq : wW x / rho x ≤ C.RWR ^ 2 := by
        rw [← Real.sq_sqrt (div_nonneg (wW_pos x).le (rho_pos x).le)]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      have := (div_le_iff₀ (rho_pos x)).mp hq
      linarith
    have hAw := wl2_rhoIR_w_le hr hσ0 hσ1
    calc (∫ x in xIR0..xIR1, wW x * vOf w x * (kD S D α w a b x * w x))
          ≤ wl2 wW xIR0 xIR1 (vOf w) * wl2 wW xIR0 xIR1 (fun x => kD S D α w a b x * w x) :=
            (le_abs_self _).trans hpair
      _ ≤ V0 * (s * C.IR_EA1 * (C.RWR * (normsOf S w).A)) := by
          refine mul_le_mul hv (hF.trans (mul_le_mul_of_nonneg_left (hR.trans
            (mul_le_mul_of_nonneg_left hAw hRWR)) (mul_nonneg hs0 hEA))) (wl2_nonneg _ _ _ _)
            (wl2_nonneg _ _ _ _)
  -- Z₁ (Hardy)
  have hZ1 : (∫ x in xIR1..xOR0, wW x * vOf w x * (kD S D α w a b x * w x))
      ≤ V0 * (s * C.hEA1 * P.sw16 + s * C.HEA1 * V0) := by
    obtain ⟨f, hf, ifW, -, hh, hH⟩ := hT.hd_EA1
    obtain ⟨-, -, -, -, -, -, -, -, -, hhE, hHE⟩ := hA
    have hW0 : ∀ x ∈ Icc xIR1 xOR0, 0 ≤ wW x := fun x _ => (wW_pos x).le
    have cWZ := cW.mono sZ
    have cvZ := cv.mono sZ; have cwZ := cw.mono sZ
    have cFZ : ContinuousOn (fun x => kD S D α w a b x * w x) (Icc xIR1 xOR0) := (cD.mono sZ).mul cwZ
    have hfZ : ∀ x ∈ Icc xIR1 xOR0, atEA1 S D α x (w x) (deriv w x) ≤ f x := fun x hx =>
      hf x hx α _ _ (boxF_of hb ⟨hx.1, hx.2.trans h3⟩)
    have hpair := abs_integral_W_mul_le h2 hW0 (ii_W_sq_of_continuousOn h2 cWZ cvZ)
      (ii_W_sq_of_continuousOn h2 cWZ cFZ) ((cF.mono sZ).intervalIntegrable_of_Icc h2)
    have hv : wl2 wW xIR1 xOR0 (vOf w) ≤ V0 := wl2_mono_interval h1 h2 h3 wW_nonneg_on iV
    have hHardy := wl2_le_hardy (W := wW) (w := w) (g := deriv w) (A := fun x => s * f x)
      (F := fun x => kD S D α w a b x * w x) h2 (fun t _ => wW_pos t) cWZ cwZ
      ((w1_contOn hr).mono (sZ.trans Icc_sub_Ow))
      (fun t ht => w_hasDerivAt hr (Icc_sub_Ow (sZ (Ioo_subset_Icc_self ht))))
      (fun t ht => mul_nonneg hs0 ((Real.sqrt_nonneg _).trans ((atEA1_eq S D α w t).symm.le.trans (hfZ t ht))))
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
    calc (∫ x in xIR1..xOR0, wW x * vOf w x * (kD S D α w a b x * w x))
          ≤ wl2 wW xIR1 xOR0 (vOf w) * wl2 wW xIR1 xOR0 (fun x => kD S D α w a b x * w x) :=
            (le_abs_self _).trans hpair
      _ ≤ V0 * (s * C.hEA1 * P.sw16 + s * C.HEA1 * V0) := by
          refine mul_le_mul hv (hHardy.trans ?_) (wl2_nonneg _ _ _ _) (wl2_nonneg _ _ _ _)
          exact add_le_add (mul_le_mul_of_nonneg_left hw16 (mul_nonneg hs0 hhE))
            (mul_le_mul_of_nonneg_left hv (mul_nonneg hs0 hHE))
  linarith

end t12

end CWFlow.Hairclip.EIMod
