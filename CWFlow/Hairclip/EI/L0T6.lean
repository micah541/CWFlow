import CWFlow.Hairclip.EI.L0Common
import CWFlow.Hairclip.Toolkit.Sobolev

/-!
# WP-21a: `T₆` at level 0 (`ei:135`, item (vii))

`‖ζc₀′w‖_{W,[10.25,57]} ≤ C_{0P}S_{all34} + C_{0Hb}V₀`: on `[10.25, 34.25]` by `|w| ≤ S_{all34}` and `‖ζc₀′‖_W ≤ C_{0P}`
(`c3_modx.py:35`); on `[34.25, 57]` (`ζ = 1`) by the Hardy bound `|w(x)| ≤ |w(34.25)| + (Φ(x) − Φ(34.25))^{1/2}V₀`
and `C_{0Hb}` (`c4_hardy.py:46–58`); the two pieces combine by Minkowski in `ℝ²`. Then Cauchy–Schwarz:
`⟨v, ζc₀′w⟩_{W,[10.25,57]} ≤ V₀C_{0W}` (`rhs_iv.py:146, 165`).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EI

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.Toolkit

theorem continuous_winv : Continuous fun t => (wW t)⁻¹ :=
  continuous_wW.inv₀ fun t => (wW_pos t).ne'

/-- `Φ(x) − Φ(x₀) = ∫_{x₀}^x W⁻¹` (`c4_hardy.py:3`). -/
theorem hardyPhi_eq_PhiH (x0 x : ℝ) : hardyPhi wW x0 x = PhiH x - PhiH x0 := by
  unfold hardyPhi PhiH
  rw [intervalIntegral.integral_interval_sub_left (continuous_winv.intervalIntegrable _ _)
    (continuous_winv.intervalIntegrable _ _)]
  simp only [one_div]

theorem t6_level0 : T6_level0_statement := by
  intro S D B C hWn hT hA hσ0 hσ1 α w P hw hP hB
  set a : ℝ := xIR0
  set b : ℝ := 34.25
  set c : ℝ := xOR0
  have hab : a ≤ b := by norm_num [a, b, xIR0]
  have hbc : b ≤ c := by norm_num [b, c, xOR0]
  have hac : a ≤ c := hab.trans hbc
  have hcO : c ≤ xOR1 := by norm_num [c, xOR0, xOR1]
  have sAC : Icc a c ⊆ O61 := Icc_sub_O61 (by norm_num [a, xIR0]) (by norm_num [c, xOR0])
  have W0 : ∀ x ∈ Icc a c, 0 ≤ wW x := fun x _ => (wW_pos x).le
  have cW := continuous_wW.continuousOn (s := Icc a c)
  set F : ℝ → ℝ := fun x => zeta x * c0x' S x * w x with hF
  set Z : ℝ → ℝ := fun x => zeta x * c0x' S x with hZ
  have cz : Continuous zeta := by rw [← zj_zero]; exact continuous_zj (by norm_num)
  have cZ : Continuous Z := cz.mul (continuous_c0x' S)
  have cF : ContinuousOn F (Icc a c) := cZ.continuousOn.mul ((continuousOn_w hw).mono sAC)
  have cv : ContinuousOn (vOf w) (Icc a c) := (continuousOn_v hw).mono sAC
  -- Cauchy–Schwarz
  have h1 := pair_le_mixed hac cW W0 cW W0 cv cF.abs (F := F) (fun x _ => le_refl _)
  rw [wl2_abs] at h1
  have hv : wl2 wW a c (vOf w) ≤ (normsOf S w).V0 := by
    rw [V0_eq]; exact wl2_zone_le le_rfl hac hcO (continuousOn_v hw)
  -- the two zone norms of `F`
  have hS0 : 0 ≤ P.Sall34 := (abs_nonneg _).trans (hP.Sall34 0 ⟨le_rfl, by norm_num⟩)
  have cFab : ContinuousOn F (Icc a b) := cF.mono (Icc_subset_Icc le_rfl hbc)
  have cFbc : ContinuousOn F (Icc b c) := cF.mono (Icc_subset_Icc hab le_rfl)
  have x1le : wl2 wW a b F ≤ P.Sall34 * wl2 wW a b Z := by
    refine wl2_le_mul_of_abs_le hab (fun x _ => (wW_pos x).le) hS0 (fun x hx => ?_)
      (ii_W_sq_of_continuousOn hab continuous_wW.continuousOn cFab)
      (ii_W_sq_of_continuousOn hab continuous_wW.continuousOn cZ.continuousOn)
    have hw0 := hP.Sall34 x ⟨by have := hx.1; norm_num [a, xIR0] at this ⊢; linarith, hx.2⟩
    simp only [hF, hZ]
    rw [abs_mul (zeta x * c0x' S x), mul_comm P.Sall34]
    exact mul_le_mul_of_nonneg_left hw0 (abs_nonneg _)
  -- Hardy on `[b, c]`
  have sBC : Icc b c ⊆ Icc xIR1 xOR0 := Icc_subset_Icc (by norm_num [b, xIR1]) le_rfl
  have hC0Hb := hT.C0Hb
  set X : ℝ := ∫ x in (34.25 : ℝ)..xOR0, wW x * c0x' S x ^ 2 * (PhiH x - PhiH 34.25)
  have hX0 : 0 ≤ X := by
    refine intervalIntegral.integral_nonneg hbc fun x hx => ?_
    have := hardyPhi_nonneg hx.1 fun t _ => wW_pos t
    rw [hardyPhi_eq_PhiH] at this
    exact mul_nonneg (mul_nonneg (wW_pos x).le (sq_nonneg _)) this
  have hH0 : 0 ≤ C.C0Hb := (Real.sqrt_nonneg _).trans hC0Hb
  have hXle : X ≤ C.C0Hb ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg X) hC0Hb 2
    rwa [Real.sq_sqrt hX0] at this
  have x2le : wl2 wW b c F ≤ wl2 wW b c Z * |w b| + C.C0Hb * wl2 wW b c (vOf w) := by
    refine wl2_le_hardy hbc (fun t _ => wW_pos t) continuous_wW.continuousOn ((continuousOn_w hw).mono
      (fun x hx => sAC ⟨hab.trans hx.1, hx.2⟩)) (cv.mono (Icc_subset_Icc hab le_rfl)) ?_
      (A := fun x => |c0x' S x|) (fun t _ => abs_nonneg _) ?_
      ((continuous_wW.mul ((continuous_c0x' S).abs.pow 2)).intervalIntegrable _ _)
      (ii_W_sq_of_continuousOn hbc continuous_wW.continuousOn cFbc) (wl2_nonneg _ _ _ _) hH0 ?_ ?_
    · intro t ht
      have htZ : t ∈ Icc xIR1 xOR0 := sBC (Ioo_subset_Icc_self ht)
      rw [(v_Z1 hw htZ).1]
      exact hasDerivAt_w hw (sAC ⟨hab.trans (Ioo_subset_Icc_self ht).1, (Ioo_subset_Icc_self ht).2⟩)
    · intro t ht
      simp only [hF, zeta_Z1' (sBC ht), one_mul, abs_mul, le_refl]
    · rw [wl2_sq hbc (fun x _ => (wW_pos x).le)]
      refine le_of_eq (integral_congr fun t ht => ?_)
      rw [uIcc_of_le hbc] at ht
      simp only [hZ, zeta_Z1' (sBC ht), one_mul, sq_abs]
    · refine le_trans (le_of_eq (integral_congr fun t ht => ?_)) hXle
      rw [sq_abs, hardyPhi_eq_PhiH]
  have hwb : |w b| ≤ P.Sall34 := hP.Sall34 b ⟨by norm_num [b], le_rfl⟩
  have hvbc : wl2 wW b c (vOf w) ≤ (normsOf S w).V0 := by
    rw [V0_eq]; exact wl2_zone_le (by norm_num [b, xIR0]) hbc hcO (continuousOn_v hw)
  have x2le' : wl2 wW b c F ≤ P.Sall34 * wl2 wW b c Z + C.C0Hb * (normsOf S w).V0 := by
    have := mul_le_mul_of_nonneg_left hwb (wl2_nonneg wW b c Z)
    have := mul_le_mul_of_nonneg_left hvbc hH0
    linarith
  -- combine
  have hV0 : 0 ≤ (normsOf S w).V0 := Real.sqrt_nonneg _
  have iFac := ii_W_sq_of_continuousOn hac continuous_wW.continuousOn cF
  have iZac := ii_W_sq_of_continuousOn hac continuous_wW.continuousOn cZ.continuousOn
  have hsF := wl2_sq_add_adjacent hab hbc W0 iFac
  have hsZ := wl2_sq_add_adjacent hab hbc W0 iZac
  have hZle : wl2 wW a c Z ≤ C.C0P := by
    refine le_trans ?_ hT.C0P
    exact wl2_mono_interval le_rfl hac hcO wW_nonneg'
      (ii_W_sq_of_continuousOn (hIRle.trans (hZ1le.trans hORle)) continuous_wW.continuousOn cZ.continuousOn)
  have hFac : wl2 wW a c F ≤ P.Sall34 * C.C0P + C.C0Hb * (normsOf S w).V0 := by
    have e : wl2 wW a c F = √(wl2 wW a b F ^ 2 + wl2 wW b c F ^ 2) := by
      rw [← hsF, Real.sqrt_sq (wl2_nonneg _ _ _ _)]
    have eZ : wl2 wW a c Z = √(wl2 wW a b Z ^ 2 + wl2 wW b c Z ^ 2) := by
      rw [← hsZ, Real.sqrt_sq (wl2_nonneg _ _ _ _)]
    rw [e]
    refine (sqrt_two_le (wl2_nonneg _ _ _ _) (wl2_nonneg _ _ _ _) hS0 (wl2_nonneg _ _ _ _)
      (wl2_nonneg _ _ _ _) (mul_nonneg hH0 hV0) x1le x2le').trans ?_
    rw [← eZ]
    have := mul_le_mul_of_nonneg_left hZle hS0
    linarith
  calc ∫ x in xIR0..xOR0, wW x * vOf w x * (zeta x * c0x' S x * w x)
        ≤ wl2 wW a c (vOf w) * wl2 wW a c F := h1
    _ ≤ (normsOf S w).V0 * (P.Sall34 * C.C0P + C.C0Hb * (normsOf S w).V0) :=
        mul_le_mul hv hFac (wl2_nonneg _ _ _ _) hV0
    _ = (normsOf S w).V0 * C0W C (normsOf S w) P := by unfold C0W; ring

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.EI.t6_level0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t6_level0

end CWFlow.Hairclip.EI
