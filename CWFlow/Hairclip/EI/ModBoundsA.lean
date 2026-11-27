import CWFlow.Hairclip.EI.ModCont
import CWFlow.Hairclip.EIS.EIStatement
import CWFlow.Hairclip.Toolkit.All

/-!
# WP-21b, part 5: level-0 bounds for `T₈`, `T₁₀`, `T₁₁`

`ei_lemma_v4c_v44.tex:137` (item (ix)): `T₈` (I5–I7) level 0 `≤ AB·T₀V₀²`; `T₁₀`: `AB|α|N_{AB}V₀`;
`T₁₁`: `|β|np₃V₀ + |(a, b)|N_{P12}V₀`. Here with `√(a² + b²)` and `|β|` in place of `AB`, `BT` (the modulation
interface `ModBounds` is applied in `ModLevel0.lean`). `V₀ = ‖v‖_W = wl2 wW 10.25 60 v`.

* `T₈`: flux identity `R = W(aq + b cos θ)v²/2` (no boundary term, `v = 0` at both ends), so
  `⟨v, T₈⟩_W = ∫W v²(aX + bY)`, `X = ψ′q/2 + q′/2 − 1`, `Y = ψ′cos θ/2 − k sin θ/2`, and
  `|aX + bY| ≤ |(a, b)|·((X² + (ψ′/2 + |k|/2)²)^{1/2}) ≤ |(a, b)|T₀` (field `T0`, `c1_cut_sups.py:104–108`).
* `T₁₀`, `T₁₁`: Cauchy–Schwarz with the fields `NAB`, `NP3`, `NH2`, `NP12` (`c3_modx.py`).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EIMod

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS
  CWFlow.Hairclip.Toolkit

/-! ### Elementary inequalities -/

/-- Cauchy–Schwarz in `ℝ²`. -/
theorem abs_dot_le (a b X Y : ℝ) : |a * X + b * Y| ≤ √(a ^ 2 + b ^ 2) * √(X ^ 2 + Y ^ 2) := by
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a * Y - b * X)])

theorem xIR0_le_xOR1' : xIR0 ≤ xOR1 := by norm_num [xIR0, xOR1]

theorem wW_nonneg_on : ∀ x ∈ II, 0 ≤ wW x := fun x _ => (wW_pos x).le

theorem contOn_wW : ContinuousOn wW II := continuous_wW.continuousOn

/-- `‖af + bg‖_W ≤ |(a, b)|·N` when `(‖f‖²_W + ‖g‖²_W)^{1/2} ≤ N`. -/
theorem wl2_ab_le {W f g : ℝ → ℝ} {lo hi a b N : ℝ} (hlh : lo ≤ hi) (hW0 : ∀ x ∈ Icc lo hi, 0 ≤ W x)
    (hWc : ContinuousOn W (Icc lo hi)) (hf : ContinuousOn f (Icc lo hi)) (hg : ContinuousOn g (Icc lo hi))
    (hN : √((∫ x in lo..hi, W x * f x ^ 2) + ∫ x in lo..hi, W x * g x ^ 2) ≤ N) :
    wl2 W lo hi (fun x => a * f x + b * g x) ≤ √(a ^ 2 + b ^ 2) * N := by
  have hN0 : 0 ≤ N := (Real.sqrt_nonneg _).trans hN
  have iF := ii_W_sq_of_continuousOn hlh hWc hf
  have iG := ii_W_sq_of_continuousOn hlh hWc hg
  have iS := ii_W_sq_of_continuousOn (f := fun x => a * f x + b * g x) hlh hWc (by fun_prop)
  have hsum0 : 0 ≤ (∫ x in lo..hi, W x * f x ^ 2) + ∫ x in lo..hi, W x * g x ^ 2 :=
    add_nonneg (integral_W_sq_nonneg hlh hW0 f) (integral_W_sq_nonneg hlh hW0 g)
  have hsq : (∫ x in lo..hi, W x * f x ^ 2) + (∫ x in lo..hi, W x * g x ^ 2) ≤ N ^ 2 := by
    have := Real.sq_sqrt hsum0
    nlinarith [Real.sqrt_nonneg ((∫ x in lo..hi, W x * f x ^ 2) + ∫ x in lo..hi, W x * g x ^ 2)]
  refine wl2_le_of_sq_le (mul_nonneg (Real.sqrt_nonneg _) hN0) ?_
  calc (∫ x in lo..hi, W x * (a * f x + b * g x) ^ 2)
        ≤ ∫ x in lo..hi, (a ^ 2 + b ^ 2) * (W x * f x ^ 2 + W x * g x ^ 2) := by
          refine intervalIntegral.integral_mono_on hlh iS ((iF.add iG).const_mul _) fun x hx => ?_
          have h1 : (a * f x + b * g x) ^ 2 ≤ (a ^ 2 + b ^ 2) * (f x ^ 2 + g x ^ 2) := by
            nlinarith [sq_nonneg (a * g x - b * f x)]
          have := mul_le_mul_of_nonneg_left h1 (hW0 x hx)
          linarith
    _ = (a ^ 2 + b ^ 2) * ((∫ x in lo..hi, W x * f x ^ 2) + ∫ x in lo..hi, W x * g x ^ 2) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add iF iG]
    _ ≤ (a ^ 2 + b ^ 2) * N ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (√(a ^ 2 + b ^ 2) * N) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]

/-- `⟨v, f⟩_W ≤ ‖v‖_W ‖f‖_W` for continuous `v, f` on `[10.25, 60]`. -/
theorem pair_le {v f : ℝ → ℝ} (hv : ContinuousOn v II) (hf : ContinuousOn f II) :
    ∫ x in xIR0..xOR1, wW x * v x * f x ≤ wl2 wW xIR0 xOR1 v * wl2 wW xIR0 xOR1 f := by
  have hab := xIR0_le_xOR1'
  refine (le_abs_self _).trans (abs_integral_W_mul_le hab wW_nonneg_on (ii_W_sq_of_continuousOn hab contOn_wW hv)
    (ii_W_sq_of_continuousOn hab contOn_wW hf) ?_)
  exact ContinuousOn.intervalIntegrable_of_Icc hab (by have := contOn_wW; fun_prop)

/-! ### `T₈` -/

section t8

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : EIC} {w : ℝ → ℝ}

/-- `X = ψ′q/2 + q′/2 − 1`. -/
def X8 (S : Shrinker) (x : ℝ) : ℝ := dpsi x * S.q x / 2 + (1 + S.k x * S.p x) / 2 - 1
/-- `Y = ψ′cos θ/2 − k sin θ/2`. -/
def Y8 (S : Shrinker) (x : ℝ) : ℝ := dpsi x * cosTh S x / 2 - S.k x * sinTh S x / 2

/-- **(I5–I7), level 0**: `⟨v, T₈⟩_W = ∫ W(aX + bY)v²`. -/
theorem t8_flux (hr : EIReg D B w) (a b : ℝ) :
    ∫ x in xIR0..xOR1, wW x * vOf w x * t8 S a b w x
      = ∫ x in xIR0..xOR1, wW x * (a * X8 S x + b * Y8 S x) * vOf w x ^ 2 := by
  have hab := xIR0_le_xOR1'
  have cv := cOw (v_contOn hr); have cv1 := cOw (v1_contOn hr)
  have := continuous_k S; have := continuous_p S; have := continuous_q S
  have := continuous_cosTh S; have := continuous_sinTh S; have := continuous_dpsi; have := continuous_wW
  refine integral_eq_of_flux hab ∅ (R := fun x => wW x * (a * S.q x + b * cosTh S x) * vOf w x ^ 2 / 2)
    (by fun_prop) ?_ ?_ ?_ ?_ ?_
  · simp [vOf_of_le w (show xIR0 ≤ 10.25 by norm_num [xIR0])]
  · simp [vOf_of_ge w (show (60 : ℝ) ≤ xOR1 by norm_num [xOR1])]
  · intro x hx _
    have hO : x ∈ Ow := Icc_sub_Ow (Ioo_subset_Icc_self hx)
    have h := ((((hasDerivAt_wW x).mul (((Fr.hasDerivAt_q S x).const_mul a).add
      ((hasDerivAt_cosTh S x).const_mul b))).mul ((v_hasDerivAt hr hO).pow 2)).div_const 2)
    refine h.congr_deriv ?_
    unfold t8 T8f X8 Y8
    rw [deriv_v hr hO]
    simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat]
    ring
  · exact ContinuousOn.intervalIntegrable_of_Icc hab (by have := contOn_t8 (S := S) hr a b; fun_prop)
  · exact ContinuousOn.intervalIntegrable_of_Icc hab (by unfold X8 Y8; fun_prop)

/-- **`T₈`, level 0** (`ei:137`): `⟨v, T₈⟩_W ≤ |(a, b)|·T₀·V₀²`. -/
theorem t8_bound (hW : NumEIW S C) (hr : EIReg D B w) (a b : ℝ) :
    ∫ x in xIR0..xOR1, wW x * vOf w x * t8 S a b w x
      ≤ √(a ^ 2 + b ^ 2) * C.T0 * wl2 wW xIR0 xOR1 (vOf w) ^ 2 := by
  have hab := xIR0_le_xOR1'
  have cv := cOw (v_contOn hr)
  have := continuous_k S; have := continuous_p S; have := continuous_q S
  have := continuous_cosTh S; have := continuous_sinTh S; have := continuous_dpsi; have := continuous_wW
  rw [t8_flux hr a b, wl2_sq hab wW_nonneg_on, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab
    (ContinuousOn.intervalIntegrable_of_Icc hab (by unfold X8 Y8; fun_prop))
    (ContinuousOn.intervalIntegrable_of_Icc hab (by fun_prop)) fun x hx => ?_
  have hp : 0 ≤ dpsi x := dpsi_nonneg (by norm_num [xIR0] at hx; linarith [hx.1])
  have hY : |Y8 S x| ≤ dpsi x / 2 + |S.k x| / 2 := by
    unfold Y8
    have h1 : |dpsi x * cosTh S x| ≤ dpsi x := by
      rw [abs_mul, abs_of_nonneg hp]; exact mul_le_of_le_one_right hp (abs_cosTh_le S x)
    have h2 : |S.k x * sinTh S x| ≤ |S.k x| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sinTh_le S x)
    calc |dpsi x * cosTh S x / 2 - S.k x * sinTh S x / 2|
          ≤ |dpsi x * cosTh S x / 2| + |S.k x * sinTh S x / 2| := abs_sub _ _
      _ = |dpsi x * cosTh S x| / 2 + |S.k x * sinTh S x| / 2 := by rw [abs_div, abs_div, abs_two]
      _ ≤ dpsi x / 2 + |S.k x| / 2 := by linarith
  have hT0 : √(X8 S x ^ 2 + Y8 S x ^ 2) ≤ C.T0 := by
    refine le_trans (Real.sqrt_le_sqrt ?_) (hW.T0 x hx)
    have : Y8 S x ^ 2 ≤ (dpsi x / 2 + |S.k x| / 2) ^ 2 := by
      rw [← sq_abs (Y8 S x)]; exact pow_le_pow_left₀ (abs_nonneg _) hY 2
    unfold X8 at this ⊢; linarith
  have hd := (le_abs_self _).trans ((abs_dot_le a b (X8 S x) (Y8 S x)).trans
    (mul_le_mul_of_nonneg_left hT0 (Real.sqrt_nonneg _)))
  have hWv : 0 ≤ wW x * vOf w x ^ 2 := mul_nonneg (wW_pos x).le (sq_nonneg _)
  calc wW x * (a * X8 S x + b * Y8 S x) * vOf w x ^ 2 = (a * X8 S x + b * Y8 S x) * (wW x * vOf w x ^ 2) := by
        ring
    _ ≤ (√(a ^ 2 + b ^ 2) * C.T0) * (wW x * vOf w x ^ 2) := mul_le_mul_of_nonneg_right hd hWv

end t8

/-! ### `T₁₀`, `T₁₁` -/

section t1011

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : EIC} {α : ℝ} {w : ℝ → ℝ}

/-- **`T₁₀`, level 0** (`ei:137`): `⟨v, T₁₀⟩_W ≤ V₀·|(a, b)|·N_{AB}|α|`. -/
theorem t10_bound (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (hr : EIReg D B w) (a b : ℝ) :
    ∫ x in xIR0..xOR1, wW x * vOf w x * t10 S D α a b x
      ≤ wl2 wW xIR0 xOR1 (vOf w) * (√(a ^ 2 + b ^ 2) * (C.NAB * |α|)) := by
  have hab := xIR0_le_xOR1'
  refine (pair_le (cOw (v_contOn hr)) (contOn_t10 hT hA hb a b)).trans
    (mul_le_mul_of_nonneg_left ?_ (wl2_nonneg _ _ _ _))
  have := contDiff_zeta.continuous
  have cA := contOn_A1u0' hT hA hb; have cB := contOn_B1u0' hT hA hb
  have hN := hT.NAB α (hb.Ba.trans (by norm_num))
  have e : t10 S D α a b = fun x => a * (zeta x * deriv (A1u0 S D α) x) + b * (zeta x * deriv (B1u0 S D α) x) := by
    funext x; unfold t10; ring
  rw [e]
  exact wl2_ab_le hab wW_nonneg_on contOn_wW (by fun_prop) (by fun_prop) hN

/-- **`T₁₁`, level 0** (`ei:137`): `⟨v, T₁₁⟩_W ≤ V₀·(|β|(N_{P3} + 2|α|N_{H2}) + |(a, b)|N_{P12})`. -/
theorem t11_bound (hT : NumEIT S D B C) (hr : EIReg D B w) (a b β : ℝ) :
    ∫ x in xIR0..xOR1, wW x * vOf w x * t11 S D α a b β x
      ≤ wl2 wW xIR0 xOR1 (vOf w) * (|β| * (C.NP3 + 2 * |α| * C.NH2) + √(a ^ 2 + b ^ 2) * C.NP12) := by
  have hab := xIR0_le_xOR1'
  refine (pair_le (cOw (v_contOn hr)) (contOn_t11 a b β)).trans
    (mul_le_mul_of_nonneg_left ?_ (wl2_nonneg _ _ _ _))
  have := contDiff_zeta.continuous; have := continuous_dpsi3 D; have := continuous_dh2 D
  have := continuous_dp S; have := continuous_dpsi2 S; have := continuous_wW
  set P3 : ℝ → ℝ := fun x => zeta x * deriv D.psi3 x
  set H2 : ℝ → ℝ := fun x => zeta x * deriv D.h2 x
  set G : ℝ → ℝ := fun x => P3 x + 2 * α * H2 x
  set F1 : ℝ → ℝ := fun x => -β * G x
  set F2 : ℝ → ℝ := fun x => -a * (zeta x * deriv S.p x) + -b * (zeta x * deriv (psi2 S) x)
  have cP3 : ContinuousOn P3 II := by fun_prop
  have cH2 : ContinuousOn H2 II := by fun_prop
  have cG : ContinuousOn G II := by fun_prop
  have cF1 : ContinuousOn F1 II := by fun_prop
  have cF2 : ContinuousOn F2 II := by fun_prop
  have ii : ∀ {h : ℝ → ℝ}, ContinuousOn h II → IntervalIntegrable h volume xIR0 xOR1 :=
    fun hh => hh.intervalIntegrable_of_Icc hab
  have e : t11 S D α a b β = fun x => F1 x + F2 x := by
    funext x; simp only [t11, F1, F2, G, P3, H2]; ring
  rw [e]
  have hM := wl2_add_le hab wW_nonneg_on (ii_W_sq_of_continuousOn hab contOn_wW cF1)
    (ii_W_sq_of_continuousOn hab contOn_wW cF2) (ii (by fun_prop))
  have h1 : wl2 wW xIR0 xOR1 F1 ≤ |β| * (C.NP3 + 2 * |α| * C.NH2) := by
    have e1 : F1 = fun x => -β * G x := rfl
    rw [e1, wl2_const_mul, abs_neg]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hG := wl2_add_le (f := P3) (g := fun x => 2 * α * H2 x) hab wW_nonneg_on
      (ii_W_sq_of_continuousOn hab contOn_wW cP3) (ii_W_sq_of_continuousOn hab contOn_wW (by fun_prop))
      (ii (by fun_prop))
    rw [wl2_const_mul] at hG
    have hP : wl2 wW xIR0 xOR1 P3 ≤ C.NP3 := hT.NP3
    have hH : wl2 wW xIR0 xOR1 H2 ≤ C.NH2 := hT.NH2
    have : |2 * α| = 2 * |α| := by rw [abs_mul, abs_two]
    rw [this] at hG
    have hH' : 2 * |α| * wl2 wW xIR0 xOR1 H2 ≤ 2 * |α| * C.NH2 :=
      mul_le_mul_of_nonneg_left hH (by positivity)
    exact hG.trans (by linarith)
  have h2 : wl2 wW xIR0 xOR1 F2 ≤ √(a ^ 2 + b ^ 2) * C.NP12 := by
    have := wl2_ab_le (a := -a) (b := -b) hab wW_nonneg_on contOn_wW
      (f := fun x => zeta x * deriv S.p x) (g := fun x => zeta x * deriv (psi2 S) x) (by fun_prop) (by fun_prop)
      hT.NP12
    rwa [neg_sq, neg_sq] at this
  linarith

end t1011

end CWFlow.Hairclip.EIMod
