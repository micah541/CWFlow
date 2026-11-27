import CWFlow.Hairclip.EI2.T1
import CWFlow.Hairclip.EI.Level0

/-!
# WP-21c: the `D₂v` toolkit (pairings at level 2)

At level 2 every term except `T₁`, `T₃`, `T₈` is "Cauchy–Schwarz with `‖D₂v‖_W ≤ 𝒟_V`, then the norm of a pointwise
majorant" (RC3 §6, `ei:105–118`). `D₂v = v⁗ − 2ψ′v‴ + (ψ′² − ψ″)v″` is not continuous (`v⁗` jumps on `B`), so the
level-0 primitives of `L0Pair.lean` (continuous `h`) are restated for `h` with `W h²` integrable only:

* `ii_D2v_sq`: `W (D₂v)²` is interval integrable on `[10.25, 60]` (`reg_W_v4_sq` + continuity of `v, …, v‴`);
* `wl2_D2v_le`: `‖D₂v‖_W ≤ V₄ + 2Ψ₁V₃ + Ψ₂V₂ ≤ 𝒟_V` (`EIS.DV`, `rhs_iv.py:142`, with `2PSI1 ≤ two_PSI1` of `EIArith`
  and `0 ≤ ψ′ ≤ PSI1`, `|ψ′² − ψ″| ≤ PSI2` of `NumEIW`);
* `pair_le_gen`, `pair_le_rho`: `∫_p^q W h F ≤ ‖h‖_{W,[p,q]}‖G‖` for a pointwise majorant `|F| ≤ G` (`W G²`
  integrable) resp. `√W|F| ≤ √ρ G` (`G` continuous); no hypothesis on `F` (non-integrable `W h F` has integral `0`);
* `pairD2_W`, `pairD2_rho`: the same with `h = D₂v` on a zone `[p, q] ⊆ [10.25, 60]`, bounded by `𝒟_V·‖G‖`.
-/

open Set MeasureTheory intervalIntegral
open scoped Interval

noncomputable section

namespace CWFlow.Hairclip.EI2

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.Toolkit
  CWFlow.Hairclip.EI

/-! ### Generic pairing with an `L²` factor -/

/-- **Pairing with a majorant, `L²` factors only**: `W > 0` continuous, `W h²` and `W G²` integrable on `[a, b]`,
`|F| ≤ G` there: `∫_a^b W h F ≤ ‖h‖_W ‖G‖_W`. -/
theorem pair_le_gen {a b : ℝ} (hab : a ≤ b) {W h F G : ℝ → ℝ} (hWc : ContinuousOn W (Icc a b))
    (hW : ∀ x ∈ Icc a b, 0 < W x) (hh : IntervalIntegrable (fun x => W x * h x ^ 2) volume a b)
    (hG : IntervalIntegrable (fun x => W x * G x ^ 2) volume a b) (hpt : ∀ x ∈ Icc a b, |F x| ≤ G x) :
    ∫ x in a..b, W x * h x * F x ≤ wl2 W a b h * wl2 W a b G := by
  have hW0 : ∀ x ∈ Icc a b, 0 ≤ W x := fun x hx => (hW x hx).le
  have hs : Ι a b ⊆ Icc a b := by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self
  by_cases hi : IntervalIntegrable (fun x => W x * h x * F x) volume a b
  · have mh := aesm_abs_of_ii hab hWc hW hh
    have mG := aesm_abs_of_ii hab hWc hW hG
    have mW : AEStronglyMeasurable W (volume.restrict (Ι a b)) :=
      (hWc.mono hs).aestronglyMeasurable measurableSet_uIoc
    have iH : IntervalIntegrable (fun x => W x * |h x * G x|) volume a b := by
      have hdom : IntervalIntegrable (fun x => (W x * h x ^ 2 + W x * G x ^ 2) / 2) volume a b :=
        (hh.add hG).div_const 2
      refine (intervalIntegrable_iff.2 ?_)
      refine Integrable.mono' (intervalIntegrable_iff.1 hdom) ?_ ?_
      · refine ((mW.mul mh).mul mG).congr ((ae_restrict_mem measurableSet_uIoc).mono fun x _ => ?_)
        simp only [Pi.mul_apply, abs_mul]; ring
      · refine (ae_restrict_mem measurableSet_uIoc).mono fun x hx => ?_
        have hWx := hW0 x (hs hx)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hWx (abs_nonneg _))]
        have key : |h x * G x| ≤ (h x ^ 2 + G x ^ 2) / 2 := by
          rw [abs_mul]
          nlinarith [sq_nonneg (|h x| - |G x|), sq_abs (h x), sq_abs (G x)]
        calc W x * |h x * G x| ≤ W x * ((h x ^ 2 + G x ^ 2) / 2) := mul_le_mul_of_nonneg_left key hWx
          _ = (W x * h x ^ 2 + W x * G x ^ 2) / 2 := by ring
    have cs := integral_W_abs_mul_le_of_ii hab hW0 hh hG iH
    calc ∫ x in a..b, W x * h x * F x ≤ |∫ x in a..b, W x * h x * F x| := le_abs_self _
      _ ≤ ∫ x in a..b, |W x * h x * F x| := abs_integral_le_integral_abs hab
      _ ≤ ∫ x in a..b, W x * |h x * G x| := by
          refine integral_mono_on hab hi.abs iH fun x hx => ?_
          have hWx := hW0 x hx
          have hG0 : 0 ≤ G x := (abs_nonneg _).trans (hpt x hx)
          rw [abs_mul, abs_mul, abs_of_nonneg hWx, abs_mul, abs_of_nonneg hG0, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpt x hx) (abs_nonneg _)) hWx
      _ ≤ wl2 W a b h * wl2 W a b G := cs
  · rw [intervalIntegral.integral_undef hi]
    exact mul_nonneg (wl2_nonneg _ _ _ _) (wl2_nonneg _ _ _ _)

/-- **Mixed weights**: `√W|F| ≤ √ρ G` with `G`, `ρ > 0` continuous: `∫_a^b W h F ≤ ‖h‖_W ‖G‖_ρ`. -/
theorem pair_le_rho {a b : ℝ} (hab : a ≤ b) {W ρ h F G : ℝ → ℝ} (hWc : ContinuousOn W (Icc a b))
    (hW : ∀ x ∈ Icc a b, 0 < W x) (hρc : ContinuousOn ρ (Icc a b)) (hρ : ∀ x ∈ Icc a b, 0 ≤ ρ x)
    (hh : IntervalIntegrable (fun x => W x * h x ^ 2) volume a b) (hGc : ContinuousOn G (Icc a b))
    (hpt : ∀ x ∈ Icc a b, √(W x) * |F x| ≤ √(ρ x) * G x) :
    ∫ x in a..b, W x * h x * F x ≤ wl2 W a b h * wl2 ρ a b G := by
  set G' : ℝ → ℝ := fun x => √(ρ x) * G x / √(W x) with hG'
  have hsW : ∀ x ∈ Icc a b, 0 < √(W x) := fun x hx => Real.sqrt_pos.2 (hW x hx)
  have e2 : ∀ x ∈ Icc a b, W x * G' x ^ 2 = ρ x * G x ^ 2 := by
    intro x hx
    simp only [hG']
    rw [div_pow, mul_pow, Real.sq_sqrt (hW x hx).le, Real.sq_sqrt (hρ x hx)]
    field_simp [(hW x hx).ne']
  have cG' : ContinuousOn G' (Icc a b) :=
    ((hρc.sqrt).mul hGc).div hWc.sqrt (fun x hx => (hsW x hx).ne')
  have iG' : IntervalIntegrable (fun x => W x * G' x ^ 2) volume a b := ii_W_sq_of_continuousOn hab hWc cG'
  have hpt' : ∀ x ∈ Icc a b, |F x| ≤ G' x := by
    intro x hx
    simp only [hG']
    rw [le_div_iff₀ (hsW x hx), mul_comm]
    exact hpt x hx
  have h := pair_le_gen hab hWc hW hh iG' hpt'
  have e : wl2 W a b G' = wl2 ρ a b G := by
    unfold wl2; congr 1
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    exact e2 x hx
  rwa [e] at h

/-! ### `D₂v` along the state -/

section D2

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : EIC} {w : ℝ → ℝ}

theorem D2v_eq (w : ℝ → ℝ) (x : ℝ) :
    D2v w x = D2f (dpsi x) (psiP2 x) (iteratedDeriv 2 (vOf w) x) (iteratedDeriv 3 (vOf w) x)
      (iteratedDeriv 4 (vOf w) x) := by
  unfold D2v D2f; ring

theorem hab0 : xIR0 ≤ xOR1 := by norm_num [xIR0, xOR1]

theorem wW_pos_on : ∀ x ∈ Icc xIR0 xOR1, 0 < wW x := fun x _ => wW_pos x

theorem V3_eq (S : Shrinker) (w : ℝ → ℝ) : (normsOf S w).V3 = wl2 wW xIR0 xOR1 (iteratedDeriv 3 (vOf w)) := rfl
theorem V4_eq (S : Shrinker) (w : ℝ → ℝ) : (normsOf S w).V4 = wl2 wW xIR0 xOR1 (iteratedDeriv 4 (vOf w)) := rfl
theorem V2_eq' (S : Shrinker) (w : ℝ → ℝ) : (normsOf S w).V2 = wl2 wW xIR0 xOR1 (iteratedDeriv 2 (vOf w)) := rfl
theorem V1_eq' (S : Shrinker) (w : ℝ → ℝ) : (normsOf S w).V1 = wl2 wW xIR0 xOR1 (iteratedDeriv 1 (vOf w)) := rfl
theorem V0_eq' (S : Shrinker) (w : ℝ → ℝ) : (normsOf S w).V0 = wl2 wW xIR0 xOR1 (iteratedDeriv 0 (vOf w)) := rfl

theorem cont_vj (hr : EIReg D B w) {j : ℕ} (hj : j ≤ 3) :
    ContinuousOn (iteratedDeriv j (vOf w)) (Icc xIR0 xOR1) := by
  have hv := reg_jet4_v hr
  interval_cases j
  exacts [hv.c0, hv.c1, hv.c2, hv.c3]

/-- `W (D₂v)²` is integrable on `[10.25, 60]`. -/
theorem ii_D2v_sq (hr : EIReg D B w) :
    IntervalIntegrable (fun x => wW x * D2v w x ^ 2) volume xIR0 xOR1 := by
  have hv := reg_jet4_v hr
  have c2 := hv.c2; have c3 := hv.c3
  have cW := continuous_wW.continuousOn (s := Icc xIR0 xOR1)
  have cP1 := (wJet4_wW xIR0 xOR1).p1.c; have cP2 := (wJet4_wW xIR0 xOR1).p1.c'
  have i44 := reg_W_v4_sq hr
  have i1 : IntervalIntegrable (fun x => (2 * (wW x * (-2 * dpsi x * iteratedDeriv 3 (vOf w) x
      + (dpsi x ^ 2 - psiP2 x) * iteratedDeriv 2 (vOf w) x))) * iteratedDeriv 4 (vOf w) x) volume xIR0 xOR1 :=
    hv.i4.continuousOn_mul (by rw [uIcc_of_le hab0]; fun_prop)
  have i2 : IntervalIntegrable (fun x => wW x * (-2 * dpsi x * iteratedDeriv 3 (vOf w) x
      + (dpsi x ^ 2 - psiP2 x) * iteratedDeriv 2 (vOf w) x) ^ 2) volume xIR0 xOR1 :=
    ContinuousOn.intervalIntegrable_of_Icc hab0 (by fun_prop)
  convert (i44.add i1).add i2 using 1
  funext x; simp only [D2v]; ring

theorem ii_D2v_sq_zone (hr : EIReg D B w) {p q : ℝ} (hp : xIR0 ≤ p) (hpq : p ≤ q) (hq : q ≤ xOR1) :
    IntervalIntegrable (fun x => wW x * D2v w x ^ 2) volume p q :=
  ii_mono hp hpq hq (ii_D2v_sq hr)

theorem dpsi_bounds (hW : NumEIW S C) {x : ℝ} (hx : x ∈ Icc xIR0 xOR1) : 0 ≤ dpsi x ∧ dpsi x ≤ C.PSI1 :=
  ⟨dpsi_nonneg (by have := hx.1; norm_num [xIR0] at this; linarith), hW.PSI1 x hx⟩

/-- **`‖D₂v‖_W ≤ 𝒟_V`** (`ei:74`, `rhs_iv.py:142`). -/
theorem wl2_D2v_le (hW : NumEIW S C) (hA : EIArith C) (hr : EIReg D B w) :
    wl2 wW xIR0 xOR1 (D2v w) ≤ DV C (normsOf S w) := by
  have hv := reg_jet4_v hr
  have c2 := hv.c2; have c3 := hv.c3
  have cW := continuous_wW.continuousOn (s := Icc xIR0 xOR1)
  have cP1 := (wJet4_wW xIR0 xOR1).p1.c; have cP2 := (wJet4_wW xIR0 xOR1).p1.c'
  have hW0 := wW_nonneg'
  have i44 := reg_W_v4_sq hr
  set f4 := iteratedDeriv 4 (vOf w)
  set f3 : ℝ → ℝ := fun x => -2 * dpsi x * iteratedDeriv 3 (vOf w) x
  set f2 : ℝ → ℝ := fun x => (dpsi x ^ 2 - psiP2 x) * iteratedDeriv 2 (vOf w) x
  have cf3 : ContinuousOn f3 (Icc xIR0 xOR1) := by fun_prop
  have cf2 : ContinuousOn f2 (Icc xIR0 xOR1) := by fun_prop
  have i33 := ii_W_sq_of_continuousOn hab0 cW cf3
  have i22 := ii_W_sq_of_continuousOn hab0 cW cf2
  have iA : IntervalIntegrable (fun x => wW x * (f4 x + f3 x) ^ 2) volume xIR0 xOR1 := by
    have j : IntervalIntegrable (fun x => (2 * (wW x * f3 x)) * f4 x) volume xIR0 xOR1 :=
      hv.i4.continuousOn_mul (by rw [uIcc_of_le hab0]; fun_prop)
    convert (i44.add j).add i33 using 1; funext x; ring
  have j42 : IntervalIntegrable (fun x => (wW x * f2 x) * f4 x) volume xIR0 xOR1 :=
    hv.i4.continuousOn_mul (by rw [uIcc_of_le hab0]; fun_prop)
  have j32 : IntervalIntegrable (fun x => wW x * f3 x * f2 x) volume xIR0 xOR1 :=
    ContinuousOn.intervalIntegrable_of_Icc hab0 (by fun_prop)
  have j43 : IntervalIntegrable (fun x => (wW x * f3 x) * f4 x) volume xIR0 xOR1 :=
    hv.i4.continuousOn_mul (by rw [uIcc_of_le hab0]; fun_prop)
  have j12 : IntervalIntegrable (fun x => wW x * (f4 x + f3 x) * f2 x) volume xIR0 xOR1 := by
    convert j42.add j32 using 1; funext x; ring
  have j43' : IntervalIntegrable (fun x => wW x * f4 x * f3 x) volume xIR0 xOR1 := by
    convert j43 using 1; funext x; ring
  have m1 := wl2_add_le (f := fun x => f4 x + f3 x) (g := f2) hab0 hW0 iA i22 j12
  have m2 := wl2_add_le (f := f4) (g := f3) hab0 hW0 i44 i33 j43'
  have hPsi1 : 0 ≤ C.PSI1 := (dpsi_bounds hW ⟨le_rfl, hab0⟩).1.trans (dpsi_bounds hW ⟨le_rfl, hab0⟩).2
  have hPsi2 : 0 ≤ C.PSI2 := (abs_nonneg _).trans (hW.PSI2 xIR0 ⟨le_rfl, hab0⟩)
  have n3 : wl2 wW xIR0 xOR1 f3 ≤ (2 * C.PSI1) * wl2 wW xIR0 xOR1 (iteratedDeriv 3 (vOf w)) := by
    refine wl2_le_mul_of_abs_le hab0 hW0 (by positivity) (fun x hx => ?_) i33
      (ii_W_sq_of_continuousOn hab0 cW c3)
    obtain ⟨p0, p1⟩ := dpsi_bounds hW hx
    simp only [f3, abs_mul, abs_neg, abs_two]
    rw [abs_of_nonneg p0]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have n2 : wl2 wW xIR0 xOR1 f2 ≤ C.PSI2 * wl2 wW xIR0 xOR1 (iteratedDeriv 2 (vOf w)) := by
    refine wl2_le_mul_of_abs_le hab0 hW0 hPsi2 (fun x hx => ?_) i22 (ii_W_sq_of_continuousOn hab0 cW c2)
    simp only [f2, abs_mul]
    exact mul_le_mul_of_nonneg_right (hW.PSI2 x hx) (abs_nonneg _)
  have e : D2v w = fun x => (f4 x + f3 x) + f2 x := by funext x; simp only [D2v, f4, f3, f2]; ring
  have hV3 := wl2_nonneg wW xIR0 xOR1 (iteratedDeriv 3 (vOf w))
  have h2P : 2 * C.PSI1 * wl2 wW xIR0 xOR1 (iteratedDeriv 3 (vOf w))
      ≤ C.two_PSI1 * wl2 wW xIR0 xOR1 (iteratedDeriv 3 (vOf w)) := mul_le_mul_of_nonneg_right hA.1 hV3
  rw [e]
  unfold DV
  rw [V4_eq, V3_eq, V2_eq']
  linarith

/-- **Level-2 pairing on a zone, `W`-majorant**: `∫_p^q W D₂v F ≤ 𝒟_V ‖G‖_{W,[p,q]}`. -/
theorem pairD2_W (hW : NumEIW S C) (hA : EIArith C) (hr : EIReg D B w) {p q : ℝ} (hp : xIR0 ≤ p)
    (hpq : p ≤ q) (hq : q ≤ xOR1) {F G : ℝ → ℝ}
    (hG : IntervalIntegrable (fun x => wW x * G x ^ 2) volume p q) (hpt : ∀ x ∈ Icc p q, |F x| ≤ G x) :
    ∫ x in p..q, wW x * D2v w x * F x ≤ DV C (normsOf S w) * wl2 wW p q G := by
  have h := pair_le_gen hpq continuous_wW.continuousOn (fun x _ => wW_pos x) (ii_D2v_sq_zone hr hp hpq hq) hG hpt
  have hz : wl2 wW p q (D2v w) ≤ wl2 wW xIR0 xOR1 (D2v w) := wl2_mono_interval hp hpq hq wW_nonneg' (ii_D2v_sq hr)
  exact h.trans (mul_le_mul_of_nonneg_right (hz.trans (wl2_D2v_le hW hA hr)) (wl2_nonneg _ _ _ _))

/-- **Level-2 pairing on a zone, `ρ`-majorant**: `√W|F| ≤ √ρ G` gives `∫_p^q W D₂v F ≤ 𝒟_V ‖G‖_{ρ,[p,q]}`. -/
theorem pairD2_rho (hW : NumEIW S C) (hA : EIArith C) (hr : EIReg D B w) {p q : ℝ} (hp : xIR0 ≤ p)
    (hpq : p ≤ q) (hq : q ≤ xOR1) {F G : ℝ → ℝ} (hGc : ContinuousOn G (Icc p q))
    (hpt : ∀ x ∈ Icc p q, √(wW x) * |F x| ≤ √(rho x) * G x) :
    ∫ x in p..q, wW x * D2v w x * F x ≤ DV C (normsOf S w) * wl2 rho p q G := by
  have h := pair_le_rho hpq continuous_wW.continuousOn (fun x _ => wW_pos x) continuous_rhoL0.continuousOn
    (fun x _ => (rho_pos x).le) (ii_D2v_sq_zone hr hp hpq hq) hGc hpt
  have hz : wl2 wW p q (D2v w) ≤ wl2 wW xIR0 xOR1 (D2v w) := wl2_mono_interval hp hpq hq wW_nonneg' (ii_D2v_sq hr)
  exact h.trans (mul_le_mul_of_nonneg_right (hz.trans (wl2_D2v_le hW hA hr)) (wl2_nonneg _ _ _ _))

end D2

/-- info: 'CWFlow.Hairclip.EI2.pair_le_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pair_le_gen
/-- info: 'CWFlow.Hairclip.EI2.wl2_D2v_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wl2_D2v_le
/-- info: 'CWFlow.Hairclip.EI2.pairD2_rho' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pairD2_rho

end CWFlow.Hairclip.EI2
