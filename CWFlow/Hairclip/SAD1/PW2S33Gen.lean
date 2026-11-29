import CWFlow.Hairclip.SAD1.PW2L4Gen
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# D1_L2 fork C2: the generic localised S33 identity bound (level 2)

Records `writeup/lean_wp/D1_L2/` (`LOG_C2.md`). New file. Pure analysis on one interval `[a, b]`.

* `hasDerivAt_mul_abs`: `(u|u|)′ = 2|u|`; `hasDerivAt_abs_cube`: `(|u|³)′ = 3u|u|`.
* `s33_gen`: for a piece weight `ψ·w` (`ψ ≥ 0` `C¹`, vanishing at `a`, `b`; `w ≥ 0` continuous, differentiable off a
  countable set `E` with a bounded measurable derivative `wd`) and a cutoff part `F` (`C¹`, vanishing at `a`, `b`) with
  `|ψ′w + ψ wd − F| ≤ √ψ·k` on `(a, b)`:
  `∫ψw|z₂|z₃² ≤ ½√(∫ψz₂⁴)(√(∫k²z₃²) + √(∫ψw²z₄²)) + (1/6)∫|F′||z₂|³`.
  Proof: `(ψwz₂|z₂|z₃)′ = (ψw)′z₂|z₂|z₃ + 2ψw|z₂|z₃² + ψwz₂|z₂|z₄` (FTC off `E`), and the cutoff part is integrated
  by parts once more, `F z₂|z₂|z₃ = F(|z₂|³)′/3` (no boundary terms), then Cauchy–Schwarz (`PW1.cs_ii`, `C1.l4_cls`).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW2.C2

theorem hasDerivAt_mul_abs (u : ℝ) : HasDerivAt (fun x => x * |x|) (2 * |u|) u := by
  rcases lt_trichotomy u 0 with h | h | h
  · have e : (fun x : ℝ => -(x ^ 2)) =ᶠ[nhds u] fun x => x * |x| := by
      filter_upwards [Iio_mem_nhds h] with x hx
      rw [abs_of_neg hx]; ring
    have := ((hasDerivAt_pow 2 u).neg).congr_of_eventuallyEq e.symm
    refine this.congr_deriv ?_
    rw [abs_of_neg h]; simp
  · subst h
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, abs_zero, mul_zero, sub_zero, smul_zero]
    refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_abs]
    exact mul_le_mul_of_nonneg_right hx.le (abs_nonneg x)
  · have e : (fun x : ℝ => x ^ 2) =ᶠ[nhds u] fun x => x * |x| := by
      filter_upwards [Ioi_mem_nhds h] with x hx
      rw [abs_of_pos hx]; ring
    have := (hasDerivAt_pow 2 u).congr_of_eventuallyEq e.symm
    refine this.congr_deriv ?_
    rw [abs_of_pos h]; simp

theorem abs_cube_eq (x : ℝ) : |x| ^ 3 = x * (x * |x|) := by
  rw [← mul_assoc, ← sq, ← sq_abs x]; ring

theorem hasDerivAt_abs_cube (u : ℝ) : HasDerivAt (fun x => |x| ^ 3) (3 * (u * |u|)) u := by
  have := (hasDerivAt_id u).mul (hasDerivAt_mul_abs u)
  have e : (fun x : ℝ => |x| ^ 3) = fun x => id x * (x * |x|) := by funext x; rw [abs_cube_eq]; rfl
  rw [e]; exact this.congr_deriv (by simp; ring)

/-- **The generic localised S33 bound.** -/
theorem s33_gen {a b : ℝ} {E : Set ℝ} (hab : a ≤ b) (hE : E.Countable)
    {ψ ψd w wd F Fd kc kb z2 z3 z4 : ℝ → ℝ} {Cw K : ℝ}
    (cψ : Continuous ψ) (cψd : Continuous ψd) (hψd : ∀ s, HasDerivAt ψ (ψd s) s) (hψ0 : ∀ s, 0 ≤ ψ s)
    (hψa : ψ a = 0) (hψb : ψ b = 0)
    (cw : Continuous w) (hw0 : ∀ s, 0 ≤ w s) (hwd : ∀ s ∈ Ioo a b \ E, HasDerivAt w (wd s) s)
    (mwd : Measurable wd) (hCw : ∀ s, |wd s| ≤ Cw)
    (cF : Continuous F) (cFd : Continuous Fd) (hFd : ∀ s, HasDerivAt F (Fd s) s) (hFa : F a = 0) (hFb : F b = 0)
    (ckc : Continuous kc) (hkc0 : ∀ s, 0 ≤ kc s) (mkb : Measurable kb) (hK : ∀ s, |kb s| ≤ K) (hkb0 : ∀ s, 0 ≤ kb s)
    (hA : ∀ s ∈ Ioo a b, |ψd s * w s + ψ s * wd s - F s| ≤ √(ψ s) * (kc s * kb s))
    (hz2c : ContinuousOn z2 (Icc a b)) (hz3c : ContinuousOn z3 (Icc a b)) (hz4c : ContinuousOn z4 (Icc a b))
    (hz2d : ∀ s ∈ Ioo a b, HasDerivAt z2 (z3 s) s) (hz3d : ∀ s ∈ Ioo a b, HasDerivAt z3 (z4 s) s) :
    (∫ s in a..b, ψ s * w s * (|z2 s| * z3 s ^ 2))
      ≤ 1 / 2 * √(∫ s in a..b, ψ s * z2 s ^ 4)
          * (√(∫ s in a..b, (kc s * kb s) ^ 2 * z3 s ^ 2) + √(∫ s in a..b, ψ s * w s ^ 2 * z4 s ^ 2))
        + 1 / 6 * ∫ s in a..b, |Fd s| * |z2 s| ^ 3 := by
  have cma : Continuous fun x : ℝ => x * |x| := continuous_id.mul continuous_abs
  have cz2a : ContinuousOn (fun s => z2 s * |z2 s|) (Icc a b) := cma.comp_continuousOn hz2c
  set X : ℝ → ℝ := fun s => z2 s * |z2 s| * z3 s with hXdef
  have cX : ContinuousOn X (Icc a b) := cz2a.mul hz3c
  -- integrability
  have iAX : IntervalIntegrable (fun s => (ψd s * w s + ψ s * wd s - F s) * X s) volume a b := by
    have i1 : IntervalIntegrable (fun s => (ψd s * w s - F s) * X s) volume a b :=
      ((((cψd.mul cw).sub cF).continuousOn).mul cX).intervalIntegrable_of_Icc hab
    have i2 : IntervalIntegrable (fun s => wd s * (ψ s * X s)) volume a b :=
      PW1.ii_sm hab (cψ.continuousOn.mul cX) mwd hCw
    exact (i1.add i2).congr fun s _ => by ring
  have cB : ContinuousOn (fun s => ψ s * w s * (2 * (|z2 s| * z3 s ^ 2)) + ψ s * w s * (z2 s * |z2 s| * z4 s))
      (Icc a b) := by
    have := hz2c.abs; fun_prop
  have iFX : IntervalIntegrable (fun s => F s * X s) volume a b := (cF.continuousOn.mul cX).intervalIntegrable_of_Icc hab
  -- first FTC (off `E`)
  have hD1 : ∀ s ∈ Ioo a b \ E, HasDerivAt (fun s => ψ s * w s * X s)
      ((ψd s * w s + ψ s * wd s - F s) * X s + F s * X s
        + (ψ s * w s * (2 * (|z2 s| * z3 s ^ 2)) + ψ s * w s * (z2 s * |z2 s| * z4 s))) s := by
    intro s hs
    have h1 := ((hψd s).mul (hwd s hs))
    have h2 := ((hasDerivAt_mul_abs (z2 s)).comp s (hz2d s hs.1)).mul (hz3d s hs.1)
    have := h1.mul h2
    refine this.congr_deriv ?_
    simp only [Pi.mul_apply, Function.comp_apply, hXdef]; ring
  have iD1 : IntervalIntegrable (fun s => (ψd s * w s + ψ s * wd s - F s) * X s + F s * X s
        + (ψ s * w s * (2 * (|z2 s| * z3 s ^ 2)) + ψ s * w s * (z2 s * |z2 s| * z4 s))) volume a b :=
    (iAX.add iFX).add (cB.intervalIntegrable_of_Icc hab)
  have FTC1 := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le _ _ hab hE
    ((cψ.continuousOn.mul cw.continuousOn).mul cX) hD1 iD1
  have e0 : (ψ * w * X) b - (ψ * w * X) a = 0 := by simp only [Pi.mul_apply, hψa, hψb]; ring
  rw [e0] at FTC1
  -- second FTC (the cutoff part)
  have cC3 : Continuous fun x : ℝ => |x| ^ 3 := continuous_abs.pow 3
  have cD2 : ContinuousOn (fun s => Fd s * |z2 s| ^ 3 + 3 * (F s * X s)) (Icc a b) := by
    have : ContinuousOn (fun s => |z2 s| ^ 3) (Icc a b) := cC3.comp_continuousOn hz2c
    exact (cFd.continuousOn.mul this).add (continuousOn_const.mul (cF.continuousOn.mul cX))
  have FTC2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (f := fun s => F s * |z2 s| ^ 3) (cF.continuousOn.mul (cC3.comp_continuousOn hz2c)) (fun s hs => by
      have := (hFd s).mul ((hasDerivAt_abs_cube (z2 s)).comp s (hz2d s hs))
      refine this.congr_deriv ?_
      simp only [Pi.mul_apply, Function.comp_apply, hXdef]; ring) (cD2.intervalIntegrable_of_Icc hab)
  simp only [hFa, hFb, zero_mul, sub_zero] at FTC2
  have iC3 : IntervalIntegrable (fun s => Fd s * |z2 s| ^ 3) volume a b :=
    (cFd.continuousOn.mul (cC3.comp_continuousOn hz2c)).intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_add iC3 (iFX.const_mul 3), intervalIntegral.integral_const_mul] at FTC2
  -- the pieces of the first identity
  have iI : IntervalIntegrable (fun s => ψ s * w s * (|z2 s| * z3 s ^ 2)) volume a b := by
    have := hz2c.abs; exact (by fun_prop : ContinuousOn (fun s => ψ s * w s * (|z2 s| * z3 s ^ 2)) (Icc a b)).intervalIntegrable_of_Icc hab
  have iT4 : IntervalIntegrable (fun s => ψ s * w s * (z2 s * |z2 s| * z4 s)) volume a b :=
    (by fun_prop : ContinuousOn (fun s => ψ s * w s * (z2 s * |z2 s| * z4 s)) (Icc a b)).intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_add (iAX.add iFX) (cB.intervalIntegrable_of_Icc hab),
    intervalIntegral.integral_add iAX iFX,
    intervalIntegral.integral_add ((iI.const_mul 2).congr fun s _ => by ring) iT4] at FTC1
  have e2 : (∫ s in a..b, ψ s * w s * (2 * (|z2 s| * z3 s ^ 2))) = 2 * ∫ s in a..b, ψ s * w s * (|z2 s| * z3 s ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext s; ring
  rw [e2] at FTC1
  -- bounds
  set T1 := ∫ s in a..b, (ψd s * w s + ψ s * wd s - F s) * X s
  set T4 := ∫ s in a..b, ψ s * w s * (z2 s * |z2 s| * z4 s)
  set I := ∫ s in a..b, ψ s * w s * (|z2 s| * z3 s ^ 2)
  set P := ∫ s in a..b, Fd s * |z2 s| ^ 3
  have hX4 : IntervalIntegrable (fun s => ψ s * z2 s ^ 4) volume a b :=
    (by fun_prop : ContinuousOn (fun s => ψ s * z2 s ^ 4) (Icc a b)).intervalIntegrable_of_Icc hab
  -- T1
  set k : ℝ → ℝ := fun s => kc s * kb s with hkdef
  have hk0 : ∀ s, 0 ≤ k s := fun s => mul_nonneg (hkc0 s) (hkb0 s)
  have iK : IntervalIntegrable (fun s => k s * (√(ψ s) * z2 s ^ 2 * |z3 s|)) volume a b := by
    have := PW1.ii_sm (F := fun s => kc s * (√(ψ s) * z2 s ^ 2 * |z3 s|)) hab
      (by have := hz3c.abs; have := Real.continuous_sqrt.comp cψ; fun_prop) mkb hK
    exact this.congr fun s _ => by simp only [hkdef]; ring
  have iG : IntervalIntegrable (fun s => k s ^ 2 * z3 s ^ 2) volume a b := by
    have := PW1.ii_sm (F := fun s => kc s ^ 2 * z3 s ^ 2) hab (by fun_prop) (mkb.pow_const 2) (fun s => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hK s) 2)
    exact this.congr fun s _ => by simp only [hkdef]; ring
  have hT1a : -T1 ≤ ∫ s in a..b, |(ψd s * w s + ψ s * wd s - F s) * X s| :=
    (neg_le_abs T1).trans (intervalIntegral.abs_integral_le_integral_abs hab)
  have hT1b : (∫ s in a..b, |(ψd s * w s + ψ s * wd s - F s) * X s|)
      ≤ ∫ s in a..b, k s * (√(ψ s) * z2 s ^ 2 * |z3 s|) :=
    intervalIntegral.integral_mono_on_of_le_Ioo hab iAX.abs iK fun s hs => by
      have hAs : |ψd s * w s + ψ s * wd s - F s| ≤ √(ψ s) * k s := hA s hs
      rw [abs_mul]
      have hXs : |X s| = z2 s ^ 2 * |z3 s| := by
        simp only [hXdef]; rw [abs_mul, abs_mul, abs_abs, ← sq, sq_abs]
      rw [hXs]
      have := mul_le_mul_of_nonneg_right hAs (by positivity : (0 : ℝ) ≤ z2 s ^ 2 * |z3 s|)
      linarith
  have hT1c : (∫ s in a..b, k s * (√(ψ s) * z2 s ^ 2 * |z3 s|))
      ≤ √(∫ s in a..b, ψ s * z2 s ^ 4) * √(∫ s in a..b, k s ^ 2 * z3 s ^ 2) := by
    have e1 : (fun s => |(√(ψ s) * z2 s ^ 2) * (k s * z3 s)|) = fun s => k s * (√(ψ s) * z2 s ^ 2 * |z3 s|) := by
      funext s; rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (hk0 s)]; ring
    have e2 : (fun s => (√(ψ s) * z2 s ^ 2) ^ 2) = fun s => ψ s * z2 s ^ 4 := by
      funext s; rw [mul_pow, Real.sq_sqrt (hψ0 s)]; ring
    have e3 : (fun s => (k s * z3 s) ^ 2) = fun s => k s ^ 2 * z3 s ^ 2 := by funext s; ring
    have := PW1.cs_ii (f := fun s => √(ψ s) * z2 s ^ 2) (g := fun s => k s * z3 s) hab
      (by rw [e2]; exact hX4) (by rw [e3]; exact iG) (by rw [e1]; exact iK)
    rw [e1, e2, e3] at this; exact this
  -- T4
  have iT4a : IntervalIntegrable (fun s => ψ s * w s * (z2 s ^ 2 * |z4 s|)) volume a b :=
    (by have := hz4c.abs; fun_prop : ContinuousOn (fun s => ψ s * w s * (z2 s ^ 2 * |z4 s|)) (Icc a b)).intervalIntegrable_of_Icc hab
  have hT4a : -T4 ≤ ∫ s in a..b, ψ s * w s * (z2 s ^ 2 * |z4 s|) := by
    refine (neg_le_abs T4).trans ((intervalIntegral.abs_integral_le_integral_abs hab).trans ?_)
    refine intervalIntegral.integral_mono_on hab iT4.abs iT4a fun s _ => le_of_eq ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hψ0 s), abs_of_nonneg (hw0 s), abs_abs, ← sq_abs (z2 s)]
    ring
  have hT4b := C1.l4_cls (φ := ψ) (z2 := z2) (y := z4) (W := w) hab hψ0 hw0 hX4
    ((by fun_prop : ContinuousOn (fun s => ψ s * w s ^ 2 * z4 s ^ 2) (Icc a b)).intervalIntegrable_of_Icc hab) iT4a
  -- P
  have hP : P ≤ ∫ s in a..b, |Fd s| * |z2 s| ^ 3 := by
    refine intervalIntegral.integral_mono_on hab iC3 ?_ fun s _ => ?_
    · exact ((cFd.abs.continuousOn).mul (cC3.comp_continuousOn hz2c)).intervalIntegrable_of_Icc hab
    · exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have h2I : 2 * I = -T1 + P / 3 - T4 := by linarith
  have := hT1a.trans (hT1b.trans hT1c)
  nlinarith [Real.sqrt_nonneg (∫ s in a..b, ψ s * z2 s ^ 4)]

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.C2.s33_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms s33_gen
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.C2.hasDerivAt_abs_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasDerivAt_abs_cube

end CWFlow.Hairclip.Step3.SA.D1.PW2.C2
