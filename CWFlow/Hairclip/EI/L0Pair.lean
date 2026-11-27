import CWFlow.Hairclip.Toolkit.WL2

/-!
# WP-21a: pairing bounds with pointwise majorants (level 0 of `T₄`, `T₅`, `T₆`)

`ei_lemma_v4c_v44.tex:133–135` (`ei`): every level-0 bound of `T₄`, `T₅`, `T₆` is "Cauchy–Schwarz, then the norm of a
pointwise majorant". On IR the majorant is measured in `ρ` with `(W/ρ)^{1/2}` inside the coefficient sups (`k₄ⱼ`,
`k₃ⱼ`, `r_{Wρ}`; `ei:77, 133`), so the general form is: if `√W |F| ≤ √ρ G` pointwise on `[a, b]` then
`∫_a^b W h F ≤ ‖h‖_W ‖G‖_ρ`. No integrability of `F` is assumed: if `W h F` is not interval integrable its integral is
`0` and the bound is trivial (the right side is `≥ 0`). This is used for `F = N_low`, `F = cK₄ + c′K₃`, whose
regularity (the graph operator `F` and `ζ⁗`) is not needed for the bound.

Also: Minkowski for continuous functions, and the Hardy variant on `Z₁` where one majorant is a certified step
function `A` known only through `∫ W A² < ∞` (`hd_A0` of `NumEIT`).
-/

open Set MeasureTheory intervalIntegral
open scoped Interval

noncomputable section

namespace CWFlow.Hairclip.EI

open CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit

/-- `‖√W f‖_{L²} = ‖f‖_W`. -/
theorem wl2_one_sqrt_mul {W f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hW : ∀ x ∈ Icc a b, 0 ≤ W x) :
    wl2 (fun _ => 1) a b (fun x => √(W x) * f x) = wl2 W a b f := by
  unfold wl2
  congr 1
  refine integral_congr fun x hx => ?_
  rw [uIcc_of_le hab] at hx
  simp only
  rw [mul_pow, Real.sq_sqrt (hW x hx), one_mul]

/-- **Pairing with a pointwise majorant, mixed weights**: `√W|F| ≤ √ρ G` on `[a, b]` gives
`∫_a^b W h F ≤ ‖h‖_W ‖G‖_ρ` (`W, ρ ≥ 0` continuous, `h, G` continuous; no hypothesis on `F`). -/
theorem pair_le_mixed {a b : ℝ} (hab : a ≤ b) {W ρ h F G : ℝ → ℝ} (hWc : ContinuousOn W (Icc a b))
    (hW : ∀ x ∈ Icc a b, 0 ≤ W x) (hρc : ContinuousOn ρ (Icc a b)) (hρ : ∀ x ∈ Icc a b, 0 ≤ ρ x)
    (hh : ContinuousOn h (Icc a b)) (hG : ContinuousOn G (Icc a b))
    (hpt : ∀ x ∈ Icc a b, √(W x) * |F x| ≤ √(ρ x) * G x) :
    ∫ x in a..b, W x * h x * F x ≤ wl2 W a b h * wl2 ρ a b G := by
  by_cases hi : IntervalIntegrable (fun x => W x * h x * F x) volume a b
  · have c1 : ContinuousOn (fun x => √(W x) * h x) (Icc a b) := hWc.sqrt.mul hh
    have c2 : ContinuousOn (fun x => √(ρ x) * G x) (Icc a b) := hρc.sqrt.mul hG
    have cs := integral_W_abs_mul_le hab (W := fun _ => 1) (fun _ _ => zero_le_one) continuousOn_const c1 c2
    rw [wl2_one_sqrt_mul hab hW, wl2_one_sqrt_mul hab hρ] at cs
    have hr : IntervalIntegrable (fun x => (1 : ℝ) * |(√(W x) * h x) * (√(ρ x) * G x)|) volume a b :=
      (continuousOn_const.mul (c1.mul c2).abs).intervalIntegrable_of_Icc hab
    calc ∫ x in a..b, W x * h x * F x ≤ |∫ x in a..b, W x * h x * F x| := le_abs_self _
      _ ≤ ∫ x in a..b, |W x * h x * F x| := abs_integral_le_integral_abs hab
      _ ≤ ∫ x in a..b, (1 : ℝ) * |(√(W x) * h x) * (√(ρ x) * G x)| := by
          refine integral_mono_on hab hi.abs hr fun x hx => ?_
          have hWx := hW x hx
          have e : |W x * h x * F x| = |h x| * (√(W x) * (√(W x) * |F x|)) := by
            have hs := Real.mul_self_sqrt hWx
            rw [abs_mul, abs_mul, abs_of_nonneg hWx]
            linear_combination (-(|h x| * |F x|)) * hs
          rw [e, one_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          have h1 : √(W x) * |F x| ≤ √(ρ x) * |G x| :=
            (hpt x hx).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.sqrt_nonneg _))
          have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (W x))
          have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (h x))
          calc |h x| * (√(W x) * (√(W x) * |F x|)) ≤ |h x| * (√(W x) * (√(ρ x) * |G x|)) := h3
            _ = √(W x) * |h x| * |√(ρ x) * G x| := by
                rw [abs_mul (√(ρ x)), abs_of_nonneg (Real.sqrt_nonneg (ρ x))]; ring
      _ ≤ wl2 W a b h * wl2 ρ a b G := cs
  · rw [intervalIntegral.integral_undef hi]
    exact mul_nonneg (wl2_nonneg _ _ _ _) (wl2_nonneg _ _ _ _)

/-- `|f|` is a.e.-strongly measurable on `Ι a b` when `W f²` is interval integrable and `W > 0` is continuous on
`[a, b]` (the certified step functions of the Hardy fields). -/
theorem aesm_abs_of_ii {a b : ℝ} (hab : a ≤ b) {W A : ℝ → ℝ} (hWc : ContinuousOn W (Icc a b))
    (hW : ∀ x ∈ Icc a b, 0 < W x) (hA : IntervalIntegrable (fun x => W x * A x ^ 2) volume a b) :
    AEStronglyMeasurable (fun x => |A x|) (volume.restrict (Ι a b)) := by
  have h1 : AEStronglyMeasurable (fun x => W x * A x ^ 2) (volume.restrict (Ι a b)) := hA.def'.aestronglyMeasurable
  have hWi : ContinuousOn (fun x => (W x)⁻¹) (Icc a b) := hWc.inv₀ fun x hx => (hW x hx).ne'
  have hs : Ι a b ⊆ Icc a b := by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self
  have h2 : AEStronglyMeasurable (fun x => (W x)⁻¹) (volume.restrict (Ι a b)) :=
    (hWi.mono hs).aestronglyMeasurable measurableSet_uIoc
  have h3 : AEStronglyMeasurable (fun x => √((W x * A x ^ 2) * (W x)⁻¹)) (volume.restrict (Ι a b)) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable (h1.mul h2)
  refine h3.congr ?_
  refine (ae_restrict_mem measurableSet_uIoc).mono fun x hx => ?_
  have hWx := (hW x (hs hx)).ne'
  simp only
  rw [show W x * A x ^ 2 * (W x)⁻¹ = A x ^ 2 by field_simp, Real.sqrt_sq_eq_abs]

/-- **Pairing with a continuous majorant plus a Hardy part** (`ei:133`, `T₅` on `Z₁`): if `|F| ≤ P + A|u|` on
`[a, b]` with `P`, `u` continuous, `A ≥ 0` and `W A²` interval integrable, then
`∫_a^b W h F ≤ ‖h‖_W (‖P‖_W + ‖A u‖_W)`. -/
theorem pair_le_hardy {a b : ℝ} (hab : a ≤ b) {W h F P A u : ℝ → ℝ} (hWc : ContinuousOn W (Icc a b))
    (hW : ∀ x ∈ Icc a b, 0 < W x) (hh : ContinuousOn h (Icc a b)) (hP : ContinuousOn P (Icc a b))
    (hu : ContinuousOn u (Icc a b)) (hA0 : ∀ x ∈ Icc a b, 0 ≤ A x)
    (hA : IntervalIntegrable (fun x => W x * A x ^ 2) volume a b)
    (hpt : ∀ x ∈ Icc a b, |F x| ≤ P x + A x * |u x|) :
    ∫ x in a..b, W x * h x * F x ≤ wl2 W a b h * (wl2 W a b P + wl2 W a b (fun x => A x * u x)) := by
  have hW0 : ∀ x ∈ Icc a b, 0 ≤ W x := fun x hx => (hW x hx).le
  have hs : Ι a b ⊆ Icc a b := by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self
  have uI : uIcc a b = Icc a b := uIcc_of_le hab
  by_cases hi : IntervalIntegrable (fun x => W x * h x * F x) volume a b
  · -- integrability of the Hardy pairing `W |h (A u)|`
    have mA := aesm_abs_of_ii hab hWc hW hA
    have iAu : IntervalIntegrable (fun x => W x * (A x * u x) ^ 2) volume a b := by
      have := hA.mul_continuousOn (g := fun x => u x ^ 2) (by rw [uI]; fun_prop)
      convert this using 1; funext x; ring
    have ih2 : IntervalIntegrable (fun x => W x * h x ^ 2) volume a b := ii_W_sq_of_continuousOn hab hWc hh
    have ihu : IntervalIntegrable (fun x => W x * (h x * u x) ^ 2) volume a b :=
      ii_W_sq_of_continuousOn hab hWc (hh.mul hu)
    have iH : IntervalIntegrable (fun x => W x * |h x * (A x * u x)|) volume a b := by
      have hdom : IntervalIntegrable (fun x => (W x * (h x * u x) ^ 2 + W x * A x ^ 2) / 2) volume a b :=
        (ihu.add hA).div_const 2
      refine (intervalIntegrable_iff.2 ?_)
      refine Integrable.mono' (intervalIntegrable_iff.1 hdom) ?_ ?_
      · have m1 : AEStronglyMeasurable (fun x => W x * |h x * u x|) (volume.restrict (Ι a b)) :=
          ((hWc.mul (hh.mul hu).abs).mono hs).aestronglyMeasurable measurableSet_uIoc
        refine (m1.mul mA).congr ((ae_restrict_mem measurableSet_uIoc).mono fun x _ => ?_)
        simp only [Pi.mul_apply, abs_mul]; ring
      · refine (ae_restrict_mem measurableSet_uIoc).mono fun x hx => ?_
        have hWx := hW0 x (hs hx)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hWx (abs_nonneg _))]
        have key : |h x * (A x * u x)| ≤ ((h x * u x) ^ 2 + A x ^ 2) / 2 := by
          rw [show h x * (A x * u x) = (h x * u x) * A x by ring, abs_mul]
          nlinarith [sq_nonneg (|h x * u x| - |A x|), sq_abs (h x * u x), sq_abs (A x)]
        calc W x * |h x * (A x * u x)| ≤ W x * (((h x * u x) ^ 2 + A x ^ 2) / 2) :=
              mul_le_mul_of_nonneg_left key hWx
          _ = (W x * (h x * u x) ^ 2 + W x * A x ^ 2) / 2 := by ring
    have cs2 := integral_W_abs_mul_le_of_ii hab hW0 ih2 iAu iH
    have cs1 := integral_W_abs_mul_le hab hW0 hWc hh hP
    have iP : IntervalIntegrable (fun x => W x * |h x * P x|) volume a b :=
      (hWc.mul (hh.mul hP).abs).intervalIntegrable_of_Icc hab
    calc ∫ x in a..b, W x * h x * F x ≤ |∫ x in a..b, W x * h x * F x| := le_abs_self _
      _ ≤ ∫ x in a..b, |W x * h x * F x| := abs_integral_le_integral_abs hab
      _ ≤ ∫ x in a..b, (W x * |h x * P x| + W x * |h x * (A x * u x)|) := by
          refine integral_mono_on hab hi.abs (iP.add iH) fun x hx => ?_
          have hWx := hW0 x hx
          have h1 := mul_le_mul_of_nonneg_left (hpt x hx) (mul_nonneg hWx (abs_nonneg (h x)))
          have h2 : |h x| * P x ≤ |h x * P x| := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)
          have h3 : |h x| * (A x * |u x|) = |h x * (A x * u x)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (hA0 x hx)]
          have e : |W x * h x * F x| = W x * |h x| * |F x| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hWx]
          rw [e]
          calc W x * |h x| * |F x| ≤ W x * |h x| * (P x + A x * |u x|) := h1
            _ = W x * (|h x| * P x) + W x * (|h x| * (A x * |u x|)) := by ring
            _ ≤ W x * |h x * P x| + W x * |h x * (A x * u x)| := by
                rw [h3]; exact add_le_add_left (mul_le_mul_of_nonneg_left h2 hWx) _
      _ = (∫ x in a..b, W x * |h x * P x|) + ∫ x in a..b, W x * |h x * (A x * u x)| :=
          integral_add iP iH
      _ ≤ wl2 W a b h * wl2 W a b P + wl2 W a b h * wl2 W a b (fun x => A x * u x) := add_le_add cs1 cs2
      _ = wl2 W a b h * (wl2 W a b P + wl2 W a b (fun x => A x * u x)) := by ring
  · rw [intervalIntegral.integral_undef hi]
    exact mul_nonneg (wl2_nonneg _ _ _ _) (add_nonneg (wl2_nonneg _ _ _ _) (wl2_nonneg _ _ _ _))

end CWFlow.Hairclip.EI
