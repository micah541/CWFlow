import CWFlow.Hairclip.Prelude

/-!
# WP-23a: Lemma A:lem:L (ii), interpolation with a `C^{1,1}` majorant, proved in generic form

Text `lemmaU/bulk/fix27_texts_v44/lemmaS_A_v44.tex:165–171` (Lemma A:lem:L (ii) and its proof "two integrations by
parts with the `C^{1,1}` weight `ΞỸ` (no point term), then pointwise Young").

For `Ξ ≥ 0`, `Ỹ ≥ 0`, `c = B_c a > 0`, `z₀′ = z₁`, `z₁′ = z₂`, and `ΞỸ`, `(ΞỸ)′` vanishing at both ends:
`∫ ΞỸ z₁² ≤ c ∫ Ξ z₂² + ∫ (ΞỸ²/(4c) + Ỹ|Ξ″|/2 + |Ỹ′||Ξ′| + Ξ|Ỹ″|/2) z₀²`,
which is the text's `∫Ξ[Ỹ²/(4B_c a) + (Ỹ/2)|Ξ″|/Ξ + |Ỹ′||Ξ′|/Ξ + |Ỹ″|/2] z_j²` multiplied out (no division by `Ξ`,
so `Ξ` may vanish). Proof: the flux `R = ΞỸ z₀z₁ − ½(ΞỸ)′z₀²` has `R′ = ΞỸz₁² + ΞỸz₀z₂ − ½(ΞỸ)″z₀²` and
`R(a) = R(b) = 0`; then Young and `|(ΞỸ)″| ≤ Ỹ|Ξ″| + 2|Ξ′||Ỹ′| + Ξ|Ỹ″|`. The boundary hypotheses hold in (A) because
`Θ = εωη_A²` and `Θ′` vanish at `y = 14, 700` (`η_A`, `η_A′` vanish there).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA

/-- **Lemma A:lem:L (ii)** (multiplied-out form; module doc). -/
theorem lemmaL_interp {Ξ Ξ1 Ξ2 Y Y1 Y2 z0 z1 z2 : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hc : 0 < c)
    (cΞ : ContinuousOn Ξ (Icc a b)) (cΞ1 : ContinuousOn Ξ1 (Icc a b)) (cΞ2 : ContinuousOn Ξ2 (Icc a b))
    (cY : ContinuousOn Y (Icc a b)) (cY1 : ContinuousOn Y1 (Icc a b)) (cY2 : ContinuousOn Y2 (Icc a b))
    (cz0 : ContinuousOn z0 (Icc a b)) (cz1 : ContinuousOn z1 (Icc a b)) (cz2 : ContinuousOn z2 (Icc a b))
    (dΞ : ∀ x ∈ Ioo a b, HasDerivAt Ξ (Ξ1 x) x) (dΞ1 : ∀ x ∈ Ioo a b, HasDerivAt Ξ1 (Ξ2 x) x)
    (dY : ∀ x ∈ Ioo a b, HasDerivAt Y (Y1 x) x) (dY1 : ∀ x ∈ Ioo a b, HasDerivAt Y1 (Y2 x) x)
    (dz0 : ∀ x ∈ Ioo a b, HasDerivAt z0 (z1 x) x) (dz1 : ∀ x ∈ Ioo a b, HasDerivAt z1 (z2 x) x)
    (hΞ0 : ∀ x ∈ Icc a b, 0 ≤ Ξ x) (hY0 : ∀ x ∈ Icc a b, 0 ≤ Y x)
    (hPa : Ξ a * Y a = 0) (hPb : Ξ b * Y b = 0)
    (hQa : Ξ1 a * Y a + Ξ a * Y1 a = 0) (hQb : Ξ1 b * Y b + Ξ b * Y1 b = 0) :
    (∫ x in a..b, Ξ x * Y x * z1 x ^ 2)
      ≤ c * (∫ x in a..b, Ξ x * z2 x ^ 2)
        + ∫ x in a..b, (Ξ x * Y x ^ 2 / (4 * c) + Y x * |Ξ2 x| / 2 + |Y1 x| * |Ξ1 x| + Ξ x * |Y2 x| / 2)
            * z0 x ^ 2 := by
  set R : ℝ → ℝ := fun x => Ξ x * Y x * z0 x * z1 x - 1 / 2 * (Ξ1 x * Y x + Ξ x * Y1 x) * z0 x ^ 2
  set R' : ℝ → ℝ := fun x => Ξ x * Y x * z1 x ^ 2 + Ξ x * Y x * z0 x * z2 x
    - 1 / 2 * (Ξ2 x * Y x + 2 * (Ξ1 x * Y1 x) + Ξ x * Y2 x) * z0 x ^ 2
  have hRd : ∀ x ∈ Ioo a b, HasDerivAt R (R' x) x := by
    intro x hx
    have h := ((((dΞ x hx).mul (dY x hx)).mul (dz0 x hx)).mul (dz1 x hx)).sub
      ((((dΞ1 x hx).mul (dY x hx)).add ((dΞ x hx).mul (dY1 x hx))).const_mul (1 / 2) |>.mul ((dz0 x hx).pow 2))
    refine h.congr_deriv ?_
    simp only [R', Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hRc : ContinuousOn R (Icc a b) := by
    simp only [R]; exact (((cΞ.mul cY).mul cz0).mul cz1).sub
      ((continuousOn_const.mul ((cΞ1.mul cY).add (cΞ.mul cY1))).mul (cz0.pow 2))
  have hR'c : ContinuousOn R' (Icc a b) := by
    simp only [R']
    exact (((cΞ.mul cY).mul (cz1.pow 2)).add (((cΞ.mul cY).mul cz0).mul cz2)).sub
      ((continuousOn_const.mul (((cΞ2.mul cY).add (continuousOn_const.mul (cΞ1.mul cY1))).add (cΞ.mul cY2))).mul
        (cz0.pow 2))
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le hab hRc hRd (hR'c.intervalIntegrable_of_Icc hab)
  have hR0 : R b - R a = 0 := by
    simp only [R]
    rw [hPa, hPb, hQa, hQb]; ring
  rw [hR0] at hFTC
  set K : ℝ → ℝ := fun x => Ξ x * Y x ^ 2 / (4 * c) + Y x * |Ξ2 x| / 2 + |Y1 x| * |Ξ1 x| + Ξ x * |Y2 x| / 2
  have hKc : ContinuousOn K (Icc a b) := by
    simp only [K]
    exact (((((cΞ.mul (cY.pow 2)).div_const _)).add ((cY.mul cΞ2.abs).div_const _)).add
      (cY1.abs.mul cΞ1.abs)).add ((cΞ.mul cY2.abs).div_const _)
  have hpt : ∀ x ∈ Icc a b, Ξ x * Y x * z1 x ^ 2 ≤ R' x + (c * (Ξ x * z2 x ^ 2) + K x * z0 x ^ 2) := by
    intro x hx
    have hΞ := hΞ0 x hx; have hY := hY0 x hx
    -- Young: `−ΞY z₀z₂ ≤ cΞz₂² + ΞY²z₀²/(4c)`
    have hy : -(Ξ x * Y x * z0 x * z2 x) ≤ c * (Ξ x * z2 x ^ 2) + Ξ x * Y x ^ 2 / (4 * c) * z0 x ^ 2 := by
      have h1 : 0 ≤ Ξ x * (2 * c * z2 x + Y x * z0 x) ^ 2 / (4 * c) := by positivity
      have e : c * (Ξ x * z2 x ^ 2) + Ξ x * Y x ^ 2 / (4 * c) * z0 x ^ 2 + Ξ x * Y x * z0 x * z2 x
          = Ξ x * (2 * c * z2 x + Y x * z0 x) ^ 2 / (4 * c) := by field_simp; ring
      linarith
    -- `½(ΞY)″ ≤ Y|Ξ″|/2 + |Y′||Ξ′| + Ξ|Y″|/2`
    have hp : 1 / 2 * (Ξ2 x * Y x + 2 * (Ξ1 x * Y1 x) + Ξ x * Y2 x)
        ≤ Y x * |Ξ2 x| / 2 + |Y1 x| * |Ξ1 x| + Ξ x * |Y2 x| / 2 := by
      have k1 : Ξ2 x * Y x ≤ Y x * |Ξ2 x| := by nlinarith [le_abs_self (Ξ2 x)]
      have k2 : Ξ1 x * Y1 x ≤ |Y1 x| * |Ξ1 x| := by
        rw [← abs_mul, mul_comm]; exact le_abs_self _
      have k3 : Ξ x * Y2 x ≤ Ξ x * |Y2 x| := mul_le_mul_of_nonneg_left (le_abs_self _) hΞ
      linarith
    have hp2 := mul_le_mul_of_nonneg_right hp (sq_nonneg (z0 x))
    simp only [R', K]
    nlinarith
  have i1 : IntervalIntegrable (fun x => Ξ x * Y x * z1 x ^ 2) volume a b :=
    ((cΞ.mul cY).mul (cz1.pow 2)).intervalIntegrable_of_Icc hab
  have iA : IntervalIntegrable (fun x => c * (Ξ x * z2 x ^ 2)) volume a b :=
    ((continuousOn_const.mul (cΞ.mul (cz2.pow 2)))).intervalIntegrable_of_Icc hab
  have iB : IntervalIntegrable (fun x => K x * z0 x ^ 2) volume a b :=
    (hKc.mul (cz0.pow 2)).intervalIntegrable_of_Icc hab
  have iR : IntervalIntegrable R' volume a b := hR'c.intervalIntegrable_of_Icc hab
  have h := intervalIntegral.integral_mono_on hab i1 (iR.add (iA.add iB)) hpt
  rw [intervalIntegral.integral_add iR (iA.add iB), intervalIntegral.integral_add iA iB, hFTC,
    intervalIntegral.integral_const_mul] at h
  simpa [K] using h

/-- info: 'CWFlow.Hairclip.Step3.SA.lemmaL_interp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lemmaL_interp

end CWFlow.Hairclip.Step3.SA
