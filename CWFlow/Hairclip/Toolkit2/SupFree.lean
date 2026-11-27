import CWFlow.Hairclip.Toolkit2.WindowSobolev

/-!
# Toolkit II (WP-18b), part 4: sup-free cubic and quartic bounds

`writeup/lean_plan/PLAN_CORE_v2.md`, WP-18b; Lemma "sup-free cubic and quartic bounds on an interval"
(`lemmaU/bulk/fix27_texts_v44/lemmaU_v44.tex:239–245`, `lem:S`), used by Lemma A:lem:Phi (`lemmaS_A_v44.tex:189–197`).

With `G = Ξ^{1/2}u` on `I = [a, b]`, `ℓ = b − a`, `0 < m ≤ Ξ` on `I`, and energy bounds `∫_I G² ≤ B₀`,
`∫_I G′² ≤ B₁`, `S := (B₀/ℓ + 2√(B₀B₁))^{1/2}` (so `sup|G| ≤ S`, `WindowSobolev.abs_le_of_energy`):

* `cubic_le`: `∫_I Ξ|u|³ ≤ B₀ S/√m`;
* `quartic_le`: `∫_I Ξu⁴ ≤ B₀ S²/m = B₀(B₀/ℓ + 2√(B₀B₁))/m`.

The text states the right-hand sides as `(inf Ξ)^{−1/2}(‖G‖³/√ℓ + √2‖G‖^{5/2}‖G′‖^{1/2})` and
`(inf Ξ)^{−1}‖G‖²(‖G‖²/ℓ + 2‖G‖‖G′‖)`. At `B₀ = ‖G‖²`, `B₁ = ‖G′‖²` the quartic forms are equal, and the cubic
form here is at most the text's (`√(p + q) ≤ √p + √q`); `cubic_le_text` gives the text's form. The hypothesis
`sup Ξ ≤ R_Ξ inf Ξ` of the text is not used.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Toolkit2

open CWFlow.Hairclip.Toolkit CWFlow.Hairclip.K6

/-- The pointwise step: `|G| ≤ S`, `m ≤ Ξ` give `|u| ≤ S/√m`. -/
theorem abs_le_div_sqrt {Ξx ux S m : ℝ} (hm : 0 < m) (hΞ : m ≤ Ξx) (hG : |√Ξx * ux| ≤ S) :
    |ux| ≤ S / √m := by
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hm)]
  have h1 : √m ≤ √Ξx := Real.sqrt_le_sqrt hΞ
  calc |ux| * √m ≤ |ux| * √Ξx := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = |√Ξx * ux| := by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
    _ ≤ S := hG

/-- **Sup-free cubic bound** (`LU:243`, first display). -/
theorem cubic_le {Ξ u G1 : ℝ → ℝ} {a b m B0 B1 : ℝ} (hab : a < b) (hm : 0 < m)
    (hΞm : ∀ x ∈ Icc a b, m ≤ Ξ x) (hΞc : ContinuousOn Ξ (Icc a b)) (hu : ContinuousOn u (Icc a b))
    (hG1 : ContinuousOn G1 (Icc a b)) (dG : ∀ z ∈ Ioo a b, HasDerivAt (fun z => √(Ξ z) * u z) (G1 z) z)
    (hB0 : (∫ z in a..b, (√(Ξ z) * u z) ^ 2) ≤ B0) (hB1 : (∫ z in a..b, G1 z ^ 2) ≤ B1) :
    (∫ z in a..b, Ξ z * |u z| ^ 3) ≤ B0 * √(B0 / (b - a) + 2 * √(B0 * B1)) / √m := by
  set S := √(B0 / (b - a) + 2 * √(B0 * B1))
  have hGc : ContinuousOn (fun z => √(Ξ z) * u z) (Icc a b) := hΞc.sqrt.mul hu
  have hS := abs_le_of_energy hab hGc hG1 dG hB0 hB1
  have hpt : ∀ z ∈ Icc a b, Ξ z * |u z| ^ 3 ≤ S / √m * (√(Ξ z) * u z) ^ 2 := by
    intro z hz
    have hΞ0 : 0 ≤ Ξ z := hm.le.trans (hΞm z hz)
    have hu' := abs_le_div_sqrt hm (hΞm z hz) (hS z hz)
    have e : (√(Ξ z) * u z) ^ 2 = Ξ z * u z ^ 2 := by rw [mul_pow, Real.sq_sqrt hΞ0]
    rw [e]
    have e2 : Ξ z * |u z| ^ 3 = |u z| * (Ξ z * u z ^ 2) := by
      rw [show |u z| ^ 3 = |u z| * |u z| ^ 2 by ring, sq_abs]; ring
    rw [e2]
    exact mul_le_mul_of_nonneg_right hu' (mul_nonneg hΞ0 (sq_nonneg _))
  have hSm : 0 ≤ S / √m := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc (∫ z in a..b, Ξ z * |u z| ^ 3) ≤ ∫ z in a..b, S / √m * (√(Ξ z) * u z) ^ 2 :=
        intervalIntegral.integral_mono_on hab.le
          ((hΞc.mul (hu.abs.pow 3)).intervalIntegrable_of_Icc hab.le)
          (((hGc.pow 2).const_smul (S / √m)).intervalIntegrable_of_Icc hab.le) hpt
    _ = S / √m * ∫ z in a..b, (√(Ξ z) * u z) ^ 2 := intervalIntegral.integral_const_mul _ _
    _ ≤ S / √m * B0 := mul_le_mul_of_nonneg_left hB0 hSm
    _ = B0 * S / √m := by ring

/-- `√(p + 2q) ≤ √p + √2 √q` for `p, q ≥ 0`. -/
theorem sqrt_add_two_mul_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : √(p + 2 * q) ≤ √p + √2 * √q := by
  rw [Real.sqrt_le_left (by positivity)]
  have h1 := Real.sq_sqrt hp; have h2 := Real.sq_sqrt hq; have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h4 : 0 ≤ √p * (√2 * √q) := by positivity
  nlinarith

/-- **Sup-free cubic bound, the text's form** (`LU:243`): with `N = √B₀ ≥ ‖G‖`, `N′ = √B₁ ≥ ‖G′‖`,
`∫ Ξ|u|³ ≤ m^{−1/2}(N³/√ℓ + √2 N^{5/2}N′^{1/2})`, written `N^{5/2}N′^{1/2} = N²√(N N′)`. -/
theorem cubic_le_text {Ξ u G1 : ℝ → ℝ} {a b m B0 B1 : ℝ} (hab : a < b) (hm : 0 < m)
    (hΞm : ∀ x ∈ Icc a b, m ≤ Ξ x) (hΞc : ContinuousOn Ξ (Icc a b)) (hu : ContinuousOn u (Icc a b))
    (hG1 : ContinuousOn G1 (Icc a b)) (dG : ∀ z ∈ Ioo a b, HasDerivAt (fun z => √(Ξ z) * u z) (G1 z) z)
    (hB0 : (∫ z in a..b, (√(Ξ z) * u z) ^ 2) ≤ B0) (hB1 : (∫ z in a..b, G1 z ^ 2) ≤ B1) :
    (∫ z in a..b, Ξ z * |u z| ^ 3)
      ≤ (√B0 ^ 3 / √(b - a) + √2 * (√B0 ^ 2 * √(√B0 * √B1))) / √m := by
  have h := cubic_le hab hm hΞm hΞc hu hG1 dG hB0 hB1
  have hB00 : 0 ≤ B0 := (intervalIntegral.integral_nonneg hab.le fun _ _ => sq_nonneg _).trans hB0
  have hB10 : 0 ≤ B1 := (intervalIntegral.integral_nonneg hab.le fun _ _ => sq_nonneg _).trans hB1
  have hl : 0 < b - a := sub_pos.mpr hab
  refine h.trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have h1 := sqrt_add_two_mul_le (p := B0 / (b - a)) (q := √(B0 * B1)) (by positivity) (Real.sqrt_nonneg _)
  have h2 : B0 * √(B0 / (b - a) + 2 * √(B0 * B1)) ≤ B0 * (√(B0 / (b - a)) + √2 * √(√(B0 * B1))) :=
    mul_le_mul_of_nonneg_left h1 hB00
  have e0 : B0 = √B0 ^ 2 := (Real.sq_sqrt hB00).symm
  have e1 : √(B0 / (b - a)) = √B0 / √(b - a) := Real.sqrt_div' _ hl.le
  have e2 : √(B0 * B1) = √B0 * √B1 := Real.sqrt_mul hB00 _
  rw [e1, e2] at h2
  calc B0 * √(B0 / (b - a) + 2 * √(B0 * B1)) ≤ B0 * (√B0 / √(b - a) + √2 * √(√B0 * √B1)) := by
        rw [e2]; exact h2
    _ = √B0 ^ 3 / √(b - a) + √2 * (√B0 ^ 2 * √(√B0 * √B1)) := by
        rw [e0, Real.sqrt_sq (Real.sqrt_nonneg _)]; ring

/-- **Sup-free quartic bound** (`LU:243`, second display). -/
theorem quartic_le {Ξ u G1 : ℝ → ℝ} {a b m B0 B1 : ℝ} (hab : a < b) (hm : 0 < m)
    (hΞm : ∀ x ∈ Icc a b, m ≤ Ξ x) (hΞc : ContinuousOn Ξ (Icc a b)) (hu : ContinuousOn u (Icc a b))
    (hG1 : ContinuousOn G1 (Icc a b)) (dG : ∀ z ∈ Ioo a b, HasDerivAt (fun z => √(Ξ z) * u z) (G1 z) z)
    (hB0 : (∫ z in a..b, (√(Ξ z) * u z) ^ 2) ≤ B0) (hB1 : (∫ z in a..b, G1 z ^ 2) ≤ B1) :
    (∫ z in a..b, Ξ z * u z ^ 4) ≤ B0 * (B0 / (b - a) + 2 * √(B0 * B1)) / m := by
  set S := √(B0 / (b - a) + 2 * √(B0 * B1))
  have hB00 : 0 ≤ B0 := (intervalIntegral.integral_nonneg hab.le fun _ _ => sq_nonneg _).trans hB0
  have hSS : S ^ 2 = B0 / (b - a) + 2 * √(B0 * B1) :=
    Real.sq_sqrt (by have := sub_pos.mpr hab; positivity)
  have hGc : ContinuousOn (fun z => √(Ξ z) * u z) (Icc a b) := hΞc.sqrt.mul hu
  have hS := abs_le_of_energy hab hGc hG1 dG hB0 hB1
  have hpt : ∀ z ∈ Icc a b, Ξ z * u z ^ 4 ≤ S ^ 2 / m * (√(Ξ z) * u z) ^ 2 := by
    intro z hz
    have hΞ0 : 0 ≤ Ξ z := hm.le.trans (hΞm z hz)
    have hu' := abs_le_div_sqrt hm (hΞm z hz) (hS z hz)
    have hu2 : u z ^ 2 ≤ S ^ 2 / m := by
      have := pow_le_pow_left₀ (abs_nonneg _) hu' 2
      rwa [sq_abs, div_pow, Real.sq_sqrt hm.le] at this
    have e : (√(Ξ z) * u z) ^ 2 = Ξ z * u z ^ 2 := by rw [mul_pow, Real.sq_sqrt hΞ0]
    rw [e, show Ξ z * u z ^ 4 = u z ^ 2 * (Ξ z * u z ^ 2) by ring]
    exact mul_le_mul_of_nonneg_right hu2 (mul_nonneg hΞ0 (sq_nonneg _))
  have hSm : 0 ≤ S ^ 2 / m := div_nonneg (sq_nonneg _) hm.le
  calc (∫ z in a..b, Ξ z * u z ^ 4) ≤ ∫ z in a..b, S ^ 2 / m * (√(Ξ z) * u z) ^ 2 :=
        intervalIntegral.integral_mono_on hab.le
          ((hΞc.mul (hu.pow 4)).intervalIntegrable_of_Icc hab.le)
          (((hGc.pow 2).const_smul (S ^ 2 / m)).intervalIntegrable_of_Icc hab.le) hpt
    _ = S ^ 2 / m * ∫ z in a..b, (√(Ξ z) * u z) ^ 2 := intervalIntegral.integral_const_mul _ _
    _ ≤ S ^ 2 / m * B0 := mul_le_mul_of_nonneg_left hB0 hSm
    _ = B0 * (B0 / (b - a) + 2 * √(B0 * B1)) / m := by rw [hSS]; ring

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Toolkit2.cubic_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cubic_le
/-- info: 'CWFlow.Hairclip.Toolkit2.cubic_le_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cubic_le_text
/-- info: 'CWFlow.Hairclip.Toolkit2.quartic_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms quartic_le

end CWFlow.Hairclip.Toolkit2
