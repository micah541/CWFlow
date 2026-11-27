import CWFlow.Hairclip.EI.ModBoundsA
import CWFlow.Hairclip.EI.ModShape

/-!
# WP-21b, part 7: level-0 bounds for `T₉` and `T₁₂`

`ei_lemma_v4c_v44.tex:137` (item (ix)) and the zone rule (`ei:77`):

* `T₉ = −ζ′(aQ_u + bC_u)g` vanishes on `Z₁` (`ζ′ = 0`); on IR `⟨v, T₉⟩_{W,IR} ≤ |(a, b)|·T_{C0}·q_u·W₁²`
  (`|aq + b cos θ| ≤ |(a, b)|(q² + 1)^{1/2}`, `(1 − ku)⁻¹ ≤ (1 − kU^{IR})⁻¹ ≤ q_u` (`QUF`), the field `TC0`, and
  `∫_IR ρw′² ≤ W₁²`); the OR part stays (it is a term of `K₀^OR`).
* `T₁₂`: `⟨v, (δQ v)′ + E_Av⟩`-type terms with the zone-table sups `G(DQ1)`, `G(DQ0)`, `G(EA0)` over `[10.25, 60]`;
  `⟨v, ζ(aE_A′ + bE_B′)w⟩` on IR with `E_{A1}^{IR}` and `‖w‖_{W,IR} ≤ r_{Wρ}A`, on `Z₁` with the Hardy pair
  `h_{EA1}, H_{EA1}` (`|w(x)| ≤ |w(16.25)| + Φ(x)^{1/2}V₀`), the OR part stays (term of `K₀^OR`).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EIMod

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS
  CWFlow.Hairclip.Toolkit

/-! ### Zones, boxes -/

theorem xIR0_le_xIR1 : xIR0 ≤ xIR1 := by norm_num [xIR0, xIR1]
theorem xIR1_le_xOR0 : xIR1 ≤ xOR0 := by norm_num [xIR1, xOR0]
theorem xOR0_le_xOR1 : xOR0 ≤ xOR1 := by norm_num [xOR0, xOR1]

/-- The zone sup `G(X) = max(max(X^{ZA}, X^{ZB}), X^{IR})` bounds `X` on `[10.25, 60]`. -/
theorem zoneG {X : ℝ → ℝ} {cIR cA cB : ℝ} (hIR : ∀ x ∈ Icc xIR0 xIR1, X x ≤ cIR)
    (hZA : ∀ x ∈ Icc xIR1 34.25, X x ≤ cA) (hZB : ∀ x ∈ Icc 34.25 xOR1, X x ≤ cB) :
    ∀ x ∈ II, X x ≤ max (max cA cB) cIR := by
  intro x hx
  by_cases h1 : x ≤ xIR1
  · exact (hIR x ⟨hx.1, h1⟩).trans (le_max_right _ _)
  · by_cases h2 : x ≤ 34.25
    · exact (hZA x ⟨(not_le.mp h1).le, h2⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (hZB x ⟨(not_le.mp h2).le, hx.2⟩).trans ((le_max_right _ _).trans (le_max_left _ _))

section boxes

variable {S : Shrinker} {α : ℝ} {w : ℝ → ℝ}

theorem boxIR_of (hb : EIBox S α w) {x : ℝ} (hx : x ∈ Icc xIR0 xIR1) : BoxIR α (w x) (deriv w x) :=
  ⟨hb.Ba, (hb.Bb x hx).1, (hb.Bb x hx).2⟩

theorem boxF_of (hb : EIBox S α w) {x : ℝ} (hx : x ∈ Icc xIR1 xOR1) : BoxF x α (w x) (deriv w x) := by
  refine ⟨hb.Ba, ?_, hb.Bc x hx⟩
  split_ifs with h
  · exact hb.Bd.1 x ⟨hx.1, h.le⟩
  · exact le_of_le_of_eq (hb.Bd.2 x ⟨not_lt.mp h, hx.2⟩) (by norm_num)

end boxes

section tables

variable (S : Shrinker) (D : SlowData) (α : ℝ) (w : ℝ → ℝ)

theorem atDQ1_eq (x : ℝ) : atDQ1 S D α x (w x) (deriv w x) = √(dQ1x S D α w x ^ 2 + dC1x S D α w x ^ 2) := by
  simp [atDQ1, dQ1x, dC1x, u0d, U0x, U1x]

theorem atDQ0_eq (x : ℝ) : atDQ0 S D α x (w x)
    = √(dQf (S.k x) (S.q x) (U0x D α w x) ^ 2 + dCf (S.k x) (cosTh S x) (U0x D α w x) ^ 2) := by
  simp [atDQ0, u0d, U0x]

theorem atEA0_eq (x : ℝ) : atEA0 S D α x (w x)
    = √(EAf (deriv (u0 D α) x) (S.q x) (S.k x) (U0x D α w x) (u0 D α x) ^ 2
      + EBf (deriv (u0 D α) x) (cosTh S x) (S.k x) (U0x D α w x) (u0 D α x) ^ 2) := by
  simp [atEA0, u0d, U0x]

theorem atEA1_eq (x : ℝ) : atEA1 S D α x (w x) (deriv w x) = √(EA1x S D α w x ^ 2 + EB1x S D α w x ^ 2) := by
  simp [atEA1, EA1x, EB1x, u0d, U0x, U1x]

end tables

/-! ### `T₉` -/

/-- Pointwise `T₉` on IR. -/
theorem t9_pt {W z z1 g q c al a b ρ TC0 QUF : ℝ} (hW : 0 ≤ W) (hz : 0 ≤ z) (hal : 0 < al) (hQ : al⁻¹ ≤ QUF)
    (hρ : 0 < ρ) (hTC : √(q ^ 2 + 1) * z * |z1| * (W / ρ) ≤ TC0) (hc : |c| ≤ 1) :
    W * (z * g) * T9f a b q c al z1 g ≤ √(a ^ 2 + b ^ 2) * TC0 * QUF * (ρ * g ^ 2) := by
  set s := √(a ^ 2 + b ^ 2)
  set r := √(q ^ 2 + 1)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hdot : |a * q + b * c| ≤ s * r := by
    refine (abs_dot_le a b q c).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hs)
    have : c ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg c]
    linarith
  have hai : 0 < al⁻¹ := inv_pos.mpr hal
  have hWr : W * z * |z1| * r ≤ ρ * TC0 := by
    have e : W * z * |z1| * r = ρ * (r * z * |z1| * (W / ρ)) := by field_simp
    rw [e]; exact mul_le_mul_of_nonneg_left hTC hρ.le
  have e : W * (z * g) * T9f a b q c al z1 g = -(W * z * z1 * g ^ 2 * (a * q + b * c)) * al⁻¹ := by
    unfold T9f; field_simp
  rw [e]
  have h0 : 0 ≤ W * z * |z1| * g ^ 2 := by positivity
  calc -(W * z * z1 * g ^ 2 * (a * q + b * c)) * al⁻¹
        ≤ |W * z * z1 * g ^ 2 * (a * q + b * c)| * al⁻¹ :=
          mul_le_mul_of_nonneg_right (neg_le_abs _) hai.le
    _ = (W * z * |z1| * g ^ 2) * |a * q + b * c| * al⁻¹ := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hW, abs_of_nonneg hz, abs_of_nonneg (sq_nonneg g)]
    _ ≤ (W * z * |z1| * g ^ 2) * (s * r) * QUF :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdot h0) hQ hai.le (mul_nonneg h0 (mul_nonneg hs hr))
    _ = s * QUF * g ^ 2 * (W * z * |z1| * r) := by ring
    _ ≤ s * QUF * g ^ 2 * (ρ * TC0) :=
          mul_le_mul_of_nonneg_left hWr (mul_nonneg (mul_nonneg hs ((hai.le.trans hQ))) (sq_nonneg g))
    _ = s * TC0 * QUF * (ρ * g ^ 2) := by ring

section t9

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : EIC} {α : ℝ} {w : ℝ → ℝ}

theorem split3 {F : ℝ → ℝ} (hF : ContinuousOn F II) :
    ∫ x in xIR0..xOR1, F x = (∫ x in xIR0..xIR1, F x) + (∫ x in xIR1..xOR0, F x) + ∫ x in xOR0..xOR1, F x := by
  have ii : ∀ {p q : ℝ}, xIR0 ≤ p → p ≤ q → q ≤ xOR1 → IntervalIntegrable F volume p q := fun hp hpq hq =>
    (hF.mono (Icc_subset_Icc hp hq)).intervalIntegrable_of_Icc hpq
  have h1 := xIR0_le_xIR1; have h2 := xIR1_le_xOR0; have h3 := xOR0_le_xOR1
  rw [intervalIntegral.integral_add_adjacent_intervals (ii le_rfl h1 (h2.trans h3)) (ii h1 h2 h3),
    intervalIntegral.integral_add_adjacent_intervals (ii le_rfl (h1.trans h2) h3) (ii (h1.trans h2) h3 le_rfl)]

/-- **`T₉`, level 0** (`ei:137`): `⟨v, T₉⟩_W ≤ |(a, b)|·T_{C0}·q_u·W₁² + ⟨v, T₉⟩_{W,OR}`. -/
theorem t9_bound (hW : NumEIW S C) (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (hr : EIReg D B w)
    (hσ0 : -2.25 ≤ S.sigmaTip) (hσ1 : S.sigmaTip ≤ -2.249) (a b : ℝ) :
    ∫ x in xIR0..xOR1, wW x * vOf w x * t9 S D α a b w x
      ≤ √(a ^ 2 + b ^ 2) * C.TC0 * C.QUF * (normsOf S w).W1 ^ 2
        + ∫ x in xOR0..xOR1, wW x * vOf w x * t9 S D α a b w x := by
  have c9 := contOn_t9 hT hA hb hr a b
  have cv := cOw (v_contOn hr)
  have cF : ContinuousOn (fun x => wW x * vOf w x * t9 S D α a b w x) II := by have := contOn_wW; fun_prop
  rw [split3 cF]
  have hZ : (∫ x in xIR1..xOR0, wW x * vOf w x * t9 S D α a b w x) = 0 := by
    rw [← intervalIntegral.integral_zero (a := xIR1) (b := xOR0)]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le xIR1_le_xOR0] at hx
    have hx' : x ∈ Icc (16.25 : ℝ) 57 :=
      ⟨by have := hx.1; norm_num [xIR1] at this ⊢; linarith, by have := hx.2; norm_num [xOR0] at this ⊢; linarith⟩
    simp [t9, T9f, zj1_Z1 hx']
  rw [hZ, add_zero, W1_sq hσ1]
  refine add_le_add ?_ le_rfl
  obtain ⟨-, hkU1, hQUF, -⟩ := hA
  have hIR : ∀ x ∈ Icc xIR0 xIR1, wW x * vOf w x * t9 S D α a b w x
      ≤ √(a ^ 2 + b ^ 2) * C.TC0 * C.QUF * (rho x * deriv w x ^ 2) := by
    intro x hx
    have hku := hT.IR_kU x hx α (w x) 0 ⟨hb.Ba, (hb.Bb x hx).1, by norm_num⟩
    rw [atKU_eq] at hku
    have hal : 1 - C.IR_kU ≤ 1 - S.k x * uOf D α w x := by
      have := le_abs_self (S.k x * (u0 D α x + w x)); simp only [uOf]; linarith
    have hpos : 0 < 1 - C.IR_kU := by linarith
    have hQ : (1 - S.k x * uOf D α w x)⁻¹ ≤ C.QUF := (inv_anti₀ hpos hal).trans hQUF
    exact t9_pt (wW_pos x).le (zeta_nonneg x) (hpos.trans_le hal) hQ (rho_pos x) (hW.TC0 x hx)
      (abs_cosTh_le S x)
  have h1 := xIR0_le_xIR1
  calc (∫ x in xIR0..xIR1, wW x * vOf w x * t9 S D α a b w x)
        ≤ ∫ x in xIR0..xIR1, √(a ^ 2 + b ^ 2) * C.TC0 * C.QUF * (rho x * deriv w x ^ 2) := by
          refine intervalIntegral.integral_mono_on h1 ((cF.mono (Icc_subset_Icc le_rfl
            (xIR1_le_xOR0.trans xOR0_le_xOR1))).intervalIntegrable_of_Icc h1) ?_ hIR
          refine ContinuousOn.intervalIntegrable_of_Icc h1 ?_
          have cr := continuous_rho
          have cg := (w1_contOn hr).mono ((Icc_subset_Icc le_rfl (xIR1_le_xOR0.trans xOR0_le_xOR1)).trans
            Icc_sub_Ow)
          fun_prop
    _ = √(a ^ 2 + b ^ 2) * C.TC0 * C.QUF * ∫ x in xIR0..xIR1, rho x * deriv w x ^ 2 :=
          intervalIntegral.integral_const_mul _ _
    _ ≤ √(a ^ 2 + b ^ 2) * C.TC0 * C.QUF * shapeRhoSq S w 1 := by
          refine mul_le_mul_of_nonneg_left (rhoIR_g_le hr hσ0 hσ1) ?_
          have hTC : 0 ≤ C.TC0 := by
            have := hW.TC0 xIR0 ⟨le_rfl, h1⟩
            exact le_trans (by have := zeta_nonneg xIR0; have := rho_pos xIR0; have := wW_pos xIR0; positivity) this
          have hQ0 : 0 ≤ C.QUF := (inv_nonneg.mpr (by linarith)).trans hQUF
          positivity

end t9

end CWFlow.Hairclip.EIMod
