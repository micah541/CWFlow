import CWFlow.Hairclip.SAD1.Cutoff
import CWFlow.Hairclip.SAD1.UEq
import CWFlow.Hairclip.K6.IBP

/-!
# WP-23a unit U5 (second part): Step 1, transport, damping, inflow (levels 0, 1)

Design `writeup/lean_wp/WP23a_DESIGN/DESIGN_D1.md` §2.5 (`transport_j`). Text `SA:205–206`
(`lemmaU/bulk/fix27_texts_v44/lemmaS_A_v44.tex`): `−2∫ωη_A²z_j∂_s^j(cu_s) = ∫c(ωη_A²)′z_j² + (1−2j)∫ωη_A²c_sz_j²`
(`j = 0, 1`; the `[j = 2]` cross term is absent), `ω′ = −ω`, damping `≥ c_min E^A_j`, loss `|1 − 2j| b̄/14`,
inflow `≤ c̄∫_{ramp} ω(η_in²)′z_j²`, outflow on `O` dropped.

Generic in the jets: `z₀, z₁` (resp. `z₁, z₂`) continuous on `[ln 14, ln 700]` with `z₀′ = z₁` (resp. `z₁′ = z₂`)
inside; `c = cOf a b cθ` (`UEq.lean`), `c_s = c1Of b cθ`.

* `transport_id_0`, `transport_id_1`: the identities (one integration by parts; the flux `−cΞz_j²` vanishes at both
  ends because `Ξ` does, `Cut.Xi_end_14/700`). Here `∂_s^j(cu_s)` is `c z₁` at `j = 0` and `c z₂ + c_s z₁` at `j = 1`;
* `transport_le`: for `|k| ≤ 1` (`k = 1 − 2j`), `|a| ≤ ā`, `|b| ≤ b̄`, `|cθ| ≤ 1`, `ā + b̄/14 ≤ ¼`:
  `∫(−cΞ + cω rem₁ + kΞc_s)z² ≤ −(c_min − |k|b̄/14)∫Ξz² + c̄∫_{ln 14}^{ln 28} ω rem₁ z²`,
  `c_min = ¼ − ā − b̄/14`, `c̄ = ¼ + ā + b̄/14`, `ω rem₁ = ω(η_in²)′` on the ramp (`SA:206`).
-/

open Set Real MeasureTheory intervalIntegral Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.Cut

/-- `c_s = b cθ e^{−s}`. -/
def c1Of (b cθ s : ℝ) : ℝ := b * cθ * Real.exp (-s)

theorem hasDerivAt_cOf (a b cθ s : ℝ) : HasDerivAt (cOf a b cθ) (c1Of b cθ s) s := by
  have := (((hasDerivAt_neg s).exp).const_mul (b * cθ)).const_sub (1 / 4 - a)
  refine (this.congr_deriv (by simp only [c1Of]; ring)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => ?_)
  unfold cOf; ring

theorem continuous_cOf (a b cθ : ℝ) : Continuous (cOf a b cθ) := by unfold cOf; fun_prop
theorem continuous_c1Of (b cθ : ℝ) : Continuous (c1Of b cθ) := by unfold c1Of; fun_prop
theorem continuous_rem1 : Continuous rem1 := by
  unfold rem1; have := continuous_eta; have := continuous_eta1; fun_prop

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700
local notation "md" => Real.log 28

theorem lo_le_hi : lo ≤ hi := log14_lt_log700.le

/-- **Step 1 identity, level 0.** -/
theorem transport_id_0 (a b cθ : ℝ) {z0 z1 : ℝ → ℝ} (hc0 : ContinuousOn z0 (Icc lo hi))
    (hc1 : ContinuousOn z1 (Icc lo hi)) (hd : ∀ s ∈ Ioo lo hi, HasDerivAt z0 (z1 s) s) :
    ∫ s in lo..hi, -2 * wA s * z0 s * (cOf a b cθ s * z1 s)
      = ∫ s in lo..hi, (-(cOf a b cθ s * wA s) + cOf a b cθ s * om s * rem1 s + wA s * c1Of b cθ s) * z0 s ^ 2 := by
  have hc := (continuous_cOf a b cθ).continuousOn (s := Icc lo hi)
  have hw := continuous_wA.continuousOn (s := Icc lo hi)
  refine K6.integral_eq_of_flux lo_le_hi ∅ (R := fun s => -(cOf a b cθ s * (wA s * (z0 s * z0 s)))) ?_ ?_ ?_ ?_
    ?_ ?_
  · exact (hc.mul (hw.mul (hc0.mul hc0))).neg
  · simp [Xi_end_14.1]
  · simp [Xi_end_700.1]
  · intro s hs _
    have h := ((hasDerivAt_cOf a b cθ s).mul ((hasDerivAt_Xi0 s).mul ((hd s hs).mul (hd s hs)))).neg
    refine h.congr_deriv ?_
    simp only [Xi1, Pi.mul_apply, Pi.neg_apply, wA_eq]; ring
  · exact (((continuous_const.mul continuous_wA).continuousOn.mul hc0).mul (hc.mul hc1)).intervalIntegrable_of_Icc
      lo_le_hi
  · have := continuous_om; have := continuous_rem1; have := continuous_c1Of b cθ
    have := continuous_cOf a b cθ; have := continuous_wA
    exact ((by fun_prop : Continuous fun s => -(cOf a b cθ s * wA s) + cOf a b cθ s * om s * rem1 s
      + wA s * c1Of b cθ s).continuousOn.mul (hc0.pow 2)).intervalIntegrable_of_Icc lo_le_hi

/-- **Step 1 identity, level 1.** -/
theorem transport_id_1 (a b cθ : ℝ) {z1 z2 : ℝ → ℝ} (hc1 : ContinuousOn z1 (Icc lo hi))
    (hc2 : ContinuousOn z2 (Icc lo hi)) (hd : ∀ s ∈ Ioo lo hi, HasDerivAt z1 (z2 s) s) :
    ∫ s in lo..hi, -2 * wA s * z1 s * (cOf a b cθ s * z2 s + c1Of b cθ s * z1 s)
      = ∫ s in lo..hi, (-(cOf a b cθ s * wA s) + cOf a b cθ s * om s * rem1 s - wA s * c1Of b cθ s) * z1 s ^ 2 := by
  have hc := (continuous_cOf a b cθ).continuousOn (s := Icc lo hi)
  have hw := continuous_wA.continuousOn (s := Icc lo hi)
  have hc' := (continuous_c1Of b cθ).continuousOn (s := Icc lo hi)
  refine K6.integral_eq_of_flux lo_le_hi ∅ (R := fun s => -(cOf a b cθ s * (wA s * (z1 s * z1 s)))) ?_ ?_ ?_ ?_
    ?_ ?_
  · exact (hc.mul (hw.mul (hc1.mul hc1))).neg
  · simp [Xi_end_14.1]
  · simp [Xi_end_700.1]
  · intro s hs _
    have h := ((hasDerivAt_cOf a b cθ s).mul ((hasDerivAt_Xi0 s).mul ((hd s hs).mul (hd s hs)))).neg
    refine h.congr_deriv ?_
    simp only [Xi1, Pi.mul_apply, Pi.neg_apply, wA_eq]; ring
  · exact (((continuous_const.mul continuous_wA).continuousOn.mul hc1).mul
      ((hc.mul hc2).add (hc'.mul hc1))).intervalIntegrable_of_Icc lo_le_hi
  · have := continuous_om; have := continuous_rem1; have := continuous_c1Of b cθ
    have := continuous_cOf a b cθ; have := continuous_wA
    exact ((by fun_prop : Continuous fun s => -(cOf a b cθ s * wA s) + cOf a b cθ s * om s * rem1 s
      - wA s * c1Of b cθ s).continuousOn.mul (hc1.pow 2)).intervalIntegrable_of_Icc lo_le_hi

/-! ### Signs of the cutoff terms -/

theorem rem1_ramp_nonneg {s : ℝ} (h2 : s ≤ Real.log 28) : 0 ≤ rem1 s := by
  have h350 : s ≤ Real.log 350 := h2.trans (Real.log_le_log (by norm_num) (by norm_num))
  have b := tout_le_zero h350
  have e0 : eta s = LemmaO.sstep (tin s) := by simp only [eta, sstep_le_zero b]; ring
  have e1 : eta1 s = LemmaO.sstep1 (tin s) / Real.log 2 := by
    simp only [eta1, sstep_le_zero b, sstep1_le_zero b]; ring
  rw [rem1, e0, e1]
  exact mul_nonneg (mul_nonneg (by norm_num) (LemmaO.sstep_nonneg _))
    (div_nonneg (LemmaO.sstep1_nonneg _) log2_pos.le)

theorem rem1_out_nonpos {s : ℝ} (h1 : Real.log 28 ≤ s) : rem1 s ≤ 0 := by
  rcases le_total s (Real.log 350) with h | h
  · obtain ⟨_, e1, _⟩ := rem_core h1 h
    simp [rem1, e1]
  · have a : 1 ≤ tin s := tin_ge_one h1
    have e0 : eta s = 1 - LemmaO.sstep (tout s) := by simp only [eta, sstep_ge_one a]; ring
    have e1 : eta1 s = -(LemmaO.sstep1 (tout s) / Real.log 2) := by
      simp only [eta1, sstep_ge_one a, sstep1_ge_one a]; ring
    rw [rem1, e0, e1]
    have := LemmaO.sstep_le_one (tout s)
    have := div_nonneg (LemmaO.sstep1_nonneg (tout s)) log2_pos.le
    nlinarith

theorem wA_nonneg (s : ℝ) : 0 ≤ wA s :=
  mul_nonneg (div_nonneg (by norm_num) (Real.exp_pos s).le) (sq_nonneg _)

theorem om_nonneg (s : ℝ) : 0 ≤ om s := by unfold om; positivity

theorem exp_neg_le {s : ℝ} (hs : lo ≤ s) : Real.exp (-s) ≤ 1 / 14 := by
  rw [Real.exp_neg, ← one_div]
  have : (14 : ℝ) ≤ Real.exp s := by
    calc (14 : ℝ) = Real.exp lo := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp s := Real.exp_le_exp.2 hs
  exact one_div_le_one_div_of_le (by norm_num) this

/-- `c ∈ [c_min, c̄]` and `|c_s| ≤ b̄/14` on `y ≥ 14` (`SA:92`). -/
theorem c_bounds {a b cθ ab bb : ℝ} (ha : |a| ≤ ab) (hb : |b| ≤ bb) (hθ : |cθ| ≤ 1) {s : ℝ} (hs : lo ≤ s) :
    1 / 4 - ab - bb / 14 ≤ cOf a b cθ s ∧ cOf a b cθ s ≤ 1 / 4 + ab + bb / 14 ∧ |c1Of b cθ s| ≤ bb / 14 := by
  have he := exp_neg_le hs
  have hp := Real.exp_pos (-s)
  have hbt : |b * cθ| ≤ bb := by
    rw [abs_mul]; calc |b| * |cθ| ≤ bb * 1 := mul_le_mul hb hθ (abs_nonneg _) ((abs_nonneg _).trans hb)
      _ = bb := mul_one _
  have hbb : 0 ≤ bb := (abs_nonneg _).trans hb
  have hc1 : |c1Of b cθ s| ≤ bb / 14 := by
    unfold c1Of
    rw [abs_mul, abs_of_pos hp]
    calc |b * cθ| * Real.exp (-s) ≤ bb * (1 / 14) := mul_le_mul hbt he hp.le hbb
      _ = bb / 14 := by ring
  have hc1' := abs_le.1 hc1
  have hA := abs_le.1 ha
  refine ⟨?_, ?_, hc1⟩ <;> · unfold cOf; unfold c1Of at hc1'; linarith [hc1'.1, hc1'.2]

/-- **Step 1 bound** (`SA:206`). -/
theorem transport_le {a b cθ ab bb k : ℝ} (ha : |a| ≤ ab) (hb : |b| ≤ bb) (hθ : |cθ| ≤ 1)
    (hcm : ab + bb / 14 ≤ 1 / 4) (hk : |k| ≤ 1) {z : ℝ → ℝ} (hz : ContinuousOn z (Icc lo hi)) :
    ∫ s in lo..hi, (-(cOf a b cθ s * wA s) + cOf a b cθ s * om s * rem1 s + k * (wA s * c1Of b cθ s)) * z s ^ 2
      ≤ -((1 / 4 - ab - bb / 14) - |k| * (bb / 14)) * (∫ s in lo..hi, wA s * z s ^ 2)
        + (1 / 4 + ab + bb / 14) * ∫ s in lo..Real.log 28, om s * rem1 s * z s ^ 2 := by
  have hlm : lo ≤ md := Real.log_le_log (by norm_num) (by norm_num)
  have hmh : md ≤ hi := Real.log_le_log (by norm_num) (by norm_num)
  have hzl := hz.mono (Icc_subset_Icc le_rfl hmh)
  have hzr := hz.mono (Icc_subset_Icc hlm le_rfl)
  have hco := continuous_cOf a b cθ; have := continuous_om; have := continuous_rem1
  have := continuous_c1Of b cθ; have := continuous_wA
  have hQc : Continuous fun s => -(cOf a b cθ s * wA s) + cOf a b cθ s * om s * rem1 s + k * (wA s * c1Of b cθ s) :=
    by fun_prop
  have iQ : ∀ {u v : ℝ}, u ≤ v → Icc u v ⊆ Icc lo hi → IntervalIntegrable (fun s => (-(cOf a b cθ s * wA s)
      + cOf a b cθ s * om s * rem1 s + k * (wA s * c1Of b cθ s)) * z s ^ 2) volume u v := fun huv hsub =>
    (hQc.continuousOn.mul ((hz.mono hsub).pow 2)).intervalIntegrable_of_Icc huv
  have iW : ∀ {u v : ℝ}, u ≤ v → Icc u v ⊆ Icc lo hi → IntervalIntegrable (fun s => wA s * z s ^ 2) volume u v :=
    fun huv hsub => (continuous_wA.continuousOn.mul ((hz.mono hsub).pow 2)).intervalIntegrable_of_Icc huv
  have iR : IntervalIntegrable (fun s => om s * rem1 s * z s ^ 2) volume lo md :=
    ((continuous_om.mul continuous_rem1).continuousOn.mul (hzl.pow 2)).intervalIntegrable_of_Icc hlm
  have sl : Icc lo md ⊆ Icc lo hi := Icc_subset_Icc le_rfl hmh
  have sr : Icc md hi ⊆ Icc lo hi := Icc_subset_Icc hlm le_rfl
  -- pointwise
  have pw : ∀ s ∈ Icc lo hi, (-(cOf a b cθ s * wA s) + cOf a b cθ s * om s * rem1 s + k * (wA s * c1Of b cθ s))
      * z s ^ 2 ≤ -((1 / 4 - ab - bb / 14) - |k| * (bb / 14)) * (wA s * z s ^ 2) + cOf a b cθ s * (om s * rem1 s * z s ^ 2) := by
    intro s hs
    obtain ⟨h1', _, h3⟩ := c_bounds ha hb hθ hs.1
    have h1 : 1 / 4 - ab - bb / 14 ≤ cOf a b cθ s := h1'
    have hW : 0 ≤ wA s * z s ^ 2 := mul_nonneg (wA_nonneg s) (sq_nonneg _)
    have hk1 : k * c1Of b cθ s ≤ |k| * (bb / 14) := by
      calc k * c1Of b cθ s ≤ |k * c1Of b cθ s| := le_abs_self _
        _ = |k| * |c1Of b cθ s| := abs_mul _ _
        _ ≤ |k| * (bb / 14) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    have e1 : -(cOf a b cθ s) * (wA s * z s ^ 2) ≤ -(1 / 4 - ab - bb / 14) * (wA s * z s ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hW
    have e2 : k * c1Of b cθ s * (wA s * z s ^ 2) ≤ |k| * (bb / 14) * (wA s * z s ^ 2) :=
      mul_le_mul_of_nonneg_right hk1 hW
    calc (-(cOf a b cθ s * wA s) + cOf a b cθ s * om s * rem1 s + k * (wA s * c1Of b cθ s)) * z s ^ 2
        = -(cOf a b cθ s) * (wA s * z s ^ 2) + k * c1Of b cθ s * (wA s * z s ^ 2)
          + cOf a b cθ s * (om s * rem1 s * z s ^ 2) := by ring
      _ ≤ -(1 / 4 - ab - bb / 14) * (wA s * z s ^ 2) + |k| * (bb / 14) * (wA s * z s ^ 2)
          + cOf a b cθ s * (om s * rem1 s * z s ^ 2) := by linarith
      _ = _ := by ring
  have pwl : ∀ s ∈ Icc lo md, (-(cOf a b cθ s * wA s) + cOf a b cθ s * om s * rem1 s + k * (wA s * c1Of b cθ s))
      * z s ^ 2 ≤ -((1 / 4 - ab - bb / 14) - |k| * (bb / 14)) * (wA s * z s ^ 2) + (1 / 4 + ab + bb / 14) * (om s * rem1 s * z s ^ 2) := by
    intro s hs
    have hp := pw s (sl hs)
    obtain ⟨_, h2', _⟩ := c_bounds ha hb hθ hs.1
    have h2 : cOf a b cθ s ≤ 1 / 4 + ab + bb / 14 := h2'
    have hR : 0 ≤ om s * rem1 s * z s ^ 2 :=
      mul_nonneg (mul_nonneg (om_nonneg s) (rem1_ramp_nonneg hs.2)) (sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_right h2 hR]
  have pwr : ∀ s ∈ Icc md hi, (-(cOf a b cθ s * wA s) + cOf a b cθ s * om s * rem1 s + k * (wA s * c1Of b cθ s))
      * z s ^ 2 ≤ -((1 / 4 - ab - bb / 14) - |k| * (bb / 14)) * (wA s * z s ^ 2) := by
    intro s hs
    have hp := pw s (sr hs)
    obtain ⟨h1, _, _⟩ := c_bounds ha hb hθ (hlm.trans hs.1)
    have hc0 : 0 ≤ cOf a b cθ s := by linarith
    have hR : om s * rem1 s * z s ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (om_nonneg s) (rem1_out_nonpos hs.1))
        (sq_nonneg _)
    linarith [mul_nonpos_of_nonneg_of_nonpos hc0 hR]
  have eQ := integral_add_adjacent_intervals (iQ hlm sl) (iQ hmh sr)
  have eW := integral_add_adjacent_intervals (iW hlm sl) (iW hmh sr)
  have Il := integral_mono_on hlm (iQ hlm sl) (((iW hlm sl).const_mul _).add (iR.const_mul (1 / 4 + ab + bb / 14))) pwl
  have Ir := integral_mono_on hmh (iQ hmh sr) ((iW hmh sr).const_mul _) pwr
  rw [intervalIntegral.integral_add ((iW hlm sl).const_mul _) (iR.const_mul (1 / 4 + ab + bb / 14)), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at Il
  rw [intervalIntegral.integral_const_mul] at Ir
  rw [← eQ, show (∫ s in lo..hi, wA s * z s ^ 2)
      = (∫ x in lo..md, wA x * z x ^ 2) + ∫ x in md..hi, wA x * z x ^ 2 from eW.symm]
  exact (add_le_add Il Ir).trans_eq (by ring)

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Cut.transport_id_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms transport_id_1
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Cut.transport_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms transport_le

end CWFlow.Hairclip.Step3.SA.D1.Cut
