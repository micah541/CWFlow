import CWFlow.Hairclip.SAD1.Asm2LBId
import CWFlow.Hairclip.SAD1.LevelBoundT
import CWFlow.Hairclip.SAD1.Asm2Stmt

/-!
# D1_L2 fork A: `LevelBound2Spec` (Steps 1 and 6 at `j = 2`)

Records `writeup/lean_wp/D1_L2/LOG_A.md`. New file; nothing existing is edited.

* `transport_le'`: `Cut.transport_le` without its hypothesis `|k| ≤ 1`, which its proof never uses (WP23b_S F-4); same proof
  text. Applied at `k = 1 − 2j = −3`.
* `cross_le`: the `c_ss` cross term `∫Ξ·2c_s z₁z₂ ≤ xterm2` (`|c_s| = |b cθ| e^{−s} ≤ ā e^{−s}`).
* `level_bound_2R` (for `SARegAB`), `levelBound2Spec_holds : Asm2.LevelBound2Spec`.
-/

open Set Real MeasureTheory intervalIntegral Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.Asm2.A

open CWFlow.Hairclip.Step3.SA.D1.Cut (JetOn XiJ epsF om rem1 c1Of)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700
local notation "md" => Real.log 28

/-- **Step 1 bound** for any `k` (`Cut.transport_le` without the unused `|k| ≤ 1`). -/
theorem transport_le' {a b cθ ab bb k : ℝ} (ha : |a| ≤ ab) (hb : |b| ≤ bb) (hθ : |cθ| ≤ 1)
    (hcm : ab + bb / 14 ≤ 1 / 4) {z : ℝ → ℝ} (hz : ContinuousOn z (Icc lo hi)) :
    ∫ s in lo..hi, (-(cOf a b cθ s * wA s) + cOf a b cθ s * om s * rem1 s + k * (wA s * c1Of b cθ s)) * z s ^ 2
      ≤ -((1 / 4 - ab - bb / 14) - |k| * (bb / 14)) * (∫ s in lo..hi, wA s * z s ^ 2)
        + (1 / 4 + ab + bb / 14) * ∫ s in lo..Real.log 28, om s * rem1 s * z s ^ 2 := by
  have hlm : lo ≤ md := Real.log_le_log (by norm_num) (by norm_num)
  have hmh : md ≤ hi := Real.log_le_log (by norm_num) (by norm_num)
  have hzl := hz.mono (Icc_subset_Icc le_rfl hmh)
  have hco := Cut.continuous_cOf a b cθ; have := Cut.continuous_om; have := Cut.continuous_rem1
  have := Cut.continuous_c1Of b cθ; have := continuous_wA
  have hQc : Continuous fun s => -(cOf a b cθ s * wA s) + cOf a b cθ s * om s * rem1 s + k * (wA s * c1Of b cθ s) :=
    by fun_prop
  have iQ : ∀ {u v : ℝ}, u ≤ v → Icc u v ⊆ Icc lo hi → IntervalIntegrable (fun s => (-(cOf a b cθ s * wA s)
      + cOf a b cθ s * om s * rem1 s + k * (wA s * c1Of b cθ s)) * z s ^ 2) volume u v := fun huv hsub =>
    (hQc.continuousOn.mul ((hz.mono hsub).pow 2)).intervalIntegrable_of_Icc huv
  have iW : ∀ {u v : ℝ}, u ≤ v → Icc u v ⊆ Icc lo hi → IntervalIntegrable (fun s => wA s * z s ^ 2) volume u v :=
    fun huv hsub => (continuous_wA.continuousOn.mul ((hz.mono hsub).pow 2)).intervalIntegrable_of_Icc huv
  have iR : IntervalIntegrable (fun s => om s * rem1 s * z s ^ 2) volume lo md :=
    ((Cut.continuous_om.mul Cut.continuous_rem1).continuousOn.mul (hzl.pow 2)).intervalIntegrable_of_Icc hlm
  have sl : Icc lo md ⊆ Icc lo hi := Icc_subset_Icc le_rfl hmh
  have sr : Icc md hi ⊆ Icc lo hi := Icc_subset_Icc hlm le_rfl
  have pw : ∀ s ∈ Icc lo hi, (-(cOf a b cθ s * wA s) + cOf a b cθ s * om s * rem1 s + k * (wA s * c1Of b cθ s))
      * z s ^ 2 ≤ -((1 / 4 - ab - bb / 14) - |k| * (bb / 14)) * (wA s * z s ^ 2) + cOf a b cθ s * (om s * rem1 s * z s ^ 2) := by
    intro s hs
    obtain ⟨h1', _, h3⟩ := Cut.c_bounds ha hb hθ hs.1
    have h1 : 1 / 4 - ab - bb / 14 ≤ cOf a b cθ s := h1'
    have hW : 0 ≤ wA s * z s ^ 2 := mul_nonneg (Cut.wA_nonneg s) (sq_nonneg _)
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
    obtain ⟨_, h2', _⟩ := Cut.c_bounds ha hb hθ hs.1
    have h2 : cOf a b cθ s ≤ 1 / 4 + ab + bb / 14 := h2'
    have hR : 0 ≤ om s * rem1 s * z s ^ 2 :=
      mul_nonneg (mul_nonneg (Cut.om_nonneg s) (Cut.rem1_ramp_nonneg hs.2)) (sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_right h2 hR]
  have pwr : ∀ s ∈ Icc md hi, (-(cOf a b cθ s * wA s) + cOf a b cθ s * om s * rem1 s + k * (wA s * c1Of b cθ s))
      * z s ^ 2 ≤ -((1 / 4 - ab - bb / 14) - |k| * (bb / 14)) * (wA s * z s ^ 2) := by
    intro s hs
    have hp := pw s (sr hs)
    obtain ⟨h1, _, _⟩ := Cut.c_bounds ha hb hθ (hlm.trans hs.1)
    have hc0 : 0 ≤ cOf a b cθ s := by linarith
    have hR : om s * rem1 s * z s ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Cut.om_nonneg s) (Cut.rem1_out_nonpos hs.1))
        (sq_nonneg _)
    linarith [mul_nonpos_of_nonneg_of_nonpos hc0 hR]
  have eQ := integral_add_adjacent_intervals (iQ hlm sl) (iQ hmh sr)
  have eW := integral_add_adjacent_intervals (iW hlm sl) (iW hmh sr)
  have Il := integral_mono_on hlm (iQ hlm sl) (((iW hlm sl).const_mul _).add (iR.const_mul (1 / 4 + ab + bb / 14))) pwl
  have Ir := integral_mono_on hmh (iQ hmh sr) ((iW hmh sr).const_mul _) pwr
  rw [intervalIntegral.integral_add ((iW hlm sl).const_mul _) (iR.const_mul (1 / 4 + ab + bb / 14)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at Il
  rw [intervalIntegral.integral_const_mul] at Ir
  rw [← eQ, show (∫ s in lo..hi, wA s * z s ^ 2)
      = (∫ x in lo..md, wA x * z x ^ 2) + ∫ x in md..hi, wA x * z x ^ 2 from eW.symm]
  exact (add_le_add Il Ir).trans_eq (by ring)

/-- **The `c_ss` cross term**: `∫Ξ·2c_s z₁z₂ ≤ 2ā∫Ξe^{−s}|z₁z₂|` (`|b| ≤ ā`, `|cθ| ≤ 1`). -/
theorem cross_le {b cθ : ℝ} (hb : |b| ≤ abar) (hθ : |cθ| ≤ 1) {z1 z2 : ℝ → ℝ}
    (hc1 : ContinuousOn z1 (Icc lo hi)) (hc2 : ContinuousOn z2 (Icc lo hi)) :
    (∫ s in lo..hi, wA s * (2 * c1Of b cθ s * z1 s * z2 s))
      ≤ 2 * abar * ∫ s in lo..hi, wA s * Real.exp (-s) * |z1 s * z2 s| := by
  have hab : lo ≤ hi := Cut.lo_le_hi
  have hcw := continuous_wA.continuousOn (s := Icc lo hi)
  have hcc := (Cut.continuous_c1Of b cθ).continuousOn (s := Icc lo hi)
  have hce : ContinuousOn (fun s : ℝ => Real.exp (-s)) (Icc lo hi) := by fun_prop
  have i1 : IntervalIntegrable (fun s => wA s * (2 * c1Of b cθ s * z1 s * z2 s)) volume lo hi :=
    (hcw.mul (((continuousOn_const.mul hcc).mul hc1).mul hc2)).intervalIntegrable_of_Icc hab
  have i2 : IntervalIntegrable (fun s => wA s * Real.exp (-s) * |z1 s * z2 s|) volume lo hi :=
    ((hcw.mul hce).mul (hc1.mul hc2).abs).intervalIntegrable_of_Icc hab
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab i1 (i2.const_mul _) fun s _ => ?_
  have hW := Cut.wA_nonneg s
  have he := Real.exp_pos (-s)
  have hab0 : 0 ≤ abar := by unfold abar; norm_num
  have hbc : |b * cθ| ≤ abar := by
    rw [abs_mul]; calc |b| * |cθ| ≤ abar * 1 := mul_le_mul hb hθ (abs_nonneg _) hab0
      _ = abar := mul_one _
  have hc : |c1Of b cθ s| ≤ abar * Real.exp (-s) := by
    unfold c1Of; rw [abs_mul, abs_of_pos he]; exact mul_le_mul_of_nonneg_right hbc he.le
  have hz : 2 * c1Of b cθ s * z1 s * z2 s ≤ 2 * (abar * Real.exp (-s)) * |z1 s * z2 s| := by
    calc 2 * c1Of b cθ s * z1 s * z2 s = 2 * (c1Of b cθ s * (z1 s * z2 s)) := by ring
      _ ≤ 2 * |c1Of b cθ s * (z1 s * z2 s)| := by gcongr; exact le_abs_self _
      _ = 2 * (|c1Of b cθ s| * |z1 s * z2 s|) := by rw [abs_mul]
      _ ≤ 2 * ((abar * Real.exp (-s)) * |z1 s * z2 s|) := by gcongr
      _ = _ := by ring
  calc wA s * (2 * c1Of b cθ s * z1 s * z2 s) ≤ wA s * (2 * (abar * Real.exp (-s)) * |z1 s * z2 s|) :=
        mul_le_mul_of_nonneg_left hz hW
    _ = 2 * abar * (wA s * Real.exp (-s) * |z1 s * z2 s|) := by ring

variable {B : BSData} {τ' : ℝ}

/-- **(D1) skeleton, level 2** (`SARegAB`): Steps 1 and 6 applied to `energy_id_2R`. -/
theorem level_bound_2R (h : SARegAB B τ') {cθ : ℝ} (hcθ : |cθ| ≤ 1)
    (hsl : ∀ τ ∈ Ioo B.τ₁ τ', ∀ s ∈ Ioo lo hi,
      SlopeEqAt (B.a τ) (B.b τ) cθ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2)) τ s)
    {τ : ℝ} (hτ : τ ∈ Ioo B.τ₁ τ') {F2 : ℝ}
    (hF : (∫ s in lo..hi, Cut.om s * iteratedDeriv 2 (Rforc B cθ τ) s ^ 2) ≤ F2) :
    EAd B τ' 2 τ ≤
      -((1 / 4 - abar - abar / 14) - 3 * (abar / 14)) * EA B 2 τ
      + (1 / 4 + abar + abar / 14) * (∫ s in lo..Real.log 28, Cut.om s * Cut.rem1 s * zJ B τ' τ 2 s ^ 2)
      + ((∫ s in lo..hi, Div.CZ_2_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s) (fun k => zJ B τ' τ k s))
        + (∫ s in lo..hi, Div.CZ_2_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s) (fun k => zJ B τ' τ k s))
        + (∫ s in lo..hi, Div.CZ_2_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s)))
      + xterm2 B τ' τ
      + 2 * √(EA B 2 τ) * √F2 := by
  have hlt : B.τ₁ < τ' := hτ.1.trans hτ.2
  have hτI : τ ∈ Icc B.τ₁ τ' := ⟨hτ.1.le, hτ.2.le⟩
  have hz := jetOn_zJR h.toSAReg hlt hτI 2
  obtain ⟨ha, hb⟩ := h.ab τ hτI
  have hT := transport_le' (k := -3) ha hb hcθ abar_small (hz.1 2 (by norm_num))
  have hX := cross_le hb hcθ (hz.1 1 (by norm_num)) (hz.1 2 (by norm_num))
  have hRd : ContDiff ℝ ∞ (deriv (Rforc B cθ τ)) := by
    simpa using (Rforc_contDiff B cθ τ).iterate_deriv 1
  have hcR : ContinuousOn (iteratedDeriv 2 (Rforc B cθ τ)) (Icc lo hi) := by
    have e : iteratedDeriv 2 (Rforc B cθ τ) = deriv (deriv (Rforc B cθ τ)) := funext (iteratedDeriv_two_eq _)
    rw [e]; exact (hRd.continuous_deriv (by simp)).continuousOn
  have hFo := forcing_le (hz.1 2 (by norm_num)) hcR hF
  have e2 : EA B 2 τ = ∫ s in lo..hi, wA s * zJ B τ' τ 2 s ^ 2 := EA_eq_zJR h hτ 2
  have h3 : |(-3 : ℝ)| = 3 := by norm_num
  rw [h3, ← e2] at hT
  rw [← e2] at hFo
  have hxt : xterm2 B τ' τ = 2 * abar * ∫ s in lo..hi, wA s * Real.exp (-s) * |zJ B τ' τ 1 s * zJ B τ' τ 2 s| := rfl
  rw [energy_id_2R h.toSAReg hsl hτ, hxt]
  linarith

/-- **`LevelBound2Spec`** (`Asm2Stmt.lean`). -/
theorem levelBound2Spec_holds : LevelBound2Spec :=
  fun _S _D _B _τ' _N2 h _cθ hcθ hsl _τ hτ _F2 hF => level_bound_2R h.toRegAB hcθ hsl hτ hF

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm2.A.transport_le'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms transport_le'
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm2.A.cross_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cross_le
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm2.A.level_bound_2R' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms level_bound_2R
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm2.A.levelBound2Spec_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms levelBound2Spec_holds

end CWFlow.Hairclip.Step3.SA.D1.Asm2.A
