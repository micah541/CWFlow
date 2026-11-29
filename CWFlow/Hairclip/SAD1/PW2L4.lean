import CWFlow.Hairclip.SAD1.PW2L4Defs
import CWFlow.Hairclip.SAD1.PW2L4Gen

/-!
# D1_L2 fork C1: the pieces of the level-2 localised `L⁴` bound

Records `writeup/lean_wp/D1_L2/` (`LOG_C1.md`). New file. Two pieces `φ₁ = Θcos²θ`, `φ₂ = Θsin²θ` of `PW1L4`
(`PW1.phi1/phi2`, `|φ′| ≤ √φ(k₁ + k₂)`: `PW1.hk1_bound/hk2_bound`), `|z₁| ≤ M1f` (`PW1.hM1`):

* `piece_X`: `√(∫ φ z₂⁴) ≤ 3‖M1f z₃‖_φ + ‖k₁M1f z₂‖ + ‖k₂M1f z₂‖` (`l4_X`);
* `piece_cls`: `∫ φ W z₂²|y| ≤ ‖W y‖_φ √(∫ φ z₂⁴)` for `(W, y) = (W2f, z₂), (W3f, z₃)` (`l4_cls`);
* integrability of all allocation integrands (`W2f`, `W3f`, `M1f` measurable bounded step functions).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW2.C1

open PW1 (M1f)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700

theorem meas_W2f : Measurable W2f := by
  unfold W2f
  exact Measurable.ite measurableSet_Iio measurable_const (Measurable.ite measurableSet_Iio measurable_const measurable_const)
theorem meas_W3f : Measurable W3f := by
  unfold W3f
  exact Measurable.ite measurableSet_Iio measurable_const (Measurable.ite measurableSet_Iio measurable_const measurable_const)
theorem abs_W2f (s : ℝ) : |W2f s| ≤ 6 := by
  unfold W2f W2C W2S W2O PW0.FaC PW0.FbC PW0.FaS PW0.FbS PW0.FaO PW0.FbO; split_ifs <;> norm_num [abs_of_pos]
theorem abs_W3f (s : ℝ) : |W3f s| ≤ 200 := by
  unfold W3f W3C W3S W3O PW0.FaC PW0.FbC PW0.FaS PW0.FbS PW0.FaO PW0.FbO; split_ifs <;> norm_num [abs_of_pos]

theorem ii_W2 (k : ℕ) {F : ℝ → ℝ} (hF : ContinuousOn F (Icc lo hi)) :
    IntervalIntegrable (fun s => W2f s ^ k * F s) volume lo hi :=
  PW1.ii_sm Cut.lohi hF (meas_W2f.pow_const k) fun s => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_W2f s) k
theorem ii_W3 (k : ℕ) {F : ℝ → ℝ} (hF : ContinuousOn F (Icc lo hi)) :
    IntervalIntegrable (fun s => W3f s ^ k * F s) volume lo hi :=
  PW1.ii_sm Cut.lohi hF (meas_W3f.pow_const k) fun s => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_W3f s) k

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

section Fixed

variable (h : SAHypT S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ')
include h hlt hτ

/-- **The identity part on one piece.** -/
theorem piece_X {φ φd k1 k2 : ℝ → ℝ} (cφ : Continuous φ) (cφd : Continuous φd) (ck1 : Continuous k1)
    (ck2 : Continuous k2) (hφd : ∀ s, HasDerivAt φ (φd s) s) (hφ0 : ∀ s, 0 ≤ φ s) (hφa : φ lo = 0)
    (hφb : φ hi = 0) (hk : ∀ s, |φd s| ≤ √(φ s) * (k1 s + k2 s)) (hk1 : ∀ s, 0 ≤ k1 s) (hk2 : ∀ s, 0 ≤ k2 s) :
    √(∫ s in lo..hi, φ s * zJ B τ' τ 2 s ^ 4)
      ≤ 3 * √(∫ s in lo..hi, φ s * M1f s ^ 2 * zJ B τ' τ 3 s ^ 2)
        + √(∫ s in lo..hi, k1 s ^ 2 * M1f s ^ 2 * zJ B τ' τ 2 s ^ 2)
        + √(∫ s in lo..hi, k2 s ^ 2 * M1f s ^ 2 * zJ B τ' τ 2 s ^ 2) := by
  have z2 := PW0.cz h hlt hτ 2; have z3 := PW0.cz h hlt hτ 3
  have sφ : Continuous fun s => √(φ s) := Real.continuous_sqrt.comp cφ
  refine l4_X Cut.lohi (fun s _ => hφd s) cφ.continuousOn cφd.continuousOn hφ0 hφa hφb (PW0.cz h hlt hτ 1) z2 z3
    (fun s hs => PW0.dz h hlt hτ 1 hs) (fun s hs => PW0.dz h hlt hτ 2 hs) (fun s hs => PW1.hM1 h hlt hτ hs)
    PW1.M1f_nonneg (fun s _ => hk s) hk1 hk2 ?_ ?_ ?_ ?_ ?_ ?_
  · exact PW1.ii_conv (PW1.ii_M 2 (cφ.continuousOn.mul (z3.pow 2))) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply]; ring)
  · exact PW1.ii_conv (PW1.ii_M 1 ((cφ.continuousOn.mul (z2.pow 2)).mul z3.abs)) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply, Pi.abs_apply]; ring)
  · exact PW1.ii_conv (PW1.ii_M 2 (((ck1.pow 2).continuousOn).mul (z2.pow 2))) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply]; ring)
  · exact PW1.ii_conv (PW1.ii_M 1 ((sφ.continuousOn.mul ck1.continuousOn).mul (z2.abs.pow 3))) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply, Pi.abs_apply]; ring)
  · exact PW1.ii_conv (PW1.ii_M 2 (((ck2.pow 2).continuousOn).mul (z2.pow 2))) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply]; ring)
  · exact PW1.ii_conv (PW1.ii_M 1 ((sφ.continuousOn.mul ck2.continuousOn).mul (z2.abs.pow 3))) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply, Pi.abs_apply]; ring)

/-- Integrability of the class and allocation integrands of one piece (`k = 2, 3`). -/
theorem piece_ii2 {φ : ℝ → ℝ} (cφ : Continuous φ) :
    IntervalIntegrable (fun s => φ s * zJ B τ' τ 2 s ^ 4) volume lo hi ∧
      IntervalIntegrable (fun s => φ s * W2f s ^ 2 * zJ B τ' τ 2 s ^ 2) volume lo hi ∧
      IntervalIntegrable (fun s => φ s * W3f s ^ 2 * zJ B τ' τ 3 s ^ 2) volume lo hi ∧
      IntervalIntegrable (fun s => φ s * W2f s * (zJ B τ' τ 2 s ^ 2 * |zJ B τ' τ 2 s|)) volume lo hi ∧
      IntervalIntegrable (fun s => φ s * W3f s * (zJ B τ' τ 2 s ^ 2 * |zJ B τ' τ 3 s|)) volume lo hi := by
  have z2 := PW0.cz h hlt hτ 2; have z3 := PW0.cz h hlt hτ 3
  refine ⟨(cφ.continuousOn.mul (z2.pow 4)).intervalIntegrable_of_Icc Cut.lohi, ?_, ?_, ?_, ?_⟩
  · exact PW1.ii_conv (ii_W2 2 (cφ.continuousOn.mul (z2.pow 2))) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply]; ring)
  · exact PW1.ii_conv (ii_W3 2 (cφ.continuousOn.mul (z3.pow 2))) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply]; ring)
  · exact PW1.ii_conv (ii_W2 1 (cφ.continuousOn.mul ((z2.pow 2).mul z2.abs)))
      (fun s => by simp only [Pi.mul_apply, Pi.pow_apply, Pi.abs_apply]; ring)
  · exact PW1.ii_conv (ii_W3 1 (cφ.continuousOn.mul ((z2.pow 2).mul z3.abs)))
      (fun s => by simp only [Pi.mul_apply, Pi.pow_apply, Pi.abs_apply]; ring)

/-- Integrability of the `M1f` allocation integrands of one piece. -/
theorem piece_iiM {φ k1 : ℝ → ℝ} (cφ : Continuous φ) (ck1 : Continuous k1) :
    IntervalIntegrable (fun s => φ s * M1f s ^ 2 * zJ B τ' τ 3 s ^ 2) volume lo hi ∧
      IntervalIntegrable (fun s => k1 s ^ 2 * M1f s ^ 2 * zJ B τ' τ 2 s ^ 2) volume lo hi := by
  have z2 := PW0.cz h hlt hτ 2; have z3 := PW0.cz h hlt hτ 3
  refine ⟨?_, ?_⟩
  · exact PW1.ii_conv (PW1.ii_M 2 (cφ.continuousOn.mul (z3.pow 2))) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply]; ring)
  · exact PW1.ii_conv (PW1.ii_M 2 (((ck1.pow 2).continuousOn).mul (z2.pow 2))) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply]; ring)

end Fixed

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.C1.piece_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms piece_X
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.C1.piece_ii2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms piece_ii2

end CWFlow.Hairclip.Step3.SA.D1.PW2.C1
