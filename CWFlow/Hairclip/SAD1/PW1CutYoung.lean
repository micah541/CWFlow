import CWFlow.Hairclip.SAD1.PW1CutNum

/-!
# D1_L1 (unit D): the Young steps of class (1,3) (ramp and outer annulus), pointwise

Records `writeup/lean_wp/D1_L1/` (`LOG_D.md`). New file.

* `ramp1_young_pt`: `εω·prof13·|z₁||z₃| ≤ δ₁₃ a_r (εωS²) z₃² + K_y13 ((prof D3R/(10−15t+6t²))²εω) z₁²`
  (`Θ = εωS²` on the ramp; `prof DR = t³ prof D3R`, `S = t³(10−15t+6t²)`; chain `ramp_rep` 'young').
* `out1_young_pt`: `εω·prof13·|z₁||z₃| ≤ δ a_o (εω(1−S)²) z₃² + (4δa_o)⁻¹ ((prof DO/(1−S))²εω) z₁²` for `t < 1`
  (T3 of `outer_L2.py`).
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW1

theorem ramp1_young_pt {t K z1 z3 : ℝ} (ht : 0 ≤ t) (hK : 0 < K) :
    K * NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_cls13_young_1 t * (|z1| * |z3|)
      ≤ Asm1.delta13 * Asm0.aminR * (K * LemmaO.sPoly t ^ 2) * z3 ^ 2
        + Asm1.Ky13 * ((NumD1.prof NumD1.D3R NumD1.c_F2_ramp_1_cls13_young_1 t
          / (10 - 15 * t + 6 * t ^ 2)) ^ 2 * K) * z1 ^ 2 := by
  have hq := Asm0.quad_pos t
  set R := NumD1.prof NumD1.D3R NumD1.c_F2_ramp_1_cls13_young_1 t / (10 - 15 * t + 6 * t ^ 2)
  have hl : ∀ c ∈ NumD1.c_F2_ramp_1_cls13_young_1, (c.1 = 1 ∧ c.2.1 = 0) ∨ (c.1 = 2 ∧ c.2.1 = 0) := by
    intro c hc; simp [NumD1.c_F2_ramp_1_cls13_young_1] at hc; simp [hc]
  have hpe := NumD1.prof_DR_eq hl ht
  have hS : LemmaO.sPoly t = t ^ 3 * (10 - 15 * t + 6 * t ^ 2) := NumD1.sPoly_eq t
  have hprof : NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_cls13_young_1 t = LemmaO.sPoly t * R := by
    rw [hpe, hS]; unfold R; rw [mul_assoc, mul_div_cancel₀ _ hq.ne']
  have hS0 : 0 ≤ LemmaO.sPoly t := by rw [hS]; positivity
  have hd : 0 < Asm1.delta13 * Asm0.aminR * K := by unfold Asm1.delta13 Asm0.aminR; positivity
  have hy := PW0.young_abs (w := K * R) (x := z1) (y := LemmaO.sPoly t * z3) hd
  rw [abs_mul (LemmaO.sPoly t), abs_of_nonneg hS0] at hy
  rw [hprof]
  have e1 : K * (LemmaO.sPoly t * R) * (|z1| * |z3|) = K * R * (|z1| * (LemmaO.sPoly t * |z3|)) := by ring
  have e2 : (K * R) ^ 2 / (4 * (Asm1.delta13 * Asm0.aminR * K)) = Asm1.Ky13 * (R ^ 2 * K) := by
    unfold Asm1.Ky13; field_simp; try ring
  rw [e1]
  refine hy.trans (le_of_eq ?_)
  rw [e2]; try ring

/-- The outer Young parameter `δ = 0.24975` (`outer_L2.json` `res.1` class (1,3) `delta`, exact). -/
def dlO13 : ℝ := 249750000 / 10 ^ 9

theorem out1_young_pt {t K z1 z3 : ℝ} (ht : t < 1) (hK : 0 < K) :
    K * NumD1.prof NumD1.DO NumD1.c_F4_outer_1_cls13_sup_w2_over_Theta t * (|z1| * |z3|)
      ≤ dlO13 * PW0.aO * (K * (1 - LemmaO.sPoly t) ^ 2) * z3 ^ 2
        + 1 / (4 * dlO13 * PW0.aO) * ((NumD1.prof NumD1.DO NumD1.c_F4_outer_1_cls13_sup_w2_over_Theta t
          / (1 - LemmaO.sPoly t)) ^ 2 * K) * z1 ^ 2 := by
  have h1 : 0 < 1 - LemmaO.sPoly t := by
    rw [NumD1.one_sub_sPoly_eq]
    have : 0 < 1 - t := by linarith
    have : 0 < 1 + 3 * t + 6 * t ^ 2 := by nlinarith [sq_nonneg (t + 1 / 4)]
    positivity
  set R := NumD1.prof NumD1.DO NumD1.c_F4_outer_1_cls13_sup_w2_over_Theta t / (1 - LemmaO.sPoly t)
  have hprof : NumD1.prof NumD1.DO NumD1.c_F4_outer_1_cls13_sup_w2_over_Theta t = (1 - LemmaO.sPoly t) * R := by
    unfold R; rw [mul_div_cancel₀ _ h1.ne']
  have hd : 0 < dlO13 * PW0.aO * K := by unfold dlO13 PW0.aO; positivity
  have hy := PW0.young_abs (w := K * R) (x := z1) (y := (1 - LemmaO.sPoly t) * z3) hd
  rw [abs_mul (1 - LemmaO.sPoly t), abs_of_pos h1] at hy
  rw [hprof]
  have e1 : K * ((1 - LemmaO.sPoly t) * R) * (|z1| * |z3|) = K * R * (|z1| * ((1 - LemmaO.sPoly t) * |z3|)) := by ring
  have e2 : (K * R) ^ 2 / (4 * (dlO13 * PW0.aO * K)) = 1 / (4 * dlO13 * PW0.aO) * (R ^ 2 * K) := by
    field_simp; try ring
  rw [e1]
  refine hy.trans (le_of_eq ?_)
  rw [e2]; try ring

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.ramp1_young_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ramp1_young_pt
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.out1_young_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms out1_young_pt

end CWFlow.Hairclip.Step3.SA.D1.PW1
