import CWFlow.Hairclip.SAD1.PW1CutNum

/-!
# D1_L1 (unit D): the level-1 outer cutoff form, pointwise (pure real)

Records `writeup/lean_wp/D1_L1/` (`LOG_D.md`). New file. Chain `outer_L2.level_classes` at `j = 1` (direct, no
integration by parts; folds `|z₀| ≤ 331/500`, `|z₁| ≤ 583/500`, box `(1/2, 1, 81/500)`):

* `out1_pt`: `εω·cutQ1 ≤ εω(prof01 |z₀z₁| + prof11 z₁² + prof12 |z₁z₂| + prof22 z₂² + prof13 |z₁||z₃|)` in the basis `DO`
  (lists `c_F4_outer_1_*`).
* `kbound_o`, `fold_o`: helpers.
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW1

theorem kbound_o {K D A w C W : ℝ} (hK : 0 ≤ K) (hA : |A| ≤ C) (hw : |w| ≤ W) :
    K * (D * A * w) ≤ K * (|D| * C * W) := by
  have h := le_abs_self (D * A * w)
  rw [abs_mul, abs_mul] at h
  refine mul_le_mul_of_nonneg_left (h.trans ?_) hK
  have hC : 0 ≤ C := (abs_nonneg _).trans hA
  exact mul_le_mul (mul_le_mul_of_nonneg_left hA (abs_nonneg _)) hw (abs_nonneg _)
    (mul_nonneg (abs_nonneg _) hC)

theorem fold_o {c m M : ℝ} (hc : 0 ≤ c) (h : m ≤ M) : c * m ≤ c * M := mul_le_mul_of_nonneg_left h hc

/-- **The outer cutoff form at level 1, pointwise** (`K = εω`, `t = tout s`). -/
theorem out1_pt {t K a00 a01 a02 a10 a11 a12 a20 a21 z0 z1 z2 z3 : ℝ} (hK : 0 ≤ K)
    (h00 : |a00| ≤ dcO00) (h01 : |a01| ≤ dcO01) (h02 : |a02| ≤ dcO02 + dcOT02 * |z2|) (h10 : |a10| ≤ dcO10)
    (h11 : |a11| ≤ dcO11 + dcOT11 * |z2|) (h12 : |a12| ≤ dcO12 + dcOT12a * |z2| + dcOT12b * |z3|)
    (h20 : |a20| ≤ dcO20) (h21 : |a21| ≤ dcO21) (hz0 : |z0| ≤ 331 / 500) (hz1 : |z1| ≤ 583 / 500) :
    K * (NumD1.DO_1_0 t * (12 * a00 - 10 * a01 + 2 * a02) * (z0 * z1)
        + NumD1.DO_1_0 t * (-10 * a00 + 4 * a01 + 12 * a10 - 10 * a11 + 2 * a12) * z1 ^ 2
        + NumD1.DO_1_0 t * (2 * a00 - 2 * a10 + 2 * a11 + 4 * a20) * (z1 * z2)
        + NumD1.DO_2_0 t * (-2 * a10 - 6 * a20) * (z1 * z2) + NumD1.DO_3_0 t * (2 * a20) * (z1 * z2)
        + NumD1.DO_1_0 t * (-3 * a10 - 5 * a20 - a21) * z2 ^ 2 + NumD1.DO_2_0 t * (4 * a20) * z2 ^ 2)
      ≤ K * NumD1.prof NumD1.DO NumD1.c_F4_outer_1_cls01_sup_w t * |z0 * z1|
        + K * NumD1.prof NumD1.DO NumD1.c_F4_outer_1_cls11_sup_w t * z1 ^ 2
        + K * NumD1.prof NumD1.DO NumD1.c_F4_outer_1_cls12_sup_w t * |z1 * z2|
        + K * NumD1.prof NumD1.DO NumD1.c_F4_outer_1_cls22_sup_w t * z2 ^ 2
        + K * NumD1.prof NumD1.DO NumD1.c_F4_outer_1_cls13_sup_w2_over_Theta t * (|z1| * |z3|) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, n00, n01, n02, nT02, n10, n11, nT11, n12, nT12a, nT12b, n20, n21⟩ :=
    dc_nonneg
  set d10 := |NumD1.DO_1_0 t| with hd10
  set d20 := |NumD1.DO_2_0 t| with hd20
  set d30 := |NumD1.DO_3_0 t| with hd30
  set u := |z0|; set v := |z1|; set X := |z2|; set Y := |z3|
  have hu : 0 ≤ u := abs_nonneg _; have hv : 0 ≤ v := abs_nonneg _
  have hX : 0 ≤ X := abs_nonneg _; have hY : 0 ≤ Y := abs_nonneg _
  have g10 : 0 ≤ d10 := abs_nonneg _; have g20 : 0 ≤ d20 := abs_nonneg _; have g30 : 0 ≤ d30 := abs_nonneg _
  have a00l := abs_le.1 h00; have a01l := abs_le.1 h01; have a02l := abs_le.1 h02; have a10l := abs_le.1 h10
  have a11l := abs_le.1 h11; have a12l := abs_le.1 h12; have a20l := abs_le.1 h20; have a21l := abs_le.1 h21
  have e01 : |12 * a00 - 10 * a01 + 2 * a02| ≤ dcOc01 + 2 * dcOT02 * X := by
    unfold dcOc01; rw [abs_le]; constructor <;> linarith [a00l.1, a00l.2, a01l.1, a01l.2, a02l.1, a02l.2]
  have e11 : |-10 * a00 + 4 * a01 + 12 * a10 - 10 * a11 + 2 * a12|
      ≤ dcOc11 + (10 * dcOT11 + 2 * dcOT12a) * X + 2 * dcOT12b * Y := by
    unfold dcOc11; rw [abs_le]; constructor <;>
      linarith [a00l.1, a00l.2, a01l.1, a01l.2, a10l.1, a10l.2, a11l.1, a11l.2, a12l.1, a12l.2]
  have eP1 : |2 * a00 - 2 * a10 + 2 * a11 + 4 * a20| ≤ (2 * dcO00 + 2 * dcO10 + 2 * dcO11 + 4 * dcO20) + 2 * dcOT11 * X := by
    rw [abs_le]; constructor <;> linarith [a00l.1, a00l.2, a10l.1, a10l.2, a11l.1, a11l.2, a20l.1, a20l.2]
  have eP2 : |-2 * a10 - 6 * a20| ≤ 2 * dcO10 + 6 * dcO20 := by
    rw [abs_le]; constructor <;> linarith [a10l.1, a10l.2, a20l.1, a20l.2]
  have e2 : |2 * a20| ≤ 2 * dcO20 := by rw [abs_le]; constructor <;> linarith [a20l.1, a20l.2]
  have eT : |-3 * a10 - 5 * a20 - a21| ≤ 3 * dcO10 + 5 * dcO20 + dcO21 := by
    rw [abs_le]; constructor <;> linarith [a10l.1, a10l.2, a20l.1, a20l.2, a21l.1, a21l.2]
  have e4 : |4 * a20| ≤ 4 * dcO20 := by rw [abs_le]; constructor <;> linarith [a20l.1, a20l.2]
  have w01 : |z0 * z1| ≤ u * v := (abs_mul _ _).le
  have w11 : |z1 ^ 2| ≤ v ^ 2 := by rw [abs_pow]
  have w12 : |z1 * z2| ≤ v * X := (abs_mul _ _).le
  have w22 : |z2 ^ 2| ≤ X ^ 2 := by rw [abs_pow]
  have t1 := kbound_o (D := NumD1.DO_1_0 t) hK e01 w01
  have t2 := kbound_o (D := NumD1.DO_1_0 t) hK e11 w11
  have t3 := kbound_o (D := NumD1.DO_1_0 t) hK eP1 w12
  have t4 := kbound_o (D := NumD1.DO_2_0 t) hK eP2 w12
  have t5 := kbound_o (D := NumD1.DO_3_0 t) hK e2 w12
  have t6 := kbound_o (D := NumD1.DO_1_0 t) hK eT w22
  have t7 := kbound_o (D := NumD1.DO_2_0 t) hK e4 w22
  have fXuv : X * (u * v) ≤ (331 / 500) * (v * X) := by
    have := mul_le_mul_of_nonneg_left hz0 (mul_nonneg hX hv)
    calc X * (u * v) = X * v * u := by ring
      _ ≤ X * v * (331 / 500) := this
      _ = _ := by ring
  have fXvv : X * v ^ 2 ≤ (583 / 500) * (v * X) := by
    have := mul_le_mul_of_nonneg_left hz1 (mul_nonneg hX hv)
    calc X * v ^ 2 = X * v * v := by ring
      _ ≤ X * v * (583 / 500) := this
      _ = _ := by ring
  have fYvv : Y * v ^ 2 ≤ (583 / 500) * (v * Y) := by
    have := mul_le_mul_of_nonneg_left hz1 (mul_nonneg hY hv)
    calc Y * v ^ 2 = Y * v * v := by ring
      _ ≤ Y * v * (583 / 500) := this
      _ = _ := by ring
  have fXvX : X * (v * X) ≤ (583 / 500) * X ^ 2 := by
    have := mul_le_mul_of_nonneg_left hz1 (mul_nonneg hX hX)
    calc X * (v * X) = X * X * v := by ring
      _ ≤ X * X * (583 / 500) := this
      _ = _ := by ring
  have Kd : ∀ {d : ℝ}, 0 ≤ d → 0 ≤ K * d := fun hd => mul_nonneg hK hd
  have g2 := fold_o (mul_nonneg (Kd g10) nT02) fXuv
  have g3 := fold_o (mul_nonneg (Kd g10) nT11) fXvv
  have g4 := fold_o (mul_nonneg (Kd g10) nT12a) fXvv
  have g5 := fold_o (mul_nonneg (Kd g10) nT12b) fYvv
  have g6 := fold_o (mul_nonneg (Kd g10) nT11) fXvX
  have L1 := fold_o (mul_nonneg (Kd g10) (mul_nonneg hu hv)) dclit_o01
  have L2 := fold_o (mul_nonneg (Kd g10) (sq_nonneg v)) dclit_o11
  have L3 := fold_o (mul_nonneg (Kd g10) (mul_nonneg hv hX)) dclit_o12_10
  have L4 := fold_o (mul_nonneg (Kd g20) (mul_nonneg hv hX)) dclit_o12_20
  have L5 := fold_o (mul_nonneg (Kd g30) (mul_nonneg hv hX)) dclit_o12_30
  have L6 := fold_o (mul_nonneg (Kd g10) (sq_nonneg X)) dclit_o22_10
  have L7 := fold_o (mul_nonneg (Kd g20) (sq_nonneg X)) dclit_o22_20
  have L8 := fold_o (mul_nonneg (Kd g10) (mul_nonneg hv hY)) dclit_o13
  have p01 : NumD1.prof NumD1.DO NumD1.c_F4_outer_1_cls01_sup_w t = 1.1425636300402e1 * d10 + 0 := by
    simp [NumD1.prof, NumD1.c_F4_outer_1_cls01_sup_w, NumD1.DO, d10]
  have p11 : NumD1.prof NumD1.DO NumD1.c_F4_outer_1_cls11_sup_w t = 1.088745703877e2 * d10 + 0 := by
    simp [NumD1.prof, NumD1.c_F4_outer_1_cls11_sup_w, NumD1.DO, d10]
  have p12 : NumD1.prof NumD1.DO NumD1.c_F4_outer_1_cls12_sup_w t
      = 5.1607396375583e1 * d10 + (9.8173574133464e0 * d20 + (2.0000055804891e0 * d30 + 0)) := by
    simp [NumD1.prof, NumD1.c_F4_outer_1_cls12_sup_w, NumD1.DO, d10, d20, d30]
  have p22 : NumD1.prof NumD1.DO NumD1.c_F4_outer_1_cls22_sup_w t = 1.3582467256449e1 * d10 + (4.0000111609782e0 * d20 + 0) := by
    simp [NumD1.prof, NumD1.c_F4_outer_1_cls22_sup_w, NumD1.DO, d10, d20]
  have p13 : NumD1.prof NumD1.DO NumD1.c_F4_outer_1_cls13_sup_w2_over_Theta t = 1.8173581590581e0 * d10 + 0 := by
    simp [NumD1.prof, NumD1.c_F4_outer_1_cls13_sup_w2_over_Theta, NumD1.DO, d10]
  have sz1 : z1 ^ 2 = v ^ 2 := (sq_abs z1).symm
  have sz2 : z2 ^ 2 = X ^ 2 := (sq_abs z2).symm
  rw [sz1] at t2
  rw [sz2] at t6 t7
  rw [p01, p11, p12, p22, p13, abs_mul, abs_mul, sz1, sz2]
  linarith

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.out1_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms out1_pt

end CWFlow.Hairclip.Step3.SA.D1.PW1
