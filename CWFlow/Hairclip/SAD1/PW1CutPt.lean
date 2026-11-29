import CWFlow.Hairclip.SAD1.PW1CutNum

/-!
# D1_L1 (unit D): the level-1 cutoff terms, pointwise (pure real)

Records `writeup/lean_wp/D1_L1/` (`LOG_D.md`). New file.

* `kbound`: `K(D·A·w) ≤ K(|D|·C·W)` from `|A| ≤ C`, `|w| ≤ W`, `K ≥ 0`.
* `ramp1_pt` (chain `ramp_rep.level_terms`, mode J, `j = 1`): the ramp cutoff form of level 1 after the integration by
  parts of pair (1,2), `m ≤ 2` (`−½(εω c)′ z₁²`, derivative in the basis `DR`), with the `m = 3` monomial and the top pair
  kept, is `≤ εω(prof q₀ z₀² + prof q₁ z₁² + prof topJ z₂² + prof cls12 |z₁z₂| + prof cls13 |z₁||z₃|)`.
* `ramp1_young_pt`: class (1,3) by Young against `δ₁₃ a_min(0.05) Θ z₃²` (`Θ = εωS²` on the ramp).
* `out1_pt` (chain `outer_L2.level_classes`, `j = 1`, direct): the outer cutoff form is
  `≤ εω(prof01 |z₀z₁| + prof11 z₁² + prof12 |z₁z₂| + prof22 z₂² + prof13 |z₁||z₃|)`.
* `out1_young_pt`: class (1,3) by T3 against `δ a_o Θ z₃²` (`Θ = εω(1−S)²` on `O`).
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW1

theorem kbound {K D A w C W : ℝ} (hK : 0 ≤ K) (hA : |A| ≤ C) (hw : |w| ≤ W) :
    K * (D * A * w) ≤ K * (|D| * C * W) := by
  have h := le_abs_self (D * A * w)
  rw [abs_mul, abs_mul] at h
  refine mul_le_mul_of_nonneg_left (h.trans ?_) hK
  have hC : 0 ≤ C := (abs_nonneg _).trans hA
  exact mul_le_mul (mul_le_mul_of_nonneg_left hA (abs_nonneg _)) hw (abs_nonneg _)
    (mul_nonneg (abs_nonneg _) hC)

theorem fold_le {c m M : ℝ} (hc : 0 ≤ c) (h : m ≤ M) : c * m ≤ c * M := mul_le_mul_of_nonneg_left h hc

/-- **The ramp cutoff form at level 1, pointwise** (`K = εω`, `t = tin s`, box `(1/20, 9/10)`). -/
theorem ramp1_pt {t K a00 a01 a02 a10 a11 a12 a20 a21 z0 z1 z2 z3 : ℝ} (hK : 0 ≤ K)
    (h00 : |a00| ≤ dcR00) (h01 : |a01| ≤ dcR01) (h02 : |a02| ≤ dcR02 + dcRT02 * |z2|) (h10 : |a10| ≤ dcR10)
    (h11 : |a11| ≤ dcR11 + dcRT11 * |z2|) (h12 : |a12| ≤ dcR12 + dcRT12a * |z2| + dcRT12b * |z3|)
    (h20 : |a20| ≤ dcR20) (h21 : |a21| ≤ dcR21) (hz0 : |z0| ≤ 1 / 50) (hz1 : |z1| ≤ 9 / 10) :
    K * (NumD1.DR_1_0 t * (12 * a00 - 10 * a01 + 2 * a02) * (z0 * z1)
        + NumD1.DR_1_0 t * (-10 * a00 + 4 * a01 + 12 * a10 - 10 * a11 + 2 * a12) * z1 ^ 2
        + NumD1.DR_3_0 t * (2 * a20) * (z1 * z2)
        + NumD1.DR_1_0 t * (-3 * a10 - 5 * a20 - a21) * z2 ^ 2 + NumD1.DR_2_0 t * (4 * a20) * z2 ^ 2)
      + (-(1 / 2)) * (K * (NumD1.DR_1_1 t * (2 * a00 - 2 * a10 + 2 * a11 + 4 * a20)
          - 4 * NumD1.DR_1_0 t * (2 * a00 - 2 * a10 + 2 * a11 + 4 * a20)
          + NumD1.DR_1_0 t * (2 * a01 - 2 * a11 + 2 * a12 + 4 * a21)
          + NumD1.DR_2_1 t * (-2 * a10 - 6 * a20) - 4 * NumD1.DR_2_0 t * (-2 * a10 - 6 * a20)
          + NumD1.DR_2_0 t * (-2 * a11 - 6 * a21))) * z1 ^ 2
      ≤ K * NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_q_0_0 t * z0 ^ 2
        + K * NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_q_1_1 t * z1 ^ 2
        + K * NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_topJ_1 t * z2 ^ 2
        + K * NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_cls12_data_1_1 t * |z1 * z2|
        + K * NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_cls13_young_1 t * (|z1| * |z3|) := by
  obtain ⟨n00, n01, n02, nT02, n10, n11, nT11, n12, nT12a, nT12b, n20, n21, -⟩ := dc_nonneg
  set d10 := |NumD1.DR_1_0 t| with hd10
  set d11 := |NumD1.DR_1_1 t| with hd11
  set d20 := |NumD1.DR_2_0 t| with hd20
  set d21 := |NumD1.DR_2_1 t| with hd21
  set d30 := |NumD1.DR_3_0 t| with hd30
  set u := |z0|; set v := |z1|; set X := |z2|; set Y := |z3|
  have hu : 0 ≤ u := abs_nonneg _; have hv : 0 ≤ v := abs_nonneg _
  have hX : 0 ≤ X := abs_nonneg _; have hY : 0 ≤ Y := abs_nonneg _
  have g10 : 0 ≤ d10 := abs_nonneg _; have g11 : 0 ≤ d11 := abs_nonneg _; have g20 : 0 ≤ d20 := abs_nonneg _
  have g21 : 0 ≤ d21 := abs_nonneg _; have g30 : 0 ≤ d30 := abs_nonneg _
  have a00l := abs_le.1 h00; have a01l := abs_le.1 h01; have a02l := abs_le.1 h02; have a10l := abs_le.1 h10
  have a11l := abs_le.1 h11; have a12l := abs_le.1 h12; have a20l := abs_le.1 h20; have a21l := abs_le.1 h21
  -- the coefficient combinations
  have e01 : |12 * a00 - 10 * a01 + 2 * a02| ≤ dcRc01 + 2 * dcRT02 * X := by
    unfold dcRc01; rw [abs_le]; constructor <;> linarith [a00l.1, a00l.2, a01l.1, a01l.2, a02l.1, a02l.2]
  have e11 : |-10 * a00 + 4 * a01 + 12 * a10 - 10 * a11 + 2 * a12|
      ≤ dcRc11 + (10 * dcRT11 + 2 * dcRT12a) * X + 2 * dcRT12b * Y := by
    unfold dcRc11; rw [abs_le]; constructor <;>
      linarith [a00l.1, a00l.2, a01l.1, a01l.2, a10l.1, a10l.2, a11l.1, a11l.2, a12l.1, a12l.2]
  have eT : |-3 * a10 - 5 * a20 - a21| ≤ 3 * dcR10 + 5 * dcR20 + dcR21 := by
    rw [abs_le]; constructor <;> linarith [a10l.1, a10l.2, a20l.1, a20l.2, a21l.1, a21l.2]
  have e4 : |4 * a20| ≤ 4 * dcR20 := by rw [abs_le]; constructor <;> linarith [a20l.1, a20l.2]
  have e2 : |2 * a20| ≤ 2 * dcR20 := by rw [abs_le]; constructor <;> linarith [a20l.1, a20l.2]
  have eP1 : |2 * a00 - 2 * a10 + 2 * a11 + 4 * a20| ≤ dcRp1 + 2 * dcRT11 * X := by
    unfold dcRp1; rw [abs_le]; constructor <;>
      linarith [a00l.1, a00l.2, a10l.1, a10l.2, a11l.1, a11l.2, a20l.1, a20l.2]
  have eP2 : |-2 * a10 - 6 * a20| ≤ dcRp2 := by
    unfold dcRp2; rw [abs_le]; constructor <;> linarith [a10l.1, a10l.2, a20l.1, a20l.2]
  have eP1d : |2 * a01 - 2 * a11 + 2 * a12 + 4 * a21|
      ≤ dcRp1d + (2 * dcRT11 + 2 * dcRT12a) * X + 2 * dcRT12b * Y := by
    unfold dcRp1d; rw [abs_le]; constructor <;>
      linarith [a01l.1, a01l.2, a11l.1, a11l.2, a12l.1, a12l.2, a21l.1, a21l.2]
  have eP2d : |-2 * a11 - 6 * a21| ≤ dcRp2d + 2 * dcRT11 * X := by
    unfold dcRp2d; rw [abs_le]; constructor <;> linarith [a11l.1, a11l.2, a21l.1, a21l.2]
  -- the terms
  have w01 : |z0 * z1| ≤ u * v := (abs_mul _ _).le
  have w11 : |z1 ^ 2| ≤ v ^ 2 := by rw [abs_pow]
  have w12 : |z1 * z2| ≤ v * X := (abs_mul _ _).le
  have w22 : |z2 ^ 2| ≤ X ^ 2 := by rw [abs_pow]
  have t1 := kbound (D := NumD1.DR_1_0 t) hK e01 w01
  have t2 := kbound (D := NumD1.DR_1_0 t) hK e11 w11
  have t3 := kbound (D := NumD1.DR_3_0 t) hK e2 w12
  have t4 := kbound (D := NumD1.DR_1_0 t) hK eT w22
  have t5 := kbound (D := NumD1.DR_2_0 t) hK e4 w22
  -- the integration-by-parts term
  set P1 := 2 * a00 - 2 * a10 + 2 * a11 + 4 * a20
  set P2 := -2 * a10 - 6 * a20
  set P1d := 2 * a01 - 2 * a11 + 2 * a12 + 4 * a21
  set P2d := -2 * a11 - 6 * a21
  set W := NumD1.DR_1_1 t * P1 - 4 * NumD1.DR_1_0 t * P1 + NumD1.DR_1_0 t * P1d + NumD1.DR_2_1 t * P2
    - 4 * NumD1.DR_2_0 t * P2 + NumD1.DR_2_0 t * P2d
  have mabs : ∀ (c D P C : ℝ), 0 ≤ c → |P| ≤ C → |c * D * P| ≤ c * |D| * C := by
    intro c D P C hc hP
    rw [abs_mul, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hP (mul_nonneg hc (abs_nonneg _))
  have k1 := mabs 1 (NumD1.DR_1_1 t) P1 _ zero_le_one eP1
  have k2 := mabs 4 (NumD1.DR_1_0 t) P1 _ (by norm_num) eP1
  have k3 := mabs 1 (NumD1.DR_1_0 t) P1d _ zero_le_one eP1d
  have k4 := mabs 1 (NumD1.DR_2_1 t) P2 _ zero_le_one eP2
  have k5 := mabs 4 (NumD1.DR_2_0 t) P2 _ (by norm_num) eP2
  have k6 := mabs 1 (NumD1.DR_2_0 t) P2d _ zero_le_one eP2d
  simp only [one_mul] at k1 k3 k4 k6
  have hW : |W| ≤ d11 * (dcRp1 + 2 * dcRT11 * X) + 4 * d10 * (dcRp1 + 2 * dcRT11 * X)
      + d10 * (dcRp1d + (2 * dcRT11 + 2 * dcRT12a) * X + 2 * dcRT12b * Y) + d21 * dcRp2 + 4 * d20 * dcRp2
      + d20 * (dcRp2d + 2 * dcRT11 * X) := by
    have q1 := abs_sub (NumD1.DR_1_1 t * P1) (4 * NumD1.DR_1_0 t * P1)
    have q2 := abs_add_le (NumD1.DR_1_1 t * P1 - 4 * NumD1.DR_1_0 t * P1) (NumD1.DR_1_0 t * P1d)
    have q3 := abs_add_le (NumD1.DR_1_1 t * P1 - 4 * NumD1.DR_1_0 t * P1 + NumD1.DR_1_0 t * P1d) (NumD1.DR_2_1 t * P2)
    have q4 := abs_sub (NumD1.DR_1_1 t * P1 - 4 * NumD1.DR_1_0 t * P1 + NumD1.DR_1_0 t * P1d + NumD1.DR_2_1 t * P2)
      (4 * NumD1.DR_2_0 t * P2)
    have q5 := abs_add_le (NumD1.DR_1_1 t * P1 - 4 * NumD1.DR_1_0 t * P1 + NumD1.DR_1_0 t * P1d + NumD1.DR_2_1 t * P2
      - 4 * NumD1.DR_2_0 t * P2) (NumD1.DR_2_0 t * P2d)
    have e1 : |NumD1.DR_1_1 t * P1| = |1 * NumD1.DR_1_1 t * P1| := by rw [one_mul]
    have e3 : |NumD1.DR_1_0 t * P1d| = |1 * NumD1.DR_1_0 t * P1d| := by rw [one_mul]
    have e4' : |NumD1.DR_2_1 t * P2| = |1 * NumD1.DR_2_1 t * P2| := by rw [one_mul]
    have e6 : |NumD1.DR_2_0 t * P2d| = |1 * NumD1.DR_2_0 t * P2d| := by rw [one_mul]
    have k1' : |NumD1.DR_1_1 t * P1| ≤ d11 * (dcRp1 + 2 * dcRT11 * X) := by rw [e1]; simpa using k1
    have k3' : |NumD1.DR_1_0 t * P1d| ≤ d10 * (dcRp1d + (2 * dcRT11 + 2 * dcRT12a) * X + 2 * dcRT12b * Y) := by
      rw [e3]; simpa using k3
    have k4' : |NumD1.DR_2_1 t * P2| ≤ d21 * dcRp2 := by rw [e4']; simpa using k4
    have k6' : |NumD1.DR_2_0 t * P2d| ≤ d20 * (dcRp2d + 2 * dcRT11 * X) := by rw [e6]; simpa using k6
    linarith
  have tW : (-(1 / 2)) * (K * W) * z1 ^ 2
      ≤ (1 / 2) * K * (d11 * (dcRp1 + 2 * dcRT11 * X) + 4 * d10 * (dcRp1 + 2 * dcRT11 * X)
        + d10 * (dcRp1d + (2 * dcRT11 + 2 * dcRT12a) * X + 2 * dcRT12b * Y) + d21 * dcRp2 + 4 * d20 * dcRp2
        + d20 * (dcRp2d + 2 * dcRT11 * X)) * v ^ 2 := by
    have hv2 : z1 ^ 2 = v ^ 2 := (sq_abs z1).symm
    rw [hv2]
    have hK2 : 0 ≤ (1 / 2) * K * v ^ 2 := mul_nonneg (mul_nonneg (by norm_num) hK) (sq_nonneg v)
    have h1 : (-(1 / 2)) * (K * W) * v ^ 2 = (1 / 2) * K * v ^ 2 * (-W) := by ring
    have h2 := mul_le_mul_of_nonneg_left ((neg_le_abs W).trans hW) hK2
    rw [h1]; refine h2.trans (le_of_eq ?_); ring
  -- folds
  have fuv : u * v ≤ (u ^ 2 + v ^ 2) / 2 := by have := sq_nonneg (u - v); linarith
  have fXuv : X * (u * v) ≤ (1 / 50) * (v * X) := by
    have := mul_le_mul_of_nonneg_left hz0 (mul_nonneg hX hv)
    calc X * (u * v) = X * v * u := by ring
      _ ≤ X * v * (1 / 50) := this
      _ = _ := by ring
  have fXvv : X * v ^ 2 ≤ (9 / 10) * (v * X) := by
    have := mul_le_mul_of_nonneg_left hz1 (mul_nonneg hX hv)
    calc X * v ^ 2 = X * v * v := by ring
      _ ≤ X * v * (9 / 10) := this
      _ = _ := by ring
  have fYvv : Y * v ^ 2 ≤ (9 / 10) * (v * Y) := by
    have := mul_le_mul_of_nonneg_left hz1 (mul_nonneg hY hv)
    calc Y * v ^ 2 = Y * v * v := by ring
      _ ≤ Y * v * (9 / 10) := this
      _ = _ := by ring
  have Kd : ∀ {d : ℝ}, 0 ≤ d → 0 ≤ K * d := fun hd => mul_nonneg hK hd
  have hc01 : 0 ≤ dcRc01 := by unfold dcRc01; positivity
  have g1 := fold_le (mul_nonneg (Kd g10) hc01) fuv
  have g2 := fold_le (mul_nonneg (Kd g10) nT02) fXuv
  have g3 := fold_le (mul_nonneg (Kd g10) nT11) fXvv
  have g4 := fold_le (mul_nonneg (Kd g10) nT12a) fXvv
  have g5 := fold_le (mul_nonneg (Kd g10) nT12b) fYvv
  have g6 := fold_le (mul_nonneg (Kd g11) nT11) fXvv
  have g7 := fold_le (mul_nonneg (Kd g20) nT11) fXvv
  -- the literals
  have L1 := fold_le (mul_nonneg (Kd g10) (sq_nonneg u)) dclit_q10
  have L2 := fold_le (mul_nonneg (Kd g10) (sq_nonneg v)) dclit_q11_10
  have L3 := fold_le (mul_nonneg (Kd g11) (sq_nonneg v)) dclit_q11_11
  have L4 := fold_le (mul_nonneg (Kd g20) (sq_nonneg v)) dclit_q11_20
  have L5 := fold_le (mul_nonneg (Kd g21) (sq_nonneg v)) dclit_q11_21
  have L6 := fold_le (mul_nonneg (Kd g10) (sq_nonneg X)) dclit_top10
  have L7 := fold_le (mul_nonneg (Kd g20) (sq_nonneg X)) dclit_top20
  have L8 := fold_le (mul_nonneg (Kd g10) (mul_nonneg hv hX)) dclit_c12_10
  have L9 := fold_le (mul_nonneg (Kd g11) (mul_nonneg hv hX)) dclit_c12_11
  have L10 := fold_le (mul_nonneg (Kd g20) (mul_nonneg hv hX)) dclit_c12_11
  have L11 := fold_le (mul_nonneg (Kd g30) (mul_nonneg hv hX)) dclit_c12_30
  have L12 := fold_le (mul_nonneg (Kd g10) (mul_nonneg hv hY)) dclit_c13_10
  -- the profiles
  have pq0 : NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_q_0_0 t = 3.7211798952064e-1 * d10 + 0 := by
    simp [NumD1.prof, NumD1.c_F2_ramp_1_q_0_0, NumD1.DR, d10]
  have pq1 : NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_q_1_1 t
      = 8.6772425309956e1 * d10 + (5.9123678479656e0 * d11 + (1.9865121624625e1 * d20 + (4.1416268642245e0 * d21 + 0))) := by
    simp [NumD1.prof, NumD1.c_F2_ramp_1_q_1_1, NumD1.DR, d10, d11, d20, d21]
  have ptp : NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_topJ_1 t = 8.6035461078878e0 * d10 + (4.0000001111142e0 * d20 + 0) := by
    simp [NumD1.prof, NumD1.c_F2_ramp_1_topJ_1, NumD1.DR, d10, d20]
  have p12 : NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_cls12_data_1_1 t
      = 2.4831431397429e1 * d10 + (1.3399921974634e-1 * d11 + (1.3399921974634e-1 * d20 + (2.0000000555571e0 * d30 + 0))) := by
    simp [NumD1.prof, NumD1.c_F2_ramp_1_cls12_data_1_1, NumD1.DR, d10, d11, d20, d30]
  have p13 : NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_cls13_young_1 t = 4.0199765923902e-1 * d10 + 0 := by
    simp [NumD1.prof, NumD1.c_F2_ramp_1_cls13_young_1, NumD1.DR, d10]
  have sz0 : z0 ^ 2 = u ^ 2 := (sq_abs z0).symm
  have sz1 : z1 ^ 2 = v ^ 2 := (sq_abs z1).symm
  have sz2 : z2 ^ 2 = X ^ 2 := (sq_abs z2).symm
  rw [sz1] at t2 tW
  rw [sz2] at t4 t5
  rw [pq0, pq1, ptp, p12, p13, abs_mul, sz0, sz1, sz2]
  linarith

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.kbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms kbound
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.ramp1_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ramp1_pt

end CWFlow.Hairclip.Step3.SA.D1.PW1
