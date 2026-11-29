import CWFlow.Hairclip.SAD1.PW2S33Piece

/-!
# D1_L2 fork C2: **`S33Spec LS2 LS3 LSU fw of`** (the localised S33 identity at level 2)

Records `writeup/lean_wp/D1_L2/` (`LOG_C2.md`). New file. `Θ Wsf ≤ Θχ₁w₁ + Θχ₂w₂` (`Wsf_le`), the two pieces
`piece` bounds (`s33_gen`, `pieceX`, feet `PW1.foot1/foot2`, cubic terms `cub1/cub2`, allocation `alloc1/alloc2`), and the
density identity `Θ(LS2 z₂² + LS3 z₃² + LSU z₄²) = Σ (constant)·(piece integrand)` (`dens_eq`).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW2.C2

open LemmaO (sstep sstep1 sstep2)
open PW0 (Th K0 aO)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700
local notation "l28" => Real.log 28
local notation "l350" => Real.log 350

theorem int_add8 {f1 f2 f3 f4 f5 f6 f7 f8 : ℝ → ℝ} {a b c1 c2 c3 c4 c5 c6 c7 c8 : ℝ}
    (i1 : IntervalIntegrable f1 volume a b) (i2 : IntervalIntegrable f2 volume a b)
    (i3 : IntervalIntegrable f3 volume a b) (i4 : IntervalIntegrable f4 volume a b)
    (i5 : IntervalIntegrable f5 volume a b) (i6 : IntervalIntegrable f6 volume a b)
    (i7 : IntervalIntegrable f7 volume a b) (i8 : IntervalIntegrable f8 volume a b) :
    (∫ s in a..b, (c1 * f1 s + c2 * f2 s + c3 * f3 s + c4 * f4 s + c5 * f5 s + c6 * f6 s + c7 * f7 s + c8 * f8 s))
      = c1 * (∫ s in a..b, f1 s) + c2 * (∫ s in a..b, f2 s) + c3 * (∫ s in a..b, f3 s) + c4 * (∫ s in a..b, f4 s)
        + c5 * (∫ s in a..b, f5 s) + c6 * (∫ s in a..b, f6 s) + c7 * (∫ s in a..b, f7 s)
        + c8 * (∫ s in a..b, f8 s) := by
  have j1 := i1.const_mul c1; have j2 := i2.const_mul c2; have j3 := i3.const_mul c3
  have j4 := i4.const_mul c4; have j5 := i5.const_mul c5; have j6 := i6.const_mul c6
  have j7 := i7.const_mul c7; have j8 := i8.const_mul c8
  rw [intervalIntegral.integral_add ((((((j1.add j2).add j3).add j4).add j5).add j6).add j7) j8,
    intervalIntegral.integral_add (((((j1.add j2).add j3).add j4).add j5).add j6) j7,
    intervalIntegral.integral_add ((((j1.add j2).add j3).add j4).add j5) j6,
    intervalIntegral.integral_add (((j1.add j2).add j3).add j4) j5,
    intervalIntegral.integral_add ((j1.add j2).add j3) j4, intervalIntegral.integral_add (j1.add j2) j3,
    intervalIntegral.integral_add j1 j2]
  simp only [intervalIntegral.integral_const_mul]

theorem sqTh (s g : ℝ) : (√(Th s) * g) ^ 2 = Th s * g ^ 2 := by rw [mul_pow, Real.sq_sqrt (PW0.Th_nonneg s)]

/-- **The density identity.** -/
theorem dens_eq (s z2 z3 z4 : ℝ) :
    Th s * (LS2 s * z2 ^ 2 + LS3 s * z3 ^ 2 + LSU s * z4 ^ 2)
      = KG1 * ((√(Th s) * gs1 s) ^ 2 * z3 ^ 2) + KQ1 * (PW1.phi1 s * PW1.M1f s ^ 2 * z3 ^ 2)
        + KR1 * (PW1.k11 s ^ 2 * PW1.M1f s ^ 2 * z2 ^ 2) + KU1 * (PW1.phi1 s * w1 s ^ 2 * z4 ^ 2)
        + KG2 * ((√(Th s) * gs2 s) ^ 2 * z3 ^ 2) + (KQ2 + cHs3 / 2 * muHs3 / Z1 ^ 2) * (PW1.phi2 s * PW1.M1f s ^ 2 * z3 ^ 2)
        + (KR2 + cHs2 / 2 * muHs2 / (25 * Z1 ^ 2)) * (PW1.k12 s ^ 2 * PW1.M1f s ^ 2 * z2 ^ 2)
        + KU2 * (PW1.phi2 s * w2 s ^ 2 * z4 ^ 2) := by
  rw [sqTh, sqTh]
  unfold PW1.k11 PW1.k12
  rw [sqTh, sqTh]
  unfold LS2 LS3 LSU PW1.phi1 PW1.phi2 PW1.chi1 PW1.chi2 PW1.g1 PW1.g2 cc ss qq
  rw [← sq_abs (Real.cos (PW1.th s)), ← sq_abs (Real.sin (PW1.th s))]
  have := Z1_pos.ne'
  field_simp
  ring

theorem meas_Wsf : Measurable Wsf := by
  unfold Wsf
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Iio (measurable_const.add (measurable_const.mul
      (PW1.cont_sstep.comp cont_t5060).measurable))
      (Measurable.ite measurableSet_Iio measurable_const measurable_const))

theorem Wsf_bd (s : ℝ) : |Wsf s| ≤ WsO := by
  have h0 := WsC_pos; have h1 := WsC_le_WsS; have h2 := WsS_le_WsO
  unfold Wsf
  split_ifs
  · rw [abs_of_pos h0]; linarith
  · have a := LemmaO.sstep_nonneg (t5060 s); have b := LemmaO.sstep_le_one (t5060 s)
    rw [abs_of_nonneg (by nlinarith)]; nlinarith
  · rw [abs_of_pos (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

/-- **Unit C2: the localised S33 identity with its allocation (level 2).** -/
theorem s33Spec_holds : S33Spec LS2 LS3 LSU fw of := by
  intro S D B τ' N2 h hN hN2 hlt τ hτ
  have hab := Cut.lohi
  have z2 := PW0.cz h hlt hτ 2; have z3 := PW0.cz h hlt hτ 3; have z4 := PW0.cz h hlt hτ 4
  have d2 : ∀ s ∈ Ioo lo hi, HasDerivAt (zJ B τ' τ 2) (zJ B τ' τ 3 s) s := fun s hs => PW0.dz h hlt hτ 2 hs
  have d3 : ∀ s ∈ Ioo lo hi, HasDerivAt (zJ B τ' τ 3) (zJ B τ' τ 4 s) s := fun s hs => PW0.dz h hlt hτ 3 hs
  have sT : Continuous fun s => √(Th s) := Real.continuous_sqrt.comp PW0.continuous_Th
  -- piece 1
  have G1 := s33_gen (E := ∅) hab Set.countable_empty PW1.cont_phi1 PW1.cont_phi1d PW1.hasDerivAt_phi1
    PW1.phi1_nonneg phi1_lo phi1_hi cont_w1 w1_nonneg (fun s _ => hasDerivAt_w1 s)
    cont_wd1.measurable wd1_le cont_F1 cont_Fd1 hasDerivAt_F1 F1_lo F1_hi sT (fun s => Real.sqrt_nonneg _)
    cont_gs1.measurable gs1_le gs1_nonneg (fun s _ => hA1 s) z2 z3 z4 d2 d3
  have X1 := pieceX h hlt hτ PW1.cont_phi1 PW1.cont_phi1d PW1.cont_k11 PW1.cont_k21 PW1.hasDerivAt_phi1
    PW1.phi1_nonneg phi1_lo phi1_hi PW1.hk1_bound PW1.k11_nonneg PW1.k21_nonneg
  have Ft1 := PW1.foot1 h hlt hτ
  have C1 := cub1 h hlt hτ hN2
  -- piece 2
  have G2 := s33_gen (E := E2) hab E2_countable PW1.cont_phi2 PW1.cont_phi2d PW1.hasDerivAt_phi2
    PW1.phi2_nonneg phi2_lo phi2_hi cont_w2 w2_nonneg (fun s hs => hasDerivAt_w2 hs.2)
    meas_wd2 wd2_le cont_F2 cont_Fd2 hasDerivAt_F2 F2_lo F2_hi sT (fun s => Real.sqrt_nonneg _)
    meas_gs2 gs2_le gs2_nonneg (fun s _ => hA2 s) z2 z3 z4 d2 d3
  have X2 := pieceX h hlt hτ PW1.cont_phi2 PW1.cont_phi2d PW1.cont_k12 PW1.cont_k22 PW1.hasDerivAt_phi2
    PW1.phi2_nonneg phi2_lo phi2_hi PW1.hk2_bound PW1.k12_nonneg PW1.k22_nonneg
  have Ft2 := PW1.foot2 h hlt hτ hN
  have C2 := cub2 h hlt hτ hN2
  have hN0 := N2_nonneg h hlt hτ
  -- the integrals
  set J := ∫ s in lo..l28, NumD1.epsOmY (Real.exp s) * zJ B τ' τ 2 s ^ 2
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg PW0.lo_lt_l28.le fun s _ =>
    mul_nonneg (Asm0.epsOmY_nonneg (Real.exp_pos s)) (sq_nonneg _)
  set Xa := ∫ s in lo..hi, PW1.phi1 s * zJ B τ' τ 2 s ^ 4
  set Ga := ∫ s in lo..hi, (√(Th s) * gs1 s) ^ 2 * zJ B τ' τ 3 s ^ 2
  set Za := ∫ s in lo..hi, PW1.phi1 s * w1 s ^ 2 * zJ B τ' τ 4 s ^ 2
  set Qa := ∫ s in lo..hi, PW1.phi1 s * PW1.M1f s ^ 2 * zJ B τ' τ 3 s ^ 2
  set Ra := ∫ s in lo..hi, PW1.k11 s ^ 2 * PW1.M1f s ^ 2 * zJ B τ' τ 2 s ^ 2
  set Fa := ∫ s in lo..hi, PW1.k21 s ^ 2 * PW1.M1f s ^ 2 * zJ B τ' τ 2 s ^ 2
  set Xb := ∫ s in lo..hi, PW1.phi2 s * zJ B τ' τ 2 s ^ 4
  set Gb := ∫ s in lo..hi, (√(Th s) * gs2 s) ^ 2 * zJ B τ' τ 3 s ^ 2
  set Zb := ∫ s in lo..hi, PW1.phi2 s * w2 s ^ 2 * zJ B τ' τ 4 s ^ 2
  set Qb := ∫ s in lo..hi, PW1.phi2 s * PW1.M1f s ^ 2 * zJ B τ' τ 3 s ^ 2
  set Rb := ∫ s in lo..hi, PW1.k12 s ^ 2 * PW1.M1f s ^ 2 * zJ B τ' τ 2 s ^ 2
  set Fb := ∫ s in lo..hi, PW1.k22 s ^ 2 * PW1.M1f s ^ 2 * zJ B τ' τ 2 s ^ 2
  have nn : ∀ {f : ℝ → ℝ}, (∀ s, 0 ≤ f s) → 0 ≤ ∫ s in lo..hi, f s := fun hf => nnI hab hf
  have hGa : 0 ≤ Ga := nn fun s => by positivity
  have hZa : 0 ≤ Za := nn fun s => mul_nonneg (mul_nonneg (PW1.phi1_nonneg s) (sq_nonneg _)) (sq_nonneg _)
  have hQa : 0 ≤ Qa := nn fun s => mul_nonneg (mul_nonneg (PW1.phi1_nonneg s) (sq_nonneg _)) (sq_nonneg _)
  have hRa : 0 ≤ Ra := nn fun s => by positivity
  have hGb : 0 ≤ Gb := nn fun s => by positivity
  have hZb : 0 ≤ Zb := nn fun s => mul_nonneg (mul_nonneg (PW1.phi2_nonneg s) (sq_nonneg _)) (sq_nonneg _)
  have hQb : 0 ≤ Qb := nn fun s => mul_nonneg (mul_nonneg (PW1.phi2_nonneg s) (sq_nonneg _)) (sq_nonneg _)
  have hRb : 0 ≤ Rb := nn fun s => by positivity
  -- feet
  have hf1 : √Fa ≤ 2 * cfS * √J := by
    have := Real.sqrt_le_sqrt Ft1
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq PW1.cf_pos.le] at this
    have e : PW1.cf = 2 * cfS := by unfold PW1.cf cfS; ring
    rw [e] at this; exact this
  have hf2 : √Fb ≤ Z1 * √PW1.HFl * √(N2 2) := by
    have := Real.sqrt_le_sqrt Ft2
    rw [Real.sqrt_mul (mul_nonneg (sq_nonneg _) HFl_pos.le), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by unfold PW1.Z1o; norm_num)] at this
    have e : PW1.Z1o = Z1 := by unfold PW1.Z1o Z1; norm_num
    rw [e] at this; exact this
  have A1 := alloc1 (Real.sqrt_nonneg Xa) (Real.sqrt_nonneg Qa) (Real.sqrt_nonneg Ra) (Real.sqrt_nonneg Ga)
    (Real.sqrt_nonneg Za) hJ X1 hf1
  have A2 := alloc2 (Real.sqrt_nonneg Xb) (Real.sqrt_nonneg Qb) (Real.sqrt_nonneg Rb) (Real.sqrt_nonneg Gb)
    (Real.sqrt_nonneg Zb) hN0 X2 hf2
  rw [Real.sq_sqrt hGa, Real.sq_sqrt hQa, Real.sq_sqrt hRa, Real.sq_sqrt hZa] at A1
  rw [Real.sq_sqrt hGb, Real.sq_sqrt hQb, Real.sq_sqrt hRb, Real.sq_sqrt hZb] at A2
  -- the class split
  set Y : ℝ → ℝ := fun s => |zJ B τ' τ 2 s| * zJ B τ' τ 3 s ^ 2 with hY
  have cY : ContinuousOn Y (Icc lo hi) := z2.abs.mul (z3.pow 2)
  have iL : IntervalIntegrable (fun s => Th s * (Wsf s * Y s)) volume lo hi := by
    have := PW1.ii_sm (F := fun s => Th s * Y s) hab (PW0.continuous_Th.continuousOn.mul cY) meas_Wsf Wsf_bd
    exact this.congr fun s _ => by ring
  have i1 : IntervalIntegrable (fun s => PW1.phi1 s * w1 s * Y s) volume lo hi :=
    ((PW1.cont_phi1.mul cont_w1).continuousOn.mul cY).intervalIntegrable_of_Icc hab
  have i2 : IntervalIntegrable (fun s => PW1.phi2 s * w2 s * Y s) volume lo hi :=
    ((PW1.cont_phi2.mul cont_w2).continuousOn.mul cY).intervalIntegrable_of_Icc hab
  have hL : (∫ s in lo..hi, Th s * (Wsf s * Y s))
      ≤ (∫ s in lo..hi, PW1.phi1 s * w1 s * Y s) + ∫ s in lo..hi, PW1.phi2 s * w2 s * Y s := by
    rw [← intervalIntegral.integral_add i1 i2]
    refine intervalIntegral.integral_mono_on hab iL (i1.add i2) fun s _ => ?_
    have hW := Wsf_le s
    have hY0 : 0 ≤ Th s * Y s := mul_nonneg (PW0.Th_nonneg s) (by simp only [hY]; positivity)
    have := mul_le_mul_of_nonneg_left hW hY0
    unfold PW1.phi1 PW1.phi2
    calc Th s * (Wsf s * Y s) = Th s * Y s * Wsf s := by ring
      _ ≤ Th s * Y s * (PW1.chi1 s * w1 s + PW1.chi2 s * w2 s) := this
      _ = _ := by ring
  -- the density integral
  have t1 : IntervalIntegrable (fun s => (√(Th s) * gs1 s) ^ 2 * zJ B τ' τ 3 s ^ 2) volume lo hi :=
    (by have := cont_gs1; fun_prop : ContinuousOn (fun s => (√(Th s) * gs1 s) ^ 2 * zJ B τ' τ 3 s ^ 2) (Icc lo hi)).intervalIntegrable_of_Icc hab
  have t2 : IntervalIntegrable (fun s => PW1.phi1 s * PW1.M1f s ^ 2 * zJ B τ' τ 3 s ^ 2) volume lo hi :=
    PW1.ii_conv (PW1.ii_M 2 (PW1.cont_phi1.continuousOn.mul (z3.pow 2))) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply]; ring)
  have t3 : IntervalIntegrable (fun s => PW1.k11 s ^ 2 * PW1.M1f s ^ 2 * zJ B τ' τ 2 s ^ 2) volume lo hi :=
    PW1.ii_conv (PW1.ii_M 2 ((PW1.cont_k11.pow 2).continuousOn.mul (z2.pow 2))) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply]; ring)
  have t4 : IntervalIntegrable (fun s => PW1.phi1 s * w1 s ^ 2 * zJ B τ' τ 4 s ^ 2) volume lo hi :=
    (by have := cont_w1; have := PW1.cont_phi1; fun_prop : ContinuousOn (fun s => PW1.phi1 s * w1 s ^ 2 * zJ B τ' τ 4 s ^ 2) (Icc lo hi)).intervalIntegrable_of_Icc hab
  have t5 : IntervalIntegrable (fun s => (√(Th s) * gs2 s) ^ 2 * zJ B τ' τ 3 s ^ 2) volume lo hi := by
    have := PW1.ii_sm (F := fun s => (√(Th s)) ^ 2 * zJ B τ' τ 3 s ^ 2) hab ((sT.continuousOn.pow 2).mul (z3.pow 2)) (meas_gs2.pow_const 2)
      (fun s => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (gs2_le s) 2)
    exact this.congr fun s _ => by ring
  have t6 : IntervalIntegrable (fun s => PW1.phi2 s * PW1.M1f s ^ 2 * zJ B τ' τ 3 s ^ 2) volume lo hi :=
    PW1.ii_conv (PW1.ii_M 2 (PW1.cont_phi2.continuousOn.mul (z3.pow 2))) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply]; ring)
  have t7 : IntervalIntegrable (fun s => PW1.k12 s ^ 2 * PW1.M1f s ^ 2 * zJ B τ' τ 2 s ^ 2) volume lo hi :=
    PW1.ii_conv (PW1.ii_M 2 ((PW1.cont_k12.pow 2).continuousOn.mul (z2.pow 2))) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply]; ring)
  have t8 : IntervalIntegrable (fun s => PW1.phi2 s * w2 s ^ 2 * zJ B τ' τ 4 s ^ 2) volume lo hi :=
    (by have := cont_w2; have := PW1.cont_phi2; fun_prop : ContinuousOn (fun s => PW1.phi2 s * w2 s ^ 2 * zJ B τ' τ 4 s ^ 2) (Icc lo hi)).intervalIntegrable_of_Icc hab
  have hR : (∫ s in lo..hi, Th s * (LS2 s * zJ B τ' τ 2 s ^ 2 + LS3 s * zJ B τ' τ 3 s ^ 2 + LSU s * zJ B τ' τ 4 s ^ 2))
      = KG1 * Ga + KQ1 * Qa + KR1 * Ra + KU1 * Za + KG2 * Gb + (KQ2 + cHs3 / 2 * muHs3 / Z1 ^ 2) * Qb
        + (KR2 + cHs2 / 2 * muHs2 / (25 * Z1 ^ 2)) * Rb + KU2 * Zb := by
    rw [← int_add8 t1 t2 t3 t4 t5 t6 t7 t8]
    congr 1; funext s; exact dens_eq s _ _ _
  -- assemble
  have e3 : Asm2.W33 * 1.5835312516429e1 / 3 * (∫ s in lo..l28, NumD1.epsOmY (Real.exp s) * |zJ B τ' τ 2 s| ^ 3)
      = Asm2.W33 * 1.5835312516429e1 / 3 * (∫ s in lo..l28, NumD1.epsOmY (Real.exp s) * |zJ B τ' τ 2 s| ^ 3) := rfl
  show (∫ s in lo..hi, Th s * (Wsf s * Y s)) ≤ _
  rw [hR]
  linarith

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.C2.s33Spec_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms s33Spec_holds

set_option pp.parens true in
#check @s33Spec_holds

end CWFlow.Hairclip.Step3.SA.D1.PW2.C2
