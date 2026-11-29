import CWFlow.Hairclip.SAD1.PW2Out

/-!
# D1_L2 fork D3: **`CutOutSpec2 k0 k1 k2 dl`** (outer annulus, level 2) — the integral assembly

Records `writeup/lean_wp/D1_L2/LOG_D3.md`. New file. From `cQ2_out_le` (one FTC, Lemma P(i) point term `≤ 0` at `ln 350`),
`fo_le_D` (pointwise classes), T6 (`t6_int`), the (2,3)-chain AM–GM with `θ*` (`sup_e2_over_theta`), T5 (`t5_int`, field
`T5comb`): `∫_O cQ2 ≤ k0∫z₀² + k1∫z₁² + k2∫z₂² + dl·a_o∫Θz₄²`.
-/

open Set Real MeasureTheory intervalIntegral

set_option linter.dupNamespace false

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW2.D3

open Cut (tout)
open PW0 (Th K0 aO K0_nonneg)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700
local notation "l350" => Real.log 350

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

theorem int6 {f1 f2 f3 f4 f5 f6 : ℝ → ℝ} {p q : ℝ} (c1 c2 c3 c4 c5 c6 : ℝ) (hpq : p ≤ q)
    (h1 : ContinuousOn f1 (Icc p q)) (h2 : ContinuousOn f2 (Icc p q)) (h3 : ContinuousOn f3 (Icc p q))
    (h4 : ContinuousOn f4 (Icc p q)) (h5 : ContinuousOn f5 (Icc p q)) (h6 : ContinuousOn f6 (Icc p q)) :
    (∫ x in p..q, (c1 * f1 x + c2 * f2 x + c3 * f3 x + c4 * f4 x + c5 * f5 x + c6 * f6 x))
      = c1 * (∫ x in p..q, f1 x) + c2 * (∫ x in p..q, f2 x) + c3 * (∫ x in p..q, f3 x) + c4 * (∫ x in p..q, f4 x)
        + c5 * (∫ x in p..q, f5 x) + c6 * (∫ x in p..q, f6 x) := by
  have i1 := (h1.intervalIntegrable_of_Icc (μ := volume) hpq).const_mul c1
  have i2 := (h2.intervalIntegrable_of_Icc (μ := volume) hpq).const_mul c2
  have i3 := (h3.intervalIntegrable_of_Icc (μ := volume) hpq).const_mul c3
  have i4 := (h4.intervalIntegrable_of_Icc (μ := volume) hpq).const_mul c4
  have i5 := (h5.intervalIntegrable_of_Icc (μ := volume) hpq).const_mul c5
  have i6 := (h6.intervalIntegrable_of_Icc (μ := volume) hpq).const_mul c6
  rw [intervalIntegral.integral_add ((((i1.add i2).add i3).add i4).add i5) i6,
    intervalIntegral.integral_add (((i1.add i2).add i3).add i4) i5,
    intervalIntegral.integral_add ((i1.add i2).add i3) i4, intervalIntegral.integral_add (i1.add i2) i3,
    intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

section Fixed

variable (h : SAHypT S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') (hN : NumD1.NumD1)
  (hN2 : NumD1L2.NumD1L2)
include h hlt hτ hN hN2

/-- **The outer cutoff terms at level 2** (one `τ`). -/
theorem cutOut2_at :
    (∫ s in l350..hi, cQ2 B τ' τ s)
      ≤ k0 * (∫ s in l350..hi, zJ B τ' τ 0 s ^ 2) + k1 * (∫ s in l350..hi, zJ B τ' τ 1 s ^ 2)
        + k2 * (∫ s in l350..hi, zJ B τ' τ 2 s ^ 2) + dl * aO * (∫ s in l350..hi, Th s * zJ B τ' τ 4 s ^ 2) := by
  have hab : l350 ≤ hi := l350_lt_hi.le
  have hsub : Icc l350 hi ⊆ Icc lo hi := Icc_subset_Icc lo_le_l350 le_rfl
  have hR := h.toReg
  have cz : ∀ k, ContinuousOn (zJ B τ' τ k) (Icc l350 hi) := fun k => (PW0.cz h hlt hτ k).mono hsub
  have hin : ∀ {x}, x ∈ Ioo l350 hi → x ∈ Ioo lo hi := fun hx => ⟨lo_le_l350.trans_lt hx.1, hx.2⟩
  -- 1. the point term (A₂(350) ≥ 0)
  have hs0 : l350 ∈ Ioo lo hi := ⟨Real.log_lt_log (by norm_num) (by norm_num), l350_lt_hi⟩
  have hy0 : Real.exp l350 ∈ Icc (350 : ℝ) 700 := by rw [Real.exp_log (by norm_num)]; norm_num
  have hU0 : |Usl B τ l350| ≤ 81 / 500 := PW0.U_le h hτ hy0.2 hN.uprof.U_700 (by norm_num)
  obtain ⟨-, -, -, -, -, -, -, -, cm⟩ := PW0.coef_bounds hR hlt hτ hs0 (h.box_out τ hτ _ hy0) hU0 (by norm_num)
    (by unfold pExp; norm_num) (by norm_num) (PW0.supsA_O hN.fab) (PW0.supsB_O hN.fab)
  have ha0 : 0 ≤ aJ B τ 2 0 l350 := le_trans (by positivity) cm
  have c1 := cQ2_out_le h hlt hτ ha0
  -- 2. pointwise
  have cDd : ContinuousOn (Dd B τ' τ) (Icc l350 hi) := by
    have := cz 0; have := cz 1; have := cz 2; have := cz 3; have := cz 4
    have := continuous_eo.continuousOn (s := Icc l350 hi)
    have := PW0.continuous_Th.continuousOn (s := Icc l350 hi)
    unfold Dd; fun_prop
  have c2 := intervalIntegral.integral_mono_on_of_le_Ioo hab
    ((cont_Fo h hlt hτ).intervalIntegrable_of_Icc (μ := volume) hab) (cDd.intervalIntegrable_of_Icc (μ := volume) hab) (fun s hs => fo_le_D h hlt hτ hN hN2 hs)
  have c3 : (∫ s in l350..hi, Dd B τ' τ s)
      = k0 * (∫ s in l350..hi, zJ B τ' τ 0 s ^ 2) + k1 * (∫ s in l350..hi, zJ B τ' τ 1 s ^ 2)
        + c2a * (∫ s in l350..hi, zJ B τ' τ 2 s ^ 2) + d24 * aO * (∫ s in l350..hi, Th s * zJ B τ' τ 4 s ^ 2)
        + Ke * (∫ s in l350..hi, eo s * |zJ B τ' τ 2 s| ^ 3)
        + K23 * (∫ s in l350..hi, eo s * (|zJ B τ' τ 2 s| * |zJ B τ' τ 3 s|)) := by
    unfold Dd
    exact int6 k0 k1 c2a (d24 * aO) Ke K23 hab ((cz 0).pow 2) ((cz 1).pow 2) ((cz 2).pow 2)
      (PW0.continuous_Th.continuousOn.mul ((cz 4).pow 2)) (continuous_eo.continuousOn.mul ((cz 2).abs.pow 3))
      (continuous_eo.continuousOn.mul ((cz 2).abs.mul (cz 3).abs))
  -- pointwise facts on the open annulus
  have tI : ∀ {x}, x ∈ Ioo l350 hi → tout x ∈ Ioo (0 : ℝ) 1 := fun hx => PW0.tout_mem hx
  have hKy : ∀ x, K0 x = NumD1.epsOmY (NumD1.yO (tout x)) := fun x => by rw [PW0.yO_tout, PW0.K0_eq]
  have hK0 : ∀ x, 0 < K0 x := fun x => mul_pos (PW0.epsF_pos x) (PW0.om_pos x)
  -- 3. T6
  have c4 := t6_int (θ := eo) (θd := fun x => K0 x * NumD1L2.auxE1 (tout x)) (z1 := zJ B τ' τ 1) (z2 := zJ B τ' τ 2)
    (z3 := zJ B τ' τ 3) (Z1 := Zo1) (E1 := e1) hab continuous_eo.continuousOn continuous_eo1.continuousOn (cz 1) (cz 2)
    (cz 3) (fun x _ => hasDerivAt_eo x) (fun x hx => PW0.dz h hlt hτ 1 (hin hx)) (fun x hx => PW0.dz h hlt hτ 2 (hin hx))
    eo_ends.1 eo_ends.2
    (fun x hx => by
      have ht := tI hx
      exact mul_nonneg (K0_nonneg x) (mul_nonneg ht.1.le (pow_nonneg (by linarith [ht.2]) _)))
    (fun x hx => by
      have hy : Real.exp x ∈ Icc (350 : ℝ) 700 := PW0.exp_mem_Icc (by norm_num) (by norm_num) ⟨hx.1.le, hx.2.le⟩
      have := (PW0.zbox hR hlt hτ (hin hx) (h.box_out τ hτ _ hy)).2
      unfold Zo1; linarith)
    (fun x hx => by
      have w := hN2.outer.sup_e1 (tout x) (Ioo_subset_Icc_self (tI hx))
      rw [abs_mul, abs_of_nonneg (K0_nonneg x), hKy]; unfold e1; exact w)
    (by unfold Zo1; norm_num)
  -- 4. the (2,3)-chain AM–GM with θ*
  have cth : ∀ x ∈ Ioo l350 hi, 0 < th x := fun x hx => by
    have ht := tI hx; unfold th; have := hK0 x; have : 0 < 1 - tout x := by linarith [ht.2]
    have := ht.1; positivity
  have c5 : (∫ s in l350..hi, eo s * (|zJ B τ' τ 2 s| * |zJ B τ' τ 3 s|))
      ≤ muC / 2 * (∫ s in l350..hi, th s * zJ B τ' τ 3 s ^ 2) + e2 / (2 * muC) * (∫ s in l350..hi, zJ B τ' τ 2 s ^ 2) := by
    have i1 := (continuous_th.continuousOn.mul ((cz 3).pow 2)).intervalIntegrable_of_Icc (μ := volume) hab
    have i2 := ((cz 2).pow 2).intervalIntegrable_of_Icc (μ := volume) hab
    have mono := intervalIntegral.integral_mono_on_of_le_Ioo hab
      ((continuous_eo.continuousOn.mul ((cz 2).abs.mul (cz 3).abs)).intervalIntegrable_of_Icc (μ := volume) hab)
      ((i1.const_mul (muC / 2)).add (i2.const_mul (e2 / (2 * muC)))) (fun x hx => by
        have ht := tI hx
        have hth := cth x hx
        have hc : 0 < muC / 2 * th x := by unfold muC; positivity
        have y := young_div (x := eo x * |zJ B τ' τ 2 x|) (y := |zJ B τ' τ 3 x|) hc
        have h1t : 0 < 1 - tout x := by linarith [ht.2]
        have e : (eo x * |zJ B τ' τ 2 x|) ^ 2 / (4 * (muC / 2 * th x))
            = (K0 x * (1 - tout x) ^ 5) * zJ B τ' τ 2 x ^ 2 / (2 * muC) := by
          unfold eo th muC; rw [← sq_abs (zJ B τ' τ 2 x)]
          have := hK0 x; have := ht.1
          field_simp
          ring
        have w := hN2.outer.sup_e2_over_theta (tout x) (Ioo_subset_Icc_self ht)
        rw [← hKy] at w
        have m := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right w (sq_nonneg (zJ B τ' τ 2 x)))
          (by unfold muC; norm_num : (0 : ℝ) ≤ 2 * muC)
        rw [e, sq_abs] at y
        unfold e2
        simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
        linear_combination y + m)
    rw [intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at mono
    exact mono
  -- 5. T5
  have c6a := t5_int (θ := th) (θ1 := th1) (θ2 := fun x => K0 x * NumD1L2.auxTh2 (tout x)) (z2 := zJ B τ' τ 2)
    (z3 := zJ B τ' τ 3) (z4 := zJ B τ' τ 4) hab continuous_th.continuousOn continuous_th1.continuousOn
    continuous_th2.continuousOn (cz 2) (cz 3) (cz 4) (fun x _ => hasDerivAt_th x) (fun x _ => hasDerivAt_th1 x)
    (fun x hx => PW0.dz h hlt hτ 2 (hin hx)) (fun x hx => PW0.dz h hlt hτ 3 (hin hx))
    th_ends.1 th_ends.2.1 th_ends.2.2.1 th_ends.2.2.2
  have c6 : (∫ s in l350..hi, th s * zJ B τ' τ 3 s ^ 2)
      ≤ dT5 * aO * (∫ s in l350..hi, Th s * zJ B τ' τ 4 s ^ 2) + T5c * (∫ s in l350..hi, zJ B τ' τ 2 s ^ 2) := by
    rw [c6a]
    have i1 := (PW0.continuous_Th.continuousOn.mul ((cz 4).pow 2)).intervalIntegrable_of_Icc (μ := volume) hab
    have i2 := ((cz 2).pow 2).intervalIntegrable_of_Icc (μ := volume) hab
    have i0 : IntervalIntegrable (fun x => 1 / 2 * (K0 x * NumD1L2.auxTh2 (tout x)) * zJ B τ' τ 2 x ^ 2
        - th x * (zJ B τ' τ 2 x * zJ B τ' τ 4 x)) volume l350 hi :=
      ((((continuousOn_const (c := (1 / 2 : ℝ))).mul continuous_th2.continuousOn).mul ((cz 2).pow 2)).sub
        (continuous_th.continuousOn.mul ((cz 2).mul (cz 4)))).intervalIntegrable_of_Icc hab
    have mono := intervalIntegral.integral_mono_on_of_le_Ioo hab i0
      ((i1.const_mul (dT5 * aO)).add (i2.const_mul T5c)) (fun x hx => by
        have ht := tI hx
        have hx' := hx
        have h1t : 0 < 1 - tout x := by linarith [ht.2]
        have hq3 : 0 < 1 + 3 * tout x + 6 * tout x ^ 2 := by nlinarith [ht.1]
        have hS := NumD1.one_sub_sPoly_eq (tout x)
        have hTh : Th x = K0 x * ((1 - tout x) ^ 3 * (1 + 3 * tout x + 6 * tout x ^ 2)) ^ 2 := by
          rw [PW1.Th_out hx', ← hS]
        have hThp : 0 < Th x := by rw [hTh]; have := hK0 x; positivity
        have hc : 0 < dT5 * aO * Th x := by unfold dT5; rw [aO_eq]; positivity
        have y := young_div (x := |th x * zJ B τ' τ 2 x|) (y := |zJ B τ' τ 4 x|) hc
        have e : |th x * zJ B τ' τ 2 x| ^ 2 / (4 * (dT5 * aO * Th x))
            = K0 x * (tout x ^ 4 / (1 + 3 * tout x + 6 * tout x ^ 2) ^ 2 / (4 * (93 / 10000000) * (16 / 25)))
              * zJ B τ' τ 2 x ^ 2 := by
          rw [sq_abs, hTh]; unfold th dT5; rw [aO_eq]
          have := hK0 x; have := ht.1
          field_simp
          ring
        rw [e, sq_abs] at y
        have w := hN2.outer.T5comb (tout x) (Ioo_subset_Icc_self ht)
        rw [← hKy] at w
        have a1 : -(th x * (zJ B τ' τ 2 x * zJ B τ' τ 4 x)) ≤ |th x * zJ B τ' τ 2 x| * |zJ B τ' τ 4 x| := by
          rw [← abs_mul, ← mul_assoc]; exact neg_le_abs _
        have a2 : 1 / 2 * (K0 x * NumD1L2.auxTh2 (tout x)) * zJ B τ' τ 2 x ^ 2
            ≤ K0 x * (|NumD1L2.auxTh2 (tout x)| / 2) * zJ B τ' τ 2 x ^ 2 := by
          have := le_abs_self (NumD1L2.auxTh2 (tout x))
          have := mul_le_mul_of_nonneg_left this (K0_nonneg x)
          have := mul_le_mul_of_nonneg_right this (sq_nonneg (zJ B τ' τ 2 x))
          linarith
        have m := mul_le_mul_of_nonneg_right w (sq_nonneg (zJ B τ' τ 2 x))
        unfold T5c
        simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
        linear_combination a1 + a2 + y + m)
    rw [intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at mono
    exact mono
  -- 6. combine
  have hKe : (0 : ℝ) ≤ Ke := by unfold Ke K222 Ka Kb; norm_num
  have hCA : (0 : ℝ) ≤ CA := by unfold CA K23 Zo1; rw [show Ke = K222 + Ka / 3 + Kb / 3 from rfl]; unfold K222 Ka Kb; norm_num
  have hCm : (0 : ℝ) ≤ CA * (muC / 2) := mul_nonneg hCA (by unfold muC; norm_num)
  have c4' := mul_le_mul_of_nonneg_left c4 hKe
  have c5' := mul_le_mul_of_nonneg_left c5 hCA
  have c6' := mul_le_mul_of_nonneg_left c6 hCm
  rw [c3] at c2
  unfold k2 dl
  unfold CA at c5' c6' ⊢
  linear_combination c1 + c2 + c4' + c5' + c6'

end Fixed

/-- **`CutOutSpec2`** (unit D3, outer annulus, level 2). -/
theorem cutOutSpec2_holds : CutOutSpec2 k0 k1 k2 dl :=
  fun _ _ _ _ _ h hN hN2 hlt _ hτ => cutOut2_at h hlt hτ hN hN2

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.D3.cutOut2_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cutOut2_at
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.D3.cutOutSpec2_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cutOutSpec2_holds

end CWFlow.Hairclip.Step3.SA.D1.PW2.D3
