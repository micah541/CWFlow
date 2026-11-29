import CWFlow.Hairclip.SAD1.PW1Cut
import CWFlow.Hairclip.SAD1.PW1OutPt

/-!
# D1_L1 (unit D): **`CutOutSpec`** — the outer-annulus cutoff terms at level 1

Records `writeup/lean_wp/D1_L1/` (`LOG_D.md`). New file. Chain `outer_L2.level_classes` at `j = 1` (direct, Lemma P
case (iii), no integration by parts): classes (0,1), (1,1), (1,2), (2,2) by T2 with the `NumOuter1` sups
(`OuterT2`, `εω = epsOmY(yO t)`), class (1,3) by T3 (`out1_young_pt`, `NumOuter1.cls13_sup_w2_over_Theta` through
`NumD1.outerT3_ratio`) against the reserve `δ a_o Θ z₃²`, `δ = 0.24975`, `Θ = εω(1−S)²` on `O`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW1

open Cut (epsF om rem1 rem2 tin tout)
open PW0 (Th K0 cz ca K0_nonneg K0_eq exp_mem_Icc U_le zbox tout_mem out_basis sO_tout yO_tout epsF_pos om_pos)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700
local notation "l350" => Real.log 350

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

theorem Th_out {s : ℝ} (hs : s ∈ Ioo l350 hi) : Th s = K0 s * (1 - LemmaO.sPoly (tout s)) ^ 2 := by
  have ht := Ioo_subset_Icc_self (tout_mem hs)
  have he := (NumD1.eta_sO ht).1
  rw [sO_tout] at he
  simp only [Th, K0, Cut.wA_eq, he]; ring

section Fixed

variable (h : SAHypT S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ')
include h hlt hτ

/-- **The outer cutoff terms at level 1** (one `τ`). -/
theorem cutOut_at (hN : NumD1.NumD1) :
    (∫ s in l350..hi, cQ1 B τ' τ s)
      ≤ 7.0470436154686e-11 * (∫ s in l350..hi, |zJ B τ' τ 0 s * zJ B τ' τ 1 s|)
        + 6.7151082527503e-10 * (∫ s in l350..hi, zJ B τ' τ 1 s ^ 2)
        + 3.8528625322374e-9 * (∫ s in l350..hi, |zJ B τ' τ 1 s * zJ B τ' τ 2 s|)
        + 2.9212808881278e-10 * (∫ s in l350..hi, zJ B τ' τ 2 s ^ 2)
        + 1.1022700354831e-10 / (4 * (249750000 / 10 ^ 9) * PW0.aO) * (∫ s in l350..hi, zJ B τ' τ 1 s ^ 2)
        + 249750000 / 10 ^ 9 * PW0.aO * (∫ s in l350..hi, Th s * zJ B τ' τ 3 s ^ 2) := by
  have h350 : lo ≤ l350 := Real.log_le_log (by norm_num) (by norm_num)
  have hpq : l350 ≤ hi := Real.log_le_log (by norm_num) (by norm_num)
  have hsub : Icc l350 hi ⊆ Icc lo hi := Icc_subset_Icc h350 le_rfl
  have cz0 := (cz h hlt hτ 0).mono hsub; have cz1 := (cz h hlt hτ 1).mono hsub
  have cz2 := (cz h hlt hτ 2).mono hsub; have cz3 := (cz h hlt hτ 3).mono hsub
  have icQ := cQ1_int_on h hlt hτ h350 le_rfl hpq
  have f1 : ContinuousOn (fun s => 7.0470436154686e-11 * |zJ B τ' τ 0 s * zJ B τ' τ 1 s|) (Icc l350 hi) :=
    continuousOn_const.mul (cz0.mul cz1).abs
  have f2 : ContinuousOn (fun s => 6.7151082527503e-10 * zJ B τ' τ 1 s ^ 2) (Icc l350 hi) :=
    continuousOn_const.mul (cz1.pow 2)
  have f3 : ContinuousOn (fun s => 3.8528625322374e-9 * |zJ B τ' τ 1 s * zJ B τ' τ 2 s|) (Icc l350 hi) :=
    continuousOn_const.mul (cz1.mul cz2).abs
  have f4 : ContinuousOn (fun s => 2.9212808881278e-10 * zJ B τ' τ 2 s ^ 2) (Icc l350 hi) :=
    continuousOn_const.mul (cz2.pow 2)
  have f5 : ContinuousOn (fun s => 1.1022700354831e-10 / (4 * (249750000 / 10 ^ 9) * PW0.aO) * zJ B τ' τ 1 s ^ 2)
      (Icc l350 hi) := continuousOn_const.mul (cz1.pow 2)
  have f6 : ContinuousOn (fun s => 249750000 / 10 ^ 9 * PW0.aO * (Th s * zJ B τ' τ 3 s ^ 2)) (Icc l350 hi) :=
    continuousOn_const.mul (PW0.continuous_Th.continuousOn.mul (cz3.pow 2))
  have i1 := f1.intervalIntegrable_of_Icc (μ := volume) hpq; have i2 := f2.intervalIntegrable_of_Icc (μ := volume) hpq
  have i3 := f3.intervalIntegrable_of_Icc (μ := volume) hpq; have i4 := f4.intervalIntegrable_of_Icc (μ := volume) hpq
  have i5 := f5.intervalIntegrable_of_Icc (μ := volume) hpq; have i6 := f6.intervalIntegrable_of_Icc (μ := volume) hpq
  have key : (∫ s in l350..hi, cQ1 B τ' τ s)
      ≤ ∫ s in l350..hi, (7.0470436154686e-11 * |zJ B τ' τ 0 s * zJ B τ' τ 1 s|
        + 6.7151082527503e-10 * zJ B τ' τ 1 s ^ 2
        + 3.8528625322374e-9 * |zJ B τ' τ 1 s * zJ B τ' τ 2 s|
        + 2.9212808881278e-10 * zJ B τ' τ 2 s ^ 2
        + 1.1022700354831e-10 / (4 * (249750000 / 10 ^ 9) * PW0.aO) * zJ B τ' τ 1 s ^ 2
        + 249750000 / 10 ^ 9 * PW0.aO * (Th s * zJ B τ' τ 3 s ^ 2)) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hpq icQ (((((i1.add i2).add i3).add i4).add i5).add i6)
      fun s hs => ?_
    have hs' : s ∈ Ioo lo hi := ⟨h350.trans_lt hs.1, hs.2⟩
    have hy : Real.exp s ∈ Icc (350 : ℝ) 700 := exp_mem_Icc (by norm_num) (by norm_num) ⟨hs.1.le, hs.2.le⟩
    have hR := h.toReg
    have hb := h.box_out τ hτ _ hy
    have hU : |Usl B τ s| ≤ 81 / 500 := U_le h hτ hy.2 hN.uprof.U_700 (by norm_num)
    obtain ⟨⟨c00, c01, c02, c10, c11, c20, c21, -, -⟩, c12⟩ :=
      coef_bounds1 hR hlt hτ hs' hb hU (by norm_num) (by unfold pExp; norm_num) (by norm_num)
        (PW0.supsA_O hN.fab) (PW0.supsB_O hN.fab)
    obtain ⟨hz0, hz1⟩ := zbox hR hlt hτ hs' hb
    obtain ⟨b1, b2, b3, -⟩ := out_basis hs
    have ht := tout_mem hs
    have hK := K0_nonneg s
    have hK' : 0 < K0 s := mul_pos (epsF_pos s) (om_pos s)
    have pt := out1_pt (t := tout s) hK c00 c01 c02 c10 c11 c12 c20 c21 hz0 (hz1.trans (by norm_num))
    have y := out1_young_pt (z1 := zJ B τ' τ 1 s) (z3 := zJ B τ' τ 3 s) ht.2 hK'
    rw [← Th_out hs] at y
    have hKe : K0 s = NumD1.epsOmY (NumD1.yO (tout s)) := by rw [yO_tout, K0_eq]
    have hI := Ioo_subset_Icc_self ht
    have w01 := hN.outer1.cls01_sup_w (tout s) hI
    have w11 := hN.outer1.cls11_sup_w (tout s) hI
    have w12 := hN.outer1.cls12_sup_w (tout s) hI
    have w22 := hN.outer1.cls22_sup_w (tout s) hI
    have w13 := NumD1.outerT3_ratio (by intro c hc; simp [NumD1.c_F4_outer_1_cls13_sup_w2_over_Theta] at hc; simp [hc])
      hN.outer1.cls13_sup_w2_over_Theta (tout s) (Ioo_subset_Ico_self ht)
    rw [← hKe] at w01 w11 w12 w22 w13
    have e : cQ1 B τ' τ s
        = K0 s * (NumD1.DO_1_0 (tout s) * (12 * aJ B τ 0 0 s - 10 * aJ B τ 0 1 s + 2 * aJ B τ 0 2 s)
              * (zJ B τ' τ 0 s * zJ B τ' τ 1 s)
            + NumD1.DO_1_0 (tout s) * (-10 * aJ B τ 0 0 s + 4 * aJ B τ 0 1 s + 12 * aJ B τ 1 0 s - 10 * aJ B τ 1 1 s
              + 2 * aJ B τ 1 2 s) * zJ B τ' τ 1 s ^ 2
            + NumD1.DO_1_0 (tout s) * (2 * aJ B τ 0 0 s - 2 * aJ B τ 1 0 s + 2 * aJ B τ 1 1 s + 4 * aJ B τ 2 0 s)
              * (zJ B τ' τ 1 s * zJ B τ' τ 2 s)
            + NumD1.DO_2_0 (tout s) * (-2 * aJ B τ 1 0 s - 6 * aJ B τ 2 0 s) * (zJ B τ' τ 1 s * zJ B τ' τ 2 s)
            + NumD1.DO_3_0 (tout s) * (2 * aJ B τ 2 0 s) * (zJ B τ' τ 1 s * zJ B τ' τ 2 s)
            + NumD1.DO_1_0 (tout s) * (-3 * aJ B τ 1 0 s - 5 * aJ B τ 2 0 s - aJ B τ 2 1 s) * zJ B τ' τ 2 s ^ 2
            + NumD1.DO_2_0 (tout s) * (4 * aJ B τ 2 0 s) * zJ B τ' τ 2 s ^ 2) := by
      simp only [cQ1, cutQ1, b1, b2, b3]; ring
    rw [e]
    set z0 := zJ B τ' τ 0 s; set z1 := zJ B τ' τ 1 s; set z2 := zJ B τ' τ 2 s; set z3 := zJ B τ' τ 3 s
    have m1 : K0 s * NumD1.prof NumD1.DO NumD1.c_F4_outer_1_cls01_sup_w (tout s) * |z0 * z1|
        ≤ 7.0470436154686e-11 * |z0 * z1| :=
      mul_le_mul_of_nonneg_right (by rw [mul_comm]; exact w01) (abs_nonneg _)
    have m2 : K0 s * NumD1.prof NumD1.DO NumD1.c_F4_outer_1_cls11_sup_w (tout s) * z1 ^ 2
        ≤ 6.7151082527503e-10 * z1 ^ 2 :=
      mul_le_mul_of_nonneg_right (by rw [mul_comm]; exact w11) (sq_nonneg _)
    have m3 : K0 s * NumD1.prof NumD1.DO NumD1.c_F4_outer_1_cls12_sup_w (tout s) * |z1 * z2|
        ≤ 3.8528625322374e-9 * |z1 * z2| :=
      mul_le_mul_of_nonneg_right (by rw [mul_comm]; exact w12) (abs_nonneg _)
    have m4 : K0 s * NumD1.prof NumD1.DO NumD1.c_F4_outer_1_cls22_sup_w (tout s) * z2 ^ 2
        ≤ 2.9212808881278e-10 * z2 ^ 2 :=
      mul_le_mul_of_nonneg_right (by rw [mul_comm]; exact w22) (sq_nonneg _)
    have hc5 : (0 : ℝ) ≤ 1 / (4 * dlO13 * PW0.aO) := by unfold dlO13 PW0.aO; norm_num
    have m5 : 1 / (4 * dlO13 * PW0.aO) * ((NumD1.prof NumD1.DO NumD1.c_F4_outer_1_cls13_sup_w2_over_Theta (tout s)
          / (1 - LemmaO.sPoly (tout s))) ^ 2 * K0 s) * z1 ^ 2
        ≤ 1 / (4 * dlO13 * PW0.aO) * 1.1022700354831e-10 * z1 ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w13 hc5) (sq_nonneg _)
    have e5 : 1 / (4 * dlO13 * PW0.aO) * 1.1022700354831e-10
        = 1.1022700354831e-10 / (4 * (249750000 / 10 ^ 9) * PW0.aO) := by unfold dlO13; ring
    have e6 : dlO13 * PW0.aO * Th s * z3 ^ 2 = 249750000 / 10 ^ 9 * PW0.aO * (Th s * z3 ^ 2) := by
      unfold dlO13; ring
    rw [e5] at m5
    linarith
  refine key.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_add ((((i1.add i2).add i3).add i4).add i5) i6,
    intervalIntegral.integral_add (((i1.add i2).add i3).add i4) i5,
    intervalIntegral.integral_add ((i1.add i2).add i3) i4, intervalIntegral.integral_add (i1.add i2) i3,
    intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

end Fixed

/-- **`CutOutSpec`** (unit D, outer annulus). -/
theorem cutOutSpec_holds : CutOutSpec := fun _ _ _ _ _ h hN hlt _ hτ => cutOut_at h hlt hτ hN

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.cutOutSpec_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cutOutSpec_holds

end CWFlow.Hairclip.Step3.SA.D1.PW1
