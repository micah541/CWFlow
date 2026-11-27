import CWFlow.Hairclip.SAD1.PW0Piece

/-!
# D1_PW0: the inner ramp `[ln 14, ln 28]` at level 0

Records `writeup/lean_wp/D1_PW0/`. New file. Chain `ramp_rep.level_terms` (route J, Lemma P case (iii)),
`assembly_rep.py:133–206`.

`piece_ramp`: `∫_ramp Qs ≤ ∫fz1 + YC0C∫fz0 − (2a_r − 2a_c/10)∫fz2 + ∫εω·prof q₀·z₀² + δa_r∫fz2 + K_y∫Fy·z₀²
+ ∫F01|z₀z₁| + ∫Ftop·z₁²` — the base part with the core data and dissipation floor `a_r`; pair (0,1), `m ≤ 2`,
by one integration by parts (no point term: `Gr` vanishes at both ends) into `q₀` and the `(0,2)` jet class (Young
against `δa_rΘz₂²`, `δ = 0.3034`); the `m = 3` monomial by data (`cls01`); the top pair by route J (`topJ`).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW0

open Cut (epsF om rem1 rem2 tin tout)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700
local notation "l28" => Real.log 28

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

theorem exp_cont_ramp {F : ℝ → ℝ} (hF : ContinuousOn F (Icc (14 : ℝ) 28)) :
    ContinuousOn (fun s => F (Real.exp s)) (Icc lo l28) :=
  hF.comp Real.continuous_exp.continuousOn Asm0.exp_maps

section Fixed

variable (h : SAHypT S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ')
include h hlt hτ

theorem Th_ramp {s : ℝ} (hs : s ∈ Ioo lo l28) : Th s = K0 s * LemmaO.sPoly (tin s) ^ 2 := by
  obtain ⟨-, -, -, -, -, -, he⟩ := ramp_basis hs
  simp only [Th, K0, Cut.wA_eq, he]; ring

/-- **The inner ramp at level 0.** -/
theorem piece_ramp (hN : NumD1.NumD1) :
    (∫ s in lo..l28, Qs B τ' τ s)
      ≤ (∫ s in lo..l28, fz1 B τ' τ s) + YC0C * (∫ s in lo..l28, fz0 B τ' τ s)
        - (2 * Asm0.aminR - 2 * (ac / 10)) * (∫ s in lo..l28, fz2 B τ' τ s)
        + (∫ s in lo..l28, K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_0_q_0_0 (tin s) * zJ B τ' τ 0 s ^ 2)
        + Asm0.delta02 * Asm0.aminR * (∫ s in lo..l28, fz2 B τ' τ s)
        + Asm0.Ky * (∫ s in lo..l28, Asm0.Fy (Real.exp s) * zJ B τ' τ 0 s ^ 2)
        + (∫ s in lo..l28, Asm0.F01 (Real.exp s) * |zJ B τ' τ 0 s * zJ B τ' τ 1 s|)
        + ∫ s in lo..l28, Asm0.Ftop (Real.exp s) * zJ B τ' τ 1 s ^ 2 := by
  have hpq : lo ≤ l28 := lo_lt_l28.le
  have hq : l28 ≤ hi := l28_lt_hi.le
  have hsub : Icc lo l28 ⊆ Icc lo hi := Icc_subset_Icc le_rfl hq
  obtain ⟨c1, c0, c2⟩ := cont_fz h hlt hτ le_rfl hq
  have cz0 := (cz h hlt hτ 0).mono hsub; have cz1 := (cz h hlt hτ 1).mono hsub
  have cz2 := (cz h hlt hτ 2).mono hsub
  have cG := Gr_cont h hlt hτ; have cGd := Grd_cont h hlt hτ
  have cbQ := (bQ_cont h hlt hτ).mono hsub
  have ht : Continuous tin := by unfold tin; fun_prop
  have cq : ContinuousOn (fun s => K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_0_q_0_0 (tin s) * zJ B τ' τ 0 s ^ 2)
      (Icc lo l28) :=
    (continuous_K0.continuousOn.mul ((Asm0.prof_cont Asm0.DR_cont _).comp ht).continuousOn).mul (cz0.pow 2)
  have cy : ContinuousOn (fun s => Asm0.Fy (Real.exp s) * zJ B τ' τ 0 s ^ 2) (Icc lo l28) :=
    (exp_cont_ramp Asm0.Fy_cont).mul (cz0.pow 2)
  have c01 : ContinuousOn (fun s => Asm0.F01 (Real.exp s) * |zJ B τ' τ 0 s * zJ B τ' τ 1 s|) (Icc lo l28) :=
    (exp_cont_ramp Asm0.F01_cont).mul (cz0.mul cz1).abs
  have ctp : ContinuousOn (fun s => Asm0.Ftop (Real.exp s) * zJ B τ' τ 1 s ^ 2) (Icc lo l28) :=
    (exp_cont_ramp Asm0.Ftop_cont).mul (cz1.pow 2)
  have iQ := Qs_int_on h hlt hτ le_rfl hq hpq
  have ibQ := cbQ.intervalIntegrable_of_Icc (μ := volume) hpq
  have icQ : IntervalIntegrable (cQ B τ' τ) volume lo l28 := by
    have e : cQ B τ' τ = fun s => Qs B τ' τ s - bQ B τ' τ s := by funext s; rw [Qs_eq]; ring
    rw [e]; exact iQ.sub ibQ
  have iGz : IntervalIntegrable (fun s => Gr B τ s * (zJ B τ' τ 0 s * zJ B τ' τ 1 s)) volume lo l28 :=
    (cG.mul (cz0.mul cz1)).intervalIntegrable_of_Icc (μ := volume) hpq
  -- Step A: split
  have eA : (∫ s in lo..l28, Qs B τ' τ s) = (∫ s in lo..l28, bQ B τ' τ s) + ∫ s in lo..l28, cQ B τ' τ s := by
    rw [← intervalIntegral.integral_add ibQ icQ]; congr 1; funext s; exact Qs_eq B τ' τ s
  -- Step B: the base part
  have hB : (∫ s in lo..l28, bQ B τ' τ s)
      ≤ (∫ s in lo..l28, fz1 B τ' τ s) + YC0C * (∫ s in lo..l28, fz0 B τ' τ s)
        - (2 * Asm0.aminR - 2 * (ac / 10)) * (∫ s in lo..l28, fz2 B τ' τ s) := by
    rw [← int_lin h hlt hτ hpq c1 c0 c2]
    have cL : ContinuousOn (fun s => fz1 B τ' τ s + YC0C * fz0 B τ' τ s
        - (2 * Asm0.aminR - 2 * (ac / 10)) * fz2 B τ' τ s) (Icc lo l28) :=
      (c1.add (continuousOn_const.mul c0)).sub (continuousOn_const.mul c2)
    refine intervalIntegral.integral_mono_on_of_le_Ioo hpq ibQ (cL.intervalIntegrable_of_Icc hpq) fun s hs => ?_
    have hs' := ramp_sub hs
    have hy : Real.exp s ∈ Icc (14 : ℝ) 28 := exp_mem_Icc (by norm_num) (by norm_num) ⟨hs.1.le, hs.2.le⟩
    have hb := base_core h hN hlt hτ hs' ⟨hy.1, hy.2.trans (by norm_num)⟩ (amin_ramp h hτ hs' hy)
    have hY : YC1C ≤ Yt s := YC1C_le.trans (le_of_eq (Yt_low (hs.2.le.trans
      (Real.log_le_log (by norm_num) (by norm_num)))).1.symm)
    have hT := Th_nonneg s
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hY (sq_nonneg (zJ B τ' τ 1 s))) hT
    refine hb.trans ?_
    simp only [fz1, fz0, fz2]
    nlinarith
  -- Step C, D: the integration by parts of pair (0,1), m ≤ 2
  have iR : IntervalIntegrable (fun s => cQ B τ' τ s - Gr B τ s * (zJ B τ' τ 0 s * zJ B τ' τ 1 s)) volume lo l28 :=
    icQ.sub iGz
  have eC : (∫ s in lo..l28, cQ B τ' τ s) = (∫ s in lo..l28, Gr B τ s * (zJ B τ' τ 0 s * zJ B τ' τ 1 s))
      + ∫ s in lo..l28, (cQ B τ' τ s - Gr B τ s * (zJ B τ' τ 0 s * zJ B τ' τ 1 s)) := by
    rw [← intervalIntegral.integral_add iGz iR]; congr 1; funext s; ring
  have eD := ibp_half hpq cG cGd cz0 cz1 (fun s hs => Gr_hasDerivAt h hlt hτ hs)
    (fun s hs => dz h hlt hτ 0 (ramp_sub hs)) (Gr_ends B τ).1 (Gr_ends B τ).2
  -- Step E
  have hE : (∫ s in lo..l28, (-(1 / 2)) * Grd B τ s * zJ B τ' τ 0 s ^ 2)
      ≤ (∫ s in lo..l28, K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_0_q_0_0 (tin s) * zJ B τ' τ 0 s ^ 2)
        + Asm0.delta02 * Asm0.aminR * (∫ s in lo..l28, fz2 B τ' τ s)
        + Asm0.Ky * (∫ s in lo..l28, Asm0.Fy (Real.exp s) * zJ B τ' τ 0 s ^ 2) := by
    have i1 := cq.intervalIntegrable_of_Icc (μ := volume) hpq
    have cc2 : ContinuousOn (fun s => Asm0.delta02 * Asm0.aminR * fz2 B τ' τ s) (Icc lo l28) :=
      continuousOn_const.mul c2
    have cc3 : ContinuousOn (fun s => Asm0.Ky * (Asm0.Fy (Real.exp s) * zJ B τ' τ 0 s ^ 2)) (Icc lo l28) :=
      continuousOn_const.mul cy
    have cc4 : ContinuousOn (fun s => (-(1 / 2)) * Grd B τ s * zJ B τ' τ 0 s ^ 2) (Icc lo l28) :=
      (continuousOn_const.mul cGd).mul (cz0.pow 2)
    have i2 := cc2.intervalIntegrable_of_Icc (μ := volume) hpq
    have i3 := cc3.intervalIntegrable_of_Icc (μ := volume) hpq
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_add (i1.add i2) i3]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hpq
      (cc4.intervalIntegrable_of_Icc hpq) ((i1.add i2).add i3) fun s hs => ?_
    have hs' := ramp_sub hs
    have hy : Real.exp s ∈ Icc (14 : ℝ) 28 := exp_mem_Icc (by norm_num) (by norm_num) ⟨hs.1.le, hs.2.le⟩
    obtain ⟨c00, c01', c10, c11, c20, c21, c22, hz0⟩ := cutR h hN hlt hτ hs' hy
    have hK := K0_nonneg s
    have q := ramp_q_pt (t := tin s) hK c00 c01' c10 c11 c20 c21 c22 hz0
    have ht0 : 0 ≤ tin s := (tin_mem hs).1.le
    have hK' : 0 < K0 s := mul_pos (epsF_pos s) (om_pos s)
    have y := ramp_young_pt (z0 := zJ B τ' τ 0 s) (z2 := zJ B τ' τ 2 s) ht0 hK'
    rw [← Th_ramp h hlt hτ hs] at y
    have eFy : Asm0.Fy (Real.exp s) = (NumD1.prof NumD1.D3R NumD1.c_F2_ramp_0_cls02_young_0 (tin s)
        / (10 - 15 * tin s + 6 * tin s ^ 2)) ^ 2 * K0 s := by
      simp only [Asm0.Fy, tOfR_exp, K0_eq]
    simp only [Grd, P1f, P2f, P1d, P2d, fz2] at q ⊢
    rw [eFy]
    linarith
  -- Step F: the m = 3 monomial and the top pair
  have hF : (∫ s in lo..l28, (cQ B τ' τ s - Gr B τ s * (zJ B τ' τ 0 s * zJ B τ' τ 1 s)))
      ≤ (∫ s in lo..l28, Asm0.F01 (Real.exp s) * |zJ B τ' τ 0 s * zJ B τ' τ 1 s|)
        + ∫ s in lo..l28, Asm0.Ftop (Real.exp s) * zJ B τ' τ 1 s ^ 2 := by
    have i1 := c01.intervalIntegrable_of_Icc (μ := volume) hpq
    have i2 := ctp.intervalIntegrable_of_Icc (μ := volume) hpq
    rw [← intervalIntegral.integral_add i1 i2]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hpq iR (i1.add i2) fun s hs => ?_
    have hs' := ramp_sub hs
    have hy : Real.exp s ∈ Icc (14 : ℝ) 28 := exp_mem_Icc (by norm_num) (by norm_num) ⟨hs.1.le, hs.2.le⟩
    obtain ⟨-, -, c10, -, c20, c21, -, -⟩ := cutR h hN hlt hτ hs' hy
    obtain ⟨b1, b2, b3, -, -, -, -⟩ := ramp_basis hs
    have hK := K0_nonneg s
    have m3 := ramp_m3_pt (t := tin s) hK c20
    have tp := ramp_top_pt (t := tin s) hK c10 c20 c21
    have eF01 : Asm0.F01 (Real.exp s) = K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_0_cls01_data_0_0 (tin s) := by
      simp only [Asm0.F01, tOfR_exp, K0_eq]; ring
    have eFt : Asm0.Ftop (Real.exp s) = K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_0_topJ_1 (tin s) := by
      simp only [Asm0.Ftop, tOfR_exp, K0_eq]; ring
    rw [eF01, eFt]
    set z0 := zJ B τ' τ 0 s; set z1 := zJ B τ' τ 1 s
    have e : cQ B τ' τ s - Gr B τ s * (z0 * z1)
        = K0 s * (2 * NumD1.DR_3_0 (tin s) * aJ B τ 2 0 s) * (z0 * z1)
          + K0 s * (NumD1.DR_1_0 (tin s) * (-3 * aJ B τ 1 0 s - 17 * aJ B τ 2 0 s + 2 * aJ B τ 2 1 s)
            + NumD1.DR_2_0 (tin s) * (4 * aJ B τ 2 0 s)) * z1 ^ 2 := by
      simp only [cQ, cutQ, Gr, P1f, P2f, b1, b2, b3]; ring
    rw [e]
    have k1 := (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right m3 (abs_nonneg (z0 * z1))))
    have k2 : K0 s * (NumD1.DR_1_0 (tin s) * (-3 * aJ B τ 1 0 s - 17 * aJ B τ 2 0 s + 2 * aJ B τ 2 1 s)
            + NumD1.DR_2_0 (tin s) * (4 * aJ B τ 2 0 s)) * z1 ^ 2
        ≤ K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_0_topJ_1 (tin s) * z1 ^ 2 :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans tp) (sq_nonneg _)
    have k1' : K0 s * (2 * NumD1.DR_3_0 (tin s) * aJ B τ 2 0 s) * (z0 * z1)
        ≤ K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_0_cls01_data_0_0 (tin s) * |z0 * z1| := k1
    linarith
  rw [eA, eC, eD]
  linarith

end Fixed

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW0.piece_ramp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms piece_ramp

end CWFlow.Hairclip.Step3.SA.D1.PW0
