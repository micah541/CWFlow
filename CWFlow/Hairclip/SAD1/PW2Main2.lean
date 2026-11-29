import CWFlow.Hairclip.SAD1.PW2Main

/-!
# D1_L2 (fork M): the group lemmas (G4)–(G6) and **`pw2_of_specs`** — `PW2` from the unit statements and `Nums2`

Records `writeup/lean_wp/D1_L2/` (LOG_M.md). New file. Level-2 analogue of the second part of `PW1Main2.lean`.
The `c_ss` cross term `xterm2` is taken by `Asm2.crossSpec2_EA` (review `R_L2S` route (a)); its two ramp pieces
`KX2∫_ramp Ξz₂²`, `KX1∫_ramp Ξz₁²` are absorbed by the ramp parts `e28·Gh22·∫_ramp Ξz₂²`, `G21·e28·∫_ramp Ξz₁²` of the
right-hand side, which no other term spends (the ramp `z₂²`, `z₁²` rates go into `src2` through `Fq22`, `Fq21`).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW2.M

open Cut (epsF om rem1 rem2 tin tout XiJ)
open CWFlow.Hairclip.Step3.SA.D1.Div
open PW0 (Pp lg Th K0 Th_nonneg K0_nonneg Ghat cz aS aO core_cut lo_lt_l28 l28_lt_hi exp_mem_Icc zeq rampG_eq
  outer_eq ramp_sub split8 exp_cont_ramp)
open PW1 (fT fW cont_fT cont_fW)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700
local notation "l28" => Real.log 28
local notation "l350" => Real.log 350

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}
variable {YC0C YC1C YC2C YC3C UC YC0S YC1S YC2S YC3S US YC0O YC1O YC2O YC3O UO : ℝ}
  {A2C A2R A2S A2M A2O UuC UuR UuS UuM UuO fw1 fw2 of1 of2 k0 k1 k2 dl : ℝ}
  {LY2 LY3 LU LS2 LS3 LSU : ℝ → ℝ}

set_option hygiene false in
local notation "IB[" a "," b "]" => ∫ s in Real.log a..Real.log b, bQ2 B τ' τ s
set_option hygiene false in
local notation "IT[" k "," a "," b "]" => ∫ s in Real.log a..Real.log b, fT B τ' τ k s
set_option hygiene false in
local notation "ICL[" a "," b "]" => ∫ s in Real.log a..Real.log b, fCL B τ' τ s
set_option hygiene false in
local notation "ICS[" a "," b "]" => ∫ s in Real.log a..Real.log b, fCS B τ' τ s
set_option hygiene false in
local notation "IL[" a "," b "]" => ∫ s in Real.log a..Real.log b, fL2 (tL2 LY2 LS2) (tL2 LY3 LS3) (tL2 LU LSU) B τ' τ s
set_option hygiene false in
local notation "IY[" a "," b "]" => ∫ s in Real.log a..Real.log b, fY2 B τ' τ s
set_option hygiene false in
local notation "IK[" c "," a "," b "]" => ∫ s in Real.log a..Real.log b, fK2 c B τ' τ s
set_option hygiene false in
local notation "IW[" k "," a "," b "]" => ∫ s in Real.log a..Real.log b, fW B τ' τ k s
set_option hygiene false in
local notation "IE[" a "," b "]" => ∫ s in Real.log a..Real.log b, SA.epsOm s * zJ B τ' τ 4 s ^ 2

section Fixed

variable (hN : NumD1.NumD1) (h : SAHypT S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ')
include hN h hlt hτ

/-- (G4) the rates: ramp shares (into `Fq22`, `Fq21`, `Fq20`), rate domination (index 2), couplings (indices 0, 1). -/
theorem g_rate2 (hn : Nums2 YC0C YC1C YC2C UC YC0S YC1S YC2S US YC0O YC1O YC2O UO A2C A2R A2S A2M A2O UuC UuR UuS UuM UuO
      fw1 fw2 of1 of2 k0 k1 k2 dl) :
    ((YC2C + A2C) * IT[2, 14, 28] + IK[cp2 0, 14, 28]
      + (∫ s in lo..l28, K0 s * NumD1.prof NumD1L2.BR NumD1L2.c_F2_ramp_2_q_2_1 (tin s) * zJ B τ' τ 2 s ^ 2)
      ≤ (∫ s in lo..l28, Asm2.Fq22 (Real.exp s) * zJ B τ' τ 2 s ^ 2)) ∧
    (YC0C * IT[0, 14, 28] + (∫ s in lo..l28, K0 s * NumD1.prof NumD1L2.BR NumD1L2.c_F2_ramp_2_q_0_0 (tin s) * zJ B τ' τ 0 s ^ 2)
      ≤ (∫ s in lo..l28, Asm2.Fq20 (Real.exp s) * zJ B τ' τ 0 s ^ 2)) ∧
    (YC1C * IT[1, 14, 28] + (∫ s in lo..l28, K0 s * NumD1.prof NumD1L2.BR NumD1L2.c_F2_ramp_2_q_1_1 (tin s) * zJ B τ' τ 1 s ^ 2)
      ≤ (∫ s in lo..l28, Asm2.Fq21 (Real.exp s) * zJ B τ' τ 1 s ^ 2)) ∧
    ((YC2C + A2C) * IT[2, 28, 40] + IK[cp2 1, 28, 40] ≤ e28 * Asm2.Gh22 * IW[2, 28, 40]) ∧
    ((YC2C + A2C) * IT[2, 40, 50] + IK[cp2 2, 40, 50] ≤ e28 * Asm2.Gh22 * IW[2, 40, 50]) ∧
    ((YC2C + A2R) * IT[2, 50, 60] + IK[cp2 3, 50, 60] ≤ e28 * Asm2.Gh22 * IW[2, 50, 60]) ∧
    ((YC2S + A2S) * IT[2, 60, 175] + IK[cp2 4, 60, 175] ≤ e28 * Asm2.Gh22 * IW[2, 60, 175]) ∧
    ((YC2S + A2S) * IT[2, 175, 250] + IK[cp2 5, 175, 250] ≤ e28 * Asm2.Gh22 * IW[2, 175, 250]) ∧
    ((YC2S + A2M) * IT[2, 250, 350] + IK[cp2 6, 250, 350] ≤ e28 * Asm2.Gh22 * IW[2, 250, 350]) ∧
    ((YC2O + A2O) * IT[2, 350, 700] + IK[cp2 7, 350, 700]
      ≤ e28 * Asm2.Gh22 * IW[2, 350, 700] + Y2L * 2.5701748939521e-11 * ∫ s in l350..hi, zJ B τ' τ 2 s ^ 2) ∧
    (YC0C * IT[0, 28, 40] ≤ e28 * G20 * IW[0, 28, 40]) ∧ (YC0C * IT[0, 40, 50] ≤ e28 * G20 * IW[0, 40, 50]) ∧
    (YC0C * IT[0, 50, 60] ≤ e28 * G20 * IW[0, 50, 60]) ∧ (YC0S * IT[0, 60, 175] ≤ e28 * G20 * IW[0, 60, 175]) ∧
    (YC0S * IT[0, 175, 250] ≤ e28 * G20 * IW[0, 175, 250]) ∧ (YC0S * IT[0, 250, 350] ≤ e28 * G20 * IW[0, 250, 350]) ∧
    (YC0O * IT[0, 350, 700] ≤ e28 * G20 * IW[0, 350, 700]) ∧
    (YC1C * IT[1, 28, 40] ≤ e28 * G21 * IW[1, 28, 40]) ∧ (YC1C * IT[1, 40, 50] ≤ e28 * G21 * IW[1, 40, 50]) ∧
    (YC1C * IT[1, 50, 60] ≤ e28 * G21 * IW[1, 50, 60]) ∧ (YC1S * IT[1, 60, 175] ≤ e28 * G21 * IW[1, 60, 175]) ∧
    (YC1S * IT[1, 175, 250] ≤ e28 * G21 * IW[1, 175, 250]) ∧ (YC1S * IT[1, 250, 350] ≤ e28 * G21 * IW[1, 250, 350]) ∧
    (YC1O * IT[1, 350, 700] ≤ e28 * G21 * IW[1, 350, 700]) := by
  have L : ∀ {a b : ℝ}, 0 < a → a ≤ b → Real.log a ≤ Real.log b := fun ha hab => lg ha hab
  have cpos : ∀ k < 8, 0 < cp2 k := cp2_pos
  obtain ⟨n0C, n1C, n0S, n1S, n0O, n1O⟩ := hn.nn
  obtain ⟨m1, m2, m3, m4, m5⟩ := hn.nn2
  have r0 := rate_ramp2 h hlt hτ hn.r0
  have r0z : YC0C * IT[0, 14, 28] + (∫ s in lo..l28, K0 s * NumD1.prof NumD1L2.BR NumD1L2.c_F2_ramp_2_q_0_0 (tin s) * zJ B τ' τ 0 s ^ 2)
      ≤ (∫ s in lo..l28, Asm2.Fq20 (Real.exp s) * zJ B τ' τ 0 s ^ 2) :=
    rate_rampLow h hlt hτ 0 (c := NumD1L2.c_F2_ramp_2_q_0_0) (G := 3.0154376213665e0) n0C hn.q0
  have r0o : YC1C * IT[1, 14, 28] + (∫ s in lo..l28, K0 s * NumD1.prof NumD1L2.BR NumD1L2.c_F2_ramp_2_q_1_1 (tin s) * zJ B τ' τ 1 s ^ 2)
      ≤ (∫ s in lo..l28, Asm2.Fq21 (Real.exp s) * zJ B τ' τ 1 s ^ 2) :=
    rate_rampLow h hlt hτ 1 (c := NumD1L2.c_F2_ramp_2_q_1_1) (G := 1.1855212858759e2) n1C hn.q1
  have hYa0 : (0 : ℝ) ≤ YaL := by unfold YaL; norm_num
  have hY10 : (0 : ℝ) ≤ Y1L := by unfold Y1L; norm_num
  have hY20 : (0 : ℝ) ≤ Y2L := by unfold Y2L; norm_num
  have hPa : 0 ≤ P1a ∧ 0 ≤ P2a := by unfold P1a P2a Y1L YaL; norm_num
  have hPb : 0 ≤ P1b ∧ 0 ≤ P2b := by unfold P1b P2b Y2L Y1L; norm_num
  have r1 := rate_mid2 h hlt hτ (p := l28) (q := Real.log 40) (c := cp2 1) (YC2 := YC2C + A2C) (ya := 28) (Yhi := YaL)
    (P1 := 0) (P2 := 0) (G := Asm2.Gh22) (L (by norm_num) (by norm_num)) le_rfl (L (by norm_num) (by norm_num))
    (by norm_num) le_rfl (cpos 1 (by norm_num))
    (fun s hs => by obtain ⟨a, b, c⟩ := YL_low hs.2.le; rw [a, b, c]; simp)
    (ghat_nn m1 hYa0 (cpos 1 (by norm_num)) le_rfl le_rfl) hn.r1
  have r2 := rate_mid2 h hlt hτ (p := Real.log 40) (q := Real.log 50) (c := cp2 2) (YC2 := YC2C + A2C) (ya := 40) (Yhi := Y1L)
    (P1 := P1a) (P2 := P2a) (G := Asm2.Gh22) (L (by norm_num) (by norm_num)) (L (by norm_num) (by norm_num))
    (L (by norm_num) (by norm_num)) (by norm_num) le_rfl (cpos 2 (by norm_num))
    (fun s hs => YL_rise1 hs.2.le) (ghat_nn m1 hY10 (cpos 2 (by norm_num)) hPa.1 hPa.2) hn.r2
  have r3 := rate_mid2 h hlt hτ (p := Real.log 50) (q := Real.log 60) (c := cp2 3) (YC2 := YC2C + A2R) (ya := 50) (Yhi := Y1L)
    (P1 := 0) (P2 := 0) (G := Asm2.Gh22) (L (by norm_num) (by norm_num)) (L (by norm_num) (by norm_num))
    (L (by norm_num) (by norm_num)) (by norm_num) le_rfl (cpos 3 (by norm_num))
    (fun s hs => by
      obtain ⟨a, b, c⟩ := YL_mid hs.1.le (hs.2.le.trans (L (by norm_num) (by norm_num))); rw [a, b, c]; simp)
    (ghat_nn m2 hY10 (cpos 3 (by norm_num)) le_rfl le_rfl) hn.r3
  have r4 := rate_mid2 h hlt hτ (p := Real.log 60) (q := Real.log 175) (c := cp2 4) (YC2 := YC2S + A2S) (ya := 60) (Yhi := Y1L)
    (P1 := 0) (P2 := 0) (G := Asm2.Gh22) (L (by norm_num) (by norm_num)) (L (by norm_num) (by norm_num))
    (L (by norm_num) (by norm_num)) (by norm_num) le_rfl (cpos 4 (by norm_num))
    (fun s hs => by
      obtain ⟨a, b, c⟩ := YL_mid ((L (by norm_num) (by norm_num) : Real.log 50 ≤ Real.log 60).trans hs.1.le) hs.2.le
      rw [a, b, c]; simp)
    (ghat_nn m3 hY10 (cpos 4 (by norm_num)) le_rfl le_rfl) hn.r4
  have r5 := rate_mid2 h hlt hτ (p := Real.log 175) (q := Real.log 250) (c := cp2 5) (YC2 := YC2S + A2S) (ya := 175)
    (Yhi := Y2L) (P1 := P1b) (P2 := P2b) (G := Asm2.Gh22) (L (by norm_num) (by norm_num)) (L (by norm_num) (by norm_num))
    (L (by norm_num) (by norm_num)) (by norm_num) le_rfl (cpos 5 (by norm_num))
    (fun s hs => YL_rise2 hs.1.le) (ghat_nn m3 hY20 (cpos 5 (by norm_num)) hPb.1 hPb.2) hn.r5
  have r6 := rate_mid2 h hlt hτ (p := Real.log 250) (q := l350) (c := cp2 6) (YC2 := YC2S + A2M) (ya := 250) (Yhi := Y2L)
    (P1 := 0) (P2 := 0) (G := Asm2.Gh22) (L (by norm_num) (by norm_num)) (L (by norm_num) (by norm_num)) le_rfl
    (by norm_num) le_rfl (cpos 6 (by norm_num))
    (fun s hs => by obtain ⟨a, b, c⟩ := YL_high hs.1.le; rw [a, b, c]; simp)
    (ghat_nn m4 hY20 (cpos 6 (by norm_num)) le_rfl le_rfl) hn.r6
  have r7 := rate_out2 h hlt hτ hN (c := cp2 7) (YC2 := YC2O + A2O) (G := Asm2.Gh22) (cpos 7 (by norm_num))
    (ghat_nn m5 hY20 (cpos 7 (by norm_num)) le_rfl le_rfl) hn.r7
  have R0 : ∀ (k : ℕ) {a b ya YC0 G : ℝ}, 14 ≤ a → a ≤ b → b ≤ 700 → 0 < ya → ya ≤ a → 0 ≤ YC0 →
      (ya ^ 4)⁻¹ * YC0 ≤ e28 * G →
      YC0 * (∫ s in Real.log a..Real.log b, fT B τ' τ k s) ≤ e28 * G * ∫ s in Real.log a..Real.log b, fW B τ' τ k s :=
    by
      intro k a b ya YC0 G h1 h2 h3 hya hya' hY0 hnum
      exact rateLow_piece h hlt hτ k (L (by linarith) h2) (L (by norm_num) h1) (L (by linarith) h3) hya (L hya hya')
        hY0 hnum
  have c1 := R0 0 (a := 28) (b := 40) (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 28) le_rfl n0C hn.c0C
  have c2 := R0 0 (a := 40) (b := 50) (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 28) (by norm_num) n0C hn.c0C
  have c3 := R0 0 (a := 50) (b := 60) (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 28) (by norm_num) n0C hn.c0C
  have c4 := R0 0 (a := 60) (b := 175) (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 60) le_rfl n0S hn.c0S
  have c5 := R0 0 (a := 175) (b := 250) (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 60) (by norm_num) n0S hn.c0S
  have c6 := R0 0 (a := 250) (b := 350) (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 60) (by norm_num) n0S hn.c0S
  have c7 := R0 0 (a := 350) (b := 700) (by norm_num) (by norm_num) le_rfl (by norm_num : (0 : ℝ) < 350) le_rfl n0O hn.c0O
  have d1 := R0 1 (a := 28) (b := 40) (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 28) le_rfl n1C hn.c1C
  have d2 := R0 1 (a := 40) (b := 50) (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 28) (by norm_num) n1C hn.c1C
  have d3 := R0 1 (a := 50) (b := 60) (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 28) (by norm_num) n1C hn.c1C
  have d4 := R0 1 (a := 60) (b := 175) (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 60) le_rfl n1S hn.c1S
  have d5 := R0 1 (a := 175) (b := 250) (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 60) (by norm_num) n1S hn.c1S
  have d6 := R0 1 (a := 250) (b := 350) (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 60) (by norm_num) n1S hn.c1S
  have d7 := R0 1 (a := 350) (b := 700) (by norm_num) (by norm_num) le_rfl (by norm_num : (0 : ℝ) < 350) le_rfl n1O hn.c1O
  exact ⟨r0, r0z, r0o, r1, r2, r3, r4, r5, r6, r7, c1, c2, c3, c4, c5, c6, c7, d1, d2, d3, d4, d5, d6, d7⟩

omit hN in
/-- (G5) the dissipation budgets of the pieces. -/
theorem g_diss2 (hn : Nums2 YC0C YC1C YC2C UC YC0S YC1S YC2S US YC0O YC1O YC2O UO A2C A2R A2S A2M A2O UuC UuR UuS UuM UuO
      fw1 fw2 of1 of2 k0 k1 k2 dl) :
    ((bcR + Asm2.deltaTop + Asm2.delta24) * Asm0.aminR + UC + UuC) * IT[4, 14, 28] ≤ 2 * Asm0.aminR * IT[4, 14, 28] ∧
    rExp 2 * ac * IE[28, 40] ≤ (2 * ac - UC - UuC - cp2 1) * IT[4, 28, 40] ∧
    rExp 2 * ac * IE[40, 50] ≤ (2 * ac - UC - UuC - cp2 2) * IT[4, 40, 50] ∧
    rExp 2 * ac * IE[50, 60] ≤ (2 * ac - UC - UuR - cp2 3) * IT[4, 50, 60] ∧
    rExp 2 * ac * IE[60, 175] ≤ (2 * aS - US - UuS - cp2 4) * IT[4, 60, 175] ∧
    rExp 2 * ac * IE[175, 250] ≤ (2 * aS - US - UuS - cp2 5) * IT[4, 175, 250] ∧
    rExp 2 * ac * IE[250, 350] ≤ (2 * aS - US - UuM - cp2 6) * IT[4, 250, 350] ∧
    0 ≤ (2 * aO - UO - UuO - cp2 7 - dl * aO) * IT[4, 350, 700] := by
  have L : ∀ {a b : ℝ}, 0 < a → a ≤ b → Real.log a ≤ Real.log b := fun ha hab => lg ha hab
  have T4 : ∀ {a b : ℝ}, 0 < a → a ≤ b → 0 ≤ ∫ s in Real.log a..Real.log b, fT B τ' τ 4 s :=
    fun ha hab => intervalIntegral.integral_nonneg (L ha hab) fun s _ => mul_nonneg (Th_nonneg s) (sq_nonneg _)
  have D0 := mul_le_mul_of_nonneg_right hn.d0 (T4 (a := 14) (b := 28) (by norm_num) (by norm_num))
  have DM : ∀ {a b : ℝ} {X : ℝ}, 28 ≤ a → a ≤ b → b ≤ 350 → rExp 2 * ac ≤ X →
      rExp 2 * ac * (∫ s in Real.log a..Real.log b, SA.epsOm s * zJ B τ' τ 4 s ^ 2)
        ≤ X * ∫ s in Real.log a..Real.log b, fT B τ' τ 4 s := by
    intro a b X h1 h2 h3 hX
    rw [← fT4_mid h hlt hτ (L (by linarith) h2) (L (by norm_num) h1) (L (by linarith) h3)]
    exact mul_le_mul_of_nonneg_right hX (T4 (by linarith) h2)
  have D1 := DM (a := 28) (b := 40) (by norm_num) (by norm_num) (by norm_num) hn.dC
  have D2 := DM (a := 40) (b := 50) (by norm_num) (by norm_num) (by norm_num) hn.d2
  have D3 := DM (a := 50) (b := 60) (by norm_num) (by norm_num) (by norm_num) hn.dR
  have D4 := DM (a := 60) (b := 175) (by norm_num) (by norm_num) (by norm_num) hn.dS
  have D5 := DM (a := 175) (b := 250) (by norm_num) (by norm_num) (by norm_num) hn.d5
  have D6 := DM (a := 250) (b := 350) (by norm_num) (by norm_num) (by norm_num) hn.dM
  have D7 := mul_nonneg hn.dO (T4 (a := 350) (b := 700) (by norm_num) (by norm_num))
  exact ⟨D0, D1, D2, D3, D4, D5, D6, D7⟩

omit hN in
/-- (G6) the outer data `N̄²` and `κᵒ_{2k}`. -/
theorem g_out2 (hn : Nums2 YC0C YC1C YC2C UC YC0S YC1S YC2S US YC0O YC1O YC2O UO A2C A2R A2S A2M A2O UuC UuR UuS UuM UuO
      fw1 fw2 of1 of2 k0 k1 k2 dl) :
    k0 * (∫ s in l350..hi, zJ B τ' τ 0 s ^ 2) + k1 * (∫ s in l350..hi, zJ B τ' τ 1 s ^ 2)
      + k2 * (∫ s in l350..hi, zJ B τ' τ 2 s ^ 2) + Y2L * 2.5701748939521e-11 * (∫ s in l350..hi, zJ B τ' τ 2 s ^ 2)
      + (of1 + of2) * N2 2 ≤ kap20 * N2 0 + kap21 * N2 1 + kap22 * N2 2 := by
  have o0 := h.outer τ hτ 0
  have o1 := h.outer τ hτ 1
  have o2 := h.outer τ hτ 2
  rw [outer_eq h hlt hτ] at o0 o1 o2
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at o0 o1 o2
  obtain ⟨n0, n1, n2⟩ := hn.kn
  have hN2 : ∀ k : Fin 3, 0 ≤ N2 k := N2_nonnegT h
  have hY : (0 : ℝ) ≤ Y2L * 2.5701748939521e-11 := by unfold Y2L; norm_num
  have O0 := mul_le_mul_of_nonneg_left o0 n0
  have O1 := mul_le_mul_of_nonneg_left o1 n1
  have O2 := mul_le_mul_of_nonneg_left o2 (add_nonneg n2 hY)
  have K0' := mul_le_mul_of_nonneg_right hn.k0 (hN2 0)
  have K1' := mul_le_mul_of_nonneg_right hn.k1 (hN2 1)
  have hk2 := hn.k2
  simp only [supRho] at hk2
  have K2' := mul_le_mul_of_nonneg_right hk2 (hN2 2)
  linarith [O0, O1, O2, K0', K1', K2']

end Fixed

set_option hygiene false in
local notation "IR2" => ∫ s in lo..l28, NumD1.epsOmY (Real.exp s) * zJ B τ' τ 2 s ^ 2

/-- **`PW2` from the unit statements.** -/
theorem pw2_of_specs (hSum : SumSpec2) (hBC : BaseSpec2 14 60 YC0C YC1C YC2C YC3C UC W2C W3C WsC)
    (hBS : BaseSpec2 60 350 YC0S YC1S YC2S YC3S US W2S W3S WsS)
    (hBO : BaseSpec2 350 700 YC0O YC1O YC2O YC3O UO W2O W3O WsO)
    (hL4 : L4Spec2 LY2 LY3 LU fw1 of1) (hS33 : S33Spec LS2 LS3 LSU fw2 of2)
    (hLint1 : ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHypT S D B τ' N2 →
      B.τ₁ < τ' → ∀ τ ∈ Icc B.τ₁ τ', IntervalIntegrable (fL2 LY2 LY3 LU B τ' τ) volume lo hi)
    (hLint2 : ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHypT S D B τ' N2 →
      B.τ₁ < τ' → ∀ τ ∈ Icc B.τ₁ τ', IntervalIntegrable (fL2 LS2 LS3 LSU B τ' τ) volume lo hi)
    (hR : Reg2 (tL2 LY2 LS2) (tL2 LY3 LS3) (tL2 LU LSU) YC3C YC3S YC3O A2C A2R A2S A2M A2O UuC UuR UuS UuM UuO)
    (hCR : CutRampSpec2) (hCO : CutOutSpec2 k0 k1 k2 dl)
    (hn : Nums2 YC0C YC1C YC2C UC YC0S YC1S YC2S US YC0O YC1O YC2O UO A2C A2R A2S A2M A2O UuC UuR UuS UuM UuO
      fw1 fw2 of1 of2 k0 k1 k2 dl)
    (hN : NumD1.NumD1) (hN2 : NumD1L2.NumD1L2) (h : SAHypT S D B τ' N2) : Asm2.PW2 B τ' N2 (Asm2.src2 B) := by
  intro τ hτo
  have hlt : B.τ₁ < τ' := hτo.1.trans hτo.2
  have hτ : τ ∈ Icc B.τ₁ τ' := ⟨hτo.1.le, hτo.2.le⟩
  have hcross := Asm2.crossSpec2_EA h hτo
  obtain ⟨hsum, hQi, hbc⟩ := hSum S D B τ' N2 h hlt τ hτ
  rw [hsum]
  have L : ∀ {a b : ℝ}, 0 < a → a ≤ b → Real.log a ≤ Real.log b := fun ha hab => lg ha hab
  have sQ := split8 hQi
  simp only [Pp] at sQ
  rw [sQ]
  have PQ : ∀ {a b : ℝ}, 14 ≤ a → a ≤ b → b ≤ 700 →
      IntervalIntegrable (cQ2 B τ' τ) volume (Real.log a) (Real.log b) ∧
      (∫ s in Real.log a..Real.log b, Qs2 B τ' τ s)
        = (∫ s in Real.log a..Real.log b, bQ2 B τ' τ s) + ∫ s in Real.log a..Real.log b, cQ2 B τ' τ s :=
    fun h1 h2 h3 => piece_Q2 h hlt hτ (L (by linarith) h2) (L (by norm_num) h1) (L (by linarith) h3) hQi hbc
  rw [(PQ (a := 14) (b := 28) (by norm_num) (by norm_num) (by norm_num)).2, (PQ (a := 28) (b := 40) (by norm_num) (by norm_num) (by norm_num)).2, (PQ (a := 40) (b := 50) (by norm_num) (by norm_num) (by norm_num)).2, (PQ (a := 50) (b := 60) (by norm_num) (by norm_num) (by norm_num)).2, (PQ (a := 60) (b := 175) (by norm_num) (by norm_num) (by norm_num)).2, (PQ (a := 175) (b := 250) (by norm_num) (by norm_num) (by norm_num)).2, (PQ (a := 250) (b := 350) (by norm_num) (by norm_num) (by norm_num)).2, (PQ (a := 350) (b := 700) (by norm_num) (by norm_num) (by norm_num)).2]
  have CZ : ∀ {a b : ℝ}, 28 ≤ a → a ≤ b → b ≤ 350 → (∫ s in Real.log a..Real.log b, cQ2 B τ' τ s) = 0 :=
    fun h1 h2 h3 => cut_zero2 h hlt hτ (L (by linarith) h2) (L (by norm_num) h1) (L (by linarith) h3)
  rw [CZ (a := 28) (b := 40) (by norm_num) (by norm_num) (by norm_num), CZ (a := 40) (b := 50) (by norm_num) (by norm_num) (by norm_num), CZ (a := 50) (b := 60) (by norm_num) (by norm_num) (by norm_num), CZ (a := 60) (b := 175) (by norm_num) (by norm_num) (by norm_num), CZ (a := 175) (b := 250) (by norm_num) (by norm_num) (by norm_num), CZ (a := 250) (b := 350) (by norm_num) (by norm_num) (by norm_num)]
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := g_base2 hN hN2 h hlt hτ hbc hBC hBS hBO
  obtain ⟨hcl, y0, y1, y2, y3, y4, y5, y6, y7⟩ := g_Y2 hN hN2 h hlt hτ hL4 hS33 (hLint1 S D B τ' N2 h hlt τ hτ)
    (hLint2 S D B τ' N2 h hlt τ hτ) hR
  have hL := g_L2 hN hN2 h hlt hτ
  obtain ⟨r0, r0z, r0o, r1, r2, r3, r4, r5, r6, r7, c1, c2, c3, c4, c5, c6, c7, d1, d2, d3, d4, d5, d6, d7⟩ :=
    g_rate2 hN h hlt hτ hn
  obtain ⟨D0, D1, D2, D3, D4, D5, D6, D7⟩ := g_diss2 h hlt hτ hn
  have hO := g_out2 h hlt hτ hn
  have cr := hCR S D B τ' N2 h hN hN2 hlt τ hτ
  have co := hCO S D B τ' N2 h hN hN2 hlt τ hτ
  have e0 : (∫ s in lo..l28, Th s * zJ B τ' τ 4 s ^ 2) = ∫ s in lo..l28, fT B τ' τ 4 s := rfl
  have e7 : (∫ s in l350..hi, Th s * zJ B τ' τ 4 s ^ 2) = ∫ s in l350..hi, fT B τ' τ 4 s := rfl
  rw [e0] at cr
  rw [e7] at co
  have nn : ∀ {p q : ℝ} {f : ℝ → ℝ}, p ≤ q → (∀ s, 0 ≤ f s) → 0 ≤ ∫ s in p..q, f s :=
    fun hpq hf => intervalIntegral.integral_nonneg hpq fun s _ => hf s
  have fWn : ∀ k s, 0 ≤ fW B τ' τ k s := fun k s => mul_nonneg (PW0.wA_nonneg s) (sq_nonneg _)
  have hE2 : EA B 2 τ = ∫ s in lo..hi, fW B τ' τ 2 s := PW1.EA_eqk h hlt hτ 2
  have hE1 : EA B 1 τ = ∫ s in lo..hi, fW B τ' τ 1 s := PW1.EA_eqk h hlt hτ 1
  have hE0 : EA B 0 τ = ∫ s in lo..hi, fW B τ' τ 0 s := PW1.EA_eqk h hlt hτ 0
  have sW2 := split8 ((cont_fW h hlt hτ 2 le_rfl le_rfl).intervalIntegrable_of_Icc (μ := volume) Cut.lohi)
  have sW1 := split8 ((cont_fW h hlt hτ 1 le_rfl le_rfl).intervalIntegrable_of_Icc (μ := volume) Cut.lohi)
  have sW0 := split8 ((cont_fW h hlt hτ 0 le_rfl le_rfl).intervalIntegrable_of_Icc (μ := volume) Cut.lohi)
  simp only [Pp] at sW2 sW1 sW0
  have W00 := nn (f := fW B τ' τ 0) lo_lt_l28.le (fWn 0)
  have W10 := nn (f := fW B τ' τ 1) lo_lt_l28.le (fWn 1)
  have W20 := nn (f := fW B τ' τ 2) lo_lt_l28.le (fWn 2)
  -- the cross term: its ramp pieces into the unspent ramp parts of the right-hand side
  have eX2 : (∫ s in lo..l28, wA s * zJ B τ' τ 2 s ^ 2) = ∫ s in lo..l28, fW B τ' τ 2 s := rfl
  have eX1 : (∫ s in lo..l28, wA s * zJ B τ' τ 1 s ^ 2) = ∫ s in lo..l28, fW B τ' τ 1 s := rfl
  rw [eX2, eX1] at hcross
  have X2 := mul_le_mul_of_nonneg_right Asm2.KX2_le W20
  have X1 := mul_le_mul_of_nonneg_right Asm2.KX1_le' W10
  have hG20 : 0 ≤ G20 * e28 := by unfold e28 G20; norm_num
  have W0n := mul_le_mul_of_nonneg_left W00 hG20
  have hX := XA2_eq h hlt hτ
  have cE : ContinuousOn (fun s => SA.epsOm s * zJ B τ' τ 4 s ^ 2) (Icc l28 l350) :=
    continuous_epsOm.continuousOn.mul (((cz h hlt hτ 4).mono (Icc_subset_Icc lo_lt_l28.le
      (L (by norm_num) (by norm_num)))).pow 2)
  have sX := PW0.split6 (cE.intervalIntegrable_of_Icc (μ := volume) (L (by norm_num) (by norm_num)))
  simp only [Pp] at sX
  have hoh : ohOf SAlit.kap N2 2 = kap20 * N2 0 + kap21 * N2 1 + kap22 * N2 2 := by
    simp [ohOf, SAlit, Fin.sum_univ_three]
  have hsrc : Asm2.src2 B τ = Asm0.cbar0 * (∫ s in lo..l28, Asm0.Finf (Real.exp s) * zJ B τ' τ 2 s ^ 2)
      + (∫ s in lo..l28, Asm2.Fq20 (Real.exp s) * zJ B τ' τ 0 s ^ 2)
      + (∫ s in lo..l28, Asm2.Fq21 (Real.exp s) * zJ B τ' τ 1 s ^ 2)
      + (∫ s in lo..l28, Asm2.Fq22 (Real.exp s) * zJ B τ' τ 2 s ^ 2)
      + Asm2.Ktop * (∫ s in lo..l28, Asm2.FtopY (Real.exp s) * zJ B τ' τ 2 s ^ 2)
      + (∫ s in lo..l28, Asm2.Ftop2 (Real.exp s) * zJ B τ' τ 2 s ^ 2)
      + (∫ s in lo..l28, Asm2.F22 (Real.exp s) * zJ B τ' τ 2 s ^ 2)
      + (∫ s in lo..l28, Asm2.F23 (Real.exp s) * |zJ B τ' τ 2 s * zJ B τ' τ 3 s|)
      + Asm2.Ky24 * (∫ s in lo..l28, Asm2.Fy24 (Real.exp s) * zJ B τ' τ 2 s ^ 2)
      + Asm2.Kphi * (∫ s in lo..l28, NumD1.epsOmY (Real.exp s) * |zJ B τ' τ 2 s| ^ 3)
      + Asm2.footw2 * IR2 := by
    unfold Asm2.src2
    rw [rampG_eq h hlt hτ, rampG_eq h hlt hτ, rampG_eq h hlt hτ, rampG_eq h hlt hτ, rampG_eq h hlt hτ,
      rampG_eq h hlt hτ, rampG_eq h hlt hτ, rampG_eq h hlt hτ, rampG_eq h hlt hτ, rampCS23_eq h hlt hτ,
      rampC3_eq h hlt hτ]
    rfl
  have hKphi : Asm2.Kphi = Kcls + Asm2.W33 * 1.5835312516429e1 / 3 := by unfold Asm2.Kphi Kcls; ring
  have hinf := mul_le_mul_of_nonneg_left (inflow_le2 h hlt hτ) Asm0.cbar0_nonneg
  have hcb : (1 / 4 + abar + abar / 14) = Asm0.cbar0 := rfl
  have hcoup := Asm2.coup2_eq (fun i => EA B i τ)
  have hfw := mul_le_mul_of_nonneg_right hn.fw (nn (f := fun s => NumD1.epsOmY (Real.exp s) * zJ B τ' τ 2 s ^ 2)
    lo_lt_l28.le fun s => mul_nonneg (Asm0.epsOmY_nonneg (Real.exp_pos s)) (sq_nonneg _))
  rw [hKphi] at hsrc
  rw [hcb, hsrc, hcoup, hoh, hE2, hE1, hE0, hX, sW2, sW1, sW0, sX]
  rw [hE2, sW2] at hcross
  have hc0 : cp2 0 * (∫ s in lo..l28, fT B τ' τ 4 s) = bcR * Asm0.aminR * ∫ s in lo..l28, fT B τ' τ 4 s := rfl
  linarith only [hinf, b0, b1, b2, b3, b4, b5, b6, b7, cr, co, hcl, y0, y1, y2, y3, y4, y5, y6, y7, hL, r0, r0z, r0o,
    r1, r2, r3, r4, r5, r6, r7, c1, c2, c3, c4, c5, c6, c7, d1, d2, d3, d4, d5, d6, d7, D0, D1, D2, D3, D4, D5, D6, D7,
    W0n, hO, hcross, X2, X1, hfw, hc0]

set_option pp.parens true in
#check @pw2_of_specs

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.M.pw2_of_specs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pw2_of_specs

end CWFlow.Hairclip.Step3.SA.D1.PW2.M
