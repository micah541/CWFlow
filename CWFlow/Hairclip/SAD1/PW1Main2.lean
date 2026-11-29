import CWFlow.Hairclip.SAD1.PW1Main

/-!
# D1_L1: **`pw1_of_specs`** — `PW1` from the unit statements and `Nums`

Records `writeup/lean_wp/D1_L1/`. New file. Assembly of Steps 2–7 at level 1 (`SA:` §A:sec:proof), pieces
`[14, 28, 40, 50, 60, 175, 250, 350, 700]`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW1

open Cut (epsF om rem1 rem2 tin tout XiJ)
open CWFlow.Hairclip.Step3.SA.D1.Div
open PW0 (Pp lg Th K0 Th_nonneg K0_nonneg Ghat cz aS aO core_cut lo_lt_l28 l28_lt_hi exp_mem_Icc zeq rampG_eq
  outer_eq amin_ramp amin_core amin_seg amin_out ramp_sub split8 exp_cont_ramp)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700
local notation "l28" => Real.log 28
local notation "l350" => Real.log 350

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

theorem ghat_nn {Y0 Y c P1 P2 : ℝ} (h0 : 0 ≤ Y0) (h1 : 0 ≤ Y) (hc : 0 < c) (h2 : 0 ≤ P1) (h3 : 0 ≤ P2) :
    0 ≤ Ghat Y0 Y c P1 P2 := by unfold Ghat; positivity

variable {YC0C YC1C YC2C UC YC0S YC1S YC2S US YC0O YC1O YC2O UO LYC LYS LYO of : ℝ} {LY LU : ℝ → ℝ}

set_option hygiene false in
local notation "IB[" a "," b "]" => ∫ s in Real.log a..Real.log b, bQ1 B τ' τ s
set_option hygiene false in
local notation "IT[" k "," a "," b "]" => ∫ s in Real.log a..Real.log b, fT B τ' τ k s
set_option hygiene false in
local notation "IC[" a "," b "]" => ∫ s in Real.log a..Real.log b, fC B τ' τ s
set_option hygiene false in
local notation "IL[" a "," b "]" => ∫ s in Real.log a..Real.log b, fL LY LU B τ' τ s
set_option hygiene false in
local notation "IY[" a "," b "]" => ∫ s in Real.log a..Real.log b, fY1 B τ' τ s
set_option hygiene false in
local notation "IK[" c "," a "," b "]" => ∫ s in Real.log a..Real.log b, fK1 c B τ' τ s
set_option hygiene false in
local notation "IW[" k "," a "," b "]" => ∫ s in Real.log a..Real.log b, fW B τ' τ k s
set_option hygiene false in
local notation "IE[" a "," b "]" => ∫ s in Real.log a..Real.log b, SA.epsOm s * zJ B τ' τ 3 s ^ 2


theorem Lg {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : Real.log a ≤ Real.log b := lg ha hab
theorem inn {a b : ℝ} (h1 : 14 ≤ a) (h2 : b ≤ 700) (hb : 0 < b) : ∀ s ∈ Ioo (Real.log a) (Real.log b), s ∈ Ioo lo hi :=
  fun s hs => ⟨(Lg (by norm_num) h1).trans_lt hs.1, hs.2.trans_le (Lg hb h2)⟩
theorem yS {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : a' ≤ a) (h2 : b ≤ b') :
    ∀ s ∈ Ioo (Real.log a) (Real.log b), Real.exp s ∈ Icc a' b' := fun s hs => by
  have := exp_mem_Icc ha hb ⟨hs.1.le, hs.2.le⟩; exact ⟨h1.trans this.1, this.2.trans h2⟩

section Fixed

variable (hN : NumD1.NumD1) (h : SAHypT S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ')
include hN h hlt hτ

/-- (G1) the base parts of the eight pieces. -/
theorem g_base (hbc : ContinuousOn (bQ1 B τ' τ) (Icc lo hi)) (hBC : BaseSpec 14 60 YC0C YC1C YC2C UC WC1)
    (hBS : BaseSpec 60 350 YC0S YC1S YC2S US WS1) (hBO : BaseSpec 350 700 YC0O YC1O YC2O UO WO1) :
    IB[14, 28] ≤ YC0C * IT[0, 14, 28] + YC1C * IT[1, 14, 28] + YC2C * IT[2, 14, 28] - (2 * Asm0.aminR - UC) * IT[3, 14, 28] + WC1 * IC[14, 28] ∧
    IB[28, 40] ≤ YC0C * IT[0, 28, 40] + YC1C * IT[1, 28, 40] + YC2C * IT[2, 28, 40] - (2 * ac - UC) * IT[3, 28, 40] + WC1 * IC[28, 40] ∧
    IB[40, 50] ≤ YC0C * IT[0, 40, 50] + YC1C * IT[1, 40, 50] + YC2C * IT[2, 40, 50] - (2 * ac - UC) * IT[3, 40, 50] + WC1 * IC[40, 50] ∧
    IB[50, 60] ≤ YC0C * IT[0, 50, 60] + YC1C * IT[1, 50, 60] + YC2C * IT[2, 50, 60] - (2 * ac - UC) * IT[3, 50, 60] + WC1 * IC[50, 60] ∧
    IB[60, 175] ≤ YC0S * IT[0, 60, 175] + YC1S * IT[1, 60, 175] + YC2S * IT[2, 60, 175] - (2 * aS - US) * IT[3, 60, 175] + WS1 * IC[60, 175] ∧
    IB[175, 250] ≤ YC0S * IT[0, 175, 250] + YC1S * IT[1, 175, 250] + YC2S * IT[2, 175, 250] - (2 * aS - US) * IT[3, 175, 250] + WS1 * IC[175, 250] ∧
    IB[250, 350] ≤ YC0S * IT[0, 250, 350] + YC1S * IT[1, 250, 350] + YC2S * IT[2, 250, 350] - (2 * aS - US) * IT[3, 250, 350] + WS1 * IC[250, 350] ∧
    IB[350, 700] ≤ YC0O * IT[0, 350, 700] + YC1O * IT[1, 350, 700] + YC2O * IT[2, 350, 700] - (2 * aO - UO) * IT[3, 350, 700] + WO1 * IC[350, 700] := by
  have L : ∀ {a b : ℝ}, 0 < a → a ≤ b → Real.log a ≤ Real.log b := fun ha hab => lg ha hab
  have inn := @inn; have yS := @yS
  have bC : ∀ {a b : ℝ}, 14 ≤ a → a ≤ b → b ≤ 60 → ∀ {am : ℝ}, (∀ s ∈ Ioo (Real.log a) (Real.log b), am ≤ aJ B τ 2 0 s) →
      (∫ s in Real.log a..Real.log b, bQ1 B τ' τ s)
        ≤ YC0C * (∫ s in Real.log a..Real.log b, fT B τ' τ 0 s) + YC1C * (∫ s in Real.log a..Real.log b, fT B τ' τ 1 s)
          + YC2C * (∫ s in Real.log a..Real.log b, fT B τ' τ 2 s) - (2 * am - UC) * (∫ s in Real.log a..Real.log b, fT B τ' τ 3 s)
          + WC1 * ∫ s in Real.log a..Real.log b, fC B τ' τ s := by
    intro a b h1 h2 h3 am ham
    exact piece_base h hlt hτ (L (by linarith) h2) (L (by norm_num) h1) (L (by linarith) (h3.trans (by norm_num))) hbc
      (fun s hs => hBC S D B τ' N2 h hN hlt τ hτ s (inn h1 (h3.trans (by norm_num)) (by linarith) s hs)
        (yS (by linarith) (by linarith) h1 h3 s hs)) ham
  have bS : ∀ {a b : ℝ}, 60 ≤ a → a ≤ b → b ≤ 350 →
      (∫ s in Real.log a..Real.log b, bQ1 B τ' τ s)
        ≤ YC0S * (∫ s in Real.log a..Real.log b, fT B τ' τ 0 s) + YC1S * (∫ s in Real.log a..Real.log b, fT B τ' τ 1 s)
          + YC2S * (∫ s in Real.log a..Real.log b, fT B τ' τ 2 s) - (2 * aS - US) * (∫ s in Real.log a..Real.log b, fT B τ' τ 3 s)
          + WS1 * ∫ s in Real.log a..Real.log b, fC B τ' τ s := by
    intro a b h1 h2 h3
    exact piece_base h hlt hτ (L (by linarith) h2) (L (by norm_num) (by linarith)) (L (by linarith) (h3.trans (by norm_num)))
      hbc (fun s hs => hBS S D B τ' N2 h hN hlt τ hτ s (inn (by linarith) (h3.trans (by norm_num)) (by linarith) s hs)
        (yS (by linarith) (by linarith) h1 h3 s hs))
      (fun s hs => amin_seg h hτ (inn (by linarith) (h3.trans (by norm_num)) (by linarith) s hs)
        (yS (by linarith) (by linarith) h1 h3 s hs))
  have b0 := bC (le_refl 14) (by norm_num) (by norm_num) (am := Asm0.aminR) fun s hs =>
    amin_ramp h hτ (inn (le_refl 14) (by norm_num) (by norm_num) s hs) (yS (by norm_num) (by norm_num) le_rfl le_rfl s hs)
  have bcore : ∀ {a b : ℝ}, 28 ≤ a → a ≤ b → b ≤ 60 → ∀ s ∈ Ioo (Real.log a) (Real.log b), ac ≤ aJ B τ 2 0 s :=
    fun h1 h2 h3 s hs => amin_core h hτ (inn (by linarith) (h3.trans (by norm_num)) (by linarith) s hs)
      (yS (by linarith) (by linarith) h1 h3 s hs)
  have b1 := bC (by norm_num : (14 : ℝ) ≤ 28) (by norm_num : (28 : ℝ) ≤ 40) (by norm_num) (bcore (le_refl 28) (by norm_num) (by norm_num))
  have b2 := bC (by norm_num : (14 : ℝ) ≤ 40) (by norm_num : (40 : ℝ) ≤ 50) (by norm_num) (bcore (by norm_num) (by norm_num) (by norm_num))
  have b3 := bC (by norm_num : (14 : ℝ) ≤ 50) (by norm_num : (50 : ℝ) ≤ 60) (le_refl 60) (bcore (by norm_num) (by norm_num) (le_refl 60))
  have b4 := bS (le_refl 60) (by norm_num : (60 : ℝ) ≤ 175) (by norm_num)
  have b5 := bS (by norm_num : (60 : ℝ) ≤ 175) (by norm_num : (175 : ℝ) ≤ 250) (by norm_num)
  have b6 := bS (by norm_num : (60 : ℝ) ≤ 250) (by norm_num : (250 : ℝ) ≤ 350) (le_refl 350)
  have b7 : (∫ s in l350..hi, bQ1 B τ' τ s)
      ≤ YC0O * (∫ s in l350..hi, fT B τ' τ 0 s) + YC1O * (∫ s in l350..hi, fT B τ' τ 1 s)
        + YC2O * (∫ s in l350..hi, fT B τ' τ 2 s) - (2 * aO - UO) * (∫ s in l350..hi, fT B τ' τ 3 s)
        + WO1 * ∫ s in l350..hi, fC B τ' τ s :=
    piece_base h hlt hτ (L (by norm_num) (by norm_num)) (L (by norm_num) (by norm_num)) le_rfl hbc
      (fun s hs => hBO S D B τ' N2 h hN hlt τ hτ s (inn (by norm_num) le_rfl (by norm_num) s hs)
        (yS (by norm_num) (by norm_num) le_rfl le_rfl s hs))
      (fun s hs => amin_out h hτ (inn (by norm_num) le_rfl (by norm_num) s hs) (yS (by norm_num) (by norm_num) le_rfl le_rfl s hs))
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩

/-- (G2) the `L⁴` unit split over the pieces, and the `Ỹ` checks per piece. -/
theorem g_Y (hL4 : L4Spec LY LU of)
    (hLint : ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHypT S D B τ' N2 →
      B.τ₁ < τ' → ∀ τ ∈ Icc B.τ₁ τ', IntervalIntegrable (fL LY LU B τ' τ) volume lo hi)
    (hLC : ∀ s ∈ Ioo lo (Real.log 60), LY s ≤ LYC ∧ LU s ≤ ac / 10)
    (hLS : ∀ s ∈ Ioo (Real.log 60) (Real.log 250), LY s ≤ LYS ∧ LU s ≤ ac / 10 * (61 / 52) ^ 2)
    (hLM : ∀ s ∈ Ioo (Real.log 250) l350, YC2S + LY s ≤ 8.5852715389352e2 ∧
      LU s ≤ ac / 10 * (61 / 52) ^ 2 + aO / 10 * (610 / 1166) ^ 2)
    (hLO : ∀ s ∈ Ioo l350 hi, LY s ≤ LYO ∧ LU s ≤ aO / 10)
    (hn : Nums YC0C YC1C YC2C UC YC0S YC1S YC2S US YC0O YC1O YC2O UO LYC LYS LYO of) :
    (WC1 * IC[14, 28] + WC1 * IC[28, 40] + WC1 * IC[40, 50] + WC1 * IC[50, 60] + WS1 * IC[60, 175]
      + WS1 * IC[175, 250] + WS1 * IC[250, 350] + WO1 * IC[350, 700]
      ≤ IL[14, 28] + IL[28, 40] + IL[40, 50] + IL[50, 60] + IL[60, 175] + IL[175, 250] + IL[250, 350] + IL[350, 700]
        + Asm1.footw1 * (∫ s in lo..l28, NumD1.epsOmY (Real.exp s) * zJ B τ' τ 2 s ^ 2) + of * N2 2) ∧
    YC2C * IT[2, 14, 28] + IL[14, 28] ≤ IY[14, 28] + ac / 10 * IT[3, 14, 28] ∧
    YC2C * IT[2, 28, 40] + IL[28, 40] ≤ IY[28, 40] + ac / 10 * IT[3, 28, 40] ∧
    YC2C * IT[2, 40, 50] + IL[40, 50] ≤ IY[40, 50] + ac / 10 * IT[3, 40, 50] ∧
    YC2C * IT[2, 50, 60] + IL[50, 60] ≤ IY[50, 60] + ac / 10 * IT[3, 50, 60] ∧
    YC2S * IT[2, 60, 175] + IL[60, 175] ≤ IY[60, 175] + ac / 10 * (61 / 52) ^ 2 * IT[3, 60, 175] ∧
    YC2S * IT[2, 175, 250] + IL[175, 250] ≤ IY[175, 250] + ac / 10 * (61 / 52) ^ 2 * IT[3, 175, 250] ∧
    YC2S * IT[2, 250, 350] + IL[250, 350] ≤ IY[250, 350]
      + (ac / 10 * (61 / 52) ^ 2 + aO / 10 * (610 / 1166) ^ 2) * IT[3, 250, 350] ∧
    YC2O * IT[2, 350, 700] + IL[350, 700] ≤ IY[350, 700] + aO / 10 * IT[3, 350, 700] := by
  have L : ∀ {a b : ℝ}, 0 < a → a ≤ b → Real.log a ≤ Real.log b := fun ha hab => lg ha hab
  -- the L⁴ unit
  have hW := W1f_split h hlt hτ
  have hl4 := hL4 S D B τ' N2 h hN hlt τ hτ
  rw [hW] at hl4
  have hLi := hLint S D B τ' N2 h hlt τ hτ
  have sL := split8 hLi
  simp only [Pp] at sL
  have eL : (∫ s in lo..hi, Th s * (LY s * zJ B τ' τ 2 s ^ 2 + LU s * zJ B τ' τ 3 s ^ 2))
      = ∫ s in lo..hi, fL LY LU B τ' τ s := rfl
  rw [eL, sL] at hl4
  simp only [Pp] at hl4
  have LI : ∀ {a b : ℝ}, 14 ≤ a → a ≤ b → b ≤ 700 → IntervalIntegrable (fL LY LU B τ' τ) volume (Real.log a) (Real.log b) :=
    fun h1 h2 h3 => hLi.mono_set (by
      rw [uIcc_of_le Cut.lohi, uIcc_of_le (L (by linarith) h2)]; exact Icc_subset_Icc (L (by norm_num) h1) (L (by linarith) h3))
  have Yp : ∀ {a b : ℝ} {YC2 LUk : ℝ}, 14 ≤ a → a ≤ b → b ≤ 700 →
      (∀ s ∈ Ioo (Real.log a) (Real.log b), YC2 + LY s ≤ YL s) → (∀ s ∈ Ioo (Real.log a) (Real.log b), LU s ≤ LUk) →
      YC2 * (∫ s in Real.log a..Real.log b, fT B τ' τ 2 s) + (∫ s in Real.log a..Real.log b, fL LY LU B τ' τ s)
        ≤ (∫ s in Real.log a..Real.log b, fY1 B τ' τ s) + LUk * ∫ s in Real.log a..Real.log b, fT B τ' τ 3 s := by
    intro a b YC2 LUk h1 h2 h3 hY hU
    refine piece_Y h hlt hτ (L (by linarith) h2) (L (by norm_num) h1) (L (by linarith) h3) (LI h1 h2 h3) (fun s hs => ?_) hU
    have := mul_le_mul_of_nonneg_right (hY s hs) (sq_nonneg (zJ B τ' τ 2 s)); linarith
  have inC : ∀ {a b : ℝ}, 14 ≤ a → b ≤ 60 → 0 < b → ∀ s ∈ Ioo (Real.log a) (Real.log b), s ∈ Ioo lo (Real.log 60) :=
    fun h1 h2 hb s hs => ⟨(L (by norm_num) h1).trans_lt hs.1, hs.2.trans_le (L hb h2)⟩
  have yCk : ∀ {a b : ℝ}, 14 ≤ a → b ≤ 60 → 0 < b → ∀ s ∈ Ioo (Real.log a) (Real.log b), YC2C + LY s ≤ YL s :=
    fun h1 h2 hb s hs => by have := (hLC s (inC h1 h2 hb s hs)).1; have := hn.yC; have := YaL_le_YL s; linarith
  have uCk : ∀ {a b : ℝ}, 14 ≤ a → b ≤ 60 → 0 < b → ∀ s ∈ Ioo (Real.log a) (Real.log b), LU s ≤ ac / 10 :=
    fun h1 h2 hb s hs => (hLC s (inC h1 h2 hb s hs)).2
  have y0 := Yp (a := 14) (b := 28) le_rfl (by norm_num) (by norm_num) (yCk le_rfl (by norm_num) (by norm_num)) (uCk le_rfl (by norm_num) (by norm_num))
  have y1 := Yp (a := 28) (b := 40) (by norm_num) (by norm_num) (by norm_num) (yCk (by norm_num) (by norm_num) (by norm_num)) (uCk (by norm_num) (by norm_num) (by norm_num))
  have y2 := Yp (a := 40) (b := 50) (by norm_num) (by norm_num) (by norm_num) (yCk (by norm_num) (by norm_num) (by norm_num)) (uCk (by norm_num) (by norm_num) (by norm_num))
  have y3 := Yp (a := 50) (b := 60) (by norm_num) (by norm_num) (by norm_num) (yCk (by norm_num) le_rfl (by norm_num)) (uCk (by norm_num) le_rfl (by norm_num))
  have inS : ∀ {a b : ℝ}, 60 ≤ a → b ≤ 250 → 0 < b → ∀ s ∈ Ioo (Real.log a) (Real.log b), s ∈ Ioo (Real.log 60) (Real.log 250) :=
    fun h1 h2 hb s hs => ⟨(L (by norm_num) h1).trans_lt hs.1, hs.2.trans_le (L hb h2)⟩
  have yS4 : ∀ {a b : ℝ}, 60 ≤ a → b ≤ 250 → 0 < b → ∀ s ∈ Ioo (Real.log a) (Real.log b), YC2S + LY s ≤ YL s :=
    fun h1 h2 hb s hs => by
      have := (hLS s (inS h1 h2 hb s hs)).1; have := hn.yS
      have := YL_ge_Y1L ((L (by norm_num) (by norm_num) : Real.log 50 ≤ Real.log 60).trans (inS h1 h2 hb s hs).1.le)
      linarith
  have y4 := Yp (a := 60) (b := 175) (by norm_num) (by norm_num) (by norm_num) (yS4 le_rfl (by norm_num) (by norm_num))
    (fun s hs => (hLS s (inS le_rfl (by norm_num) (by norm_num) s hs)).2)
  have y5 := Yp (a := 175) (b := 250) (by norm_num) (by norm_num) (by norm_num) (yS4 (by norm_num) le_rfl (by norm_num))
    (fun s hs => (hLS s (inS (by norm_num) le_rfl (by norm_num) s hs)).2)
  have y6 := Yp (a := 250) (b := 350) (YC2 := YC2S) (LUk := ac / 10 * (61 / 52) ^ 2 + aO / 10 * (610 / 1166) ^ 2) (by norm_num) (by norm_num) (by norm_num)
    (fun s hs => by
      have := (hLM s hs).1; have := hn.yM; rw [(YL_high hs.1.le).1]; linarith)
    (fun s hs => (hLM s hs).2)
  have y7 := Yp (a := 350) (b := 700) (YC2 := YC2O) (LUk := aO / 10) (by norm_num) (by norm_num) le_rfl
    (fun s hs => by
      have := (hLO s hs).1; have := hn.yO
      rw [(YL_high ((L (by norm_num) (by norm_num) : Real.log 250 ≤ l350).trans hs.1.le)).1]; linarith)
    (fun s hs => (hLO s hs).2)
  exact ⟨hl4, y0, y1, y2, y3, y4, y5, y6, y7⟩

/-- (G3) Lemma L(ii) on the pieces. -/
theorem g_L :
    IY[14, 28] + IY[28, 40] + IY[40, 50] + IY[50, 60] + IY[60, 175] + IY[175, 250] + IY[250, 350] + IY[350, 700]
      ≤ (3 / 2 * Asm0.aminR * IT[3, 14, 28] + IK[3 / 2 * Asm0.aminR, 14, 28])
        + (9 / 20 * ac * IT[3, 28, 40] + IK[9 / 20 * ac, 28, 40]) + (9 / 20 * ac * IT[3, 40, 50] + IK[9 / 20 * ac, 40, 50])
        + (9 / 20 * ac * IT[3, 50, 60] + IK[9 / 20 * ac, 50, 60]) + (bcS1 * aS * IT[3, 60, 175] + IK[bcS1 * aS, 60, 175])
        + (bcS1 * aS * IT[3, 175, 250] + IK[bcS1 * aS, 175, 250]) + (bcM * aS * IT[3, 250, 350] + IK[bcM * aS, 250, 350])
        + (bcO1 * aO * IT[3, 350, 700] + IK[bcO1 * aO, 350, 700]) := by
  have hL := lemmaL_app1 h hlt hτ
  have sY := split8 ((cont_fY1 h hlt hτ le_rfl le_rfl).intervalIntegrable_of_Icc (μ := volume) Cut.lohi)
  simp only [Pp] at sY hL
  rw [sY] at hL
  simp only [cp1] at hL
  exact hL

/-- (G4) the rates: ramp shares, rate domination (index 1), coupling (index 0). -/
theorem g_rate (hn : Nums YC0C YC1C YC2C UC YC0S YC1S YC2S US YC0O YC1O YC2O UO LYC LYS LYO of) :
    (YC1C * IT[1, 14, 28] + IK[3 / 2 * Asm0.aminR, 14, 28] + (∫ s in lo..l28, K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_q_1_1 (tin s) * zJ B τ' τ 1 s ^ 2) ≤ (∫ s in lo..l28, Asm1.Fq11 (Real.exp s) * zJ B τ' τ 1 s ^ 2)) ∧
    (YC0C * IT[0, 14, 28] + (∫ s in lo..l28, K0 s * NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_q_0_0 (tin s) * zJ B τ' τ 0 s ^ 2) ≤ (∫ s in lo..l28, Asm1.Fq10 (Real.exp s) * zJ B τ' τ 0 s ^ 2)) ∧
    (YC1C * IT[1, 28, 40] + IK[9 / 20 * ac, 28, 40] ≤ e28 * Asm1.Gh11 * IW[1, 28, 40]) ∧
    (YC1C * IT[1, 40, 50] + IK[9 / 20 * ac, 40, 50] ≤ e28 * Asm1.Gh11 * IW[1, 40, 50]) ∧
    (YC1C * IT[1, 50, 60] + IK[9 / 20 * ac, 50, 60] ≤ e28 * Asm1.Gh11 * IW[1, 50, 60]) ∧
    (YC1S * IT[1, 60, 175] + IK[bcS1 * aS, 60, 175] ≤ e28 * Asm1.Gh11 * IW[1, 60, 175]) ∧
    (YC1S * IT[1, 175, 250] + IK[bcS1 * aS, 175, 250] ≤ e28 * Asm1.Gh11 * IW[1, 175, 250]) ∧
    (YC1S * IT[1, 250, 350] + IK[bcM * aS, 250, 350] ≤ e28 * Asm1.Gh11 * IW[1, 250, 350]) ∧
    (YC1O * IT[1, 350, 700] + IK[bcO1 * aO, 350, 700]
      ≤ e28 * Asm1.Gh11 * IW[1, 350, 700] + Y2L * 2.5701748939521e-11 * ∫ s in l350..hi, zJ B τ' τ 1 s ^ 2) ∧
    (YC0C * IT[0, 28, 40] ≤ e28 * G10 * IW[0, 28, 40]) ∧ (YC0C * IT[0, 40, 50] ≤ e28 * G10 * IW[0, 40, 50]) ∧
    (YC0C * IT[0, 50, 60] ≤ e28 * G10 * IW[0, 50, 60]) ∧ (YC0S * IT[0, 60, 175] ≤ e28 * G10 * IW[0, 60, 175]) ∧
    (YC0S * IT[0, 175, 250] ≤ e28 * G10 * IW[0, 175, 250]) ∧ (YC0S * IT[0, 250, 350] ≤ e28 * G10 * IW[0, 250, 350]) ∧
    (YC0O * IT[0, 350, 700] ≤ e28 * G10 * IW[0, 350, 700]) := by
  have L : ∀ {a b : ℝ}, 0 < a → a ≤ b → Real.log a ≤ Real.log b := fun ha hab => lg ha hab
  have cpos : ∀ k < 8, 0 < cp1 k := cp1_pos
  have r0 := rate_ramp1 h hlt hτ hn.r0
  have r0z := rate_ramp0 h hlt hτ hn.nn.1 hn.q0
  obtain ⟨n0C, n1C, n0S, n1S, n0O, n1O⟩ := hn.nn
  have hYa0 : (0 : ℝ) ≤ YaL := by unfold YaL; norm_num
  have hY10 : (0 : ℝ) ≤ Y1L := by unfold Y1L; norm_num
  have hY20 : (0 : ℝ) ≤ Y2L := by unfold Y2L; norm_num
  have hPa : 0 ≤ P1a ∧ 0 ≤ P2a := by unfold P1a P2a Y1L YaL; norm_num
  have hPb : 0 ≤ P1b ∧ 0 ≤ P2b := by unfold P1b P2b Y2L Y1L; norm_num
  have r1 := rate_mid1 h hlt hτ (p := l28) (q := Real.log 40) (c := cp1 1) (YC1 := YC1C) (ya := 28) (Yhi := YaL)
    (P1 := 0) (P2 := 0) (G := Asm1.Gh11) (L (by norm_num) (by norm_num)) le_rfl (L (by norm_num) (by norm_num))
    (by norm_num) le_rfl (cpos 1 (by norm_num))
    (fun s hs => by obtain ⟨a, b, c⟩ := YL_low hs.2.le; rw [a, b, c]; simp)
    (ghat_nn n1C hYa0 (cpos 1 (by norm_num)) le_rfl le_rfl) hn.r1
  have r2 := rate_mid1 h hlt hτ (p := Real.log 40) (q := Real.log 50) (c := cp1 2) (YC1 := YC1C) (ya := 40) (Yhi := Y1L)
    (P1 := P1a) (P2 := P2a) (G := Asm1.Gh11) (L (by norm_num) (by norm_num)) (L (by norm_num) (by norm_num))
    (L (by norm_num) (by norm_num)) (by norm_num) le_rfl (cpos 2 (by norm_num))
    (fun s hs => YL_rise1 hs.2.le) (ghat_nn n1C hY10 (cpos 2 (by norm_num)) hPa.1 hPa.2) hn.r2
  have r3 := rate_mid1 h hlt hτ (p := Real.log 50) (q := Real.log 60) (c := cp1 3) (YC1 := YC1C) (ya := 50) (Yhi := Y1L)
    (P1 := 0) (P2 := 0) (G := Asm1.Gh11) (L (by norm_num) (by norm_num)) (L (by norm_num) (by norm_num))
    (L (by norm_num) (by norm_num)) (by norm_num) le_rfl (cpos 3 (by norm_num))
    (fun s hs => by
      obtain ⟨a, b, c⟩ := YL_mid hs.1.le (hs.2.le.trans (L (by norm_num) (by norm_num))); rw [a, b, c]; simp)
    (ghat_nn n1C hY10 (cpos 3 (by norm_num)) le_rfl le_rfl) hn.r3
  have r4 := rate_mid1 h hlt hτ (p := Real.log 60) (q := Real.log 175) (c := cp1 4) (YC1 := YC1S) (ya := 60) (Yhi := Y1L)
    (P1 := 0) (P2 := 0) (G := Asm1.Gh11) (L (by norm_num) (by norm_num)) (L (by norm_num) (by norm_num))
    (L (by norm_num) (by norm_num)) (by norm_num) le_rfl (cpos 4 (by norm_num))
    (fun s hs => by
      obtain ⟨a, b, c⟩ := YL_mid ((L (by norm_num) (by norm_num) : Real.log 50 ≤ Real.log 60).trans hs.1.le) hs.2.le
      rw [a, b, c]; simp)
    (ghat_nn n1S hY10 (cpos 4 (by norm_num)) le_rfl le_rfl) hn.r4
  have r5 := rate_mid1 h hlt hτ (p := Real.log 175) (q := Real.log 250) (c := cp1 5) (YC1 := YC1S) (ya := 175) (Yhi := Y2L)
    (P1 := P1b) (P2 := P2b) (G := Asm1.Gh11) (L (by norm_num) (by norm_num)) (L (by norm_num) (by norm_num))
    (L (by norm_num) (by norm_num)) (by norm_num) le_rfl (cpos 5 (by norm_num))
    (fun s hs => YL_rise2 hs.1.le) (ghat_nn n1S hY20 (cpos 5 (by norm_num)) hPb.1 hPb.2) hn.r5
  have r6 := rate_mid1 h hlt hτ (p := Real.log 250) (q := l350) (c := cp1 6) (YC1 := YC1S) (ya := 250) (Yhi := Y2L)
    (P1 := 0) (P2 := 0) (G := Asm1.Gh11) (L (by norm_num) (by norm_num)) (L (by norm_num) (by norm_num)) le_rfl
    (by norm_num) le_rfl (cpos 6 (by norm_num))
    (fun s hs => by obtain ⟨a, b, c⟩ := YL_high hs.1.le; rw [a, b, c]; simp)
    (ghat_nn n1S hY20 (cpos 6 (by norm_num)) le_rfl le_rfl) hn.r6
  have r7 := rate_out1 h hlt hτ hN (c := cp1 7) (YC1 := YC1O) (G := Asm1.Gh11) (cpos 7 (by norm_num))
    (ghat_nn n1O hY20 (cpos 7 (by norm_num)) le_rfl le_rfl) hn.r7
  have R0 : ∀ {a b ya YC0 : ℝ}, 14 ≤ a → a ≤ b → b ≤ 700 → 0 < ya → ya ≤ a → 0 ≤ YC0 →
      (ya ^ 4)⁻¹ * YC0 ≤ e28 * G10 →
      YC0 * (∫ s in Real.log a..Real.log b, fT B τ' τ 0 s) ≤ e28 * G10 * ∫ s in Real.log a..Real.log b, fW B τ' τ 0 s :=
    fun h1 h2 h3 hya hya' hY0 hnum => rate0_piece h hlt hτ (L (by linarith) h2) (L (by norm_num) h1) (L (by linarith) h3)
      hya (L hya hya') hY0 hnum
  have c1 := R0 (a := 28) (b := 40) (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 28) le_rfl n0C hn.c1
  have c2 := R0 (a := 40) (b := 50) (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 28) (by norm_num) n0C hn.c1
  have c3 := R0 (a := 50) (b := 60) (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 28) (by norm_num) n0C hn.c1
  have c4 := R0 (a := 60) (b := 175) (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 60) le_rfl n0S hn.c4
  have c5 := R0 (a := 175) (b := 250) (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 60) (by norm_num) n0S hn.c4
  have c6 := R0 (a := 250) (b := 350) (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 60) (by norm_num) n0S hn.c4
  have c7 := R0 (a := 350) (b := 700) (by norm_num) (by norm_num) le_rfl (by norm_num : (0 : ℝ) < 350) le_rfl n0O hn.c7
  simp only [cp1] at r0 r1 r2 r3 r4 r5 r6 r7
  exact ⟨r0, r0z, r1, r2, r3, r4, r5, r6, r7, c1, c2, c3, c4, c5, c6, c7⟩

/-- (G5) the dissipation budgets of the pieces. -/
theorem g_diss (hn : Nums YC0C YC1C YC2C UC YC0S YC1S YC2S US YC0O YC1O YC2O UO LYC LYS LYO of) :
    ((3 / 2 + Asm1.delta13) * Asm0.aminR + UC + ac / 10) * IT[3, 14, 28] ≤ 2 * Asm0.aminR * IT[3, 14, 28] ∧
    rExp 1 * ac * IE[28, 40] ≤ (2 * ac - UC - ac / 10 - 9 / 20 * ac) * IT[3, 28, 40] ∧
    rExp 1 * ac * IE[40, 50] ≤ (2 * ac - UC - ac / 10 - 9 / 20 * ac) * IT[3, 40, 50] ∧
    rExp 1 * ac * IE[50, 60] ≤ (2 * ac - UC - ac / 10 - 9 / 20 * ac) * IT[3, 50, 60] ∧
    rExp 1 * ac * IE[60, 175] ≤ (2 * aS - US - ac / 10 * (61 / 52) ^ 2 - bcS1 * aS) * IT[3, 60, 175] ∧
    rExp 1 * ac * IE[175, 250] ≤ (2 * aS - US - ac / 10 * (61 / 52) ^ 2 - bcS1 * aS) * IT[3, 175, 250] ∧
    rExp 1 * ac * IE[250, 350]
      ≤ (2 * aS - US - (ac / 10 * (61 / 52) ^ 2 + aO / 10 * (610 / 1166) ^ 2) - bcM * aS) * IT[3, 250, 350] ∧
    0 ≤ (2 * aO - UO - aO / 10 - bcO1 * aO - 249750000 / 10 ^ 9 * aO) * IT[3, 350, 700] := by
  have L : ∀ {a b : ℝ}, 0 < a → a ≤ b → Real.log a ≤ Real.log b := fun ha hab => lg ha hab
  have nn : ∀ {p q : ℝ} {f : ℝ → ℝ}, p ≤ q → (∀ s, 0 ≤ f s) → 0 ≤ ∫ s in p..q, f s :=
    fun hpq hf => intervalIntegral.integral_nonneg hpq fun s _ => hf s
  have fTn : ∀ k s, 0 ≤ fT B τ' τ k s := fun k s => mul_nonneg (Th_nonneg s) (sq_nonneg _)
  have fWn : ∀ k s, 0 ≤ fW B τ' τ k s := fun k s => mul_nonneg (PW0.wA_nonneg s) (sq_nonneg _)
  have T3 : ∀ {a b : ℝ}, 0 < a → a ≤ b → 0 ≤ ∫ s in Real.log a..Real.log b, fT B τ' τ 3 s :=
    fun ha hab => nn (L ha hab) (fTn 3)
  -- dissipation budgets (with the Θz₃² integrals)
  have hc : ∀ k : ℕ, cp1 k = cp1 k := fun _ => rfl
  have D0 := mul_le_mul_of_nonneg_right hn.d0 (T3 (a := 14) (b := 28) (by norm_num) (by norm_num))
  have DM : ∀ {a b : ℝ} {X : ℝ}, 28 ≤ a → a ≤ b → b ≤ 350 → rExp 1 * ac ≤ X →
      rExp 1 * ac * (∫ s in Real.log a..Real.log b, SA.epsOm s * zJ B τ' τ 3 s ^ 2)
        ≤ X * ∫ s in Real.log a..Real.log b, fT B τ' τ 3 s := by
    intro a b X h1 h2 h3 hX
    rw [← fT3_mid h hlt hτ (L (by linarith) h2) (L (by norm_num) h1) (L (by linarith) h3)]
    exact mul_le_mul_of_nonneg_right hX (T3 (by linarith) h2)
  have D1 := DM (a := 28) (b := 40) (by norm_num) (by norm_num) (by norm_num) hn.dC
  have D2 := DM (a := 40) (b := 50) (X := 2 * ac - UC - ac / 10 - cp1 2) (by norm_num) (by norm_num) (by norm_num) hn.dC
  have D3 := DM (a := 50) (b := 60) (X := 2 * ac - UC - ac / 10 - cp1 3) (by norm_num) (by norm_num) (by norm_num) hn.dC
  have D4 := DM (a := 60) (b := 175) (by norm_num) (by norm_num) (by norm_num) hn.dS
  have D5 := DM (a := 175) (b := 250) (X := 2 * aS - US - ac / 10 * (61 / 52) ^ 2 - cp1 5) (by norm_num) (by norm_num) (by norm_num) hn.dS
  have D6 := DM (a := 250) (b := 350) (by norm_num) (by norm_num) (by norm_num) hn.dM
  have D7 := mul_nonneg (by have := hn.dO; linarith : (0 : ℝ) ≤ 2 * aO - UO - aO / 10 - cp1 7 - dl13 * aO)
    (T3 (a := 350) (b := 700) (by norm_num) (by norm_num))
  simp only [cp1, dl13] at D0 D1 D2 D3 D4 D5 D6 D7
  exact ⟨D0, D1, D2, D3, D4, D5, D6, D7⟩

/-- (G6) the outer terms: AM–GM, the data `N̄²`, and `κᵒ_{1k}`. -/
theorem g_out (hn : Nums YC0C YC1C YC2C UC YC0S YC1S YC2S US YC0O YC1O YC2O UO LYC LYS LYO of) :
    7.0470436154686e-11 * (∫ s in l350..hi, |zJ B τ' τ 0 s * zJ B τ' τ 1 s|) + 6.7151082527503e-10 * (∫ s in l350..hi, zJ B τ' τ 1 s ^ 2) + 3.8528625322374e-9 * (∫ s in l350..hi, |zJ B τ' τ 1 s * zJ B τ' τ 2 s|)
      + 2.9212808881278e-10 * (∫ s in l350..hi, zJ B τ' τ 2 s ^ 2) + 1.1022700354831e-10 / (4 * (249750000 / 10 ^ 9) * aO) * (∫ s in l350..hi, zJ B τ' τ 1 s ^ 2)
      + Y2L * 2.5701748939521e-11 * (∫ s in l350..hi, zJ B τ' τ 1 s ^ 2) + of * N2 2 ≤ kap10 * N2 0 + kap11 * N2 1 + kap12 * N2 2 := by
  have L : ∀ {a b : ℝ}, 0 < a → a ≤ b → Real.log a ≤ Real.log b := fun ha hab => lg ha hab
  have nn : ∀ {p q : ℝ} {f : ℝ → ℝ}, p ≤ q → (∀ s, 0 ≤ f s) → 0 ≤ ∫ s in p..q, f s :=
    fun hpq hf => intervalIntegral.integral_nonneg hpq fun s _ => hf s
  -- outer
  have o0 := h.outer τ hτ 0
  have o1 := h.outer τ hτ 1
  have o2 := h.outer τ hτ 2
  rw [outer_eq h hlt hτ] at o0 o1 o2
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at o0 o1 o2
  have hsub7 : Icc l350 hi ⊆ Icc lo hi := Icc_subset_Icc (L (by norm_num) (by norm_num)) le_rfl
  have N0n : 0 ≤ ∫ s in l350..hi, zJ B τ' τ 0 s ^ 2 := nn (L (by norm_num) (by norm_num)) fun s => sq_nonneg _
  have N1n : 0 ≤ ∫ s in l350..hi, zJ B τ' τ 1 s ^ 2 := nn (L (by norm_num) (by norm_num)) fun s => sq_nonneg _
  have N2n : 0 ≤ ∫ s in l350..hi, zJ B τ' τ 2 s ^ 2 := nn (L (by norm_num) (by norm_num)) fun s => sq_nonneg _
  have amgm : ∀ (i j : ℕ) {mu : ℝ}, 0 < mu → (∫ s in l350..hi, |zJ B τ' τ i s * zJ B τ' τ j s|)
      ≤ mu / 2 * (∫ s in l350..hi, zJ B τ' τ i s ^ 2) + 1 / (2 * mu) * ∫ s in l350..hi, zJ B τ' τ j s ^ 2 := by
    intro i j mu hmu
    have czi := (cz h hlt hτ i).mono hsub7; have czj := (cz h hlt hτ j).mono hsub7
    have hpq : l350 ≤ hi := L (by norm_num) (by norm_num)
    have c0' : ContinuousOn (fun s => mu / 2 * zJ B τ' τ i s ^ 2) (Icc l350 hi) := continuousOn_const.mul (czi.pow 2)
    have c1' : ContinuousOn (fun s => 1 / (2 * mu) * zJ B τ' τ j s ^ 2) (Icc l350 hi) := continuousOn_const.mul (czj.pow 2)
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (c0'.intervalIntegrable_of_Icc (μ := volume) hpq)
        (c1'.intervalIntegrable_of_Icc (μ := volume) hpq)]
    refine intervalIntegral.integral_mono_on hpq (((czi.mul czj).abs).intervalIntegrable_of_Icc hpq)
      ((c0'.add c1').intervalIntegrable_of_Icc hpq) fun s _ => ?_
    have := PW0.young_abs (w := 1) (x := zJ B τ' τ j s) (y := zJ B τ' τ i s) (d := mu / 2) (by positivity)
    rw [abs_mul, mul_comm |zJ B τ' τ i s|]
    have e : (1 : ℝ) ^ 2 / (4 * (mu / 2)) = 1 / (2 * mu) := by field_simp; ring
    rw [e] at this; linarith
  have am01 := amgm 0 1 (mu := mu01) (by unfold mu01; norm_num)
  have am12 := amgm 1 2 (mu := mu12) (by unfold mu12; norm_num)
  have hN2 : ∀ k : Fin 3, 0 ≤ N2 k := N2_nonnegT h
  have A0n : (0 : ℝ) ≤ s01 * (mu01 / 2) := by unfold s01 mu01; norm_num
  have A1n : (0 : ℝ) ≤ s01 * (1 / (2 * mu01)) + s11 + s12 * (mu12 / 2) + s13 / (4 * dl13 * aO) + Y2L * supRho := by
    unfold s01 mu01 s11 s12 mu12 s13 dl13 aO Y2L supRho; norm_num
  have A2n : (0 : ℝ) ≤ s12 * (1 / (2 * mu12)) + s22 := by unfold s12 mu12 s22; norm_num
  have O0 := mul_le_mul_of_nonneg_left o0 A0n
  have O1 := mul_le_mul_of_nonneg_left o1 A1n
  have O2 := mul_le_mul_of_nonneg_left o2 A2n
  have K0' := mul_le_mul_of_nonneg_right hn.k0 (hN2 0)
  have K1' := mul_le_mul_of_nonneg_right hn.k1 (hN2 1)
  have K2' := mul_le_mul_of_nonneg_right hn.k2 (hN2 2)
  simp only [s01, s11, s12, s22, s13, dl13, supRho, mu12] at O0 O1 O2 K0' K1' K2'
  simp only [mu12] at am12
  linarith only [am01, am12, O0, O1, O2, K0', K1', K2']

end Fixed

/-- **`PW1` from the unit statements.** -/
theorem pw1_of_specs (hSum : SumSpec) (hBC : BaseSpec 14 60 YC0C YC1C YC2C UC WC1)
    (hBS : BaseSpec 60 350 YC0S YC1S YC2S US WS1)
    (hBO : BaseSpec 350 700 YC0O YC1O YC2O UO WO1) (hL4 : L4Spec LY LU of)
    (hLint : ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHypT S D B τ' N2 →
      B.τ₁ < τ' → ∀ τ ∈ Icc B.τ₁ τ', IntervalIntegrable (fL LY LU B τ' τ) volume lo hi)
    (hLC : ∀ s ∈ Ioo lo (Real.log 60), LY s ≤ LYC ∧ LU s ≤ ac / 10)
    (hLS : ∀ s ∈ Ioo (Real.log 60) (Real.log 250), LY s ≤ LYS ∧ LU s ≤ ac / 10 * (61 / 52) ^ 2)
    (hLM : ∀ s ∈ Ioo (Real.log 250) l350, YC2S + LY s ≤ 8.5852715389352e2 ∧
      LU s ≤ ac / 10 * (61 / 52) ^ 2 + aO / 10 * (610 / 1166) ^ 2)
    (hLO : ∀ s ∈ Ioo l350 hi, LY s ≤ LYO ∧ LU s ≤ aO / 10)
    (hCR : CutRampSpec) (hCO : CutOutSpec)
    (hn : Nums YC0C YC1C YC2C UC YC0S YC1S YC2S US YC0O YC1O YC2O UO LYC LYS LYO of)
    (hN : NumD1.NumD1) (h : SAHypT S D B τ' N2) : Asm1.PW1 B τ' N2 (Asm1.src1 B) := by
  intro τ hτo
  have hlt : B.τ₁ < τ' := hτo.1.trans hτo.2
  have hτ : τ ∈ Icc B.τ₁ τ' := ⟨hτo.1.le, hτo.2.le⟩
  obtain ⟨hsum, hQi, hbc⟩ := hSum S D B τ' N2 h hlt τ hτ
  rw [hsum]
  have L : ∀ {a b : ℝ}, 0 < a → a ≤ b → Real.log a ≤ Real.log b := fun ha hab => lg ha hab
  -- the eight pieces of ∫ Qs1
  have sQ := split8 hQi
  simp only [Pp] at sQ
  rw [sQ]
  have PQ : ∀ {a b : ℝ}, 14 ≤ a → a ≤ b → b ≤ 700 →
      IntervalIntegrable (cQ1 B τ' τ) volume (Real.log a) (Real.log b) ∧
      (∫ s in Real.log a..Real.log b, Qs1 B τ' τ s)
        = (∫ s in Real.log a..Real.log b, bQ1 B τ' τ s) + ∫ s in Real.log a..Real.log b, cQ1 B τ' τ s :=
    fun h1 h2 h3 => piece_Q h hlt hτ (L (by linarith) h2) (L (by norm_num) h1) (L (by linarith) h3) hQi hbc
  rw [(PQ (a := 14) (b := 28) (by norm_num) (by norm_num) (by norm_num)).2, (PQ (a := 28) (b := 40) (by norm_num) (by norm_num) (by norm_num)).2, (PQ (a := 40) (b := 50) (by norm_num) (by norm_num) (by norm_num)).2, (PQ (a := 50) (b := 60) (by norm_num) (by norm_num) (by norm_num)).2, (PQ (a := 60) (b := 175) (by norm_num) (by norm_num) (by norm_num)).2, (PQ (a := 175) (b := 250) (by norm_num) (by norm_num) (by norm_num)).2, (PQ (a := 250) (b := 350) (by norm_num) (by norm_num) (by norm_num)).2, (PQ (a := 350) (b := 700) (by norm_num) (by norm_num) (by norm_num)).2]
  have CZ : ∀ {a b : ℝ}, 28 ≤ a → a ≤ b → b ≤ 350 → (∫ s in Real.log a..Real.log b, cQ1 B τ' τ s) = 0 :=
    fun h1 h2 h3 => cut_zero h hlt hτ (L (by linarith) h2) (L (by norm_num) h1) (L (by linarith) h3)
  rw [CZ (a := 28) (b := 40) (by norm_num) (by norm_num) (by norm_num), CZ (a := 40) (b := 50) (by norm_num) (by norm_num) (by norm_num), CZ (a := 50) (b := 60) (by norm_num) (by norm_num) (by norm_num), CZ (a := 60) (b := 175) (by norm_num) (by norm_num) (by norm_num), CZ (a := 175) (b := 250) (by norm_num) (by norm_num) (by norm_num), CZ (a := 250) (b := 350) (by norm_num) (by norm_num) (by norm_num)]
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := g_base hN h hlt hτ hbc hBC hBS hBO
  obtain ⟨hl4, y0, y1, y2, y3, y4, y5, y6, y7⟩ := g_Y hN h hlt hτ hL4 hLint hLC hLS hLM hLO hn
  have hL := g_L hN h hlt hτ
  obtain ⟨r0, r0z, r1, r2, r3, r4, r5, r6, r7, c1, c2, c3, c4, c5, c6, c7⟩ := g_rate hN h hlt hτ hn
  obtain ⟨D0, D1, D2, D3, D4, D5, D6, D7⟩ := g_diss hN h hlt hτ hn
  have hO := g_out hN h hlt hτ hn
  have cr := hCR S D B τ' N2 h hN hlt τ hτ
  have co := hCO S D B τ' N2 h hN hlt τ hτ
  have e0 : (∫ s in lo..l28, Th s * zJ B τ' τ 3 s ^ 2) = ∫ s in lo..l28, fT B τ' τ 3 s := rfl
  have e7 : (∫ s in l350..hi, Th s * zJ B τ' τ 3 s ^ 2) = ∫ s in l350..hi, fT B τ' τ 3 s := rfl
  rw [e0] at cr
  rw [e7] at co
  have nn : ∀ {p q : ℝ} {f : ℝ → ℝ}, p ≤ q → (∀ s, 0 ≤ f s) → 0 ≤ ∫ s in p..q, f s :=
    fun hpq hf => intervalIntegral.integral_nonneg hpq fun s _ => hf s
  have fWn : ∀ k s, 0 ≤ fW B τ' τ k s := fun k s => mul_nonneg (PW0.wA_nonneg s) (sq_nonneg _)
  have hE1 : EA B 1 τ = ∫ s in lo..hi, fW B τ' τ 1 s := EA_eqk h hlt hτ 1
  have hE0 : EA B 0 τ = ∫ s in lo..hi, fW B τ' τ 0 s := EA_eqk h hlt hτ 0
  have sW1 := split8 ((cont_fW h hlt hτ 1 le_rfl le_rfl).intervalIntegrable_of_Icc (μ := volume) Cut.lohi)
  have sW0 := split8 ((cont_fW h hlt hτ 0 le_rfl le_rfl).intervalIntegrable_of_Icc (μ := volume) Cut.lohi)
  simp only [Pp] at sW1 sW0
  have W10 := nn (f := fW B τ' τ 1) lo_lt_l28.le (fWn 1)
  have W00 := nn (f := fW B τ' τ 0) lo_lt_l28.le (fWn 0)
  have hX := XA1_eq h hlt hτ
  have cE : ContinuousOn (fun s => SA.epsOm s * zJ B τ' τ 3 s ^ 2) (Icc l28 l350) :=
    continuous_epsOm.continuousOn.mul (((cz h hlt hτ 3).mono (Icc_subset_Icc lo_lt_l28.le
      (L (by norm_num) (by norm_num)))).pow 2)
  have sX := PW0.split6 (cE.intervalIntegrable_of_Icc (μ := volume) (L (by norm_num) (by norm_num)))
  simp only [Pp] at sX
  have hoh : ohOf SAlit.kap N2 1 = kap10 * N2 0 + kap11 * N2 1 + kap12 * N2 2 := by
    simp [ohOf, SAlit, Fin.sum_univ_three]
  -- the source
  have hsrc : Asm1.src1 B τ = Asm0.cbar0 * (∫ s in lo..l28, Asm0.Finf (Real.exp s) * zJ B τ' τ 1 s ^ 2)
      + (∫ s in lo..l28, Asm1.Fq10 (Real.exp s) * zJ B τ' τ 0 s ^ 2)
      + (∫ s in lo..l28, Asm1.Fq11 (Real.exp s) * zJ B τ' τ 1 s ^ 2)
      + (∫ s in lo..l28, Asm1.Ftop1 (Real.exp s) * zJ B τ' τ 2 s ^ 2)
      + (∫ s in lo..l28, Asm1.F12 (Real.exp s) * |zJ B τ' τ 1 s * zJ B τ' τ 2 s|)
      + Asm1.Ky13 * (∫ s in lo..l28, Asm1.Fy13 (Real.exp s) * zJ B τ' τ 1 s ^ 2)
      + Asm1.footw1 * (∫ s in lo..l28, NumD1.epsOmY (Real.exp s) * zJ B τ' τ 2 s ^ 2) := by
    unfold Asm1.src1
    rw [rampG_eq h hlt hτ, rampG_eq h hlt hτ, rampG_eq h hlt hτ, rampG_eq h hlt hτ, rampG_eq h hlt hτ,
      rampG_eq h hlt hτ, rampCS2_eq h hlt hτ]
    rfl
  have hinf := mul_le_mul_of_nonneg_left (inflow_le1 h hlt hτ) Asm0.cbar0_nonneg
  have hcb : (1 / 4 + abar + abar / 14) = Asm0.cbar0 := rfl
  have hcoup := Asm1.coup1_eq (fun i => EA B i τ)
  -- (coup1_eq is already in β-normal form)
  rw [hcb, hsrc, hcoup, hoh, hE1, hE0, hX, sW1, sW0, sX]
  have hG11 : 0 ≤ e28 * Asm1.Gh11 := by unfold e28 Asm1.Gh11; norm_num
  have hG10 : 0 ≤ G10 * e28 := by unfold e28 G10; norm_num
  have W1n := mul_le_mul_of_nonneg_left W10 hG11
  have W0n := mul_le_mul_of_nonneg_left W00 hG10
  linarith only [hinf, b0, b1, b2, b3, b4, b5, b6, b7, cr, co, hl4, y0, y1, y2, y3, y4, y5, y6, y7, hL, r0, r0z,
    r1, r2, r3, r4, r5, r6, r7, c1, c2, c3, c4, c5, c6, c7, D0, D1, D2, D3, D4, D5, D6, D7, W1n, W0n, hO]

set_option pp.parens true in
#check @pw1_of_specs

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.pw1_of_specs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pw1_of_specs

end CWFlow.Hairclip.Step3.SA.D1.PW1
