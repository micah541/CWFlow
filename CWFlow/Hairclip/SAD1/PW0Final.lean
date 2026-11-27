import CWFlow.Hairclip.SAD1.PW0Split

/-!
# D1_PW0: **`PW0` at level 0 for every `SAHypT` instance, and `SA_level_atT SAlit 0`**

Records `writeup/lean_wp/D1_PW0/`. New file; the assembly described in `PW0Split.lean`.

* `pw0_holds (hN : NumD1) (h : SAHypT S D B τ′ N2) : Asm0.PW0 B τ′ N2 (Asm0.src0 B)`;
* `SA_level_atT_0 (hN : NumD1) : SA_level_atT SAlit 0` (through `Asm0.SA_level_atT_0_of_PW0`).

Hypotheses used: `NumD1` (the export fields `NumFab`, `NumRamp0`, `NumRampAux` (through `src0`), `NumOuter`,
`NumOuter0`, `NumForc`, `NumUprof`) and `SAHypT` (boxes, `|α| ≤ α₁`, `outer`, (P1), and what `Src0`/`level_bound_0T`
use). Nothing else.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW0

open Cut (epsF om rem1 rem2 tin tout XiJ XiC)
open CWFlow.Hairclip.Step3.SA.D1.Div

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700
local notation "l28" => Real.log 28
local notation "l350" => Real.log 350

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

section Fixed

variable (h : SAHypT S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ')
include h hlt hτ

/-- The three `CZ` integrals of `PW0` add up to `∫ Qs`. -/
theorem sum3 :
    ((∫ s in lo..hi, CZ_0_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s) (fun k => zJ B τ' τ k s))
      + (∫ s in lo..hi, CZ_0_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s) (fun k => zJ B τ' τ k s))
      + (∫ s in lo..hi, CZ_0_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s)))
      = ∫ s in lo..hi, Qs B τ' τ s := by
  have c0 : ContinuousOn (fun s => CZ_0_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s)
      (fun k => zJ B τ' τ k s)) (Icc lo hi) := by
    simp only [CZ_0_0, XiJ]
    have := Cut.continuous_epsF.continuousOn (s := Icc lo hi)
    have := continuous_wA.continuousOn (s := Icc lo hi); have := Cut.continuous_Xi1.continuousOn (s := Icc lo hi)
    have := cz h hlt hτ 0; have := cz h hlt hτ 1; have := cz h hlt hτ 2
    have := ca h hlt hτ 0 0; have := ca h hlt hτ 0 1; have := ca h hlt hτ 0 2
    fun_prop
  have c1 : ContinuousOn (fun s => CZ_0_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s)
      (fun k => zJ B τ' τ k s)) (Icc lo hi) := by
    simp only [CZ_0_1, XiJ]
    have := Cut.continuous_epsF.continuousOn (s := Icc lo hi)
    have := continuous_wA.continuousOn (s := Icc lo hi); have := Cut.continuous_Xi1.continuousOn (s := Icc lo hi)
    have := Cut.continuous_Xi2.continuousOn (s := Icc lo hi)
    have := cz h hlt hτ 0; have := cz h hlt hτ 1
    have := ca h hlt hτ 1 0; have := ca h hlt hτ 1 1
    fun_prop
  have c2 : ContinuousOn (fun s => CZ_0_2 (epsF s) (fun m => XiC m s) (fun r => aJ B τ 2 r s)
      (fun k => zJ B τ' τ k s)) (Icc lo hi) := by
    simp only [CZ_0_2, XiC]
    have := Cut.continuous_epsF.continuousOn (s := Icc lo hi)
    have := continuous_wA.continuousOn (s := Icc lo hi); have := Cut.continuous_Xi1.continuousOn (s := Icc lo hi)
    have := Cut.continuous_Xi2.continuousOn (s := Icc lo hi)
    have := cz h hlt hτ 0; have := cz h hlt hτ 1; have := cz h hlt hτ 2
    have := ca h hlt hτ 2 0; have := ca h hlt hτ 2 1
    simp only [mul_zero, zero_mul, add_zero, sub_zero]
    fun_prop
  have c3 : ContinuousOn (fun s => 2 * aJ B τ 2 0 s * epsF s * zJ B τ' τ 0 s * zJ B τ' τ 1 s) (Icc lo hi) := by
    have := Cut.continuous_epsF.continuousOn (s := Icc lo hi)
    have := cz h hlt hτ 0; have := cz h hlt hτ 1; have := ca h hlt hτ 2 0
    fun_prop
  have i3 := Cut.Xi3_mul_intervalIntegrable c3
  have i0 := c0.intervalIntegrable_of_Icc (μ := volume) Cut.lohi
  have i1 := c1.intervalIntegrable_of_Icc (μ := volume) Cut.lohi
  have i2 : IntervalIntegrable (fun s => CZ_0_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s)
      (fun k => zJ B τ' τ k s)) volume lo hi := by
    have e : (fun s => CZ_0_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s))
        = fun s => CZ_0_2 (epsF s) (fun m => XiC m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s)
          + Cut.Xi3 s * (2 * aJ B τ 2 0 s * epsF s * zJ B τ' τ 0 s * zJ B τ' τ 1 s) := by
      funext s; rw [Cut.czSplit_0_2]
    rw [e]; exact (c2.intervalIntegrable_of_Icc Cut.lohi).add i3
  rw [← intervalIntegral.integral_add i0 i1, ← intervalIntegral.integral_add (i0.add i1) i2]
  rfl

theorem zeq {s : ℝ} (hs : s ∈ Ioo lo hi) (k : ℕ) : sDer k (B.vA τ) s = zJ B τ' τ k s :=
  zeta_eqR h.toReg hlt hτ k hs

theorem EA_eq : EA B 0 τ = ∫ s in lo..hi, fw0 B τ' τ s := by
  unfold EA energyA
  refine intervalIntegral.integral_congr_Ioo_of_le Cut.lohi fun s hs => ?_
  simp only [fw0, wA, Fin.val_zero, Fin.isValue, zeq h hlt hτ hs]

theorem XA_eq : XA B 0 τ = ∫ s in l28..l350, SA.epsOm s * zJ B τ' τ 2 s ^ 2 := by
  unfold XA Xd
  refine intervalIntegral.integral_congr_Ioo_of_le (lg (by norm_num) (by norm_num)) fun s hs => ?_
  have hs' : s ∈ Ioo lo hi := ⟨(lo_lt_l28).trans hs.1, hs.2.trans (Real.log_lt_log (by norm_num) (by norm_num))⟩
  simp only [Fin.val_zero, Fin.isValue, zero_add, zeq h hlt hτ hs']

theorem outer_eq (k : ℕ) : outerL2 (B.vA τ) k = ∫ s in l350..hi, zJ B τ' τ k s ^ 2 := by
  unfold outerL2
  refine intervalIntegral.integral_congr_Ioo_of_le (lg (by norm_num) (by norm_num)) fun s hs => ?_
  have hs' : s ∈ Ioo lo hi := ⟨(Real.log_lt_log (by norm_num) (by norm_num)).trans hs.1, hs.2⟩
  simp only [zeq h hlt hτ hs' k]

theorem rampG_eq (F : ℝ → ℝ) (k : ℕ) :
    Asm0.rampG B F k τ = ∫ s in lo..l28, F (Real.exp s) * zJ B τ' τ k s ^ 2 := by
  unfold Asm0.rampG
  exact intervalIntegral.integral_congr_Ioo_of_le lo_lt_l28.le fun s hs => by
    simp only [zeq h hlt hτ (ramp_sub hs) k]

theorem rampCS_eq (F : ℝ → ℝ) :
    Asm0.rampCS B F τ = ∫ s in lo..l28, F (Real.exp s) * |zJ B τ' τ 0 s * zJ B τ' τ 1 s| := by
  unfold Asm0.rampCS
  exact intervalIntegral.integral_congr_Ioo_of_le lo_lt_l28.le fun s hs => by
    simp only [zeq h hlt hτ (ramp_sub hs) 0, zeq h hlt hτ (ramp_sub hs) 1]

/-- On a piece of the core, `Θ = εω` (the dissipation weight of `X₀`). -/
theorem fz2_mid {p q : ℝ} (hpq : p ≤ q) (hp : l28 ≤ p) (hq : q ≤ l350) :
    (∫ s in p..q, fz2 B τ' τ s) = ∫ s in p..q, SA.epsOm s * zJ B τ' τ 2 s ^ 2 := by
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le hpq] at hs
  obtain ⟨-, -, -, hw, -, -⟩ := Cut.rem_core (hp.trans hs.1) (hs.2.trans hq)
  simp only [fz2, Th, hw, SA.epsOm, NumD1.om_eq, epsF]

theorem inflow_le :
    (∫ s in lo..l28, Cut.om s * Cut.rem1 s * zJ B τ' τ 0 s ^ 2)
      ≤ ∫ s in lo..l28, Asm0.Finf (Real.exp s) * zJ B τ' τ 0 s ^ 2 := by
  have hsub : Icc lo l28 ⊆ Icc lo hi := Icc_subset_Icc le_rfl l28_lt_hi.le
  have cz0 := (cz h hlt hτ 0).mono hsub
  have cr : Continuous Cut.rem1 := by unfold Cut.rem1; exact (continuous_const.mul Cut.continuous_eta).mul Cut.continuous_eta1
  have c1 : ContinuousOn (fun s => Cut.om s * Cut.rem1 s * zJ B τ' τ 0 s ^ 2) (Icc lo l28) :=
    ((Cut.continuous_om.mul cr).continuousOn).mul (cz0.pow 2)
  have c2 : ContinuousOn (fun s => Asm0.Finf (Real.exp s) * zJ B τ' τ 0 s ^ 2) (Icc lo l28) :=
    (exp_cont_ramp Asm0.Finf_cont).mul (cz0.pow 2)
  refine intervalIntegral.integral_mono_on_of_le_Ioo lo_lt_l28.le (c1.intervalIntegrable_of_Icc lo_lt_l28.le)
    (c2.intervalIntegrable_of_Icc lo_lt_l28.le) fun s hs => ?_
  have ht : tin s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (tin_mem hs)
  have e := NumD1.dS2_eq ht
  rw [sR_tin] at e
  have hF : Asm0.Finf (Real.exp s) = |Cut.rem1 s * Cut.om s| := by
    simp only [Asm0.Finf, tOfR_exp, e, NumD1.om_eq]
  rw [hF]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [mul_comm]; exact le_abs_self _

end Fixed

/-- **PW0 at level 0** (`Asm0Main.lean:47`), for every `SAHypT` instance, from `NumD1`. -/
theorem pw0_holds (hN : NumD1.NumD1) (h : SAHypT S D B τ' N2) : Asm0.PW0 B τ' N2 (Asm0.src0 B) := by
  intro τ hτ
  have hlt : B.τ₁ < τ' := hτ.1.trans hτ.2
  have hτI : τ ∈ Icc B.τ₁ τ' := ⟨hτ.1.le, hτ.2.le⟩
  rw [sum3 h hlt hτI]
  -- the pieces
  have lgl : ∀ {a b : ℝ}, 0 < a → a ≤ b → Real.log a ≤ Real.log b := fun ha hab => lg ha hab
  have sQ := split8 (Qs_int h hlt hτI)
  have hA_int : IntervalIntegrable (fz1 B τ' τ) volume lo hi :=
    (cont_fz h hlt hτI le_rfl le_rfl).1.intervalIntegrable_of_Icc Cut.lohi
  have sA := split8 hA_int
  have hL := lemmaL_app h hlt hτI
  simp only [Pp, cp] at sQ sA hL
  have p0 := piece_ramp h hlt hτI hN
  have yS : ∀ {a b : ℝ}, 0 < a → 0 < b → ∀ s ∈ Ioo (Real.log a) (Real.log b), Real.exp s ∈ Icc a b :=
    fun ha hb s hs => exp_mem_Icc ha hb ⟨hs.1.le, hs.2.le⟩
  have inn : ∀ {a b : ℝ}, 14 ≤ a → b ≤ 700 → 0 < b → ∀ s ∈ Ioo (Real.log a) (Real.log b), s ∈ Ioo lo hi :=
    fun h1 h2 hb s hs => ⟨(lgl (by norm_num) h1).trans_lt hs.1, hs.2.trans_le (lgl hb h2)⟩
  -- core pieces
  have bc : ∀ {a b : ℝ}, 28 ≤ a → b ≤ 60 → a ≤ b → ∀ s ∈ Ioo (Real.log a) (Real.log b),
      bQ B τ' τ s ≤ Th s * (YC0C * zJ B τ' τ 0 s ^ 2 + YC1C * zJ B τ' τ 1 s ^ 2
        - (2 * ac - 2 * (ac / 10)) * zJ B τ' τ 2 s ^ 2) := by
    intro a b h1 h2 hab s hs
    have hy := yS (by linarith) (by linarith) s hs
    have hy' : Real.exp s ∈ Icc (28 : ℝ) 60 := ⟨h1.trans hy.1, hy.2.trans h2⟩
    exact base_core h hN hlt hτI (inn (by linarith) (by linarith) (by linarith) s hs) ⟨by linarith [hy'.1], hy'.2⟩
      (amin_core h hτI (inn (by linarith) (by linarith) (by linarith) s hs) hy')
  have bs : ∀ {a b : ℝ}, 60 ≤ a → b ≤ 350 → a ≤ b → ∀ s ∈ Ioo (Real.log a) (Real.log b),
      bQ B τ' τ s ≤ Th s * (YC0S * zJ B τ' τ 0 s ^ 2 + YC1S * zJ B τ' τ 1 s ^ 2
        - (2 * aS - 2 * (aS / 10)) * zJ B τ' τ 2 s ^ 2) := by
    intro a b h1 h2 hab s hs
    have hy := yS (by linarith) (by linarith) s hs
    exact base_seg h hN hlt hτI (inn (by linarith) (by linarith) (by linarith) s hs) ⟨h1.trans hy.1, hy.2.trans h2⟩
  have yc : ∀ s, YC1C ≤ Yt s := fun s => YC1C_le.trans (Ya_le_Yt s)
  have ys : ∀ s, Real.log 50 ≤ s → YC1S ≤ Yt s := fun s hs => YC1S_le.trans (Yt_ge_Y1 hs)
  have p1 := piece_mid h hlt hτI (lgl (by norm_num) (by norm_num) : l28 ≤ Real.log 40) le_rfl
    (lgl (by norm_num) (by norm_num)) (bc (by norm_num) (by norm_num) (by norm_num)) (fun s _ => yc s)
  have p2 := piece_mid h hlt hτI (lgl (by norm_num) (by norm_num) : Real.log 40 ≤ Real.log 50)
    (lgl (by norm_num) (by norm_num)) (lgl (by norm_num) (by norm_num))
    (bc (by norm_num) (by norm_num) (by norm_num)) (fun s _ => yc s)
  have p3 := piece_mid h hlt hτI (lgl (by norm_num) (by norm_num) : Real.log 50 ≤ Real.log 60)
    (lgl (by norm_num) (by norm_num)) (lgl (by norm_num) (by norm_num))
    (bc (by norm_num) (by norm_num) (by norm_num)) (fun s _ => yc s)
  have p4 := piece_mid h hlt hτI (lgl (by norm_num) (by norm_num) : Real.log 60 ≤ Real.log 175)
    (lgl (by norm_num) (by norm_num)) (lgl (by norm_num) (by norm_num))
    (bs (by norm_num) (by norm_num) (by norm_num))
    (fun s hs => ys s ((lgl (by norm_num) (by norm_num) : Real.log 50 ≤ Real.log 60).trans hs.1.le))
  have p5 := piece_mid h hlt hτI (lgl (by norm_num) (by norm_num) : Real.log 175 ≤ Real.log 250)
    (lgl (by norm_num) (by norm_num)) (lgl (by norm_num) (by norm_num))
    (bs (by norm_num) (by norm_num) (by norm_num))
    (fun s hs => ys s ((lgl (by norm_num) (by norm_num) : Real.log 50 ≤ Real.log 175).trans hs.1.le))
  have p6 := piece_mid h hlt hτI (lgl (by norm_num) (by norm_num) : Real.log 250 ≤ Real.log 350)
    (lgl (by norm_num) (by norm_num)) le_rfl
    (bs (by norm_num) (by norm_num) (by norm_num))
    (fun s hs => ys s ((lgl (by norm_num) (by norm_num) : Real.log 50 ≤ Real.log 250).trans hs.1.le))
  have p7 := piece_out h hlt hτI hN
  -- the z₀² budgets
  have r0 := rate_ramp h hlt hτI
  have G0 : ∀ {Y0 Y c P1 P2 : ℝ}, 0 ≤ Y0 → 0 ≤ Y → 0 < c → 0 ≤ P1 → 0 ≤ P2 → 0 ≤ Ghat Y0 Y c P1 P2 := by
    intro Y0 Y c P1 P2 a b hc d e; unfold Ghat; positivity
  have YC0C_nn : 0 ≤ YC0C := by
    unfold YC0C; norm_num [YC0f, g01, Ab00, Ab01, Ab02, At02, Ab10, Ab20, Ab21, FaC, FbC, pExp, ac]
  have YC0S_nn : 0 ≤ YC0S := by
    unfold YC0S; norm_num [YC0f, g01, Ab00, Ab01, Ab02, At02, Ab10, Ab20, Ab21, FaS, FbS, pExp, aS]
  have hYa : 0 ≤ Ya := by unfold Ya; norm_num
  have hY1 : 0 ≤ Y1 := by unfold Y1; norm_num
  have hY2 : 0 ≤ Y2 := by unfold Y2; norm_num
  have cc : (0 : ℝ) < 11 / 20 * ac := by unfold ac; norm_num
  have cs : (0 : ℝ) < bcS * aS := by unfold bcS aS; norm_num
  have q1 : (0 : ℝ) ≤ (Y1 - Ya) * (15 / 8) / (1 - 40 / 50) := by unfold Y1 Ya; norm_num
  have q2 : (0 : ℝ) ≤ (Y1 - Ya) * 6 / (1 - 40 / 50) ^ 2 := by unfold Y1 Ya; norm_num
  have q3 : (0 : ℝ) ≤ (Y2 - Y1) * (15 / 8) / (1 - 175 / 250) := by unfold Y2 Y1; norm_num
  have q4 : (0 : ℝ) ≤ (Y2 - Y1) * 6 / (1 - 175 / 250) ^ 2 := by unfold Y2 Y1; norm_num
  have r1 := rate_mid h hlt hτI (p := l28) (q := Real.log 40) (ya := 28) (Yhi := Ya) (P1 := 0) (P2 := 0)
    (lgl (by norm_num) (by norm_num)) le_rfl (lgl (by norm_num) (by norm_num)) (by norm_num) le_rfl cc
    (fun s hs => by obtain ⟨a, b, c⟩ := Yt_low hs.2.le; rw [a, b, c]; simp) (G0 YC0C_nn hYa cc le_rfl le_rfl) z28_40
  have r2 := rate_mid h hlt hτI (p := Real.log 40) (q := Real.log 50) (ya := 40) (Yhi := Y1)
    (lgl (by norm_num) (by norm_num)) (lgl (by norm_num) (by norm_num)) (lgl (by norm_num) (by norm_num))
    (by norm_num) le_rfl cc (fun s hs => Yt_rise1 hs.2.le) (G0 YC0C_nn hY1 cc q1 q2) z40_50
  have r3 := rate_mid h hlt hτI (p := Real.log 50) (q := Real.log 60) (ya := 50) (Yhi := Y1) (P1 := 0) (P2 := 0)
    (lgl (by norm_num) (by norm_num)) (lgl (by norm_num) (by norm_num)) (lgl (by norm_num) (by norm_num))
    (by norm_num) le_rfl cc
    (fun s hs => by
      obtain ⟨a, b, c⟩ := Yt_mid hs.1.le (hs.2.le.trans (lgl (by norm_num) (by norm_num))); rw [a, b, c]; simp)
    (G0 YC0C_nn hY1 cc le_rfl le_rfl) z50_60
  have r4 := rate_mid h hlt hτI (p := Real.log 60) (q := Real.log 175) (ya := 60) (Yhi := Y1) (P1 := 0) (P2 := 0)
    (lgl (by norm_num) (by norm_num)) (lgl (by norm_num) (by norm_num)) (lgl (by norm_num) (by norm_num))
    (by norm_num) le_rfl cs
    (fun s hs => by
      obtain ⟨a, b, c⟩ := Yt_mid ((lgl (by norm_num) (by norm_num) : Real.log 50 ≤ Real.log 60).trans hs.1.le)
        hs.2.le; rw [a, b, c]; simp)
    (G0 YC0S_nn hY1 cs le_rfl le_rfl) z60_175
  have r5 := rate_mid h hlt hτI (p := Real.log 175) (q := Real.log 250) (ya := 175) (Yhi := Y2)
    (lgl (by norm_num) (by norm_num)) (lgl (by norm_num) (by norm_num)) (lgl (by norm_num) (by norm_num))
    (by norm_num) le_rfl cs (fun s hs => Yt_rise2 hs.1.le) (G0 YC0S_nn hY2 cs q3 q4) z175_250
  have r6 := rate_mid h hlt hτI (p := Real.log 250) (q := Real.log 350) (ya := 250) (Yhi := Y2) (P1 := 0) (P2 := 0)
    (lgl (by norm_num) (by norm_num)) (lgl (by norm_num) (by norm_num)) le_rfl
    (by norm_num) le_rfl cs
    (fun s hs => by obtain ⟨a, b, c⟩ := Yt_high hs.1.le; rw [a, b, c]; simp)
    (G0 YC0S_nn hY2 cs le_rfl le_rfl) z250_350
  have r7 := rate_out h hlt hτI hN
  -- the z₂² budgets (in the syntactic forms of the piece lemmas and of `lemmaL_app`)
  have nn : ∀ {p q : ℝ} {f : ℝ → ℝ}, p ≤ q → (∀ s, 0 ≤ f s) → 0 ≤ ∫ s in p..q, f s :=
    fun hpq hf => intervalIntegral.integral_nonneg hpq fun s _ => hf s
  have fz2nn : ∀ s, 0 ≤ fz2 B τ' τ s := fun s => mul_nonneg (Th_nonneg s) (sq_nonneg _)
  have Zn : ∀ {p q : ℝ}, p ≤ q → 0 ≤ ∫ s in p..q, fz2 B τ' τ s := fun hpq => nn hpq fz2nn
  have b0 : -((2 * Asm0.aminR - 2 * (ac / 10)) * (∫ s in lo..l28, fz2 B τ' τ s))
      + Asm0.delta02 * Asm0.aminR * (∫ s in lo..l28, fz2 B τ' τ s)
      + 3 / 2 * Asm0.aminR * (∫ s in lo..l28, fz2 B τ' τ s) ≤ 0 := by
    have := mul_le_mul_of_nonneg_right ramp_budget (Zn lo_lt_l28.le)
    have e : -((2 * Asm0.aminR - 2 * (ac / 10)) * (∫ s in lo..l28, fz2 B τ' τ s))
        + Asm0.delta02 * Asm0.aminR * (∫ s in lo..l28, fz2 B τ' τ s)
        + 3 / 2 * Asm0.aminR * (∫ s in lo..l28, fz2 B τ' τ s)
        = ((3 / 2 + Asm0.delta02) * Asm0.aminR + 2 * (ac / 10)) * (∫ s in lo..l28, fz2 B τ' τ s)
          - 2 * Asm0.aminR * (∫ s in lo..l28, fz2 B τ' τ s) := by ring
    rw [e]; exact sub_nonpos.mpr this
  have b7 : -((2 * aO - 2 * (aO / 10)) * (∫ s in l350..hi, fz2 B τ' τ s))
      + bcO * aO * (∫ s in l350..hi, fz2 B τ' τ s) ≤ 0 := by
    have := mul_nonneg ret_O (Zn (lgl (by norm_num) (by norm_num) : l350 ≤ hi))
    have e : -((2 * aO - 2 * (aO / 10)) * (∫ s in l350..hi, fz2 B τ' τ s))
        + bcO * aO * (∫ s in l350..hi, fz2 B τ' τ s)
        = -((2 * aO - 2 * (aO / 10) - bcO * aO) * (∫ s in l350..hi, fz2 B τ' τ s)) := by ring
    rw [e]; exact neg_nonpos.mpr this
  have bcore : ∀ {p q : ℝ}, p ≤ q → l28 ≤ p → q ≤ l350 →
      -((2 * ac - 2 * (ac / 10)) * (∫ s in p..q, fz2 B τ' τ s)) + 11 / 20 * ac * (∫ s in p..q, fz2 B τ' τ s)
        ≤ -(rExp 0 * ac * ∫ s in p..q, SA.epsOm s * zJ B τ' τ 2 s ^ 2) := by
    intro p q hpq hp hq
    rw [← fz2_mid h hlt hτI hpq hp hq]
    have := mul_le_mul_of_nonneg_right ret_core (Zn hpq)
    have e : -((2 * ac - 2 * (ac / 10)) * (∫ s in p..q, fz2 B τ' τ s)) + 11 / 20 * ac * (∫ s in p..q, fz2 B τ' τ s)
        = -((2 * ac - 2 * (ac / 10) - 11 / 20 * ac) * (∫ s in p..q, fz2 B τ' τ s)) := by ring
    rw [e]; exact neg_le_neg this
  have bseg : ∀ {p q : ℝ}, p ≤ q → l28 ≤ p → q ≤ l350 →
      -((2 * aS - 2 * (aS / 10)) * (∫ s in p..q, fz2 B τ' τ s)) + bcS * aS * (∫ s in p..q, fz2 B τ' τ s)
        ≤ -(rExp 0 * ac * ∫ s in p..q, SA.epsOm s * zJ B τ' τ 2 s ^ 2) := by
    intro p q hpq hp hq
    rw [← fz2_mid h hlt hτI hpq hp hq]
    have := mul_le_mul_of_nonneg_right ret_seg (Zn hpq)
    have e : -((2 * aS - 2 * (aS / 10)) * (∫ s in p..q, fz2 B τ' τ s)) + bcS * aS * (∫ s in p..q, fz2 B τ' τ s)
        = -((2 * aS - 2 * (aS / 10) - bcS * aS) * (∫ s in p..q, fz2 B τ' τ s)) := by ring
    rw [e]; exact neg_le_neg this
  have b1 := bcore (lgl (by norm_num) (by norm_num) : l28 ≤ Real.log 40) le_rfl (lgl (by norm_num) (by norm_num))
  have b2 := bcore (lgl (by norm_num) (by norm_num) : Real.log 40 ≤ Real.log 50)
    (lgl (by norm_num) (by norm_num)) (lgl (by norm_num) (by norm_num))
  have b3 := bcore (lgl (by norm_num) (by norm_num) : Real.log 50 ≤ Real.log 60)
    (lgl (by norm_num) (by norm_num)) (lgl (by norm_num) (by norm_num))
  have b4 := bseg (lgl (by norm_num) (by norm_num) : Real.log 60 ≤ Real.log 175)
    (lgl (by norm_num) (by norm_num)) (lgl (by norm_num) (by norm_num))
  have b5 := bseg (lgl (by norm_num) (by norm_num) : Real.log 175 ≤ Real.log 250)
    (lgl (by norm_num) (by norm_num)) (lgl (by norm_num) (by norm_num))
  have b6 := bseg (lgl (by norm_num) (by norm_num) : Real.log 250 ≤ Real.log 350)
    (lgl (by norm_num) (by norm_num)) le_rfl
  -- rate total ≤ E^A, dissipation total = X
  have hEA := EA_eq h hlt hτI
  have sW := split8 ((cont_fw0 h hlt hτI le_rfl le_rfl).intervalIntegrable_of_Icc (μ := volume) Cut.lohi)
  simp only [Pp] at sW
  have W0n := nn (f := fw0 B τ' τ) lo_lt_l28.le fun s => mul_nonneg (wA_nonneg s) (sq_nonneg _)
  have hXA := XA_eq h hlt hτI
  have cE : ContinuousOn (fun s => SA.epsOm s * zJ B τ' τ 2 s ^ 2) (Icc l28 l350) :=
    continuous_epsOm.continuousOn.mul (((cz h hlt hτI 2).mono (Icc_subset_Icc lo_lt_l28.le
      (lgl (by norm_num) (by norm_num)))).pow 2)
  have sX := split6 (cE.intervalIntegrable_of_Icc (μ := volume) (lgl (by norm_num) (by norm_num)))
  simp only [Pp] at sX
  -- outer
  have o0 := h.outer τ hτI 0
  have o1 := h.outer τ hτI 1
  have o2 := h.outer τ hτI 2
  rw [outer_eq h hlt hτI] at o0 o1 o2
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at o0 o1 o2
  have N0n : 0 ≤ ∫ s in l350..hi, zJ B τ' τ 0 s ^ 2 := nn (lgl (by norm_num) (by norm_num)) fun s => sq_nonneg _
  have N1n : 0 ≤ ∫ s in l350..hi, zJ B τ' τ 1 s ^ 2 := nn (lgl (by norm_num) (by norm_num)) fun s => sq_nonneg _
  have N2n : 0 ≤ ∫ s in l350..hi, zJ B τ' τ 2 s ^ 2 := nn (lgl (by norm_num) (by norm_num)) fun s => sq_nonneg _
  have hsub7 : Icc l350 hi ⊆ Icc lo hi := Icc_subset_Icc (lgl (by norm_num) (by norm_num)) le_rfl
  have cz07 := (cz h hlt hτI 0).mono hsub7; have cz17 := (cz h hlt hτI 1).mono hsub7
  have hmu : (0 : ℝ) < muO := by unfold muO; norm_num
  have amgm : (∫ s in l350..hi, |zJ B τ' τ 0 s * zJ B τ' τ 1 s|)
      ≤ muO / 2 * (∫ s in l350..hi, zJ B τ' τ 0 s ^ 2) + 1 / (2 * muO) * ∫ s in l350..hi, zJ B τ' τ 1 s ^ 2 := by
    have cL : ContinuousOn (fun s => |zJ B τ' τ 0 s * zJ B τ' τ 1 s|) (Icc l350 hi) := (cz07.mul cz17).abs
    have cR : ContinuousOn (fun s => muO / 2 * zJ B τ' τ 0 s ^ 2 + 1 / (2 * muO) * zJ B τ' τ 1 s ^ 2)
        (Icc l350 hi) := (continuousOn_const.mul (cz07.pow 2)).add (continuousOn_const.mul (cz17.pow 2))
    have c0' : ContinuousOn (fun s => muO / 2 * zJ B τ' τ 0 s ^ 2) (Icc l350 hi) := continuousOn_const.mul (cz07.pow 2)
    have c1' : ContinuousOn (fun s => 1 / (2 * muO) * zJ B τ' τ 1 s ^ 2) (Icc l350 hi) :=
      continuousOn_const.mul (cz17.pow 2)
    have hpq : l350 ≤ hi := lgl (by norm_num) (by norm_num)
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (c0'.intervalIntegrable_of_Icc (μ := volume) hpq)
        (c1'.intervalIntegrable_of_Icc (μ := volume) hpq)]
    refine intervalIntegral.integral_mono_on hpq (cL.intervalIntegrable_of_Icc hpq) (cR.intervalIntegrable_of_Icc hpq)
      fun s _ => ?_
    have := young_abs (w := 1) (x := zJ B τ' τ 1 s) (y := zJ B τ' τ 0 s) (d := muO / 2) (by positivity)
    rw [abs_mul, mul_comm |zJ B τ' τ 0 s|]
    have e : (1 : ℝ) ^ 2 / (4 * (muO / 2)) = 1 / (2 * muO) := by field_simp; ring
    rw [e] at this; linarith
  have k00 : 3.8640262692296e-9 * (muO / 2 * (∫ s in l350..hi, zJ B τ' τ 0 s ^ 2))
      + Y2 * 2.5701748939521e-11 * (∫ s in l350..hi, zJ B τ' τ 0 s ^ 2)
      ≤ kap00 * (∫ s in l350..hi, zJ B τ' τ 0 s ^ 2) := by
    have := mul_le_mul_of_nonneg_right kap00_le N0n
    refine le_trans (le_of_eq (by ring)) this
  have k01 : 3.8640262692296e-9 * (1 / (2 * muO) * (∫ s in l350..hi, zJ B τ' τ 1 s ^ 2))
      + 3.3668392600047e-10 * (∫ s in l350..hi, zJ B τ' τ 1 s ^ 2)
      ≤ kap01 * (∫ s in l350..hi, zJ B τ' τ 1 s ^ 2) := by
    have := mul_le_mul_of_nonneg_right kap01_le N1n
    refine le_trans (le_of_eq (by ring)) this
  have hk02 : 0 ≤ kap02 := by unfold kap02; norm_num
  have N0le := mul_le_mul_of_nonneg_left o0 (by unfold kap00; norm_num : (0 : ℝ) ≤ kap00)
  have N1le := mul_le_mul_of_nonneg_left o1 (by unfold kap01; norm_num : (0 : ℝ) ≤ kap01)
  have N2le := mul_le_mul_of_nonneg_left (N2n.trans o2) hk02
  have hoh : ohOf SAlit.kap N2 0 = kap00 * N2 0 + kap01 * N2 1 + kap02 * N2 2 := by
    simp [ohOf, SAlit, Fin.sum_univ_three]
  -- the ramp source
  have hsrc : Asm0.src0 B τ = Asm0.cbar0 * (∫ s in lo..l28, Asm0.Finf (Real.exp s) * zJ B τ' τ 0 s ^ 2)
      + (∫ s in lo..l28, Asm0.Fq (Real.exp s) * zJ B τ' τ 0 s ^ 2)
      + (∫ s in lo..l28, Asm0.Ftop (Real.exp s) * zJ B τ' τ 1 s ^ 2)
      + (∫ s in lo..l28, Asm0.F01 (Real.exp s) * |zJ B τ' τ 0 s * zJ B τ' τ 1 s|)
      + Asm0.Ky * (∫ s in lo..l28, Asm0.Fy (Real.exp s) * zJ B τ' τ 0 s ^ 2) := by
    unfold Asm0.src0
    rw [rampG_eq h hlt hτI, rampG_eq h hlt hτI, rampG_eq h hlt hτI, rampG_eq h hlt hτI, rampCS_eq h hlt hτI]
  have hinf := inflow_le h hlt hτI
  have hcb : (1 / 4 + abar + abar / 14) = Asm0.cbar0 := rfl
  have hcb0 := Asm0.cbar0_nonneg
  have hinf' := mul_le_mul_of_nonneg_left hinf hcb0
  rw [hEA, hXA, hoh, hsrc, hcb]
  -- the sum of the pieces
  have amgm' := mul_le_mul_of_nonneg_left amgm (by norm_num : (0 : ℝ) ≤ 3.8640262692296e-9)
  have hge : 0 ≤ e28 * Asm0.Gh00 := by unfold e28 Asm0.Gh00; norm_num
  have hW := mul_le_mul_of_nonneg_left W0n hge
  rw [sW, sX, sQ]
  have hWs : ∀ a b c d e f g k : ℝ, e28 * Asm0.Gh00 * (a + b + c + d + e + f + g + k)
      = e28 * Asm0.Gh00 * a + e28 * Asm0.Gh00 * b + e28 * Asm0.Gh00 * c + e28 * Asm0.Gh00 * d
        + e28 * Asm0.Gh00 * e + e28 * Asm0.Gh00 * f + e28 * Asm0.Gh00 * g + e28 * Asm0.Gh00 * k :=
    fun a b c d e f g k => by ring
  have hXs : ∀ a b c d e f : ℝ, rExp 0 * ac * (a + b + c + d + e + f)
      = rExp 0 * ac * a + rExp 0 * ac * b + rExp 0 * ac * c + rExp 0 * ac * d + rExp 0 * ac * e
        + rExp 0 * ac * f := fun a b c d e f => by ring
  rw [hWs, hXs]
  linarith

/-- **`SA_level_atT SAlit 0`** (D1 at level 0, true reading), from `NumD1` alone. -/
theorem SA_level_atT_0 (hN : NumD1.NumD1) : SA_level_atT SAlit 0 :=
  Asm0.SA_level_atT_0_of_PW0 hN fun _ _ _ _ _ h => pw0_holds hN h

set_option pp.parens true in
#check @SA_level_atT_0

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW0.pw0_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pw0_holds
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW0.SA_level_atT_0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SA_level_atT_0

end CWFlow.Hairclip.Step3.SA.D1.PW0
