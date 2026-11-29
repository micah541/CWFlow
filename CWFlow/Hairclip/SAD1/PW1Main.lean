import CWFlow.Hairclip.SAD1.PW1Asm

/-!
# D1_L1: `PW1` from the unit statements (`pw1_of_specs`)

Records `writeup/lean_wp/D1_L1/`. New file. The constants of the base and `L⁴` units, the `L⁴` densities and the
numeric facts are hypotheses here; `PW1Final.lean` instantiates them with the units' results and `norm_num`.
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

/-- The outer sups and the T3 reserve (`NumOuter1`, `outer_L2.json`). -/
def s01 : ℝ := 7.0470436154686e-11
def s11 : ℝ := 6.7151082527503e-10
def s12 : ℝ := 3.8528625322374e-9
def s22 : ℝ := 2.9212808881278e-10
def s13 : ℝ := 1.1022700354831e-10
def dl13 : ℝ := 249750000 / 10 ^ 9
def supRho : ℝ := 2.5701748939521e-11
/-- The AM–GM points of the outer classes (chain `mu_xy` at `N2ref`; any positive values are admissible). -/
def mu01 : ℝ := 6369051672525773 / 4503599627370496
def mu12 : ℝ := 5

/-- The rise bounds of `Ỹ₁`. -/
def P1a : ℝ := (Y1L - YaL) * (15 / 8) / (1 - 40 / 50)
def P2a : ℝ := (Y1L - YaL) * 6 / (1 - 40 / 50) ^ 2
def P1b : ℝ := (Y2L - Y1L) * (15 / 8) / (1 - 175 / 250)
def P2b : ℝ := (Y2L - Y1L) * 6 / (1 - 175 / 250) ^ 2

/-- The numeric facts consumed by `pw1_of_specs` (discharged by `norm_num` in `PW1Final`). -/
structure Nums (YC0C YC1C YC2C UC YC0S YC1S YC2S US YC0O YC1O YC2O UO LYC LYS LYO of : ℝ) : Prop where
  yC : YC2C + LYC ≤ YaL
  yS : YC2S + LYS ≤ Y1L
  yO : YC2O + LYO ≤ Y2L
  yM : (8.5852715389352e2 : ℝ) ≤ Y2L
  nn : 0 ≤ YC0C ∧ 0 ≤ YC1C ∧ 0 ≤ YC0S ∧ 0 ≤ YC1S ∧ 0 ≤ YC0O ∧ 0 ≤ YC1O
  r0 : Ghat YC1C YaL (3 / 2 * Asm0.aminR) 0 0 ≤ 2.428951457826e3
  q0 : YC0C ≤ 5.9177781334618e-1
  r1 : ((28 : ℝ) ^ 4)⁻¹ * Ghat YC1C YaL (cp1 1) 0 0 ≤ e28 * Asm1.Gh11
  r2 : ((40 : ℝ) ^ 4)⁻¹ * Ghat YC1C Y1L (cp1 2) P1a P2a ≤ e28 * Asm1.Gh11
  r3 : ((50 : ℝ) ^ 4)⁻¹ * Ghat YC1C Y1L (cp1 3) 0 0 ≤ e28 * Asm1.Gh11
  r4 : ((60 : ℝ) ^ 4)⁻¹ * Ghat YC1S Y1L (cp1 4) 0 0 ≤ e28 * Asm1.Gh11
  r5 : ((175 : ℝ) ^ 4)⁻¹ * Ghat YC1S Y2L (cp1 5) P1b P2b ≤ e28 * Asm1.Gh11
  r6 : ((250 : ℝ) ^ 4)⁻¹ * Ghat YC1S Y2L (cp1 6) 0 0 ≤ e28 * Asm1.Gh11
  r7 : ((350 : ℝ) ^ 4)⁻¹ * Ghat YC1O Y2L (cp1 7) 0 0 ≤ e28 * Asm1.Gh11
  c1 : ((28 : ℝ) ^ 4)⁻¹ * YC0C ≤ e28 * G10
  c4 : ((60 : ℝ) ^ 4)⁻¹ * YC0S ≤ e28 * G10
  c7 : ((350 : ℝ) ^ 4)⁻¹ * YC0O ≤ e28 * G10
  d0 : (3 / 2 + Asm1.delta13) * Asm0.aminR + UC + ac / 10 ≤ 2 * Asm0.aminR
  dC : rExp 1 * ac ≤ 2 * ac - UC - ac / 10 - cp1 1
  dS : rExp 1 * ac ≤ 2 * aS - US - ac / 10 * (61 / 52) ^ 2 - cp1 4
  dM : rExp 1 * ac ≤ 2 * aS - US - (ac / 10 * (61 / 52) ^ 2 + aO / 10 * (610 / 1166) ^ 2) - cp1 6
  dO : 2 * aO - UO - aO / 10 - cp1 7 - dl13 * aO ≥ 0
  k0 : s01 * (mu01 / 2) ≤ kap10
  k1 : s01 * (1 / (2 * mu01)) + s11 + s12 * (mu12 / 2) + s13 / (4 * dl13 * aO) + Y2L * supRho ≤ kap11
  k2 : s12 * (1 / (2 * mu12)) + s22 + of ≤ kap12


section Fixed

variable (h : SAHypT S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ')
include h hlt hτ

theorem EA_eqk (k : Fin 3) : EA B k τ = ∫ s in lo..hi, fW B τ' τ k s := by
  unfold EA energyA
  refine intervalIntegral.integral_congr_Ioo_of_le Cut.lohi fun s hs => ?_
  simp only [fW, wA, zeq h hlt hτ hs]

theorem XA1_eq : XA B 1 τ = ∫ s in l28..l350, SA.epsOm s * zJ B τ' τ 3 s ^ 2 := by
  unfold XA Xd
  refine intervalIntegral.integral_congr_Ioo_of_le (lg (by norm_num) (by norm_num)) fun s hs => ?_
  have hs' : s ∈ Ioo lo hi := ⟨(lo_lt_l28).trans hs.1, hs.2.trans (Real.log_lt_log (by norm_num) (by norm_num))⟩
  simp only [Fin.val_one, Fin.isValue, zeq h hlt hτ hs']

theorem fT3_mid {p q : ℝ} (hpq : p ≤ q) (hp : l28 ≤ p) (hq : q ≤ l350) :
    (∫ s in p..q, fT B τ' τ 3 s) = ∫ s in p..q, SA.epsOm s * zJ B τ' τ 3 s ^ 2 := by
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le hpq] at hs
  obtain ⟨-, -, -, hw, -, -⟩ := Cut.rem_core (hp.trans hs.1) (hs.2.trans hq)
  simp only [fT, Th, hw, SA.epsOm, NumD1.om_eq, epsF]

theorem rampCS2_eq (F : ℝ → ℝ) :
    Asm1.rampCS2 B F 1 2 τ = ∫ s in lo..l28, F (Real.exp s) * |zJ B τ' τ 1 s * zJ B τ' τ 2 s| := by
  unfold Asm1.rampCS2
  exact intervalIntegral.integral_congr_Ioo_of_le lo_lt_l28.le fun s hs => by
    simp only [zeq h hlt hτ (ramp_sub hs) 1, zeq h hlt hτ (ramp_sub hs) 2]

theorem inflow_le1 :
    (∫ s in lo..l28, Cut.om s * Cut.rem1 s * zJ B τ' τ 1 s ^ 2)
      ≤ ∫ s in lo..l28, Asm0.Finf (Real.exp s) * zJ B τ' τ 1 s ^ 2 := by
  have hsub : Icc lo l28 ⊆ Icc lo hi := Icc_subset_Icc le_rfl l28_lt_hi.le
  have cz1 := (cz h hlt hτ 1).mono hsub
  have cr : Continuous Cut.rem1 := by unfold Cut.rem1; exact (continuous_const.mul Cut.continuous_eta).mul Cut.continuous_eta1
  have c1 : ContinuousOn (fun s => Cut.om s * Cut.rem1 s * zJ B τ' τ 1 s ^ 2) (Icc lo l28) :=
    ((Cut.continuous_om.mul cr).continuousOn).mul (cz1.pow 2)
  have c2 : ContinuousOn (fun s => Asm0.Finf (Real.exp s) * zJ B τ' τ 1 s ^ 2) (Icc lo l28) :=
    (exp_cont_ramp Asm0.Finf_cont).mul (cz1.pow 2)
  refine intervalIntegral.integral_mono_on_of_le_Ioo lo_lt_l28.le (c1.intervalIntegrable_of_Icc lo_lt_l28.le)
    (c2.intervalIntegrable_of_Icc lo_lt_l28.le) fun s hs => ?_
  have ht : tin s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (PW0.tin_mem hs)
  have e := NumD1.dS2_eq ht
  rw [PW0.sR_tin] at e
  have hF : Asm0.Finf (Real.exp s) = |Cut.rem1 s * Cut.om s| := by
    simp only [Asm0.Finf, PW0.tOfR_exp, e, NumD1.om_eq]
  rw [hF]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [mul_comm]; exact le_abs_self _

/-- `∫_p^q Qs1 = ∫_p^q bQ1 + ∫_p^q cQ1`, with `cQ1` integrable there. -/
theorem piece_Q {p q : ℝ} (hpq : p ≤ q) (hp : lo ≤ p) (hq : q ≤ hi)
    (hQi : IntervalIntegrable (Qs1 B τ' τ) volume lo hi) (hbc : ContinuousOn (bQ1 B τ' τ) (Icc lo hi)) :
    IntervalIntegrable (cQ1 B τ' τ) volume p q ∧
      (∫ s in p..q, Qs1 B τ' τ s) = (∫ s in p..q, bQ1 B τ' τ s) + ∫ s in p..q, cQ1 B τ' τ s := by
  have iQ : IntervalIntegrable (Qs1 B τ' τ) volume p q :=
    hQi.mono_set (by rw [uIcc_of_le Cut.lohi, uIcc_of_le hpq]; exact Icc_subset_Icc hp hq)
  have ib : IntervalIntegrable (bQ1 B τ' τ) volume p q := (hbc.mono (Icc_subset_Icc hp hq)).intervalIntegrable_of_Icc hpq
  have ec : cQ1 B τ' τ = fun s => Qs1 B τ' τ s - bQ1 B τ' τ s := by funext s; simp only [Qs1]; ring
  have ic : IntervalIntegrable (cQ1 B τ' τ) volume p q := by rw [ec]; exact iQ.sub ib
  refine ⟨ic, ?_⟩
  rw [← intervalIntegral.integral_add ib ic]
  rfl

theorem cut_zero {p q : ℝ} (hpq : p ≤ q) (hp : l28 ≤ p) (hq : q ≤ l350) : (∫ s in p..q, cQ1 B τ' τ s) = 0 := by
  rw [show (0 : ℝ) = ∫ s in p..q, (0 : ℝ) by simp]
  refine intervalIntegral.integral_congr_Ioo_of_le hpq fun s hs => ?_
  obtain ⟨r1, r2, r3⟩ := core_cut (hp.trans hs.1.le) (hs.2.le.trans hq)
  simp [cQ1, cutQ1, r1, r2, r3]

end Fixed

end CWFlow.Hairclip.Step3.SA.D1.PW1
