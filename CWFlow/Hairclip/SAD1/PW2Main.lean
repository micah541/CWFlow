import CWFlow.Hairclip.SAD1.PW2Asm
import CWFlow.Hairclip.SAD1.PW2Cross

/-!
# D1_L2 (fork M): numeric facts `Nums2`, region hypotheses `Reg2`, and the group lemmas (G1)–(G3) of `pw2_of_specs`

Records `writeup/lean_wp/D1_L2/` (LOG_M.md). New file. Level-2 analogue of `PW1Main.lean` and the first part of
`PW1Main2.lean`. Pieces `[14, 28, 40, 50, 60, 175, 250, 350, 700]`.

* `Nums2`: the numeric facts of the assembly (rates, couplings, dissipation budgets, `κᵒ_2k`, foot), discharged by `norm_num`
  in `PW2Final.lean` (pre-check `D1_L2/tools/m_precheck.py`).
* `Reg2`: the region bounds of the unit output densities `Y2 = LY2 + LS2`, `Y3 = LY3 + LS3`, `U = LU + LSU`
  (`L⁴` unit C1 + S33 unit C2): `z₂²` coefficient `≤ A2_r`, `YC₃ + Y3 ≤ Ỹ₂`, `z₄²` usage `≤ Uu_r` on the regions
  `(14, 50)`, `(50, 60)` (S33 rise), `(60, 250)`, `(250, 350)` (`χ` partition, F3 field), `(350, 700)`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW2.M

open Cut (epsF om rem1 rem2 tin tout XiJ)
open PW0 (Pp lg Th K0 Th_nonneg K0_nonneg Ghat cz aS aO core_cut lo_lt_l28 l28_lt_hi exp_mem_Icc zeq rampG_eq
  outer_eq amin_ramp amin_core amin_seg amin_out ramp_sub split8 exp_cont_ramp)
open PW1 (fT fW cont_fT cont_fW)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700
local notation "l28" => Real.log 28
local notation "l350" => Real.log 350

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

theorem ghat_nn {Y0 Y c P1 P2 : ℝ} (h0 : 0 ≤ Y0) (h1 : 0 ≤ Y) (hc : 0 < c) (h2 : 0 ≤ P1) (h3 : 0 ≤ P2) :
    0 ≤ Ghat Y0 Y c P1 P2 := by unfold Ghat; positivity
theorem inn {a b : ℝ} (h1 : 14 ≤ a) (h2 : b ≤ 700) (hb : 0 < b) : ∀ s ∈ Ioo (Real.log a) (Real.log b), s ∈ Ioo lo hi :=
  fun s hs => ⟨(lg (by norm_num) h1).trans_lt hs.1, hs.2.trans_le (lg hb h2)⟩
theorem yS {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : a' ≤ a) (h2 : b ≤ b') :
    ∀ s ∈ Ioo (Real.log a) (Real.log b), Real.exp s ∈ Icc a' b' := fun s hs => by
  have := exp_mem_Icc ha hb ⟨hs.1.le, hs.2.le⟩; exact ⟨h1.trans this.1, this.2.trans h2⟩

/-- `sup|ρ_O|·εω` (the `NumD1.outer.sup_rho` literal). -/
def supRho : ℝ := 2.5701748939521e-11
/-- The rise bounds of `Ỹ₂`. -/
def P1a : ℝ := (Y1L - YaL) * (15 / 8) / (1 - 40 / 50)
def P2a : ℝ := (Y1L - YaL) * 6 / (1 - 40 / 50) ^ 2
def P1b : ℝ := (Y2L - Y1L) * (15 / 8) / (1 - 175 / 250)
def P2b : ℝ := (Y2L - Y1L) * 6 / (1 - 175 / 250) ^ 2

/-- The total unit density `f + g`. -/
def tL2 (f g : ℝ → ℝ) (s : ℝ) : ℝ := f s + g s

/-- **The numeric facts consumed by `pw2_of_specs`** (discharged in `PW2Final` by `norm_num`). -/
structure Nums2 (YC0C YC1C YC2C UC YC0S YC1S YC2S US YC0O YC1O YC2O UO A2C A2R A2S A2M A2O UuC UuR UuS UuM UuO
    fw1 fw2 of1 of2 k0 k1 k2 dl : ℝ) : Prop where
  nn : 0 ≤ YC0C ∧ 0 ≤ YC1C ∧ 0 ≤ YC0S ∧ 0 ≤ YC1S ∧ 0 ≤ YC0O ∧ 0 ≤ YC1O
  nn2 : 0 ≤ YC2C + A2C ∧ 0 ≤ YC2C + A2R ∧ 0 ≤ YC2S + A2S ∧ 0 ≤ YC2S + A2M ∧ 0 ≤ YC2O + A2O
  kn : 0 ≤ k0 ∧ 0 ≤ k1 ∧ 0 ≤ k2
  r0 : Ghat (YC2C + A2C) YaL (cp2 0) 0 0 ≤ 9.5088494864409e4
  q0 : YC0C ≤ 3.0154376213665e0
  q1 : YC1C ≤ 1.1855212858759e2
  r1 : ((28 : ℝ) ^ 4)⁻¹ * Ghat (YC2C + A2C) YaL (cp2 1) 0 0 ≤ e28 * Asm2.Gh22
  r2 : ((40 : ℝ) ^ 4)⁻¹ * Ghat (YC2C + A2C) Y1L (cp2 2) P1a P2a ≤ e28 * Asm2.Gh22
  r3 : ((50 : ℝ) ^ 4)⁻¹ * Ghat (YC2C + A2R) Y1L (cp2 3) 0 0 ≤ e28 * Asm2.Gh22
  r4 : ((60 : ℝ) ^ 4)⁻¹ * Ghat (YC2S + A2S) Y1L (cp2 4) 0 0 ≤ e28 * Asm2.Gh22
  r5 : ((175 : ℝ) ^ 4)⁻¹ * Ghat (YC2S + A2S) Y2L (cp2 5) P1b P2b ≤ e28 * Asm2.Gh22
  r6 : ((250 : ℝ) ^ 4)⁻¹ * Ghat (YC2S + A2M) Y2L (cp2 6) 0 0 ≤ e28 * Asm2.Gh22
  r7 : ((350 : ℝ) ^ 4)⁻¹ * Ghat (YC2O + A2O) Y2L (cp2 7) 0 0 ≤ e28 * Asm2.Gh22
  c0C : ((28 : ℝ) ^ 4)⁻¹ * YC0C ≤ e28 * G20
  c0S : ((60 : ℝ) ^ 4)⁻¹ * YC0S ≤ e28 * G20
  c0O : ((350 : ℝ) ^ 4)⁻¹ * YC0O ≤ e28 * G20
  c1C : ((28 : ℝ) ^ 4)⁻¹ * YC1C ≤ e28 * G21
  c1S : ((60 : ℝ) ^ 4)⁻¹ * YC1S ≤ e28 * G21
  c1O : ((350 : ℝ) ^ 4)⁻¹ * YC1O ≤ e28 * G21
  d0 : (bcR + Asm2.deltaTop + Asm2.delta24) * Asm0.aminR + UC + UuC ≤ 2 * Asm0.aminR
  dC : rExp 2 * ac ≤ 2 * ac - UC - UuC - cp2 1
  d2 : rExp 2 * ac ≤ 2 * ac - UC - UuC - cp2 2
  dR : rExp 2 * ac ≤ 2 * ac - UC - UuR - cp2 3
  dS : rExp 2 * ac ≤ 2 * aS - US - UuS - cp2 4
  d5 : rExp 2 * ac ≤ 2 * aS - US - UuS - cp2 5
  dM : rExp 2 * ac ≤ 2 * aS - US - UuM - cp2 6
  dO : 0 ≤ 2 * aO - UO - UuO - cp2 7 - dl * aO
  k0 : k0 ≤ kap20
  k1 : k1 ≤ kap21
  k2 : k2 + of1 + of2 + Y2L * supRho ≤ kap22
  fw : fw1 + fw2 ≤ Asm2.footw2

/-- **The region bounds of the unit densities** (`Y2 = LY2 + LS2`, `Y3`, `U` likewise). -/
structure Reg2 (Y2 Y3 U : ℝ → ℝ) (YC3C YC3S YC3O A2C A2R A2S A2M A2O UuC UuR UuS UuM UuO : ℝ) : Prop where
  c : ∀ s ∈ Ioo lo (Real.log 50), Y2 s ≤ A2C ∧ YC3C + Y3 s ≤ YaL ∧ U s ≤ UuC
  r : ∀ s ∈ Ioo (Real.log 50) (Real.log 60), Y2 s ≤ A2R ∧ YC3C + Y3 s ≤ Y1L ∧ U s ≤ UuR
  sg : ∀ s ∈ Ioo (Real.log 60) (Real.log 250), Y2 s ≤ A2S ∧ YC3S + Y3 s ≤ Y1L ∧ U s ≤ UuS
  m : ∀ s ∈ Ioo (Real.log 250) l350, Y2 s ≤ A2M ∧ YC3S + Y3 s ≤ Y2L ∧ U s ≤ UuM
  o : ∀ s ∈ Ioo l350 hi, Y2 s ≤ A2O ∧ YC3O + Y3 s ≤ Y2L ∧ U s ≤ UuO

/-! ### The class weights per box -/

theorem WsC_le_WsS : WsC ≤ WsS := by unfold WsC WsS PW0.FaC PW0.FbC PW0.FaS PW0.FbS; norm_num

theorem wf_core {s : ℝ} (h : s < Real.log 60) : W2f s = W2C ∧ W3f s = W3C ∧ WsC ≤ Wsf s := by
  refine ⟨by simp [W2f, h], by simp [W3f, h], ?_⟩
  unfold Wsf
  by_cases h50 : s < Real.log 50
  · simp [h50]
  · simp only [h50, h, if_false, if_true]
    have := mul_nonneg (sub_nonneg.2 WsC_le_WsS) (LemmaO.sstep_nonneg (t5060 s)); linarith

theorem wf_seg {s : ℝ} (h1 : Real.log 60 ≤ s) (h2 : s < l350) : W2f s = W2S ∧ W3f s = W3S ∧ WsS ≤ Wsf s := by
  have a : ¬ s < Real.log 60 := not_lt.2 h1
  have a' : ¬ s < Real.log 50 := not_lt.2 ((lg (by norm_num) (by norm_num) : Real.log 50 ≤ Real.log 60).trans h1)
  refine ⟨by simp [W2f, a, h2], by simp [W3f, a, h2], by simp [Wsf, a, a', h2]⟩

theorem wf_out {s : ℝ} (h : l350 ≤ s) : W2f s = W2O ∧ W3f s = W3O ∧ WsO ≤ Wsf s := by
  have b : ¬ s < l350 := not_lt.2 h
  have a : ¬ s < Real.log 60 := not_lt.2 ((lg (by norm_num) (by norm_num) : Real.log 60 ≤ l350).trans h)
  have a' : ¬ s < Real.log 50 := not_lt.2 ((lg (by norm_num) (by norm_num) : Real.log 50 ≤ l350).trans h)
  refine ⟨by simp [W2f, a, b], by simp [W3f, a, b], by simp [Wsf, a, a', b]⟩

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

section Fixed

variable (hN : NumD1.NumD1) (hN2 : NumD1L2.NumD1L2) (h : SAHypT S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ}
  (hτ : τ ∈ Icc B.τ₁ τ')
include hN hN2 h hlt hτ

omit hN hN2 in
theorem iCL {a b : ℝ} (k : ℕ) (hk : k < 8) (ha : Pp k = Real.log a) (hb : Pp (k + 1) = Real.log b) :
    IntervalIntegrable (fCL B τ' τ) volume (Real.log a) (Real.log b) := by
  rw [← ha, ← hb]; exact fCL_piece h hlt hτ k hk
omit hN hN2 in
theorem iCS {a b : ℝ} (k : ℕ) (hk : k < 8) (ha : Pp k = Real.log a) (hb : Pp (k + 1) = Real.log b) :
    IntervalIntegrable (fCS B τ' τ) volume (Real.log a) (Real.log b) := by
  rw [← ha, ← hb]; exact fCS_piece h hlt hτ k hk

/-- (G1) the base parts of the eight pieces. -/
theorem g_base2 (hbc : ContinuousOn (bQ2 B τ' τ) (Icc lo hi))
    (hBC : BaseSpec2 14 60 YC0C YC1C YC2C YC3C UC W2C W3C WsC)
    (hBS : BaseSpec2 60 350 YC0S YC1S YC2S YC3S US W2S W3S WsS)
    (hBO : BaseSpec2 350 700 YC0O YC1O YC2O YC3O UO W2O W3O WsO) :
    IB[14, 28] ≤ YC0C * IT[0, 14, 28] + YC1C * IT[1, 14, 28] + YC2C * IT[2, 14, 28] + YC3C * IT[3, 14, 28] - (2 * Asm0.aminR - UC) * IT[4, 14, 28] + ICL[14, 28] + ICS[14, 28] ∧
    IB[28, 40] ≤ YC0C * IT[0, 28, 40] + YC1C * IT[1, 28, 40] + YC2C * IT[2, 28, 40] + YC3C * IT[3, 28, 40] - (2 * ac - UC) * IT[4, 28, 40] + ICL[28, 40] + ICS[28, 40] ∧
    IB[40, 50] ≤ YC0C * IT[0, 40, 50] + YC1C * IT[1, 40, 50] + YC2C * IT[2, 40, 50] + YC3C * IT[3, 40, 50] - (2 * ac - UC) * IT[4, 40, 50] + ICL[40, 50] + ICS[40, 50] ∧
    IB[50, 60] ≤ YC0C * IT[0, 50, 60] + YC1C * IT[1, 50, 60] + YC2C * IT[2, 50, 60] + YC3C * IT[3, 50, 60] - (2 * ac - UC) * IT[4, 50, 60] + ICL[50, 60] + ICS[50, 60] ∧
    IB[60, 175] ≤ YC0S * IT[0, 60, 175] + YC1S * IT[1, 60, 175] + YC2S * IT[2, 60, 175] + YC3S * IT[3, 60, 175] - (2 * aS - US) * IT[4, 60, 175] + ICL[60, 175] + ICS[60, 175] ∧
    IB[175, 250] ≤ YC0S * IT[0, 175, 250] + YC1S * IT[1, 175, 250] + YC2S * IT[2, 175, 250] + YC3S * IT[3, 175, 250] - (2 * aS - US) * IT[4, 175, 250] + ICL[175, 250] + ICS[175, 250] ∧
    IB[250, 350] ≤ YC0S * IT[0, 250, 350] + YC1S * IT[1, 250, 350] + YC2S * IT[2, 250, 350] + YC3S * IT[3, 250, 350] - (2 * aS - US) * IT[4, 250, 350] + ICL[250, 350] + ICS[250, 350] ∧
    IB[350, 700] ≤ YC0O * IT[0, 350, 700] + YC1O * IT[1, 350, 700] + YC2O * IT[2, 350, 700] + YC3O * IT[3, 350, 700] - (2 * aO - UO) * IT[4, 350, 700] + ICL[350, 700] + ICS[350, 700] := by
  have L : ∀ {a b : ℝ}, 0 < a → a ≤ b → Real.log a ≤ Real.log b := fun ha hab => lg ha hab
  have bC : ∀ {a b : ℝ}, 14 ≤ a → a ≤ b → b ≤ 60 → ∀ {am : ℝ}, (∀ s ∈ Ioo (Real.log a) (Real.log b), am ≤ aJ B τ 2 0 s) →
      IntervalIntegrable (fCL B τ' τ) volume (Real.log a) (Real.log b) →
      IntervalIntegrable (fCS B τ' τ) volume (Real.log a) (Real.log b) →
      (∫ s in Real.log a..Real.log b, bQ2 B τ' τ s)
        ≤ YC0C * (∫ s in Real.log a..Real.log b, fT B τ' τ 0 s) + YC1C * (∫ s in Real.log a..Real.log b, fT B τ' τ 1 s)
          + YC2C * (∫ s in Real.log a..Real.log b, fT B τ' τ 2 s) + YC3C * (∫ s in Real.log a..Real.log b, fT B τ' τ 3 s)
          - (2 * am - UC) * (∫ s in Real.log a..Real.log b, fT B τ' τ 4 s)
          + (∫ s in Real.log a..Real.log b, fCL B τ' τ s) + ∫ s in Real.log a..Real.log b, fCS B τ' τ s := by
    intro a b h1 h2 h3 am ham i1 i2
    exact piece_base2 h hlt hτ (L (by linarith) h2) (L (by norm_num) h1) (L (by linarith) (h3.trans (by norm_num))) hbc
      (fun s hs => hBC S D B τ' N2 h hN hN2 hlt τ hτ s (inn h1 (h3.trans (by norm_num)) (by linarith) s hs)
        (yS (by linarith) (by linarith) h1 h3 s hs)) ham
      (fun s hs => by
        obtain ⟨x, y, z⟩ := wf_core (hs.2.trans_le (L (by linarith) h3)); exact ⟨x.symm, y.symm, z⟩) i1 i2
  have bS : ∀ {a b : ℝ}, 60 ≤ a → a ≤ b → b ≤ 350 →
      IntervalIntegrable (fCL B τ' τ) volume (Real.log a) (Real.log b) →
      IntervalIntegrable (fCS B τ' τ) volume (Real.log a) (Real.log b) →
      (∫ s in Real.log a..Real.log b, bQ2 B τ' τ s)
        ≤ YC0S * (∫ s in Real.log a..Real.log b, fT B τ' τ 0 s) + YC1S * (∫ s in Real.log a..Real.log b, fT B τ' τ 1 s)
          + YC2S * (∫ s in Real.log a..Real.log b, fT B τ' τ 2 s) + YC3S * (∫ s in Real.log a..Real.log b, fT B τ' τ 3 s)
          - (2 * aS - US) * (∫ s in Real.log a..Real.log b, fT B τ' τ 4 s)
          + (∫ s in Real.log a..Real.log b, fCL B τ' τ s) + ∫ s in Real.log a..Real.log b, fCS B τ' τ s := by
    intro a b h1 h2 h3 i1 i2
    exact piece_base2 h hlt hτ (L (by linarith) h2) (L (by norm_num) (by linarith)) (L (by linarith) (h3.trans (by norm_num)))
      hbc (fun s hs => hBS S D B τ' N2 h hN hN2 hlt τ hτ s (inn (by linarith) (h3.trans (by norm_num)) (by linarith) s hs)
        (yS (by linarith) (by linarith) h1 h3 s hs))
      (fun s hs => amin_seg h hτ (inn (by linarith) (h3.trans (by norm_num)) (by linarith) s hs)
        (yS (by linarith) (by linarith) h1 h3 s hs))
      (fun s hs => by
        obtain ⟨x, y, z⟩ := wf_seg ((L (by norm_num) h1).trans hs.1.le) (hs.2.trans_le (L (by linarith) h3))
        exact ⟨x.symm, y.symm, z⟩) i1 i2
  have bcore : ∀ {a b : ℝ}, 28 ≤ a → a ≤ b → b ≤ 60 → ∀ s ∈ Ioo (Real.log a) (Real.log b), ac ≤ aJ B τ 2 0 s :=
    fun h1 h2 h3 s hs => amin_core h hτ (inn (by linarith) (h3.trans (by norm_num)) (by linarith) s hs)
      (yS (by linarith) (by linarith) h1 h3 s hs)
  have b0 := bC (le_refl 14) (by norm_num : (14 : ℝ) ≤ 28) (by norm_num) (am := Asm0.aminR) (fun s hs =>
    amin_ramp h hτ (inn (le_refl 14) (by norm_num) (by norm_num) s hs) (yS (by norm_num) (by norm_num) le_rfl le_rfl s hs))
    (iCL h hlt hτ 0 (by norm_num) rfl rfl) (iCS h hlt hτ 0 (by norm_num) rfl rfl)
  have b1 := bC (by norm_num : (14 : ℝ) ≤ 28) (by norm_num : (28 : ℝ) ≤ 40) (by norm_num)
    (bcore (le_refl 28) (by norm_num) (by norm_num))
    (iCL h hlt hτ 1 (by norm_num) rfl rfl) (iCS h hlt hτ 1 (by norm_num) rfl rfl)
  have b2 := bC (by norm_num : (14 : ℝ) ≤ 40) (by norm_num : (40 : ℝ) ≤ 50) (by norm_num)
    (bcore (by norm_num) (by norm_num) (by norm_num))
    (iCL h hlt hτ 2 (by norm_num) rfl rfl) (iCS h hlt hτ 2 (by norm_num) rfl rfl)
  have b3 := bC (by norm_num : (14 : ℝ) ≤ 50) (by norm_num : (50 : ℝ) ≤ 60) (le_refl 60)
    (bcore (by norm_num) (by norm_num) (le_refl 60))
    (iCL h hlt hτ 3 (by norm_num) rfl rfl) (iCS h hlt hτ 3 (by norm_num) rfl rfl)
  have b4 := bS (le_refl 60) (by norm_num : (60 : ℝ) ≤ 175) (by norm_num)
    (iCL h hlt hτ 4 (by norm_num) rfl rfl) (iCS h hlt hτ 4 (by norm_num) rfl rfl)
  have b5 := bS (by norm_num : (60 : ℝ) ≤ 175) (by norm_num : (175 : ℝ) ≤ 250) (by norm_num)
    (iCL h hlt hτ 5 (by norm_num) rfl rfl) (iCS h hlt hτ 5 (by norm_num) rfl rfl)
  have b6 := bS (by norm_num : (60 : ℝ) ≤ 250) (by norm_num : (250 : ℝ) ≤ 350) (le_refl 350)
    (iCL h hlt hτ 6 (by norm_num) rfl rfl) (iCS h hlt hτ 6 (by norm_num) rfl rfl)
  have b7 : (∫ s in l350..hi, bQ2 B τ' τ s)
      ≤ YC0O * (∫ s in l350..hi, fT B τ' τ 0 s) + YC1O * (∫ s in l350..hi, fT B τ' τ 1 s)
        + YC2O * (∫ s in l350..hi, fT B τ' τ 2 s) + YC3O * (∫ s in l350..hi, fT B τ' τ 3 s)
        - (2 * aO - UO) * (∫ s in l350..hi, fT B τ' τ 4 s)
        + (∫ s in l350..hi, fCL B τ' τ s) + ∫ s in l350..hi, fCS B τ' τ s :=
    piece_base2 h hlt hτ (L (by norm_num) (by norm_num)) (L (by norm_num) (by norm_num)) le_rfl hbc
      (fun s hs => hBO S D B τ' N2 h hN hN2 hlt τ hτ s (inn (by norm_num) le_rfl (by norm_num) s hs)
        (yS (by norm_num) (by norm_num) le_rfl le_rfl s hs))
      (fun s hs => amin_out h hτ (inn (by norm_num) le_rfl (by norm_num) s hs) (yS (by norm_num) (by norm_num) le_rfl le_rfl s hs))
      (fun s hs => by obtain ⟨x, y, z⟩ := wf_out hs.1.le; exact ⟨x.symm, y.symm, z⟩)
      (iCL h hlt hτ 7 (by norm_num) rfl rfl) (iCS h hlt hτ 7 (by norm_num) rfl rfl)
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩

/-- (G2) the two class units (`L⁴` + S33) split over the pieces, and the `Ỹ` checks per piece. -/
theorem g_Y2 (hL4 : L4Spec2 LY2 LY3 LU fw1 of1) (hS33 : S33Spec LS2 LS3 LSU fw2 of2)
    (hLi1 : IntervalIntegrable (fL2 LY2 LY3 LU B τ' τ) volume lo hi)
    (hLi2 : IntervalIntegrable (fL2 LS2 LS3 LSU B τ' τ) volume lo hi)
    (hR : Reg2 (tL2 LY2 LS2) (tL2 LY3 LS3) (tL2 LU LSU) YC3C YC3S YC3O A2C A2R A2S A2M A2O UuC UuR UuS UuM UuO) :
    (ICL[14, 28] + ICL[28, 40] + ICL[40, 50] + ICL[50, 60] + ICL[60, 175] + ICL[175, 250] + ICL[250, 350] + ICL[350, 700]
      + (ICS[14, 28] + ICS[28, 40] + ICS[40, 50] + ICS[50, 60] + ICS[60, 175] + ICS[175, 250] + ICS[250, 350] + ICS[350, 700])
      ≤ IL[14, 28] + IL[28, 40] + IL[40, 50] + IL[50, 60] + IL[60, 175] + IL[175, 250] + IL[250, 350] + IL[350, 700]
        + Asm2.W33 * 1.5835312516429e1 / 3 * (∫ s in lo..l28, NumD1.epsOmY (Real.exp s) * |zJ B τ' τ 2 s| ^ 3)
        + (fw1 + fw2) * (∫ s in lo..l28, NumD1.epsOmY (Real.exp s) * zJ B τ' τ 2 s ^ 2) + (of1 + of2) * N2 2) ∧
    YC3C * IT[3, 14, 28] + IL[14, 28] ≤ IY[14, 28] + A2C * IT[2, 14, 28] + UuC * IT[4, 14, 28] ∧
    YC3C * IT[3, 28, 40] + IL[28, 40] ≤ IY[28, 40] + A2C * IT[2, 28, 40] + UuC * IT[4, 28, 40] ∧
    YC3C * IT[3, 40, 50] + IL[40, 50] ≤ IY[40, 50] + A2C * IT[2, 40, 50] + UuC * IT[4, 40, 50] ∧
    YC3C * IT[3, 50, 60] + IL[50, 60] ≤ IY[50, 60] + A2R * IT[2, 50, 60] + UuR * IT[4, 50, 60] ∧
    YC3S * IT[3, 60, 175] + IL[60, 175] ≤ IY[60, 175] + A2S * IT[2, 60, 175] + UuS * IT[4, 60, 175] ∧
    YC3S * IT[3, 175, 250] + IL[175, 250] ≤ IY[175, 250] + A2S * IT[2, 175, 250] + UuS * IT[4, 175, 250] ∧
    YC3S * IT[3, 250, 350] + IL[250, 350] ≤ IY[250, 350] + A2M * IT[2, 250, 350] + UuM * IT[4, 250, 350] ∧
    YC3O * IT[3, 350, 700] + IL[350, 700] ≤ IY[350, 700] + A2O * IT[2, 350, 700] + UuO * IT[4, 350, 700] := by
  have L : ∀ {a b : ℝ}, 0 < a → a ≤ b → Real.log a ≤ Real.log b := fun ha hab => lg ha hab
  have hl4 := hL4 S D B τ' N2 h hN hN2 hlt τ hτ
  have hs33 := hS33 S D B τ' N2 h hN hN2 hlt τ hτ
  have eCL : (∫ s in lo..hi, Th s * (W2f s * |zJ B τ' τ 2 s| ^ 3 + W3f s * (zJ B τ' τ 2 s ^ 2 * |zJ B τ' τ 3 s|)))
      = ∫ s in lo..hi, fCL B τ' τ s := rfl
  have eCS : (∫ s in lo..hi, Th s * (Wsf s * (|zJ B τ' τ 2 s| * zJ B τ' τ 3 s ^ 2))) = ∫ s in lo..hi, fCS B τ' τ s := rfl
  have e1 : (∫ s in lo..hi, Th s * (LY2 s * zJ B τ' τ 2 s ^ 2 + LY3 s * zJ B τ' τ 3 s ^ 2 + LU s * zJ B τ' τ 4 s ^ 2))
      = ∫ s in lo..hi, fL2 LY2 LY3 LU B τ' τ s := rfl
  have e2 : (∫ s in lo..hi, Th s * (LS2 s * zJ B τ' τ 2 s ^ 2 + LS3 s * zJ B τ' τ 3 s ^ 2 + LSU s * zJ B τ' τ 4 s ^ 2))
      = ∫ s in lo..hi, fL2 LS2 LS3 LSU B τ' τ s := rfl
  rw [eCL, fCL_split h hlt hτ, e1] at hl4
  rw [eCS, fCS_split h hlt hτ, e2] at hs33
  simp only [Pp] at hl4 hs33
  have hLi : IntervalIntegrable (fL2 (tL2 LY2 LS2) (tL2 LY3 LS3) (tL2 LU LSU) B τ' τ) volume lo hi := by
    have : fL2 (tL2 LY2 LS2) (tL2 LY3 LS3) (tL2 LU LSU) B τ' τ
        = fun s => fL2 LY2 LY3 LU B τ' τ s + fL2 LS2 LS3 LSU B τ' τ s := by
      funext s; simp only [fL2, tL2]; ring
    rw [this]; exact hLi1.add hLi2
  have eS : (∫ s in lo..hi, fL2 LY2 LY3 LU B τ' τ s) + (∫ s in lo..hi, fL2 LS2 LS3 LSU B τ' τ s)
      = ∫ s in lo..hi, fL2 (tL2 LY2 LS2) (tL2 LY3 LS3) (tL2 LU LSU) B τ' τ s := by
    rw [← intervalIntegral.integral_add hLi1 hLi2]
    congr 1; funext s; simp only [fL2, tL2]; ring
  have sL := split8 hLi
  simp only [Pp] at sL
  have LI : ∀ {a b : ℝ}, 14 ≤ a → a ≤ b → b ≤ 700 →
      IntervalIntegrable (fL2 (tL2 LY2 LS2) (tL2 LY3 LS3) (tL2 LU LSU) B τ' τ) volume (Real.log a) (Real.log b) :=
    fun h1 h2 h3 => hLi.mono_set (by
      rw [uIcc_of_le Cut.lohi, uIcc_of_le (L (by linarith) h2)]; exact Icc_subset_Icc (L (by norm_num) h1) (L (by linarith) h3))
  have Yp : ∀ {a b : ℝ} {YC3 A2 Uk : ℝ}, 14 ≤ a → a ≤ b → b ≤ 700 →
      (∀ s ∈ Ioo (Real.log a) (Real.log b), tL2 LY2 LS2 s ≤ A2 ∧ YC3 + tL2 LY3 LS3 s ≤ YL s ∧ tL2 LU LSU s ≤ Uk) →
      YC3 * (∫ s in Real.log a..Real.log b, fT B τ' τ 3 s)
          + (∫ s in Real.log a..Real.log b, fL2 (tL2 LY2 LS2) (tL2 LY3 LS3) (tL2 LU LSU) B τ' τ s)
        ≤ (∫ s in Real.log a..Real.log b, fY2 B τ' τ s) + A2 * (∫ s in Real.log a..Real.log b, fT B τ' τ 2 s)
          + Uk * ∫ s in Real.log a..Real.log b, fT B τ' τ 4 s := by
    intro a b YC3 A2 Uk h1 h2 h3 hY
    exact piece_Y2 h hlt hτ (L (by linarith) h2) (L (by norm_num) h1) (L (by linarith) h3) (LI h1 h2 h3)
      (fun s hs => (hY s hs).2.1) (fun s hs => (hY s hs).1) (fun s hs => (hY s hs).2.2)
  have sub : ∀ {a b a' b' : ℝ}, 0 < a' → 0 < b → a' ≤ a → b ≤ b' → ∀ s ∈ Ioo (Real.log a) (Real.log b),
      s ∈ Ioo (Real.log a') (Real.log b') := fun ha hb h1 h2 s hs =>
    ⟨(L ha h1).trans_lt hs.1, hs.2.trans_le (L hb h2)⟩
  have yC : ∀ {a b : ℝ}, 14 ≤ a → b ≤ 50 → 0 < b → ∀ s ∈ Ioo (Real.log a) (Real.log b),
      tL2 LY2 LS2 s ≤ A2C ∧ YC3C + tL2 LY3 LS3 s ≤ YL s ∧ tL2 LU LSU s ≤ UuC := fun h1 h2 hb s hs => by
    obtain ⟨x, y, z⟩ := hR.c s (sub (by norm_num) hb h1 h2 s hs)
    exact ⟨x, y.trans (YaL_le_YL s), z⟩
  have y0 := Yp (a := 14) (b := 28) le_rfl (by norm_num) (by norm_num) (yC le_rfl (by norm_num) (by norm_num))
  have y1 := Yp (a := 28) (b := 40) (by norm_num) (by norm_num) (by norm_num) (yC (by norm_num) (by norm_num) (by norm_num))
  have y2 := Yp (a := 40) (b := 50) (by norm_num) (by norm_num) (by norm_num) (yC (by norm_num) le_rfl (by norm_num))
  have y3 := Yp (a := 50) (b := 60) (YC3 := YC3C) (A2 := A2R) (Uk := UuR) (by norm_num) (by norm_num) (by norm_num)
    (fun s hs => by
      obtain ⟨x, y, z⟩ := hR.r s hs
      exact ⟨x, y.trans (YL_ge_Y1L hs.1.le), z⟩)
  have yS4 : ∀ {a b : ℝ}, 60 ≤ a → b ≤ 250 → 0 < b → ∀ s ∈ Ioo (Real.log a) (Real.log b),
      tL2 LY2 LS2 s ≤ A2S ∧ YC3S + tL2 LY3 LS3 s ≤ YL s ∧ tL2 LU LSU s ≤ UuS := fun h1 h2 hb s hs => by
    have hs' := sub (by norm_num) hb h1 h2 s hs
    obtain ⟨x, y, z⟩ := hR.sg s hs'
    exact ⟨x, y.trans (YL_ge_Y1L ((L (by norm_num) (by norm_num) : Real.log 50 ≤ Real.log 60).trans hs'.1.le)), z⟩
  have y4 := Yp (a := 60) (b := 175) (by norm_num) (by norm_num) (by norm_num) (yS4 le_rfl (by norm_num) (by norm_num))
  have y5 := Yp (a := 175) (b := 250) (by norm_num) (by norm_num) (by norm_num) (yS4 (by norm_num) le_rfl (by norm_num))
  have y6 := Yp (a := 250) (b := 350) (YC3 := YC3S) (A2 := A2M) (Uk := UuM) (by norm_num) (by norm_num) (by norm_num)
    (fun s hs => by
      obtain ⟨x, y, z⟩ := hR.m s hs
      exact ⟨x, by rw [(YL_high hs.1.le).1]; exact y, z⟩)
  have y7 := Yp (a := 350) (b := 700) (YC3 := YC3O) (A2 := A2O) (Uk := UuO) (by norm_num) (by norm_num) le_rfl
    (fun s hs => by
      obtain ⟨x, y, z⟩ := hR.o s hs
      exact ⟨x, by rw [(YL_high ((L (by norm_num) (by norm_num) : Real.log 250 ≤ l350).trans hs.1.le)).1]; exact y, z⟩)
  refine ⟨?_, y0, y1, y2, y3, y4, y5, y6, y7⟩
  have e := eS.trans sL
  linarith [hl4, hs33, e]

/-- (G3) Lemma L(ii) on the pieces. -/
theorem g_L2 :
    IY[14, 28] + IY[28, 40] + IY[40, 50] + IY[50, 60] + IY[60, 175] + IY[175, 250] + IY[250, 350] + IY[350, 700]
      ≤ (cp2 0 * IT[4, 14, 28] + IK[cp2 0, 14, 28]) + (cp2 1 * IT[4, 28, 40] + IK[cp2 1, 28, 40])
        + (cp2 2 * IT[4, 40, 50] + IK[cp2 2, 40, 50]) + (cp2 3 * IT[4, 50, 60] + IK[cp2 3, 50, 60])
        + (cp2 4 * IT[4, 60, 175] + IK[cp2 4, 60, 175]) + (cp2 5 * IT[4, 175, 250] + IK[cp2 5, 175, 250])
        + (cp2 6 * IT[4, 250, 350] + IK[cp2 6, 250, 350]) + (cp2 7 * IT[4, 350, 700] + IK[cp2 7, 350, 700]) := by
  have hL := lemmaL_app2 h hlt hτ
  have sY := split8 ((cont_fY2 h hlt hτ le_rfl le_rfl).intervalIntegrable_of_Icc (μ := volume) Cut.lohi)
  simp only [Pp] at sY hL
  rw [sY] at hL
  exact hL

end Fixed

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.M.g_base2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms g_base2
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.M.g_Y2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms g_Y2
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.M.g_L2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms g_L2

end CWFlow.Hairclip.Step3.SA.D1.PW2.M
