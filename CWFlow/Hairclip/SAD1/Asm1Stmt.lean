import CWFlow.Hairclip.SAD1.Asm0Src
import CWFlow.Hairclip.SAD1.LevelBoundT
import CWFlow.Hairclip.SAD1.LevelAtT

/-!
# D1_L1, level 1: the statements `PW1`, `Src1` and the level-1 ramp source `src1`

Records `writeup/lean_wp/D1_L1/`. New file; nothing existing is edited.

Level-1 analogue of `Asm0Main.PW0` / `Asm0Main.Src0` / `Asm0Src.src0` (`SA:` §A:sec:proof Steps 2–7 at `j = 1`):

* `Gh11`: d1_tree node `w/1/Ghat_core/1` (literal, side up); Lean's exact `Ĝ^core_11` with `Ỹ = 87.336484641982` is
  5492.07005002795 (pre-check `D1_L1/tools/pw1_base.py`, room 2.1e-12);
* `gp1_arith`: node `asm/1/gp` in Lean's form, `gp1 ≤ (1/4 − ā − ā/14 − ā/14) − 28⁻⁴ Ĝ11` (Lean's transport loss at
  `j = 1` is `ā/14 + ā/14` = the chain's `(|1−2j|+1)ā/14`);
* `PW1 𝔰` (open here): inflow + `Σ_i ∫ CZ_{1,i}` ≤ `28⁻⁴Ĝ11 E^A_1 − r₁a_c X₁ + 𝔰(τ) + coup₁ + oh₁`, with
  `coup₁ = coupOf SAlit.Gh E 1 = G10·28⁻⁴·E^A_0` (`coup1_eq`);
* `Src1 𝔰`: the Lemma A:lem:int inputs at level 1 (integrable, `≥ 0`, damped `≤ D^src_1`, windows `≤ D^src_1 + D^s_1 T`);
* `src1`: the chain's level-1 ramp source (`assembly_rep.py:133–206` at `j = 1`, trace `D1_L1/out/asm1_trace.json`):

| part | density on `y = e^s ∈ [14, 28]` | chain call | `NumD1` field(s) |
|---|---|---|---|
| inflow | `c̄ ∫ |(S²)′/ln2·ω| z₁²` | `cv(1, infl_tab(1)).sc(c̄)` | `NumRampAux.infl_1_1` |
| ramp_comm `q₀` | `∫ (prof q₁₀ εω + Ĝ^ramp_10 εωS²) z₀²` | `cv(0, q₀)` | `NumRamp1.q_0_0` |
| ramp_comm `q₁` | `∫ (prof q₁₁ εω + Ĝ^ramp_11 εωS² + Y_C εω|ρ_R|/2) z₁²` | `cv(1, q₁)` | `NumRamp1.q_1_1` |
| top (route J) | `∫ prof topJ εω z₂²` | `cv(2, topJ)` | `NumRamp1.topJ_1`, `topJ_2` |
| class (1,2), data | `∫ prof cls12 εω |z₁ z₂|` | `trp(cv(1, ·), cv(2, ·))` | `cls12_data_1_1`, `_2_1`, `_2_2` |
| class (1,3), Young `δ = 0.2054` | `(4 a_min(0.05) δ)⁻¹ ∫ (prof D3 young/(10−15t+6t²))² εω z₁²` | `cv(1, young).sc(1/(4AMIN_R))/δ` | `cls13_young_1` |
| foot (L⁴ identity) | `footw ∫ εω z₂²` | `trq(Jf2, cvd(2, FR)).sc(FOOTW)` | `NumRampAux.frm_1`, `frm_2` |
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.Asm1

open Cut (JetOn XiJ epsF)
open LemmaO (sPoly)
open Asm0 (rampG Finf cbar0 aminR)

/-- d1_tree node `w/1/Ghat_core/1` (literal, `d1_tree_v3.json` `nodes`, side up). -/
def Gh11 : ℝ := 5.4920700500394e3

/-- **Node `asm/1/gp`** in Lean's form: `gp1 ≤ (1/4 − ā − ā/14 − ā/14) − 28⁻⁴ Ĝ11` (room 6.4e-8). -/
theorem gp1_arith : gp1 ≤ ((1 / 4 - abar - abar / 14) - abar / 14) - e28 * Gh11 := by
  unfold gp1 abar e28 Gh11; norm_num

/-- The level-1 coupling is `G10·28⁻⁴·E₀`. -/
theorem coup1_eq (E : Fin 3 → ℝ) : coupOf SAlit.Gh E 1 = G10 * e28 * E 0 := by
  unfold coupOf; simp [Fin.sum_univ_three, SAlit]

/-- **Steps 2–5 at level 1, pointwise** (open here; `D1_L1/LOG.md`). -/
def PW1 (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ) (𝔰 : ℝ → ℝ) : Prop :=
  ∀ τ ∈ Ioo B.τ₁ τ',
    (1 / 4 + abar + abar / 14) * (∫ s in Real.log 14..Real.log 28, Cut.om s * Cut.rem1 s * zJ B τ' τ 1 s ^ 2)
      + ((∫ s in Real.log 14..Real.log 700,
            Div.CZ_1_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s) (fun k => zJ B τ' τ k s))
        + (∫ s in Real.log 14..Real.log 700,
            Div.CZ_1_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s) (fun k => zJ B τ' τ k s))
        + (∫ s in Real.log 14..Real.log 700,
            Div.CZ_1_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s)))
      ≤ e28 * Gh11 * EA B 1 τ - rExp 1 * ac * XA B 1 τ + 𝔰 τ
        + coupOf SAlit.Gh (fun i => EA B i τ) 1 + ohOf SAlit.kap N2 1

/-- **The ramp-source conditions at level 1** (Lemma A:lem:int inputs). -/
def Src1 (B : BSData) (τ' : ℝ) (𝔰 : ℝ → ℝ) : Prop :=
  IntervalIntegrable 𝔰 volume B.τ₁ τ' ∧ (∀ τ ∈ Icc B.τ₁ τ', 0 ≤ 𝔰 τ) ∧
    (∀ τ ∈ Icc B.τ₁ τ', damped (SAlit.gp 1) 𝔰 B.τ₁ τ ≤ SAlit.Dsrc 1) ∧
    (∀ τa T : ℝ, Window B.τ₁ τ' τa T → (∫ τ in τa..τa + T, 𝔰 τ) ≤ SAlit.Dsrc 1 + SAlit.Ds 1 * T)

/-! ### The level-1 ramp weights (functions of `y ∈ [14, 28]`) -/

/-- `q₀` weight at level 1: `prof q₁₀·εω + Ĝ^ramp_10 εω S²` (the literals of `NumRamp1.q_0_0`; `Y_C = 0`). -/
def Fq10 (y : ℝ) : ℝ :=
  NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_q_0_0 (NumD1.tOfR y) * NumD1.epsOmY y
    + (5.9177781334618e-1 * (NumD1.epsOmY y * sPoly (NumD1.tOfR y) ^ 2)
      + 0 * (NumD1.epsOmY y * |NumD1.rhoR (NumD1.tOfR y)| / 2))

/-- `q₁` weight at level 1: `prof q₁₁·εω + Ĝ^ramp_11 εω S² + Y_C εω |ρ_R|/2` (the literals of `NumRamp1.q_1_1`). -/
def Fq11 (y : ℝ) : ℝ :=
  NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_q_1_1 (NumD1.tOfR y) * NumD1.epsOmY y
    + (2.428951457826e3 * (NumD1.epsOmY y * sPoly (NumD1.tOfR y) ^ 2)
      + 8.7336484641982e1 * (NumD1.epsOmY y * |NumD1.rhoR (NumD1.tOfR y)| / 2))

/-- Top-pair weight at level 1 (route J, `z₂²`). -/
def Ftop1 (y : ℝ) : ℝ := NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_topJ_1 (NumD1.tOfR y) * NumD1.epsOmY y

/-- Class (1,2) weight (data, Cauchy–Schwarz). -/
def F12 (y : ℝ) : ℝ := NumD1.prof NumD1.DR NumD1.c_F2_ramp_1_cls12_data_1_1 (NumD1.tOfR y) * NumD1.epsOmY y

/-- Class (1,3) Young weight. -/
def Fy13 (y : ℝ) : ℝ :=
  (NumD1.prof NumD1.D3R NumD1.c_F2_ramp_1_cls13_young_1 (NumD1.tOfR y)
    / (10 - 15 * NumD1.tOfR y + 6 * NumD1.tOfR y ^ 2)) ^ 2 * NumD1.epsOmY y

/-- The cutoff-free foot datum weight `εω`. -/
def Ffrm (y : ℝ) : ℝ := NumD1.epsOmY y

/-- `∫_ramp F(e^s)|z_i z_k| ds`. -/
def rampCS2 (B : BSData) (F : ℝ → ℝ) (i k : ℕ) (τ : ℝ) : ℝ :=
  ∫ s in (Real.log 14)..(Real.log 28), F (Real.exp s) * |sDer i (B.vA τ) s * sDer k (B.vA τ) s|

/-- The Young parameter of class (1,3) (chain `deltas`, `rat_floor(SLACK₁·0.999)`, one user). -/
def delta13 : ℝ := 0.2054
/-- `K_y = (4 a_min(0.05) δ₁₃)⁻¹`. -/
def Ky13 : ℝ := (4 * aminR * delta13)⁻¹
/-- d1_tree node `w/1/footw` (literal, side up; Lean's exact value with `Real.log_two_gt_d9` is below, room 2.0e-13). -/
def footw1 : ℝ := 1.9406565552703

/-- **The level-1 ramp source** `𝔰₁(τ)`. -/
def src1 (B : BSData) (τ : ℝ) : ℝ :=
  cbar0 * rampG B Finf 1 τ + rampG B Fq10 0 τ + rampG B Fq11 1 τ + rampG B Ftop1 2 τ + rampCS2 B F12 1 2 τ
    + Ky13 * rampG B Fy13 1 τ + footw1 * rampG B Ffrm 2 τ

set_option pp.parens true in
#print PW1
set_option pp.parens true in
#print Src1
set_option pp.parens true in
#print src1

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm1.gp1_arith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gp1_arith
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm1.coup1_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms coup1_eq

end CWFlow.Hairclip.Step3.SA.D1.Asm1
