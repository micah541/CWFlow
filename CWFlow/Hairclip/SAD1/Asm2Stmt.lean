import CWFlow.Hairclip.SAD1.Asm1Stmt
import CWFlow.Hairclip.SAD1.NumD1L2
import CWFlow.Hairclip.SAD1.DivAlg2

/-!
# WP23b_S, level 2: the statements `PW2`, `Src2`, the level-2 ramp source `src2`, and the two `A`-side specs

Records `writeup/lean_wp/WP23b_S/`. New file; nothing existing is edited. **Statements to be reviewed** (`#print`s at the end,
recorded in `WP23b_S/logs/`). Level-2 analogue of `Asm1Stmt.lean` (`SA:` §A:sec:proof Steps 2–7 at `j = 2`; design
`lean_wp/WP23b_DESIGN/DESIGN_L2.md` §4 unit S).

* `Gh22`: node `w/2/Ghat_core/2` of `d1_tree_L2_v4.json` (literal, side up).
* `gp2_arith`: node `asm/2/gp` in Lean's form, `gp2 ≤ (1/4 − ā − ā/14) − 3ā/14 − ā/14 − 28⁻⁴Ĝ22` (chain
  `assembly_rep.py:141`: `γ′_j = c_min − (|1−2j|+1) b̄/14 − ε(28) Ĝ_jj`; Lean's transport loss at `j = 2` is `|1 − 2j| ā/14 = 3ā/14`,
  the remaining `ā/14` is handed to `PW2` for the `c_ss` cross term, `SA:206`).
* `xterm2`: the `c_ss` cross term of the level-2 energy identity, `SA:206` (`−2∫ωη_A² c_ss z₁z₂`, `c_ss = −b cθ e^{−s}`), bounded
  by its absolute value with `|b| ≤ ā`, `|cθ| ≤ 1`: `2ā∫Ξ e^{−s}|z₁z₂|`.
* `PW2 𝔰` (open here): inflow + `Σ_i ∫ CZ_{2,i}` + `xterm2` ≤ `28⁻⁴Ĝ22 E^A_2 + (ā/14) E^A_2 − r₂a_c X₂ + 𝔰(τ) + coup₂ + oh₂`,
  `coup₂ = G20·28⁻⁴·E^A_0 + G21·28⁻⁴·E^A_1` (`coup2_eq`).
* `Src2 𝔰`: the Lemma A:lem:int inputs at level 2.
* `src2`: the chain's level-2 ramp source (`assembly_rep.py:133–206` at `j = 2`, Lean-shaped tree `d1_tree_L2_v4.json` `parts`):

| part | density on `y = e^s ∈ [14, 28]` | chain | Num field(s) |
|---|---|---|---|
| inflow | `c̄ |(S²)′/ln2·ω| z₂²` | `cv(2, infl_tab(2)).sc(c̄)` | `NumRampAux2.infl_tab_2_1, _2_2` |
| ramp_comm `q₀` | `(prof q₀₀ εω + Ĝ^ramp_20 εωS²) z₀²` | `cv(0, q₀)` | `NumRamp2.q_0_0` |
| ramp_comm `q₁` | `(prof q₁₁ εω + Ĝ^ramp_21 εωS²) z₁²` | `cv(1, q₁)` | `NumRamp2.q_1_1` |
| ramp_comm `q₂` | `(prof q₂ εω + Ĝ^ramp_22 εωS² + Y_c εω|ρ_R|/2) z₂²` | `cv(2, q₂)` | `NumRamp2.q_2_1, q_2_2` |
| top, route IBP, Young `δ = 0.3236` | `(4a_min δ)⁻¹ (prof BR3 topY/(10−15t+6t²))² εω z₂²` | `cv(2, topY).sc(1/(4AMIN_R))/δ` | `topY_1, topY_2` |
| top, `½c″` jet-free | `prof top2 εω z₂²` | `cv(2, top2)` | `top2_1, top2_2` |
| class (2,2), data | `prof cls22 εω z₂²` | `cv(2, data)` | `cls22_data_2_1, _2_2` |
| class (2,3), data | `prof cls23 εω |z₂z₃|` | `trp(cv(2, ·), cv(3, ·))` | `cls23_data_2_*, _3_*` |
| class (2,4), Young `δ = 0.0019` | `(4a_min δ)⁻¹ (prof BR3 young/(10−15t+6t²))² εω z₂²` | `cv(2, young).sc(1/(4AMIN_R))/δ` | `cls24_young_1, _2` |
| cubic (Φ): classes (2,2,2) pairs+top, (2,2,3) ×4 by IBP, S33 ramp | `K_Φ εω |z₂|³` | `Phi.sc(·)` | `cls222/top222 sup_w`, `cls223*/top223* sup_dw`, `C_eta` |
| foot (L⁴, S33 identities) | `footw₂ εω z₂²` | `trq(Jf2, cvd(2, FR)).sc(FOOTW)` | `NumRampAux.frm_1, frm_2` |

`K_Φ = sup_w(2,2,2) + sup_w^top(2,2,2) + (Σ_4 sup_dw(2,2,3))/3 + W33·C_η/3` (chain: `Phi.sc(sup_w)`, `Phi.sc(sup_dw/3)`,
`S33d = Phi.sc(W33·CE/3)`, `assembly_rep.py:155–208`).

The two specs `LevelBound2Spec` (energy identity + transport + forcing pairing at `j = 2`) and `Forcing2Spec` (node `forc/2/F2`)
are the level-2 analogues of `level_bound_1T` and `Asm1.forcing1_le` (unit A of DESIGN_L2 §4).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.Asm2

open Cut (JetOn XiJ epsF)
open LemmaO (sPoly)
open Asm0 (rampG Finf cbar0 aminR)
open Asm1 (rampCS2 Ffrm)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700
local notation "l28" => Real.log 28

/-- d1_tree_L2 node `w/2/Ghat_core/2` (literal, `d1_tree_L2_v4.json` `nodes`, side up). -/
def Gh22 : ℝ := 8.0183760873046e4

/-- **Node `asm/2/gp`** in Lean's form: `gp2 ≤ (1/4 − ā − ā/14) − 3ā/14 − ā/14 − 28⁻⁴ Ĝ22` (room 1.18e-10 = 0.99 pad). -/
theorem gp2_arith : gp2 ≤ (((1 / 4 - abar - abar / 14) - 3 * (abar / 14)) - abar / 14) - e28 * Gh22 := by
  unfold gp2 abar e28 Gh22; norm_num

/-- The level-2 coupling is `G20·28⁻⁴·E₀ + G21·28⁻⁴·E₁`. -/
theorem coup2_eq (E : Fin 3 → ℝ) : coupOf SAlit.Gh E 2 = G20 * e28 * E 0 + G21 * e28 * E 1 := by
  unfold coupOf; simp [Fin.sum_univ_three, SAlit]

/-- The `c_ss` cross term of the level-2 energy identity, majorised (`SA:206`): `2ā ∫_{ln 14}^{ln 700} Ξ e^{−s} |z₁ z₂|`. -/
def xterm2 (B : BSData) (τ' τ : ℝ) : ℝ :=
  2 * abar * ∫ s in lo..hi, wA s * Real.exp (-s) * |zJ B τ' τ 1 s * zJ B τ' τ 2 s|

/-- **Steps 2–5 at level 2, pointwise** (open here). -/
def PW2 (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ) (𝔰 : ℝ → ℝ) : Prop :=
  ∀ τ ∈ Ioo B.τ₁ τ',
    (1 / 4 + abar + abar / 14) * (∫ s in lo..l28, Cut.om s * Cut.rem1 s * zJ B τ' τ 2 s ^ 2)
      + ((∫ s in lo..hi,
            Div.CZ_2_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s) (fun k => zJ B τ' τ k s))
        + (∫ s in lo..hi,
            Div.CZ_2_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s) (fun k => zJ B τ' τ k s))
        + (∫ s in lo..hi,
            Div.CZ_2_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s)))
      + xterm2 B τ' τ
      ≤ e28 * Gh22 * EA B 2 τ + abar / 14 * EA B 2 τ - rExp 2 * ac * XA B 2 τ + 𝔰 τ
        + coupOf SAlit.Gh (fun i => EA B i τ) 2 + ohOf SAlit.kap N2 2

/-- **The ramp-source conditions at level 2** (Lemma A:lem:int inputs). -/
def Src2 (B : BSData) (τ' : ℝ) (𝔰 : ℝ → ℝ) : Prop :=
  IntervalIntegrable 𝔰 volume B.τ₁ τ' ∧ (∀ τ ∈ Icc B.τ₁ τ', 0 ≤ 𝔰 τ) ∧
    (∀ τ ∈ Icc B.τ₁ τ', damped (SAlit.gp 2) 𝔰 B.τ₁ τ ≤ SAlit.Dsrc 2) ∧
    (∀ τa T : ℝ, Window B.τ₁ τ' τa T → (∫ τ in τa..τa + T, 𝔰 τ) ≤ SAlit.Dsrc 2 + SAlit.Ds 2 * T)

/-! ### The level-2 ramp weights (functions of `y ∈ [14, 28]`) -/

/-- `q₀` weight at level 2: `prof q₀₀·εω + Ĝ^ramp_20 εωS²` (the literals of `NumRamp2.q_0_0`; `Y_C = 0`). -/
def Fq20 (y : ℝ) : ℝ :=
  NumD1.prof NumD1L2.BR NumD1L2.c_F2_ramp_2_q_0_0 (NumD1.tOfR y) * NumD1.epsOmY y
    + (3.0154376213665e0 * (NumD1.epsOmY y * sPoly (NumD1.tOfR y) ^ 2)
      + 0 * (NumD1.epsOmY y * |NumD1.rhoR (NumD1.tOfR y)| / 2))

/-- `q₁` weight at level 2 (the literals of `NumRamp2.q_1_1`; `Y_C = 0`). -/
def Fq21 (y : ℝ) : ℝ :=
  NumD1.prof NumD1L2.BR NumD1L2.c_F2_ramp_2_q_1_1 (NumD1.tOfR y) * NumD1.epsOmY y
    + (1.1855212858759e2 * (NumD1.epsOmY y * sPoly (NumD1.tOfR y) ^ 2)
      + 0 * (NumD1.epsOmY y * |NumD1.rhoR (NumD1.tOfR y)| / 2))

/-- `q₂` weight at level 2: `prof q₂·εω + Ĝ^ramp_22 εωS² + Y_c εω|ρ_R|/2` (the literals of `NumRamp2.q_2_1`, `q_2_2`). -/
def Fq22 (y : ℝ) : ℝ :=
  NumD1.prof NumD1L2.BR NumD1L2.c_F2_ramp_2_q_2_1 (NumD1.tOfR y) * NumD1.epsOmY y
    + (9.5088494864409e4 * (NumD1.epsOmY y * sPoly (NumD1.tOfR y) ^ 2)
      + 6.8488806856386e2 * (NumD1.epsOmY y * |NumD1.rhoR (NumD1.tOfR y)| / 2))

/-- Top pair, route IBP, Young part (`c₀`, cutoff coefficient of `z₂z₄`; tables `topY`). -/
def FtopY (y : ℝ) : ℝ :=
  (NumD1.prof NumD1L2.BR3 NumD1L2.c_F2_ramp_2_topY_1 (NumD1.tOfR y)
    / (10 - 15 * NumD1.tOfR y + 6 * NumD1.tOfR y ^ 2)) ^ 2 * NumD1.epsOmY y

/-- Top pair, route IBP, the jet-free `½c″` part (tables `top2`). -/
def Ftop2 (y : ℝ) : ℝ := NumD1.prof NumD1L2.BR NumD1L2.c_F2_ramp_2_top2_1 (NumD1.tOfR y) * NumD1.epsOmY y

/-- Class (2,2) weight (data). -/
def F22 (y : ℝ) : ℝ := NumD1.prof NumD1L2.BR NumD1L2.c_F2_ramp_2_cls22_data_2_1 (NumD1.tOfR y) * NumD1.epsOmY y

/-- Class (2,3) weight (data, Cauchy–Schwarz). -/
def F23 (y : ℝ) : ℝ := NumD1.prof NumD1L2.BR NumD1L2.c_F2_ramp_2_cls23_data_2_1 (NumD1.tOfR y) * NumD1.epsOmY y

/-- Class (2,4) Young weight. -/
def Fy24 (y : ℝ) : ℝ :=
  (NumD1.prof NumD1L2.BR3 NumD1L2.c_F2_ramp_2_cls24_young_1 (NumD1.tOfR y)
    / (10 - 15 * NumD1.tOfR y + 6 * NumD1.tOfR y ^ 2)) ^ 2 * NumD1.epsOmY y

/-- The Young parameter of the top pair (chain `deltas['top']`, `rat_floor(SLACK₂·0.999·√A_i/Σ√A)`). -/
def deltaTop : ℝ := 0.3236
/-- The Young parameter of class (2,4) (chain `deltas['5']`). -/
def delta24 : ℝ := 0.0019
/-- `K_top = (4 a_min(0.05) δ_top)⁻¹`. -/
def Ktop : ℝ := (4 * aminR * deltaTop)⁻¹
/-- `K_y = (4 a_min(0.05) δ₂₄)⁻¹`. -/
def Ky24 : ℝ := (4 * aminR * delta24)⁻¹
/-- d1_tree_L2 node `w/2/W33` (core S33 weight, literal, side up; Lean's `PW2.WsC` is below). -/
def W33 : ℝ := 6.0492430208256e0
/-- d1_tree_L2 node `w/2/footw` (literal, side up). -/
def footw2 : ℝ := 3.1194216376337e3

/-- The coefficient of the cubic ramp density `εω|z₂|³` in `src2`: the classes (2,2,2) (pairs, top) by their `sup_w`, the
four (2,2,3) classes by `sup_dw/3` (one integration by parts, `z₂²z₃ = (z₂³)′/3`), and the S33 ramp term `W33·C_η/3`
(the `NumRamp2`/`NumRampAux2` literals). -/
def Kphi : ℝ :=
  2.4399891990225e2 + 1.5166793824103e2
    + (1.6761677059161e1 + 5.0285031177416e1 + 3.3523354118321e1 + 1.8856886691531e1) / 3
    + W33 * 1.5835312516429e1 / 3

/-- `∫_ramp F(e^s)|z₂|³` (the Lemma Φ density, `SA:189–197`). -/
def rampC3 (B : BSData) (F : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ s in lo..l28, F (Real.exp s) * |sDer 2 (B.vA τ) s| ^ 3

/-- **The level-2 ramp source** `𝔰₂(τ)`. -/
def src2 (B : BSData) (τ : ℝ) : ℝ :=
  cbar0 * rampG B Finf 2 τ + rampG B Fq20 0 τ + rampG B Fq21 1 τ + rampG B Fq22 2 τ
    + Ktop * rampG B FtopY 2 τ + rampG B Ftop2 2 τ + rampG B F22 2 τ + rampCS2 B F23 2 3 τ
    + Ky24 * rampG B Fy24 2 τ + Kphi * rampC3 B NumD1.epsOmY τ + footw2 * rampG B Ffrm 2 τ

/-! ### The two `A`-side specs (unit A of DESIGN_L2 §4) -/

/-- **(D1) skeleton at level 2** (level-2 analogue of `level_bound_1T`): Step 1 (energy identity, `SA:117, 205–206`) and
Step 6 (transport with `k = 1 − 2j = −3`, forcing pairing `2∫Ξz₂∂²_sR ≤ 2√E^A_2 √F₂`), with the `c_ss` cross term kept as
`xterm2`. The level-2 energy identity is `d/dτE^A_2 = ∫(−cΞ + cω rem₁ − 3Ξc_s)z₂² + Σ_i∫CZ_{2,i} − 2∫Ξc_ss z₁z₂ + ∫Ξ·2z₂∂²_sR`
(`c = cOf`, `c_s = c1Of`, `c_ss = −c1Of`); transport as `Cut.transport_le` with `|k| = 3` (its `|k| ≤ 1` hypothesis is not
needed for the bound, only `ā + 4ā/14 ≤ 1/4`). -/
def LevelBound2Spec : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHypT S D B τ' N2 →
    ∀ cθ : ℝ, |cθ| ≤ 1 →
    (∀ τ ∈ Ioo B.τ₁ τ', ∀ s ∈ Ioo lo hi,
      SlopeEqAt (B.a τ) (B.b τ) cθ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2)) τ s) →
    ∀ τ ∈ Ioo B.τ₁ τ', ∀ F2 : ℝ, (∫ s in lo..hi, Cut.om s * iteratedDeriv 2 (Rforc B cθ τ) s ^ 2) ≤ F2 →
      EAd B τ' 2 τ ≤
        -((1 / 4 - abar - abar / 14) - 3 * (abar / 14)) * EA B 2 τ
        + (1 / 4 + abar + abar / 14) * (∫ s in lo..l28, Cut.om s * Cut.rem1 s * zJ B τ' τ 2 s ^ 2)
        + ((∫ s in lo..hi, Div.CZ_2_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s) (fun k => zJ B τ' τ k s))
          + (∫ s in lo..hi, Div.CZ_2_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s) (fun k => zJ B τ' τ k s))
          + (∫ s in lo..hi, Div.CZ_2_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s)))
        + xterm2 B τ' τ
        + 2 * √(EA B 2 τ) * √F2

/-- **Node `forc/2/F2`** (level-2 analogue of `Asm1.forcing1_le`): `∫ω(∂²_sR)² ≤ F2_2` from `NumForc` (`I_int`) and
`NumForc2` (`Feps2_2`) via `F₂ ≤ (r₀′p²√I_int + √Feps2_2)²` (Minkowski, `assembly_rep.py` `R3.F_honest`; U0 room 1.0013 pad). -/
def Forcing2Spec : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHypT S D B τ' N2 →
    NumD1.NumForc → NumD1L2.NumForc2 → ∀ cθ : ℝ, |cθ| ≤ 1 → ∀ τ ∈ Ioo B.τ₁ τ',
      (∫ s in lo..hi, Cut.om s * iteratedDeriv 2 (Rforc B cθ τ) s ^ 2) ≤ SAlit.F2 2

set_option pp.parens true in
#print PW2
set_option pp.parens true in
#print Src2
set_option pp.parens true in
#print src2
set_option pp.parens true in
#print xterm2
set_option pp.parens true in
#print Kphi
set_option pp.parens true in
#print LevelBound2Spec
set_option pp.parens true in
#print Forcing2Spec

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm2.gp2_arith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gp2_arith
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm2.coup2_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms coup2_eq

end CWFlow.Hairclip.Step3.SA.D1.Asm2
