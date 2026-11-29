import CWFlow.Hairclip.SAD1.Asm2Stmt
import CWFlow.Hairclip.SAD1.PW2Q
import CWFlow.Hairclip.SAD1.PW2W
import CWFlow.Hairclip.SAD1.PW1L4Defs

/-!
# WP23b_S: the interface statements of the `PW2` proof (level 2 of (D1)) — fork specs

Records `writeup/lean_wp/WP23b_S/`. New file; nothing existing is edited. Definitions and `Prop`s only: the forks of
DESIGN_L2 §4 prove these statements in their own files, the assembly (unit M, `pw2_of_specs`) consumes them. Constants that
the units derive (region `Y_C`, Young usages, `L⁴`/S33 output densities, foot and outer coefficients) are **parameters**, as in
`PW1Spec.lean`; the class weights (`PW2W.lean`), the quadratic forms (`PW2Q.lean`), the cutoff partition (`PW1L4Defs`) and the
six outer-foot halves on `[250, 350]` (below) are fixed here. **Statements to be reviewed** (`#print`s at the end).

Chain references: `C/` = `writeup/lemmaU/bulk/fix13_v37chain/t2_A/rigor/`, `SA:` = `fix27_texts_v44/lemmaS_A_v44.tex`,
`X2/` = `s1spec/step3nl_v4c_d1export_L2/tools/l2tree.py`.

| spec | fork (DESIGN_L2 §4) | chain |
|---|---|---|
| `SumSpec2` | B | `Σ_i CZ_{2,i} = εΞ baseQ2 + εω cutQ2` (`PW2Q`), `C/weights_t2.py` header |
| `BaseSpec2` | B | `C/weights_t2.py:48–66` (`Reg.level`, `classify_x`), `SA:117–160` |
| `L4Spec2` | C1 | `C/weights_t2.py:90–111` (`alloc`, L4 groups, ramp foot), `:193–196` (O foot), `X2:308–316` (halves) |
| `S33Spec` | C2 | `C/weights_t2.py:112–124, 197–203, 243–245` (S33, foot3/4, O foot, `[50,60]` rise `dW`), `X2:308–316`, `C/assembly_rep.py:207–208` |
| `CutRampSpec2` | D1 | `C/assembly_rep.py:163–205` (`RR['2']`, route IBP, classes, Young δ), `SA:233–250` |
| `PhiSpec` | D2 | `C/assembly_rep.py:154–163` (Lemma Φ, `trc`), `SA:192–197`, `SAProof.phi_le` |
| `CutOutSpec2` | D3 | `C/outer_L2.py:140–215` (T2, T3, T5–T7, (2,3)-chain, reserve), `X2:497–560` |
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW2

open Cut (epsF om rem1 rem2 tin tout XiJ)
open CWFlow.Hairclip.Step3.SA.D1.Div
open PW0 (Th K0 aO)
open LemmaO (sstep)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700
local notation "l28" => Real.log 28
local notation "l350" => Real.log 350

/-! ### Piecewise class weights -/

/-- `L⁴` group `r = 2` weight on `[ln 14, ln 700]`: core box on `s < ln 60` (incl. the ramp, `weights_t2.py` header (a)),
segment box on `[ln 60, ln 350)`, outer box on `[ln 350, ∞)` (as `PW1.W1f`). -/
def W2f (s : ℝ) : ℝ := if s < Real.log 60 then W2C else if s < l350 then W2S else W2O
/-- `L⁴` group `r = 3` weight (same pieces). -/
def W3f (s : ℝ) : ℝ := if s < Real.log 60 then W3C else if s < l350 then W3S else W3O
/-- `t` of the `[50, 60]` S33 weight rise, `t = ln(y/50)/ln(6/5)`. -/
def t5060 (s : ℝ) : ℝ := (s - Real.log 50) / Real.log (6 / 5)
/-- S33 weight: core on `s < ln 50`, the `C¹` rise `WsC + (WsS − WsC) S(t)` on `[ln 50, ln 60)` (`weights_t2.py:243–245`,
`dW`; requires `WsC ≤ WsS`), segment on `[ln 60, ln 350)`, outer on `[ln 350, ∞)`. -/
def Wsf (s : ℝ) : ℝ :=
  if s < Real.log 50 then WsC else if s < Real.log 60 then WsC + (WsS - WsC) * sstep (t5060 s)
  else if s < l350 then WsS else WsO

/-! ### The six outer-foot base halves on side b of `[250, 350]` (DESIGN_L2 §1, `X2:308–316`; hand derivation in LOG.md)

On `[250, 350]` the outer piece `P₂ = [250, 700]` carries `φ₂ = χ₂Θ` (`χ₂ = sin²(π/2·S(t))`, `PW1.chi2`) and side b uses the
SEGMENT data (`W2S`, `W3S`, `sup|z₁| = 61/100`) with the O-reference constants (`μ` fixed at O, Lemma L(iii)), and the continuous
side-b S33 weight `wB` (`WsS` up to `t = 4/5`, linear in `s` to `WsO` at `350`; review `R_L2S` R-2) in the S33 products, (H3), (H4).
`q = |χ₂′|/√χ₂ ≤ 2|θ′| = 2|PW1.thd|`. Units: coefficients of `Θ z_k²` (`k = 2, 3`) and of `Θ z₄²` (usage). -/

/-- `Z₁ = sup|z₁|` on the O box (`1166/1000`). -/
def Z1 : ℝ := 1166 / 1000
/-- `sup|z₁|` on the segment box (`61/100`, the data `M₁` of side b). -/
def M1S : ℝ := 61 / 100
/-- The O-plateau AM-GM points (`d1_export_L2.json` `tree.model.mu_O_plateau`, exact rationals; any value `> 0` is admissible). -/
def muL4_2 : ℝ := 1188373017739213169503538542580764410466399478018345592683103 / 50216813883093446110686315385661331328818843555712276103168
def muL4_3 : ℝ := 291549707094293708499193850399611031018032253612562531259123 / 6427752177035961102167848369364650410088811975131171341205504
def muS33g : ℝ := 682261067039872211454857675695174387327278589295814036551559 / 3213876088517980551083924184682325205044405987565585670602752
def muHs2 : ℝ := 1299810056455438746068329988272923875453254968534697107833069 / 25108406941546723055343157692830665664409421777856138051584
def muHs3 : ℝ := 986543438317792811394739123499818802601169818991717503170413 / 6277101735386680763835789423207666416102355444464034512896
/-- `c₃ = (w_O/6)·3·Z₁`, `c₂ = (w_O/6)·κ·Z₁` (the `h_s` products of the S33 outer foot, `κ = 5`). -/
def cHs3 : ℝ := WsO / 6 * 3 * Z1
def cHs2 : ℝ := WsO / 6 * 5 * Z1
/-- `δ_F = (1/100)·a_O/w_O²` (the S33 outer-foot `z₄` Young parameter, `FOOT_RES`). -/
def dlF : ℝ := 1 / 100 * aO / WsO ^ 2

/-- `q(s) = 2|θ′(s)|` on `[ln 250, ln 350]`. -/
def qB (s : ℝ) : ℝ := 2 * |PW1.thd s|

/-- **Side-b S33 weight** on `[ln 250, ln 350]` (review `R_L2S` F-2/R-2, records `lean_wp/WP23b_R2/`): continuous, piecewise `C¹`,
`w_b = WsS` for `t ≤ 4/5` (`t = PW1.tz s = ln(y/250)/ln(7/5)`), then linear in `s` to `WsO` at `t = 1` (`y = 350`), so no point
term at `350` in the `P₂` identity. Extra split point `t = 4/5` (`y = 250·(7/5)^{4/5}`). -/
def wB (s : ℝ) : ℝ := if PW1.tz s ≤ 4 / 5 then WsS else WsS + (WsO - WsS) * (5 * PW1.tz s - 4)
/-- `w_b′ = dw_b/ds`: `0` for `t ≤ 4/5`, `5(WsO − WsS)/ln(7/5)` on the rise (the right derivative at `t = 4/5`). -/
def wB1 (s : ℝ) : ℝ := if PW1.tz s ≤ 4 / 5 then 0 else 5 * (WsO - WsS) / PW1.l75

/-- **Halves (H1), (H6)**: addition to the `Θz₂²` coefficient on side b:
(H1) `Z₁/2·μ_{L4,2}·χ₂·W2S²` (L⁴ group 2), (H6) `c₂/2·μ_{hs2}·(√χ₂ + q/κ)²·(M₁/Z₁)²` (S33 `h_s`, z₂ part). -/
def halfY2 (s : ℝ) : ℝ :=
  Z1 / 2 * muL4_2 * PW1.chi2 s * W2S ^ 2 + cHs2 / 2 * muHs2 * (√(PW1.chi2 s) + qB s / 5) ^ 2 * (M1S / Z1) ^ 2

/-- **Halves (H2), (H3), (H5)**: addition to the `Θz₃²` coefficient on side b:
(H2) `Z₁/2·μ_{L4,3}·χ₂·W3S²` (L⁴ group 3), (H3) `Z₁/4·μ_g·g²`, `g = (κ√χ₂ + q)·w_b + √χ₂·w_b′` (S33 `g`-product with the
side-b weight `wB`, `wB1`; review `R_L2S` R-2), (H5) `c₃/2·μ_{hs3}·χ₂·(M₁/Z₁)²` (S33 `h_s`, z₃ part). -/
def halfY3 (s : ℝ) : ℝ :=
  Z1 / 2 * muL4_3 * PW1.chi2 s * W3S ^ 2
    + Z1 / 4 * muS33g * ((5 * √(PW1.chi2 s) + qB s) * wB s + √(PW1.chi2 s) * wB1 s) ^ 2
    + cHs3 / 2 * muHs3 * PW1.chi2 s * (M1S / Z1) ^ 2

/-- **Half (H4)**: the `z₄` usage on side b, `δ_F·χ₂·w_b²` (units `Θz₄²`; charged to the zone budget, no O reserve here;
weight `wB`, review `R_L2S` R-2). -/
def halfU (s : ℝ) : ℝ := dlF * PW1.chi2 s * wB s ^ 2

/-! ### The unit specs -/

/-- **Unit B, sum**: the three integrals of `PW2` equal `∫ Qs2`, and `Qs2` is interval integrable on `[lo, hi]`. -/
def SumSpec2 : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHypT S D B τ' N2 → B.τ₁ < τ' →
    ∀ τ ∈ Icc B.τ₁ τ',
      ((∫ s in lo..hi, CZ_2_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s) (fun k => zJ B τ' τ k s))
        + (∫ s in lo..hi, CZ_2_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s) (fun k => zJ B τ' τ k s))
        + (∫ s in lo..hi, CZ_2_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s)))
        = ∫ s in lo..hi, Qs2 B τ' τ s ∧
      IntervalIntegrable (Qs2 B τ' τ) volume lo hi ∧
      ContinuousOn (bQ2 B τ' τ) (Icc lo hi)

/-- **Unit B, base classification** on the region `exp s ∈ [ylo, yhi]` (`weights_t2.py:48–66`, `Reg.level` at `j = 2`): the jet-free and pair
coefficients `YC0..YC3` (`YC_base` + `P` items, `z₄` pairs by Young with usage `U`, absolute, units `Θz₄²`), and the three
nonlinear classes with the box weights `W2, W3, Ws` (`L⁴` groups `[2,2,2]`, `[2,2,3]`, S33 `[2,3,3]`). -/
def BaseSpec2 (ylo yhi YC0 YC1 YC2 YC3 U W2 W3 Ws : ℝ) : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHypT S D B τ' N2 → NumD1.NumD1 →
    NumD1L2.NumD1L2 → B.τ₁ < τ' → ∀ τ ∈ Icc B.τ₁ τ', ∀ s ∈ Ioo lo hi, Real.exp s ∈ Icc ylo yhi →
      bQ2 B τ' τ s ≤ Th s * (YC0 * zJ B τ' τ 0 s ^ 2 + YC1 * zJ B τ' τ 1 s ^ 2 + YC2 * zJ B τ' τ 2 s ^ 2
          + YC3 * zJ B τ' τ 3 s ^ 2 - (2 * aJ B τ 2 0 s - U) * zJ B τ' τ 4 s ^ 2)
        + Th s * (W2 * |zJ B τ' τ 2 s| ^ 3 + W3 * (zJ B τ' τ 2 s ^ 2 * |zJ B τ' τ 3 s|)
          + Ws * (|zJ B τ' τ 2 s| * zJ B τ' τ 3 s ^ 2))

/-- **Unit C1, the localised `L⁴` identities of the two groups `r = 2, 3`** (`SA:` Lemma A:lem:L(iii); pieces
`P₁ = [14, 350]` (core constants), `P₂ = [250, 700]` (O constants), partition `PW1.chi1/chi2` on `[250, 350]`): the classes
`∫ Θ (W2f|z₂|³ + W3f z₂²|z₃|)` are bounded by `Θ`-weighted `z₂², z₃², z₄²` densities (`LY2, LY3, LU`; on `[250, 350]` they
contain the halves (H1), (H2) of side b), the ramp foot datum `fw ∫_ramp εω z₂²` and the outer foot datum `of·N̄₂²`. -/
def L4Spec2 (LY2 LY3 LU : ℝ → ℝ) (fw of : ℝ) : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHypT S D B τ' N2 → NumD1.NumD1 →
    NumD1L2.NumD1L2 → B.τ₁ < τ' → ∀ τ ∈ Icc B.τ₁ τ',
      (∫ s in lo..hi, Th s * (W2f s * |zJ B τ' τ 2 s| ^ 3 + W3f s * (zJ B τ' τ 2 s ^ 2 * |zJ B τ' τ 3 s|)))
        ≤ (∫ s in lo..hi, Th s * (LY2 s * zJ B τ' τ 2 s ^ 2 + LY3 s * zJ B τ' τ 3 s ^ 2 + LU s * zJ B τ' τ 4 s ^ 2))
          + fw * (∫ s in lo..l28, NumD1.epsOmY (Real.exp s) * zJ B τ' τ 2 s ^ 2) + of * N2 2

/-- **Unit C2, the localised S33 identity** (`weights_t2.py` (c): `∫Θχw|z₂|z₃² ≤ ½X_χ(‖(κ√χ+q)wz₃‖ + ‖√χ wz₄‖)`, pieces as
`L4Spec2`, weight `Wsf` with its `[50, 60]` rise, ramp foot `foot3`/`foot4`, outer foot incl. the halves (H3)–(H6) of side b): the
class `∫Θ Wsf |z₂|z₃²` is bounded by `Θ`-weighted densities `LS2, LS3, LSU`, the ramp cubic term `W33·C_η/3·∫_ramp εω|z₂|³`
(chain `S33d`, `assembly_rep.py:207–208`), the ramp foot datum `fw ∫_ramp εω z₂²` and the outer foot datum `of·N̄₂²`.
On `[250, 350]` the proof uses the majorant `χ₁·WsS + χ₂·wB ≥ WsS = Wsf` (review `R_L2S` §2; statement unchanged). -/
def S33Spec (LS2 LS3 LSU : ℝ → ℝ) (fw of : ℝ) : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHypT S D B τ' N2 → NumD1.NumD1 →
    NumD1L2.NumD1L2 → B.τ₁ < τ' → ∀ τ ∈ Icc B.τ₁ τ',
      (∫ s in lo..hi, Th s * (Wsf s * (|zJ B τ' τ 2 s| * zJ B τ' τ 3 s ^ 2)))
        ≤ (∫ s in lo..hi, Th s * (LS2 s * zJ B τ' τ 2 s ^ 2 + LS3 s * zJ B τ' τ 3 s ^ 2 + LSU s * zJ B τ' τ 4 s ^ 2))
          + Asm2.W33 * 1.5835312516429e1 / 3 * (∫ s in lo..l28, NumD1.epsOmY (Real.exp s) * |zJ B τ' τ 2 s| ^ 3)
          + fw * (∫ s in lo..l28, NumD1.epsOmY (Real.exp s) * zJ B τ' τ 2 s ^ 2) + of * N2 2

/-- The class part of `Asm2.Kphi` (all but the S33 ramp term): `sup_w(2,2,2)` pairs + top, `sup_dw(2,2,3)/3` ×4. -/
def Kcls : ℝ :=
  2.4399891990225e2 + 1.5166793824103e2
    + (1.6761677059161e1 + 5.0285031177416e1 + 3.3523354118321e1 + 1.8856886691531e1) / 3

/-- **Unit D1, ramp cutoff terms at level 2** (`SA:233–250`, Step 3 at `j = 2`, `assembly_rep.py:163–205`): the jet-free pairs into
`q₀, q₁, q₂` (IBP of the cross pairs, `m ≤ 3`), the top pair `∫c z₃²` by route IBP (`SA:241`: `= −∫c z₂z₄ + ½∫c″_reg z₂² +`
point term; the point term combines with that of the `m = 3` monomial of (2,3) into `−g_c z₂(28)² ≤ 0` by Lemma P(i) and is
dropped; `|c z₂z₄|` by Young with `δ_top a_min(0.05)`, `c″` jet-free part to `top2`, jet parts to (2,2,2), (2,2,3)), the data
classes (2,2), (2,3), the class (2,4) by Young with `δ₂₄ a_min(0.05)`, and the jet classes (2,2,2) (`sup_w`) and (2,2,3) (one IBP,
`sup_dw/3`) into the cubic density `εω|z₂|³` (coefficient `Kcls`). -/
def CutRampSpec2 : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHypT S D B τ' N2 → NumD1.NumD1 →
    NumD1L2.NumD1L2 → B.τ₁ < τ' → ∀ τ ∈ Icc B.τ₁ τ',
      (∫ s in lo..l28, cQ2 B τ' τ s)
        ≤ (∫ s in lo..l28, K0 s * NumD1.prof NumD1L2.BR NumD1L2.c_F2_ramp_2_q_0_0 (tin s) * zJ B τ' τ 0 s ^ 2)
          + (∫ s in lo..l28, K0 s * NumD1.prof NumD1L2.BR NumD1L2.c_F2_ramp_2_q_1_1 (tin s) * zJ B τ' τ 1 s ^ 2)
          + (∫ s in lo..l28, K0 s * NumD1.prof NumD1L2.BR NumD1L2.c_F2_ramp_2_q_2_1 (tin s) * zJ B τ' τ 2 s ^ 2)
          + Asm2.Ktop * (∫ s in lo..l28, Asm2.FtopY (Real.exp s) * zJ B τ' τ 2 s ^ 2)
          + (∫ s in lo..l28, Asm2.Ftop2 (Real.exp s) * zJ B τ' τ 2 s ^ 2)
          + (∫ s in lo..l28, Asm2.F22 (Real.exp s) * zJ B τ' τ 2 s ^ 2)
          + (∫ s in lo..l28, Asm2.F23 (Real.exp s) * |zJ B τ' τ 2 s * zJ B τ' τ 3 s|)
          + Asm2.Ky24 * (∫ s in lo..l28, Asm2.Fy24 (Real.exp s) * zJ B τ' τ 2 s ^ 2)
          + Kcls * (∫ s in lo..l28, NumD1.epsOmY (Real.exp s) * |zJ B τ' τ 2 s| ^ 3)
          + (Asm2.deltaTop + Asm2.delta24) * Asm0.aminR * (∫ s in lo..l28, Th s * zJ B τ' τ 4 s ^ 2)

/-- **Unit D2, Lemma Φ for the cubic ramp density** (`SA:192–197`, `SAProof.phi_le`, chain `Phi = trc(Φ_w, sup_ramp[2]·cvd(2, FR))`
in the true reading: `J_F, J_G` with `Z_w = (1+β₂₂)D²w′`, `F_max` from `lam_peak`, the d-part via `DProfFactsC`, conversions by
`conv_true` at `k = 2, 3`): the Lemma A:lem:int inputs for `τ ↦ ∫_ramp εω|z₂|³` with the triple `(PhiD, PhiC, PhiS)` (damped,
window constant, window slope; chain `Phi.d = 3.3259e-5`, `d1_tree_L2_v4.json` `parts.Phi`). -/
def PhiSpec (PhiD PhiC PhiS : ℝ) : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHypT S D B τ' N2 → NumD1.NumD1 →
    NumD1L2.NumD1L2 → B.τ₁ < τ' →
      IntervalIntegrable (Asm2.rampC3 B NumD1.epsOmY) volume B.τ₁ τ' ∧
      (∀ τ ∈ Icc B.τ₁ τ', damped (SAlit.gp 2) (Asm2.rampC3 B NumD1.epsOmY) B.τ₁ τ ≤ PhiD) ∧
      (∀ τa T : ℝ, Window B.τ₁ τ' τa T → (∫ τ in τa..τa + T, Asm2.rampC3 B NumD1.epsOmY τ) ≤ PhiC + PhiS * T)

/-- **Unit D3, outer cutoff terms at level 2** (`SA:` Step 5 at `j = 2`, `outer_L2.py` `res.2`): the classes (0,2), (1,2), (2,2)
by T2, (2,4) by T3 against the reserve, (2,2,2) by T6 (`θ = Ke`), (2,2,3) by T7 (`|κ′| ≤ K′e`) → (2,2,2), (2,3) by the envelope +
AM-GM → T5 (`θ_*`) + T2 with the `(2,3)`-chain; output: diagonal data `k_i ∫_O z_i²` (the `N̄₂²` norms of `SAHypT.outer`) and the
reserve `δ a_O ∫_O Θ z₄²` (chain: used `0.24956 ≤ 1/4` incl. the S33 foot reserve `1/100`). The Lemma P(i) point term at `ln 350`
of the top pair and (2,3) integrations by parts (`|co| ≤ 5.763e-9` per `z₂(350)²`, D1EXPORT_L2_REPORT §4.2) is dropped by its sign,
as in the chain; the proof must show the sign (DESIGN_L2 risk 3). -/
def CutOutSpec2 (k0 k1 k2 dl : ℝ) : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHypT S D B τ' N2 → NumD1.NumD1 →
    NumD1L2.NumD1L2 → B.τ₁ < τ' → ∀ τ ∈ Icc B.τ₁ τ',
      (∫ s in l350..hi, cQ2 B τ' τ s)
        ≤ k0 * (∫ s in l350..hi, zJ B τ' τ 0 s ^ 2) + k1 * (∫ s in l350..hi, zJ B τ' τ 1 s ^ 2)
          + k2 * (∫ s in l350..hi, zJ B τ' τ 2 s ^ 2) + dl * aO * (∫ s in l350..hi, Th s * zJ B τ' τ 4 s ^ 2)

set_option pp.parens true in
#print SumSpec2
set_option pp.parens true in
#print BaseSpec2
set_option pp.parens true in
#print L4Spec2
set_option pp.parens true in
#print S33Spec
set_option pp.parens true in
#print CutRampSpec2
set_option pp.parens true in
#print PhiSpec
set_option pp.parens true in
#print CutOutSpec2
set_option pp.parens true in
#print Wsf
set_option pp.parens true in
#print wB
set_option pp.parens true in
#print wB1
set_option pp.parens true in
#print halfY2
set_option pp.parens true in
#print halfY3
set_option pp.parens true in
#print halfU

end CWFlow.Hairclip.Step3.SA.D1.PW2
