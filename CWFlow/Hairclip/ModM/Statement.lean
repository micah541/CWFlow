import CWFlow.Hairclip.ModM.Final
import CWFlow.Hairclip.E02S.Statement
import CWFlow.Hairclip.E02S.Split
import CWFlow.Hairclip.EIS.NumT

/-!
# Unit M stage 1: the state-level objects, `Num.Mod`, the stage-2 interface `NlPair`, the export statements

At one time, for the state `(α, a, b, β, w)` (as `E02S`): `⟨·,·⟩ = ipRho S`, `w̃ = χw`, `f₁ = χp`, `f₂ = χψ₂`,
`f₃ = D.f3`, `g₀ = χψ̂₃`, `u = u₀ + w`.

* `gvOf`: the Gram data `GV` of the true functions (the G-b witness `G′` as an argument);
* `msOf`: the record `MS` of the true pieces of the modulation system (`R^lin_j = ⟨Lw̃, f_j⟩`,
  `R^S_j = −⟨[L,χ]w, f_j⟩`, `R^F_j = ⟨χΦ_F, f_j⟩`, `R^N_j = ⟨χN(w), f_j⟩`,
  `E_aj = −⟨χA₁(u), f_j⟩`, `E_bj = −⟨χB₁(u), f_j⟩`, `E_βj = 2α⟨χĥ₂, f_j⟩`), `A, W₁, B` the true norms, `F_n = ‖χΦ_F‖_ρ`,
  and the strip bounds `S₀ … S₃` as arguments;
* `NumMod`: the numeric hypotheses (`Num.Mod` groups G-a, G-b, G-c, G-e, G-f; DESIGN in `UNITM_S1_REPORT.md`);
* `NlPair`: **the stage-2 interface** (the integrated-by-parts non-linear pairing, `MOD_IBP`), state form of
  `Core.NlPairV`;
* the export statements: `modBounds_statement` (EIS form), `modBoundsR2_statement` (closure form),
  `modFine_statement` (all three proved in `FromHyp.lean`); the hair-form E0/E2 targets are in `E02Hair.lean`
  (review M-5: `E02S.E0_mod_statement`, `E2_mod_statement` are generic and not provable by unit M as stated).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

variable (S : Shrinker) (D : SlowData)

/-! ### The true objects -/

/-- The Gram data of the true functions; `G′` is the G-b witness (`NumMod.gb`). -/
def gvOf (G' : ℝ × ℝ × ℝ) : GV where
  m00 := ipRho S (f1 S) (f1 S)
  m01 := ipRho S (f1 S) (f2 S)
  m11 := ipRho S (f2 S) (f2 S)
  c0 := ipRho S (f1 S) D.f3
  c1 := ipRho S (f2 S) D.f3
  r0 := ipRho S (g0 S D) (f1 S)
  r1 := ipRho S (g0 S D) (f2 S)
  g33 := ipRho S (g0 S D) D.f3
  gp00 := G'.1
  gp01 := G'.2.1
  gp11 := G'.2.2
  f33 := ipRho S D.f3 D.f3
  gA := ipRho S (gA S D) D.f3
  gB := ipRho S (gB S D) D.f3

/-- `χA₁(u)`, `u = u₀ + w`. -/
def chiA1 (α : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  S.chi x * A1 (S.k x) (S.q x) (uOf D α w x) (deriv (uOf D α w) x)
/-- `χB₁(u)`. -/
def chiB1 (α : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  S.chi x * B1 (S.k x) (cosTh S x) (uOf D α w x) (deriv (uOf D α w) x)
/-- `χĥ₂`. -/
def chiH2 (x : ℝ) : ℝ := S.chi x * D.h2 x

/-- The record of the true pieces at one time (`S0 … S3`: bounds of `sup_strip |w^{(r)}|`). -/
def msOf (α a b β : ℝ) (w : ℝ → ℝ) (S0 S1 S2 S3 : ℝ) : MS where
  a := a
  b := b
  β := β
  l0 := ipRho S (pLin S w) (f1 S)
  l1 := ipRho S (pLin S w) (f2 S)
  l2 := ipRho S (pLin S w) D.f3
  s0 := -ipRho S (pComm S w) (f1 S)
  s1 := -ipRho S (pComm S w) (f2 S)
  s2 := -ipRho S (pComm S w) D.f3
  f0 := ipRho S (pForc S D α) (f1 S)
  f1 := ipRho S (pForc S D α) (f2 S)
  f2 := ipRho S (pForc S D α) D.f3
  n0 := ipRho S (pNl S D α w) (f1 S)
  n1 := ipRho S (pNl S D α w) (f2 S)
  n2 := ipRho S (pNl S D α w) D.f3
  e00 := -ipRho S (chiA1 S D α w) (f1 S)
  e01 := -ipRho S (chiA1 S D α w) (f2 S)
  e02 := -ipRho S (chiA1 S D α w) D.f3
  e10 := -ipRho S (chiB1 S D α w) (f1 S)
  e11 := -ipRho S (chiB1 S D α w) (f2 S)
  e12 := -ipRho S (chiB1 S D α w) D.f3
  e20 := 2 * α * ipRho S (chiH2 S D) (f1 S)
  e21 := 2 * α * ipRho S (chiH2 S D) (f2 S)
  e22 := 2 * α * ipRho S (chiH2 S D) D.f3
  al := |α|
  A := (normsOf S w).A
  W1 := (normsOf S w).W1
  B := (normsOf S w).B
  Fn := nrm S (pForc S D α)
  S0 := S0
  S1 := S1
  S2 := S2
  S3 := S3

/-- The strip sups are bounded by `S0 … S3` (`σ ∈ [29, 32]`, i.e. `x ∈ [x_χ₀, x_χ₁]`). -/
def StripSup (w : ℝ → ℝ) (S0 S1 S2 S3 : ℝ) : Prop :=
  ∀ x ∈ Icc S.xChi0 S.xChi1, |w x| ≤ S0 ∧ |deriv w x| ≤ S1 ∧ |iteratedDeriv 2 w x| ≤ S2 ∧
    |iteratedDeriv 3 w x| ≤ S3

/-- `e α + P_w W₁ + P_v|α|A + I_s S₁ + I_k|α|S₀` (the `E`-row form). -/
def eRow (e Pw Pv Is Ik al W1 A S1 S0 : ℝ) : ℝ := e * al + Pw * W1 + Pv * (al * A) + Is * S1 + Ik * (al * S0)

/-- The box of the `E`-matrix integrals, **two zones** (review REVIEW_UNITM_S1 M-3, finding F-E): `|α| ≤ 10⁻³`,
`|w| ≤ 0.01` on the core `[0, x_χ₀]` and `|w| ≤ 0.02` on the strip `[x_χ₀, x_χ₁]`. `lem_integrals.py` uses one global
`α_g ≥ ag_min = 1 − kpsi − kmax·0.01`; on its 300 strip boxes `sup|k| ≤ 1.09·10⁻¹⁹`, so
`|k|(|u₀| + 0.02) ≤ 7.2·10⁻²⁰ ≪ 1 − ag_min` there and every integrand bound of the script holds in this box
(`R_UNITM_S1/tools/fe_strip_k.py`, `out/fe_strip_k.json`; **owed**: that check as a recorded certified addendum or in
the pin stage R-7, Micah's OK). Consumers: `JetBox16`, `B1cBox.d2a` (`[16.25, 31.25] ⊇ [16.25, x_χ₀]`),
`ValidityBox.strip`. -/
def EBox (α : ℝ) (w : ℝ → ℝ) : Prop :=
  |α| ≤ 1e-3 ∧ (∀ x ∈ Icc (0 : ℝ) S.xChi0, |w x| ≤ 0.01) ∧ ∀ x ∈ Icc S.xChi0 S.xChi1, |w x| ≤ 0.02

/-- **`Num.Mod`** (numeric hypotheses of unit M; not proved in Lean). Constants in `C : ModC` (tags in
`Const.lean`), `C2 : E02C` (`EPS1`). Groups (DESIGN §2 of the report):

* G-a: the Gram boxes (`gram8_g1s4.json`, `lyap_consts2.json psif3` + `SP`, `psi3ip.json` ± `SP`, `pair_f3.json`,
  `lyap_extra.json nf3_hi`);
* G-b: the projected Gram of `(L*f₁, L*f₂)` as "∃ `G′` in the box, form bound" (G0 §3 item 3);
* G-c: the adjoint residual of `f₃` with integrability (strengthens `NumSpectral.u3res`);
* G-e: the `E`-matrix rows (pairing form over the certificate box; `lem_integrals.json`);
* G-f: the strip commutator in the U-3 and the R-2 form (pairing form; `lem_integrals.json kappa_j`,
  `r2_strip_ibp.json kappa_new`).

G-e and G-f are stated as pairing bounds over the state class (not as fixed-function integrals as DESIGN §2 G-e,
G-f propose); their derivation from the fixed-function integrals is owed (review item, report §4). -/
structure NumMod (C : ModC) (C2 : E02C) : Prop where
  m00 : Mem (ipRho S (f1 S) (f1 S)) C.m00lo C.m00hi
  m01 : Mem (ipRho S (f1 S) (f2 S)) C.m01lo C.m01hi
  m11 : Mem (ipRho S (f2 S) (f2 S)) C.m11lo C.m11hi
  c0 : |ipRho S (f1 S) D.f3| ≤ C.g13
  c1 : |ipRho S (f2 S) D.f3| ≤ C.g23
  r0 : Mem (ipRho S (g0 S D) (f1 S)) C.r0lo C.r0hi
  r1 : Mem (ipRho S (g0 S D) (f2 S)) C.r1lo C.r1hi
  g33L : Mem (ipRho S (g0 S D) D.f3) C.g33Llo C.g33Lhi
  g33P : Mem (ipRho S (g0 S D) D.f3) C.g33Plo C.g33Phi
  nf3 : nrm S D.f3 ≤ C.nf3
  gA : Mem (ipRho S (gA S D) D.f3) C.gAlo C.gAhi
  gB : Mem (ipRho S (gB S D) D.f3) C.gBlo C.gBhi
  /-- G-b, box form: `∃ G′ ∈ [Ĝ_π]`, `(h₁⟨Lv, f₁⟩ + h₂⟨Lv, f₂⟩)² ≤ h ᵀG′h ‖v‖²` on `{f₁, f₂}^⊥`. -/
  gb : ∃ G' : ℝ × ℝ × ℝ, Mem G'.1 C.gp00lo C.gp00hi ∧ Mem G'.2.1 C.gp01lo C.gp01hi ∧ Mem G'.2.2 C.gp11lo C.gp11hi ∧
    ∀ v, SpecClass S v → ipRho S v (f1 S) = 0 → ipRho S v (f2 S) = 0 → ∀ h1 h2 : ℝ,
      (h1 * ipRho S (LAt S v) (f1 S) + h2 * ipRho S (LAt S v) (f2 S)) ^ 2
        ≤ (G'.1 * h1 ^ 2 + 2 * G'.2.1 * (h1 * h2) + G'.2.2 * h2 ^ 2) * normRhoSq S v
  /-- G-c: `⟨Lv, f₃⟩ = ⟨v, u₃⟩ + λ̃⟨v, f₃⟩`, `‖u₃‖ ≤ ε₁`, `ρu₃²` integrable (`e0_lemma_consts.json eps1`). -/
  u3 : ∃ u3 : ℝ → ℝ, (∀ v, SpecClass S v → ipRho S (LAt S v) D.f3 = ipRho S v u3 + D.lamt * ipRho S v D.f3) ∧
    nrm S u3 ≤ C2.EPS1 ∧ IntervalIntegrable (fun x => rho x * u3 x ^ 2) volume 0 S.xChi1 ∧
    AEStronglyMeasurable u3 (volume.restrict (Ioc 0 S.xChi1))
  /-- G-e, `a`-row (`e1_j`, `Pq1_j`, `Pq0_j`, `ISq_j`, `ISqk_j`): with the constraint term `⟨w̃, f_j⟩` (`A₁` contains
  `−u`). -/
  EA0 : ∀ α (w : ℝ → ℝ) S0 S1, EBox S α w → ContDiffOn ℝ 1 w (Ioo (-1) 61) → (∀ x ∈ Icc S.xChi0 S.xChi1,
    |w x| ≤ S0 ∧ |deriv w x| ≤ S1) → |ipRho S (chiA1 S D α w) (f1 S) + ipRho S (wTilde S w) (f1 S)|
      ≤ eRow C.e1_0 C.Pq1_0 C.Pq0_0 C.ISq_0 C.ISqk_0 |α| (normsOf S w).W1 (normsOf S w).A S1 S0
  EA1 : ∀ α (w : ℝ → ℝ) S0 S1, EBox S α w → ContDiffOn ℝ 1 w (Ioo (-1) 61) → (∀ x ∈ Icc S.xChi0 S.xChi1,
    |w x| ≤ S0 ∧ |deriv w x| ≤ S1) → |ipRho S (chiA1 S D α w) (f2 S) + ipRho S (wTilde S w) (f2 S)|
      ≤ eRow C.e1_1 C.Pq1_1 C.Pq0_1 C.ISq_1 C.ISqk_1 |α| (normsOf S w).W1 (normsOf S w).A S1 S0
  EA2 : ∀ α (w : ℝ → ℝ) S0 S1, EBox S α w → ContDiffOn ℝ 1 w (Ioo (-1) 61) → (∀ x ∈ Icc S.xChi0 S.xChi1,
    |w x| ≤ S0 ∧ |deriv w x| ≤ S1) → |ipRho S (chiA1 S D α w) D.f3 + ipRho S (wTilde S w) D.f3|
      ≤ eRow C.e1_2 C.Pq1_2 C.Pq0_2 C.ISq_2 C.ISqk_2 |α| (normsOf S w).W1 (normsOf S w).A S1 S0
  /-- G-e, `b`-row (`e2_j`, `Pc1_j`, `Pc0_j`, `ISc_j`, `ISck_j`). -/
  EB0 : ∀ α (w : ℝ → ℝ) S0 S1, EBox S α w → ContDiffOn ℝ 1 w (Ioo (-1) 61) → (∀ x ∈ Icc S.xChi0 S.xChi1,
    |w x| ≤ S0 ∧ |deriv w x| ≤ S1) → |ipRho S (chiB1 S D α w) (f1 S)|
      ≤ eRow C.e2_0 C.Pc1_0 C.Pc0_0 C.ISc_0 C.ISck_0 |α| (normsOf S w).W1 (normsOf S w).A S1 S0
  EB1 : ∀ α (w : ℝ → ℝ) S0 S1, EBox S α w → ContDiffOn ℝ 1 w (Ioo (-1) 61) → (∀ x ∈ Icc S.xChi0 S.xChi1,
    |w x| ≤ S0 ∧ |deriv w x| ≤ S1) → |ipRho S (chiB1 S D α w) (f2 S)|
      ≤ eRow C.e2_1 C.Pc1_1 C.Pc0_1 C.ISc_1 C.ISck_1 |α| (normsOf S w).W1 (normsOf S w).A S1 S0
  EB2 : ∀ α (w : ℝ → ℝ) S0 S1, EBox S α w → ContDiffOn ℝ 1 w (Ioo (-1) 61) → (∀ x ∈ Icc S.xChi0 S.xChi1,
    |w x| ≤ S0 ∧ |deriv w x| ≤ S1) → |ipRho S (chiB1 S D α w) D.f3|
      ≤ eRow C.e2_2 C.Pc1_2 C.Pc0_2 C.ISc_2 C.ISck_2 |α| (normsOf S w).W1 (normsOf S w).A S1 S0
  /-- G-f, U-3 form (`lem_integrals.json kappa_j`). -/
  SU0 : ∀ (w : ℝ → ℝ) S0 S1 S2 S3, ContDiffOn ℝ 4 w (Ioo (-1) 61) → StripSup S w S0 S1 S2 S3 →
    |ipRho S (pComm S w) (f1 S)| ≤ C.kap0_0 * S0 + C.kap0_1 * S1 + C.kap0_2 * S2 + C.kap0_3 * S3
  SU1 : ∀ (w : ℝ → ℝ) S0 S1 S2 S3, ContDiffOn ℝ 4 w (Ioo (-1) 61) → StripSup S w S0 S1 S2 S3 →
    |ipRho S (pComm S w) (f2 S)| ≤ C.kap1_0 * S0 + C.kap1_1 * S1 + C.kap1_2 * S2 + C.kap1_3 * S3
  SU2 : ∀ (w : ℝ → ℝ) S0 S1 S2 S3, ContDiffOn ℝ 4 w (Ioo (-1) 61) → StripSup S w S0 S1 S2 S3 →
    |ipRho S (pComm S w) D.f3| ≤ C.kap2_0 * S0 + C.kap2_1 * S1 + C.kap2_2 * S2 + C.kap2_3 * S3
  /-- G-f, R-2 form (one integration by parts; `r2_strip_ibp.json kappa_new`, `κ′_{j,3} = 0`). -/
  SR0 : ∀ (w : ℝ → ℝ) S0 S1 S2 S3, ContDiffOn ℝ 4 w (Ioo (-1) 61) → StripSup S w S0 S1 S2 S3 →
    |ipRho S (pComm S w) (f1 S)| ≤ C.kap0_0 * S0 + C.kap0_1 * S1 + C.kapR0_2 * S2
  SR1 : ∀ (w : ℝ → ℝ) S0 S1 S2 S3, ContDiffOn ℝ 4 w (Ioo (-1) 61) → StripSup S w S0 S1 S2 S3 →
    |ipRho S (pComm S w) (f2 S)| ≤ C.kap1_0 * S0 + C.kap1_1 * S1 + C.kapR1_2 * S2
  SR2 : ∀ (w : ℝ → ℝ) S0 S1 S2 S3, ContDiffOn ℝ 4 w (Ioo (-1) 61) → StripSup S w S0 S1 S2 S3 →
    |ipRho S (pComm S w) D.f3| ≤ C.kap2_0 * S0 + C.kap2_1 * S1 + C.kapR2_2 * S2

/-- The box of the non-linear-pairing certificate (`final_5e-4.json hypotheses`): `|α| ≤ 5·10⁻⁴`, `A, W₁ ≤ 10⁻³`,
the core jet box `|w|, |w′| ≤ 0.02` on `σ ≤ 29`, and the strip sups `S₀, S₁, S₂ ≤ 0.02`. -/
def NlBox (α : ℝ) (w : ℝ → ℝ) (S0 S1 S2 S3 : ℝ) : Prop :=
  |α| ≤ 5e-4 ∧ (normsOf S w).A ≤ 1e-3 ∧ (normsOf S w).W1 ≤ 1e-3 ∧
    (∀ x ∈ Icc (0 : ℝ) S.xChi0, |w x| ≤ 0.02 ∧ |deriv w x| ≤ 0.02) ∧ StripSup S w S0 S1 S2 S3 ∧
    S0 ≤ 0.02 ∧ S1 ≤ 0.02 ∧ S2 ≤ 0.02

/-- **`NlPair`: the stage-2 interface** (state form of `Core.NlPairV`; `MOD_IBP`, `ibp/run_0.0005_0.02_n8.json`,
`mod_ibp.json strip`). For every state of the class (regularity `EIReg`, evenness, constraints) in the certificate
box: with `Ψ_i = Σ_j H_ij⟨χN(w), f_j⟩` (`H` the block inverse transpose of the true `G`), there is an `α`-linear
part `λ` with the (a, b) Gram form `[[m_a², t], [t, m_b²]]` for some `|t| ≤ off` (review B-1), `|λ_β| ≤ m_β|α|A`, and
`|Ψ_i − λ_i| ≤ J_i(A, W₁, B) + Σ_r nlS_ir S_r + sl_i|α|S₀`. Stage 2 (M-S2, M6) defines the coefficients through
derivatives and proves this. -/
def NlPair (C : ModC) (B : Finset ℝ) : Prop :=
  ∀ (α : ℝ) (w : ℝ → ℝ) (S0 S1 S2 S3 : ℝ), EIReg D B w → E02Tip w → Constraints S D w →
    NlBox S α w S0 S1 S2 S3 →
    NlPairV C (gvOf S D (0, 0, 0)) (msOf S D α 0 0 0 w S0 S1 S2 S3)

/-! ### The export statements (DESIGN §4) -/

/-- The common hypotheses of the three modulation exports at one time. -/
structure ModHyp (C : ModC) (CE : EIC) (C2 : E02C) (B : Finset ℝ) (α a b β : ℝ) (w : ℝ → ℝ) : Prop where
  arith : ModArith C CE C2
  num : NumMod S D C C2
  spec : NumSpectral S D C2
  e0t : NumE0T S D C2
  e0n : NumE0N S D C2
  nl : NlPair S D C B
  tipLo : -2.25 ≤ S.sigmaTip
  tipHi : S.sigmaTip ≤ -2.249
  reg : EIReg D B w
  tip : E02Tip w
  f3c : Continuous D.f3
  cons : Constraints S D w
  modEq : ModEq S D α a b β w
  valid : ValidityBox S α w
  e0box : E0Box α w
  jet16 : JetBox16 w
  agmin : 0 < C2.AG_MIN
  /-- the `E`-matrix certificate box, two zones (finding F-E, review M-3). -/
  ebox : EBox S α w
  /-- **M-1**: `Num.EI` part T (the forcing norm `F_n`, field `FN`, is used; `‖χΦ_F‖_ρ ≤ F_n(|α|)`). -/
  numT : NumEIT S D B CE
  /-- **M-2**: the core jet box of `w′` between `16.25` and `x_χ₀` (`NlBox`; consumers: `EIBox.Bc`, `B1cBox.d1`). -/
  d1core : ∀ x ∈ Icc (16.25 : ℝ) S.xChi0, |deriv w x| ≤ 0.02

/-- **Export 1: `ModBounds` (EIS U-3 state form)**, for the sups `P` of `EIS.SupHyp`. -/
def modBounds_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (α a b β : ℝ) (w : ℝ → ℝ) (P : EISup),
    ModHyp S D modC eiC e02C B α a b β w → SupHyp w P → |α| ≤ 2.5e-4 →
      ModBounds eiC α a b β (normsOf S w) P

/-- **Export 2: `ModBoundsR2`** (the `closure.py:22` constant-strip form; R_WP22 D-2). -/
def modBoundsR2_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (α a b β : ℝ) (w : ℝ → ℝ),
    ModHyp S D modC eiC e02C B α a b β w → |α| ≤ 2.5e-4 →
      |β| ≤ (eiC.BETA0 + eiC.BETA0_dlead + eiC.BETA1 * |α|) * (normsOf S w).A + eiC.QB * Qs (normsOf S w)
          + eiC.BETAF * Fn eiC |α| + modC.stripBR2 ∧
        Real.sqrt (a ^ 2 + b ^ 2) ≤ (eiC.CAB0 + eiC.CAB0_dlead + eiC.MAB * |α|) * (normsOf S w).A
          + eiC.QAB * Qs (normsOf S w) + eiC.PHIAB * Fn eiC |α| + modC.stripABR2

/-- **Export 3: `ModFine`** (`β` and `(a, b)` minus their leads; E0 lemma (v), E2 `R_AB`), U-3 strip form.
`betaLead = Σ_j H_βj⟨Lw̃, f_j⟩`; `(y₁, y₂)` is the 2×2 lead of `q2lead` (`M y = (⟨Lw̃, f₁⟩, ⟨Lw̃, f₂⟩)`). -/
def modFine_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (α a b β : ℝ) (w : ℝ → ℝ) (P : EISup) (y1 y2 : ℝ),
    ModHyp S D modC eiC e02C B α a b β w → SupHyp w P → |α| ≤ 2.5e-4 →
    y1 * ipRho S (f1 S) (f1 S) + y2 * ipRho S (f2 S) (f1 S) = ipRho S (LAt S (wTilde S w)) (f1 S) →
    y1 * ipRho S (f1 S) (f2 S) + y2 * ipRho S (f2 S) (f2 S) = ipRho S (LAt S (wTilde S w)) (f2 S) →
      |β - Lin2 (gvOf S D (0, 0, 0)) (msOf S D α a b β w 0 0 0 0)|
          ≤ (eiC.BETA0_dlead + eiC.BETA1 * |α|) * (normsOf S w).A + eiC.QB * Qs (normsOf S w) + BTs eiC |α| P
            + eiC.BETAF * Fn eiC |α| ∧
        Real.sqrt ((a - y1) ^ 2 + (b - y2) ^ 2)
          ≤ (e02C.DAB + eiC.CAB0_dlead + eiC.MAB * |α|) * (normsOf S w).A + eiC.QAB * Qs (normsOf S w)
            + ABs eiC |α| P + eiC.PHIAB * Fn eiC |α|

end CWFlow.Hairclip.ModM
