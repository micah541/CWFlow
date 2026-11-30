import CWFlow.Hairclip.E02S.Expr
import CWFlow.Hairclip.E02S.Hyp
import CWFlow.Hairclip.E02S.NumE0T
import CWFlow.Hairclip.E02S.Gard
import CWFlow.Hairclip.EIS.NumW

/-!
# WP-20-S: statements of the E0 and E2 blocks (no proofs)

`E0_LEMMA_v4c_v44.tex` (Lemma "E0 couplings", the companion bounds, "E2 couplings"), `ei_lemma_v4c_v44.tex:142–146`
(§"The E0 and E2 blocks of fin13v4c"), `step3_proof_v32.tex:120–165`; verifier `fin13v4c`,
`s1spec/step3nl_v4c/verifier/rhs_iv.py` (sha256 `725faa16…`) `rhs_pn` and `_ei_v4`.
Statement-first (PLAN R5): downstream packages take `(h : E0_block_statement)` etc. as hypotheses.

**Form** (as `EIS/EIStatement.lean`): pairing inequalities at one time, for the state `(α, a, b, β, w)`:

* E0 block: `⟨w̃, ∂_τw̃⟩_ρ ≤ −NEG₀ + R0p + f F_n A` (`= ½ d/dτ A²` by the E0 energy identity, a WP-20 proof unit);
* E2 block: `⟨∂_τw̃, D_ρw̃⟩_ρ ≤ −½D₄² + R2p + F_{E2}F_n D_q` (`= ½ d/dτ B²`).

The verifier's E block is `E0 + ε·E2` (`rhs_iv.py:305`: `H = R0p + εR2p + μ(I₀ + ε_I I₂)`, `NEG = nlin + ε½D₄² + …`;
`L` holds `f·F_n·A` and `ε F_{E2}F_n D_q`); the verifier-form corollary (`ei:122–124`, WP-22/28) adds these to
`μ·EI_level0 + με_I·EI_level2`.

**Split** (the WP-20 proof plan; each piece is its own statement): `∂_τw̃ = Lw̃ − [L,χ]w + χM + χΦ_F + χN(w)`
(`E0_LEMMA_v4c_v44.tex:33`), so the block is the sum of

* `lin`  — `⟨Lw̃, w̃⟩ ≤ −ωA² − θB²` (θ-certificate, `NumSpectral.theta`); E2: Gårding (`NumSpectral.garding2`);
* `comm` — `−⟨[L,χ]w, w̃⟩ ≤ strip` (`rhs_iv.py:283`); E2: `DS·D_q` (`:296`);
* `rest` — modulation + forcing + nonlinear: E0 lemma (i)–(v) + `𝓗₁, 𝓗₂, 𝓗₈`, `alin`, `cub`, `q_β` term;
  E2: `ND·D_q + 43.33A² + E2add + F_{E2}F_nD_q`.

**Hypotheses** (`ei:46–60`, E0 lemma l.42–43, E2 couplings l.122–123): `NumSpectral` (spectral facts, numeric
hypotheses), `NumE02T` (E2 tables; E2 only), the tip enclosure, `EIReg` + `E02Tip` (regularity), `Constraints`
(`w̃ ⊥ f₁, f₂, f₃`), `ModEq` (the modulation system), `ModBounds` (the modulation lemma, `EIS`), the sups `SupHyp`,
`RegSupHyp`, the boxes `EIBox` (B-b, B-c, B-d, B-f), `E0Box`, `H8Box` (E0), `E2Box` (E2), `JetBox16` (both; S2).
S2 (review §6): `rest` is split into `nl` (proved later from `NumE0T`) and `mod` (interface until unit M);
`E02Num` = `NumE0T`, `NumE0N`, `NumGard`, `NumE02T`.
S2: the E0 tables and strip data have meaning fields (`NumE0T`, `NumE0N`, `NumGard`); the composites `LOOPC`, `HOB`,
`H12*`, `DAB`, `NEEDE`, `FNEED` remain for `Num.Mod` (S2c, after the unit-M design).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.E02S

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS

/-! ### The hypothesis list shared by every E0 / E2 statement -/

/-- The common hypotheses at one time (`ei:46–60`; the block-specific boxes are added in each statement). -/
structure E02Common (S : Shrinker) (D : SlowData) (B : Finset ℝ) (CE : EIC) (C : E02C)
    (α a b β : ℝ) (w : ℝ → ℝ) (P : EISup) (R : E02Sup) : Prop where
  spec : NumSpectral S D C
  tipLo : -2.25 ≤ S.sigmaTip
  tipHi : S.sigmaTip ≤ -2.249
  reg : EIReg D B w
  tip : E02Tip w
  cons : Constraints S D w
  modEq : ModEq S D α a b β w
  modB : ModBounds CE α a b β (normsOf S w) P
  sup : SupHyp w P
  rsup : RegSupHyp w R
  box : EIBox S α w
  /-- S2: the closed arithmetic of the coded constants (`E02Arith`; for the hair instance a `norm_num` theorem). -/
  arith : E02Arith CE C

/-- The numeric interface of the E0/E2 blocks beyond `NumSpectral` (S2). -/
structure E02Num (S : Shrinker) (D : SlowData) (C : E02C) : Prop where
  t : NumE0T S D C
  n : NumE0N S D C
  g : NumGard S C
  e2 : NumE02T S D C

/-! ### E0 -/

/-- **E0 block** (`rhs_iv.py:255–287, 302`, `L_list` `(f572·fn, A)`). -/
def E0_block_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (CE : EIC) (C : E02C) (α a b β : ℝ) (w : ℝ → ℝ)
    (P : EISup) (R : E02Sup),
    E02Common S D B CE C α a b β w P R → NumEIW S CE → E02Num S D C → E0Box α w → H8Box α w → JetBox16 w →
      pairE0 S D α a b β w
        ≤ -neg0 C (normsOf S w) + R0p C CE |α| (normsOf S w) P R + forcE0 C CE |α| (normsOf S w)

/-- E0 split, identity: `⟨w̃, ∂_τw̃⟩ = ⟨Lw̃, w̃⟩ − ⟨[L,χ]w, w̃⟩ + ⟨χM, w̃⟩ + ⟨χΦ_F, w̃⟩ + ⟨χN(w), w̃⟩`.
S2: the drift table `AG_MIN` (`1 − ku ≥ AG_MIN > 0` on `[0, x_χ₁]`, so `N(w)`, `Φ_F`, `M` have no junk values) and the
box `E0Box` are hypotheses (without them `1 − ku` may vanish on `[0, 10.25]` and the integrals need not split). -/
def E0_split_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (C : E02C) (α a b β : ℝ) (w : ℝ → ℝ),
    -2.25 ≤ S.sigmaTip → S.sigmaTip ≤ -2.249 → EIReg D B w → E02Tip w → NumE0T S D C → 0 < C.AG_MIN → E0Box α w →
      pairE0 S D α a b β w
        = ipRho S (pLin S w) (wTilde S w) - ipRho S (pComm S w) (wTilde S w)
          + ipRho S (pMod S D α a b β w) (wTilde S w) + ipRho S (pForc S D α) (wTilde S w)
          + ipRho S (pNl S D α w) (wTilde S w)

/-- E0 `lin`: `⟨Lw̃, w̃⟩ ≤ −ωA² − θB²` (θ-certificate). -/
def E0_lin_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (CE : EIC) (C : E02C) (α a b β : ℝ) (w : ℝ → ℝ)
    (P : EISup) (R : E02Sup),
    E02Common S D B CE C α a b β w P R →
      ipRho S (pLin S w) (wTilde S w) ≤ rhsE0lin C (normsOf S w)

/-- E0 `comm`: the strip commutator (`rhs_iv.py:283`; E0-6). WP20P (review R_WP20S2 F-2(a)): `NumEIW S CE` gives
the meaning `φ′ ≤ PHX` of the constant `CE.PHX` in `stripE0` (also in `E0_block`, `E02_hair`). -/
def E0_comm_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (CE : EIC) (C : E02C) (α a b β : ℝ) (w : ℝ → ℝ)
    (P : EISup) (R : E02Sup),
    E02Common S D B CE C α a b β w P R → NumEIW S CE → NumE0T S D C →
      -ipRho S (pComm S w) (wTilde S w) ≤ stripE0 C CE (normsOf S w)

/-- E0 `nl` (S2): `⟨χN(w), w̃⟩ ≤ alin + cub + 𝓗₈ + 𝓗₁ + 𝓗₂ + C_dr|α|A²` (review §6 item 2, N-4). -/
def E0_nl_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (CE : EIC) (C : E02C) (α a b β : ℝ) (w : ℝ → ℝ)
    (P : EISup) (R : E02Sup),
    E02Common S D B CE C α a b β w P R → NumE0T S D C → E0Box α w → H8Box α w → JetBox16 w →
      ipRho S (pNl S D α w) (wTilde S w) ≤ rhsE0nl C CE |α| (normsOf S w) P R

/-- E0 `mod` (S2; the E0 lemma without `D_core`): `⟨χM, w̃⟩ + ⟨χΦ_F, w̃⟩ ≤ (Π₃ + (M_α − C_dr)|α|)A² + fF_nA +
7.52q_βQA + n₁₂₃BT_sA + 𝓗₃ … 𝓗₇`. **Interface hypothesis until unit M (modulation algebra) exists** (review §6
item 5). -/
def E0_mod_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (CE : EIC) (C : E02C) (α a b β : ℝ) (w : ℝ → ℝ)
    (P : EISup) (R : E02Sup),
    E02Common S D B CE C α a b β w P R → NumE0T S D C → NumE0N S D C → E0Box α w →
      ipRho S (pMod S D α a b β w) (wTilde S w) + ipRho S (pForc S D α) (wTilde S w)
        ≤ rhsE0mod C CE |α| (normsOf S w) P

/-! ### E2 -/

/-- **E2 block** (`rhs_iv.py:289–298, 303`, `L_list` `(fe, D4), (fe·t22, W3), (fe·t12, B)`). -/
def E2_block_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (CE : EIC) (C : E02C) (α a b β : ℝ) (w : ℝ → ℝ)
    (P : EISup) (R : E02Sup),
    E02Common S D B CE C α a b β w P R → E02Num S D C → E0Box α w → E2Box α w → JetBox16 w →
      pairE2 S D α a b β w
        ≤ -neg2 (normsOf S w) + R2p C CE |α| (normsOf S w) P R + forcE2 C CE |α| (normsOf S w)

/-- E2 split, identity (pairing with `D_ρw̃`; hypotheses as `E0_split_statement`). -/
def E2_split_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (C : E02C) (α a b β : ℝ) (w : ℝ → ℝ),
    -2.25 ≤ S.sigmaTip → S.sigmaTip ≤ -2.249 → EIReg D B w → E02Tip w → NumE0T S D C → 0 < C.AG_MIN → E0Box α w →
      pairE2 S D α a b β w
        = ipRho S (pLin S w) (Drho (wTilde S w)) - ipRho S (pComm S w) (Drho (wTilde S w))
          + ipRho S (pMod S D α a b β w) (Drho (wTilde S w)) + ipRho S (pForc S D α) (Drho (wTilde S w))
          + ipRho S (pNl S D α w) (Drho (wTilde S w))

/-- E2 `lin` (Gårding; `rhs_iv.py:296` `r143 BB + r163 W1B + r107 AB`, NEG `½D₄²`). -/
def E2_lin_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (CE : EIC) (C : E02C) (α a b β : ℝ) (w : ℝ → ℝ)
    (P : EISup) (R : E02Sup),
    E02Common S D B CE C α a b β w P R → NumGard S C →
      ipRho S (pLin S w) (Drho (wTilde S w)) ≤ rhsE2lin C (normsOf S w)

/-- E2 `comm` (`rhs_iv.py:296`: `(DS0 V₂ + DS1 V₁ + DS2 V₀ + DS3 wstrip)D_q`). -/
def E2_comm_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (CE : EIC) (C : E02C) (α a b β : ℝ) (w : ℝ → ℝ)
    (P : EISup) (R : E02Sup),
    E02Common S D B CE C α a b β w P R → NumE0T S D C →
      -ipRho S (pComm S w) (Drho (wTilde S w)) ≤ rhsE2comm C (normsOf S w) P

/-- E2 `nl` (S2): `⟨χN(w), D_ρw̃⟩ ≤ (ND + N_S)D_q`. -/
def E2_nl_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (CE : EIC) (C : E02C) (α a b β : ℝ) (w : ℝ → ℝ)
    (P : EISup) (R : E02Sup),
    E02Common S D B CE C α a b β w P R → NumE02T S D C → NumE0T S D C → E0Box α w → E2Box α w → JetBox16 w →
      ipRho S (pNl S D α w) (Drho (wTilde S w)) ≤ rhsE2nl C CE (normsOf S w) P R

/-- E2 `mod` (S2): `⟨χM + χΦ_F, D_ρw̃⟩ ≤ 43.33A² + R_M D_q + F_{E2}F_nD_q`. **Interface hypothesis until unit M.** -/
def E2_mod_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (CE : EIC) (C : E02C) (α a b β : ℝ) (w : ℝ → ℝ)
    (P : EISup) (R : E02Sup),
    E02Common S D B CE C α a b β w P R → NumE0T S D C → NumE0N S D C → E0Box α w →
      ipRho S (pMod S D α a b β w) (Drho (wTilde S w)) + ipRho S (pForc S D α) (Drho (wTilde S w))
        ≤ rhsE2mod C CE |α| (normsOf S w) P

/-! ### The hair-clip instance (the form WP-22/28 consume) -/

/-- **E0 and E2 blocks at the verifier's constants** (`eiC`, `e02C`). -/
def E02_hair_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (α a b β : ℝ) (w : ℝ → ℝ) (P : EISup) (R : E02Sup),
    E02Common S D B eiC e02C α a b β w P R → NumEIW S eiC → E02Num S D e02C → E0Box α w → H8Box α w → E2Box α w → JetBox16 w →
      pairE0 S D α a b β w
          ≤ -neg0 e02C (normsOf S w) + R0p e02C eiC |α| (normsOf S w) P R + forcE0 e02C eiC |α| (normsOf S w) ∧
        pairE2 S D α a b β w
          ≤ -neg2 (normsOf S w) + R2p e02C eiC |α| (normsOf S w) P R + forcE2 e02C eiC |α| (normsOf S w)

/-- The region sups may be replaced by the verifier's Sobolev sups `sset(K_r)` (target of a WP-21d-type lemma, as
`EIS.derivedSups_statement`): under the E0 hypotheses, `RegSupHyp w (ssetSup e02C eiC (normsOf S w))`. S2: with
the `E_I` numeric fields `NumEIW S eiC` (`PHX`, `K12`, `KREG*`: the meaning of the Sobolev constants). -/
def E02_regSups_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (w : ℝ → ℝ),
    -2.25 ≤ S.sigmaTip → S.sigmaTip ≤ -2.249 → NumEIW S eiC → EIReg D B w → E02Tip w →
      RegSupHyp w (ssetSup e02C eiC (normsOf S w))

/-! ### Printed statements (fully parenthesised; kept in the compile log) -/

set_option pp.parens true in
#print E0_block_statement
set_option pp.parens true in
#print E2_block_statement
set_option pp.parens true in
#print E02_hair_statement
set_option pp.parens true in
#print NumSpectral

end CWFlow.Hairclip.E02S
