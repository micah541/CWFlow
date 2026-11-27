import CWFlow.Hairclip.SA.Hyp

/-!
# WP-23-S: the statements of Lemma S(A) (no proofs)

`writeup/lean_plan/PLAN_CORE_v2.md`, WP-23-S (statements first; proofs in WP-23a/b after the review RC1).
Design: `writeup/lean_wp/WP23S/WP23S_DESIGN.md`. `SA:` = `lemmaU/bulk/fix27_texts_v44/lemmaS_A_v44.tex`,
`LU:` = `lemmaU/bulk/fix27_texts_v44/lemmaU_v44.tex`, `C/` = `lemmaU/bulk/fix13_v37chain/`.

| `Prop` | text |
|---|---|
| `SA_level_statement K` | Proposition A:prop:level (`SA:114–127`) + (D2) on every window (`SA:318, 326`) + the damped data bound `D^src(γ′)` (`SA:301`) |
| `SA_int_statement` | Lemma A:lem:int, rule (R-sup) (`SA:300–308`) |
| `SA_lemmaD_statement` | Lemma D, window form (`SA:317–322`, `LU:173–190`), in the certified form (text item T-1, design §1) |
| `SA_coreSobolev_statement` | the Sobolev step of Lemma A:lem:z1 and of Theorem (c) (`SA:108`, `SA:331`) |
| `SA_theorem_statement K` | Theorem A:thm:A (a), (b), (c) (`SA:130–139`) |
| `SA_rampBox_statement` | Theorem A:thm:A (d) (`SA:136`, `SA:99`, C:lem:bd(iv)) |
| `SA_F1_statement K` | Theorem A:thm:A (e), the (BΦ) part (`SA:137`; `flux2_lemma_v44.tex:200`) |
| `SA_leaf_statement` | the closed arithmetic of the values (`SA:139`, `LU:193`), kind (a) |

The target instance is `K := SAlit`. Every statement ends with a fully parenthesised `#print` (review R_K6 §6).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA

/-- The datum bound `E^A_j(τ₁) ≤ H_{2,j} + H^f_{2,j}` (`SA:312`). -/
def HOdat : Fin 3 → ℝ := fun j => H2thr j + H2fthr j

/-! ### Proposition A:prop:level -/

/-- **Proposition A:prop:level with its data bounds** (`SA:114–127`; design D-1, D-3, D-4). Under `SAHyp`, for every
level `j`: `E^A_j` is differentiable on `(τ₁, τ′)` with an integrable derivative, `X_j` is integrable, and there is a
nonnegative integrable ramp source `𝔰_j` with

* (D1) `E′ + γ′_j E^A_j + r_j a_c X_j ≤ 𝔰_j + 2√(E^A_j) F_j + coup_j(τ) + oh_j`, `coup_j(τ) = Σ_{k<j} Ĝ_{jk}28⁻⁴E^A_k(τ)`,
  `oh_j = Σ_k κᵒ_{jk} N̄_k²` (`SA:117, 125–126`), at every `τ ∈ (τ₁, τ′)`;
* the damped bound `∫_{τ₁}^{τ} e^{−γ′_j(τ−σ)} 𝔰_j ≤ D^src_j` (`SA:301`; `C/t2_A/rigor/assembly_rep.py:216` `data.d`);
* (D2) `∫_{τ_a}^{τ_a+T} 𝔰_j ≤ D^src_j + D^s_j T` on every window (`SA:318, 326`; with `D^src` as window constant,
  design D-3). -/
def SA_level_statement (K : SAConsts) : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHyp S D B τ' N2 →
    ∀ j : Fin 3, ∃ (E' 𝔰 : ℝ → ℝ),
      (∀ τ ∈ Ioo B.τ₁ τ', HasDerivAt (EA B j) (E' τ) τ) ∧
      IntervalIntegrable E' volume B.τ₁ τ' ∧
      IntervalIntegrable (XA B j) volume B.τ₁ τ' ∧
      IntervalIntegrable 𝔰 volume B.τ₁ τ' ∧
      (∀ τ ∈ Icc B.τ₁ τ', 0 ≤ 𝔰 τ) ∧
      (∀ τ ∈ Ioo B.τ₁ τ',
        E' τ + K.gp j * EA B j τ + rExp j * ac * XA B j τ
          ≤ 𝔰 τ + 2 * √(EA B j τ) * √(K.F2 j) + coupOf K.Gh (fun i => EA B i τ) j + ohOf K.kap N2 j) ∧
      (∀ τ ∈ Icc B.τ₁ τ', damped (K.gp j) 𝔰 B.τ₁ τ ≤ K.Dsrc j) ∧
      (∀ τa T : ℝ, Window B.τ₁ τ' τa T → (∫ τ in τa..τa + T, 𝔰 τ) ≤ K.Dsrc j + K.Ds j * T)

/-! ### Lemma A:lem:int (R-sup) -/

/-- **Lemma A:lem:int, rule (R-sup)** (`SA:300–308`; the rule of `AI` `EA_of_N2`, `assembly_rep.py:214–218`;
design D-9). Generic: for a continuous nonnegative `E` on `[τ₁, τ′]`, differentiable inside with an integrable
derivative, satisfying `E′ + γE ≤ 𝔰 + 2√E √F2 + q` with `q ≤ ĉ + oh` (a constant, `ĉ + oh ≥ 0`), the damped bound
`∫_{τ₁}^{τ} e^{−γ(τ−σ)}𝔰 ≤ D^src` and `E(τ₁) ≤ E₀`:
`E(τ) ≤ A + 2F2/γ² + 2(√F2/γ)(A + F2/γ²)^{1/2}`, `A = E₀ + D^src + (ĉ + oh)/γ`. -/
def SA_int_statement : Prop :=
  ∀ (τ₁ τ' : ℝ) (E E' 𝔰 q : ℝ → ℝ) (γ F2 Dsrc chat oh E0 : ℝ),
    τ₁ ≤ τ' → 0 < γ → 0 ≤ F2 → 0 ≤ chat + oh →
    ContinuousOn E (Icc τ₁ τ') → (∀ τ ∈ Ioo τ₁ τ', HasDerivAt E (E' τ) τ) →
    IntervalIntegrable E' volume τ₁ τ' → (∀ τ ∈ Icc τ₁ τ', 0 ≤ E τ) →
    IntervalIntegrable 𝔰 volume τ₁ τ' → IntervalIntegrable q volume τ₁ τ' →
    (∀ τ ∈ Ioo τ₁ τ', E' τ + γ * E τ ≤ 𝔰 τ + 2 * √(E τ) * √F2 + q τ) →
    (∀ τ ∈ Icc τ₁ τ', q τ ≤ chat + oh) →
    (∀ τ ∈ Icc τ₁ τ', damped γ 𝔰 τ₁ τ ≤ Dsrc) →
    E τ₁ ≤ E0 →
    ∀ τ ∈ Icc τ₁ τ', E τ ≤ rsup γ F2 (E0 + Dsrc + (chat + oh) / γ)

/-! ### Lemma D (window form), certified form (text item T-1) -/

/-- **Lemma D, window form, in the certified form** (`SA:317–322`, `LU:173–190`; design §1, T-1). Level `k`, with the
time-dependent coupling of (D1) (`SA:117, 125`) and (D3) at `k` *and at the lower levels* `i < k`; conclusion with
`C0_k = (Ê_k + D^src_k)/(r a)` and `C1_k = (2F2/γ + ĉ_k + oh_k + D^s_k)/(r a)`, `ĉ_k = Σ_{i<k} Ĝ_{ki}28⁻⁴Ê_i` (the
constant of the chain, `assembly_rep.py:210, 235–236`). Generic in the constants; `Ĝ ≥ 0` is a hypothesis. -/
def SA_lemmaD_statement : Prop :=
  ∀ (τ₁ τ' : ℝ) (E E' : Fin 3 → ℝ → ℝ) (x 𝔰 : ℝ → ℝ) (k : Fin 3) (Gh kap : Fin 3 → Fin 3 → ℝ)
      (N2 Eh : Fin 3 → ℝ) (γ r a F2 Dsrc Ds : ℝ),
    τ₁ ≤ τ' → 0 < γ → 0 < r → 0 < a → 0 ≤ F2 → (∀ i l : Fin 3, 0 ≤ Gh i l) →
    ContinuousOn (E k) (Icc τ₁ τ') → (∀ τ ∈ Ioo τ₁ τ', HasDerivAt (E k) (E' k τ) τ) →
    IntervalIntegrable (E' k) volume τ₁ τ' → (∀ τ ∈ Icc τ₁ τ', 0 ≤ E k τ) →
    (∀ i : Fin 3, IntervalIntegrable (E i) volume τ₁ τ') →
    IntervalIntegrable x volume τ₁ τ' → IntervalIntegrable 𝔰 volume τ₁ τ' →
    (∀ τ ∈ Ioo τ₁ τ',
      E' k τ + γ * E k τ + r * a * x τ
        ≤ 𝔰 τ + 2 * √(E k τ) * √F2 + coupOf Gh (fun i => E i τ) k + ohOf kap N2 k) →
    (∀ τa T : ℝ, Window τ₁ τ' τa T → (∫ τ in τa..τa + T, 𝔰 τ) ≤ Dsrc + Ds * T) →
    (∀ i : Fin 3, i ≤ k → ∀ τ ∈ Icc τ₁ τ', E i τ ≤ Eh i) →
    ∀ τa T : ℝ, Window τ₁ τ' τa T →
      (∫ τ in τa..τa + T, x τ)
        ≤ (Eh k + Dsrc) / (r * a) + (2 * F2 / γ + coupOf Gh Eh k + ohOf kap N2 k + Ds) / (r * a) * T

/-! ### The core Sobolev step -/

/-- **The Sobolev step of Lemma A:lem:z1 and Theorem (c)** (`SA:108`, `SA:331`): if the `ω`-energies on `[28, 60]`
are at most `E_j` (`ω = 28/y ≥ 28/60`), then `sup|z₀| ≤ S^v_0(E)`, `sup|z₁| ≤ S^v_1(E)` on `[28, 60]`
(`assembly_rep.py`: `conv = 60/28`, `ell = ln(60/28)`). `v` is `C²` in `s` on a neighbourhood of `[ln 28, ln 60]`. -/
def SA_coreSobolev_statement : Prop :=
  ∀ (v : ℝ → ℝ) (E : Fin 3 → ℝ),
    ContDiffOn ℝ 2 (fun s => v (Real.exp s)) (Ioo (Real.log 14) (Real.log 700)) →
    (∀ j : Fin 3, (∫ s in Real.log 28..Real.log 60, 28 / Real.exp s * sDer j v s ^ 2) ≤ E j) →
    ∀ y ∈ Icc (28 : ℝ) 60, |v y| ≤ S0core E ∧ |sDer 1 v (Real.log y)| ≤ S1core E

/-! ### Theorem A:thm:A -/

/-- **Theorem A:thm:A, (a)–(c)** (`SA:130–139`), at the constants `K`, the outer data `N̄² = N2` and the datum
(H2), (H2f) (`SA:312`: `E^A_j(τ₁) ≤ shell(14, 60) + shell(60, 700)` with the step-4 thresholds `H2thr`, `H2fthr`):

* (a) `E^A_j ≤ Ê_j := EhVec` on `[τ₁, τ′]` (Lemma A:lem:int, rule (R-sup));
* (b) for `k = 0, 1, 2`, `X_k` is integrable and every window satisfies `∫ X_k ≤ C0_k + C1_k T` (Lemma D, certified
  form);
* (c) on `[28, 60]`: `|v_A| ≤ S^v_0(Ê)`, `|z^A_1| ≤ S^v_1(Ê)`; and, through the core chart, the verifier's
  `y|w″| ≤ S^v_1(Ê) + sup_core|Dd| + sup|χ^add_1|` on `x ∈ [34.25, 60]` (`SA:331`, interface (I2)), with `w″` the
  derivative within `[−60, 60]` as in member B2′ (`BSMembers.MemB2.s1`).
  The strict B2′ margins are in `SA_leaf_statement`. -/
def SA_theorem_statement (K : SAConsts) : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHyp S D B τ' N2 →
    (∀ j : Fin 3, shellE (B.vA B.τ₁) j 14 60 ≤ H2thr j) →
    (∀ j : Fin 3, shellE (B.vA B.τ₁) j 60 700 ≤ H2fthr j) →
    (∀ j : Fin 3, ∀ τ ∈ Icc B.τ₁ τ', EA B j τ ≤ K.EhVec N2 HOdat j) ∧
    (∀ k : Fin 3, IntervalIntegrable (XA B k) volume B.τ₁ τ' ∧
      ∀ τa T : ℝ, Window B.τ₁ τ' τa T →
        (∫ τ in τa..τa + T, XA B k τ) ≤ K.C0of N2 HOdat k + K.C1of N2 HOdat k * T) ∧
    (∀ τ ∈ Icc B.τ₁ τ', ∀ y ∈ Icc (28 : ℝ) 60,
      |B.vA τ y| ≤ S0core (K.EhVec N2 HOdat) ∧ |sDer 1 (B.vA τ) (Real.log y)| ≤ S1core (K.EhVec N2 HOdat)) ∧
    (∀ τ ∈ Icc B.τ₁ τ', CoreChart D B τ → ∀ x ∈ Icc (34.25 : ℝ) 60,
      yOf x * |wD2 (B.w D τ) x| ≤ S1core (K.EhVec N2 HOdat) + dCore 1 + chiC1)

/-- **Theorem A:thm:A (d): the ramp values lie strictly inside the ramp box** (`SA:136`, `SA:99`; C:lem:bd(iv),
`chart_lemma_body_v44.tex:58`). From `|α| ≤ α₁`, the `d` tables, the ramp chart, and the verifier's ramp sups
`|w′| ≤ s_{I1}`, `|w″| ≤ M₁^ver/28` on `x ∈ [14 − 2⁻¹⁹, 28 + 2⁻¹⁹] + yShift` (`assembly_rep.py` `margins`:
`M1`, `sI1` rounded up to 4 digits; `M₁^ver = 28 s_{I2}`), with the ray chart smooth on `[14, 700]`:
`|f| < 0.05`, `|y f_y| < 0.52`, `|z^A_0| < 1/50`, `|z^A_1| < 0.52` on `[14, 28]`. -/
def SA_rampBox_statement : Prop :=
  ∀ (D : SlowData) (B : BSData) (τ : ℝ),
    ContDiffOn ℝ 2 (fun s => B.f τ (Real.exp s)) (Icc (Real.log 14) (Real.log 700)) →
    700 ≤ B.Ymax τ → |B.alpha τ| ≤ alpha1 → DProfFacts D → RampChart D B τ →
    (∀ x ∈ Icc (14 - ws19 + yShift) (28 + ws19 + yShift),
      |deriv (B.w D τ) x| ≤ sI1 ∧ |iteratedDeriv 2 (B.w D τ) x| ≤ M1ver / 28) →
    ∀ y ∈ Icc (14 : ℝ) 28, BoxAtStrict B (1 / 20) (52 / 100) (1 / 50) (52 / 100) τ y

/-- **Theorem A:thm:A (e), the (BΦ) part** (`SA:137`; `flux2_lemma_v44.tex:200`; design D-11): the window export (b)
at `k = 1, 2` gives the bootstrap member BF (F1) (`BSMembers.MemF1`) with the constants `C0_k, C1_k` of `K`, and
the bound without the factor 2. The pointwise shell norms `N̄_l, M̄_l` of the flux data lemma belong to WP-24. -/
def SA_F1_statement (K : SAConsts) : Prop :=
  ∀ (B : BSData) (KB : BSConsts) (τ' : ℝ) (N2 : Fin 3 → ℝ),
    (∀ k : Fin 3, (k : ℕ) ≠ 0 → KB.C0 k = K.C0of N2 HOdat k ∧ KB.C1 k = K.C1of N2 HOdat k) →
    (∀ k : Fin 3, ∀ τa T : ℝ, Window B.τ₁ τ' τa T →
      (∫ τ in τa..τa + T, XA B k τ) ≤ K.C0of N2 HOdat k + K.C1of N2 HOdat k * T) →
    ∀ τ ∈ Icc B.τ₁ τ', MemF1 B KB τ ∧
      ∀ k : ℕ, k = 1 ∨ k = 2 → ∀ τa T : ℝ, B.τ₁ ≤ τa → 0 ≤ T → τa + T ≤ τ →
        (∫ τ'' in τa..(τa + T), ∫ s in Real.log 28..Real.log 350,
            Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer (k + 2) (B.vA τ'') s ^ 2)
          ≤ KB.C0 k + KB.C1 k * T

/-! ### Closed arithmetic (kind a) -/

/-- The display values of `Ê` (`SA:139`, `\EhV`). -/
def Ehdisp : Fin 3 → ℝ := ![1.2004e-6, 1.0442e-4, 0.056789]

/-- **The values, as closed arithmetic** (kind (a); to be proved by `norm_num` with bounds of `√`, `ln`, `rpow` in
WP-23a; checked in exact rationals by `writeup/lean_wp/WP23S/tools/extract_sa.py`, `consts_sa.json` `leaf`):

1. at `0 ≤ N̄² ≤ N2sup` (the supersolution, `UC` `supersolution.N2`): `Ê ≤ (1.2004e-6, 1.0442e-4, 0.056789)`,
   `C0_{0,1} ≤ (1.1328e-6, 1.6626e-4)`, `C1_{0,1} ≤ (1.5226e-9, 5.5258e-8)` (`SA:139`, `LU:193`);
2. at `0 ≤ N̄² ≤ 4N₂^ref`: `C0₂ ≤ 116.3593`, `C1₂ ≤ 0.2605999` (`SA:328`);
3. `N2sup ≤ 4N₂^ref` (`UC` `supersolution.N2_le_4N2ref`);
4. B2′ strictly (`SA:331`, `bootstrap_v44.tex:39`): `S^v_0(Ê) + sup_core|d| < 0.0153`,
   `S^v_1(Ê) + sup_core|Dd| + sup|χ^add_1| < 0.6`, `sup_{[28,60]}U + S^v_0(Ê) < 0.11`,
   `p sup_{[28,60]}U + S^v_1(Ê) < 0.52`; Lemma A:lem:z1 `S^v_1(2Ê) < 0.148` (`SA:106`);
5. the ramp box (`SA:99`): `s_{I1} + U(28) + sup|d| + sup|χ^add_0| < 0.05`, `s_{I1} + sup|d| + sup|χ^add_0| < 1/50`,
   `M₁^ver(28 + 2⁻¹⁹)/28 + sup|Dd| + sup|χ^add_1| < 0.52`, and the same plus `pU(28)` `< 0.52`. -/
def SA_leaf_statement : Prop :=
  (∀ N2 : Fin 3 → ℝ, (∀ k, 0 ≤ N2 k) → (∀ k, N2 k ≤ N2sup k) →
    (∀ j, SAlit.EhVec N2 HOdat j ≤ Ehdisp j) ∧
    SAlit.C0of N2 HOdat 0 ≤ 1.1328e-6 ∧ SAlit.C0of N2 HOdat 1 ≤ 1.6626e-4 ∧
    SAlit.C1of N2 HOdat 0 ≤ 1.5226e-9 ∧ SAlit.C1of N2 HOdat 1 ≤ 5.5258e-8) ∧
  (∀ N2 : Fin 3 → ℝ, (∀ k, 0 ≤ N2 k) → (∀ k, N2 k ≤ 4 * N2ref k) →
    SAlit.C0of N2 HOdat 2 ≤ 116.3593 ∧ SAlit.C1of N2 HOdat 2 ≤ 0.2605999) ∧
  (∀ k, N2sup k ≤ 4 * N2ref k) ∧
  S0core Ehdisp + dCore 0 < 0.0153 ∧
  S1core Ehdisp + dCore 1 + chiC1 < 0.6 ∧
  cU * alpha1 * (60 : ℝ) ^ pExp + S0core Ehdisp < 0.11 ∧
  pExp * (cU * alpha1 * (60 : ℝ) ^ pExp) + S1core Ehdisp < 0.52 ∧
  S1core (fun j => 2 * Ehdisp j) < 0.148 ∧
  sI1 + cU * alpha1 * (28 : ℝ) ^ pExp + dRamp 0 + chiRamp 0 < 1 / 20 ∧
  sI1 + dRamp 0 + chiRamp 0 < 1 / 50 ∧
  M1ver * (28 + ws19) / 28 + dRamp 1 + chiRamp 1 < 52 / 100 ∧
  M1ver * (28 + ws19) / 28 + dRamp 1 + chiRamp 1 + pExp * (cU * alpha1 * (28 : ℝ) ^ pExp) < 52 / 100

/-! ### Fully parenthesised statements (for the reviewer; R_K6 §6) -/

set_option pp.parens true in
#print SA_level_statement
set_option pp.parens true in
#print SA_int_statement
set_option pp.parens true in
#print SA_lemmaD_statement
set_option pp.parens true in
#print SA_coreSobolev_statement
set_option pp.parens true in
#print SA_theorem_statement
set_option pp.parens true in
#print SA_rampBox_statement
set_option pp.parens true in
#print SA_F1_statement
set_option pp.parens true in
#print SA_leaf_statement
set_option pp.parens true in
#print SAHyp
set_option pp.parens true in
#print RampChart
set_option pp.parens true in
#print ChartIdAt
set_option pp.parens true in
#print SAConsts.EhVec
set_option pp.parens true in
#print SAConsts.C1of

end CWFlow.Hairclip.Step3.SA
