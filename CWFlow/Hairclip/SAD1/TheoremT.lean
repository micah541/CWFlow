import CWFlow.Hairclip.SAD1.LevelAtT

/-!
# Theorem A:thm:A in the **true reading**: `CoreChartT`, `SA_rampBoxT_statement`, `SA_theorem_statementT`
(REVIEW_CONV2 F-1)

Records `writeup/lean_wp/TRUE_READ/`. `SA/Hyp.lean`, `SA/Statement.lean`, `SAD1/LevelAtT.lean` are **unchanged**.
**New statements; to be reviewed** (`#print`s at the end, recorded in `TRUE_READ/logs/`). The statement texts are
checked against `SA/Statement.lean` by `TRUE_READ/tools/check_thmT.py` (only the listed replacements differ).

* `CoreChartC c`: `CoreChart` (`SA/Hyp.lean`) at chart shift `c` (`ChartIdC c … (dProfC D α c)`, tip-chart point
  `σ + c < 60`); `coreChartC_yShift_iff` (`Iff.rfl`). `CoreChartT S := CoreChartC (−σ_tip)`, the reading that
  `n1_chart.py` certifies (`n1_chart_fin13v4c.json` `core`, `X0` ball `2.2490776515 ∪ −STIP`).
* `SA_rampBoxT_statement`: `SA_rampBox_statement` with `DProfFactsC (−σ_tip)`, `RampChartC (−σ_tip)` and the
  verifier's ramp sups on `x ∈ [14 − 2⁻¹⁹, 28 + 2⁻¹⁹] − σ_tip` (`x = σ + c`). Statement only.
* `SA_theorem_statementT K`: `SA_theorem_statement K` with `SAHypT` for `SAHyp` and, in conjunct (c)-chart,
  `CoreChartT` for `CoreChart` **and the factor `σ = x + σ_tip` for `y = x − yShift`** (see below). Conjuncts (a),
  (b), (c)-core are character for character those of `SA_theorem_statement`.
* `SA_theorem_statementT_of_level`: from `SA_level_statementT K` (+ the sign facts of `SA_theorem_abT`) and the
  (c)-chart part `SA_coreChartT_statement K` (open), `SA_theorem_statementT K`; i.e. (a), (b), (c)-core are proved
  (`SA_theorem_abT`, `SA_theorem_coreT`), (c)-chart is the only open conjunct.

**Why the (c)-chart factor changes.** Through `ChartIdC c` the chart gives, at `x = σ + c`,
`σ w″(x) = z^A_1(Y(σ)) − Dd_c(σ) − χ^add_1(σ)`, so the derivable bound is `σ|w″(x)| ≤ S^v_1 + sup|Dd| + sup|χ₁|`
with `σ = x − c = x + σ_tip`. `y = x − yShift` exceeds `σ` when `−σ_tip > yShift` (allowed by `TipEncl`, by at most
`tipHi − yShift = 1.95·10⁻¹¹`), and then the old conclusion with the same right side does not follow from the
hypotheses. The bridge lemmas give the old form (`chart_oldForm_of_le`, when `−σ_tip ≤ yShift`, e.g. under the
conditioned enclosure of `s1_tight/ext_tip`, REVIEW_CONV2 F-8) and the form with a factor `1 + 10⁻¹²` in general
(`yOf_le_tip`), which is what member B2′ (`BSMembers.MemB2.s1`) consumes (`memB2_s1_of_thmT`).

**Consumers** (grep of all `.lean` under `CWFlow/`, 27 Nov): no Lean declaration uses `SA_theorem_statement`,
`SA_rampBox_statement` or `CoreChart`; `SAHyp` is used only by the (D1) proof files (true-reading copies:
`UEqT`, `EnergyIdT`, `LevelBoundT`, `JetsR`, `LevelAtT`) and `SAProof/ThmAB.lean` (superseded by `LevelAt(T)`).
The planned consumers (bootstrap closure, WP-24) must take the `…T` forms; see `TRUE_READ/LOG.md`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1

open TR Conv

/-! ### The core chart at chart shift `c` -/

/-- **The chart on (A)'s core at chart shift `c`** (`CoreChart` with `x = σ + c`: the identity `ChartIdC c` with
`d_c`, required where the tip-chart point `σ + c` is interior, `σ + c < 60`). Literals `eC`, `chiC0`, `chiC1` as
in `CoreChart` (`n1_chart_fin13v4c.json` `core`). -/
def CoreChartC (c : ℝ) (D : SlowData) (B : BSData) (τ : ℝ) : Prop :=
  ∃ W : ChartW, ∀ σ ∈ Icc (28 : ℝ) 60,
    |W.Y σ - σ| ≤ eC ∧ (σ + c < XS → ChartIdC c (B.vA τ) (B.w D τ) (dProfC D (B.alpha τ) c) W σ) ∧
      |W.χ 0 σ| ≤ chiC0 ∧ |W.χ 1 σ| ≤ chiC1

set_option pp.parens true in
#print CoreChartC

/-- At `c = yShift`, `CoreChartC` is `CoreChart` (the Lean reading). -/
theorem coreChartC_yShift_iff (D : SlowData) (B : BSData) (τ : ℝ) : CoreChartC yShift D B τ ↔ CoreChart D B τ :=
  Iff.rfl

/-- **The core chart in the true reading** (`c = −σ_tip`). -/
def CoreChartT (S : Shrinker) (D : SlowData) (B : BSData) (τ : ℝ) : Prop := CoreChartC (-S.sigmaTip) D B τ

set_option pp.parens true in
#print CoreChartT

/-! ### Theorem (d), true reading (statement only) -/

/-- **Theorem A:thm:A (d), true reading**: `SA_rampBox_statement` with the `d` tables and the ramp chart at
`c = −σ_tip` and the verifier's ramp sups `|w′| ≤ s_{I1}`, `|w″| ≤ M₁^ver/28` on `x ∈ [14 − 2⁻¹⁹, 28 + 2⁻¹⁹] − σ_tip`
(the tip-chart points `σ + c` of the ramp chart range). Not proved here. -/
def SA_rampBoxT_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ : ℝ),
    ContDiffOn ℝ 2 (fun s => B.f τ (Real.exp s)) (Icc (Real.log 14) (Real.log 700)) →
    700 ≤ B.Ymax τ → |B.alpha τ| ≤ alpha1 → DProfFactsC (-S.sigmaTip) D → RampChartC (-S.sigmaTip) D B τ →
    (∀ x ∈ Icc (14 - ws19 + -S.sigmaTip) (28 + ws19 + -S.sigmaTip),
      |deriv (B.w D τ) x| ≤ sI1 ∧ |iteratedDeriv 2 (B.w D τ) x| ≤ M1ver / 28) →
    ∀ y ∈ Icc (14 : ℝ) 28, BoxAtStrict B (1 / 20) (52 / 100) (1 / 50) (52 / 100) τ y

set_option pp.parens true in
#print SA_rampBoxT_statement

/-! ### Theorem (a)–(c), true reading -/

/-- **Theorem A:thm:A, (a)–(c), true reading**: `SA_theorem_statement K` with `SAHypT` for `SAHyp`, and in (c)-chart
`CoreChartT` for `CoreChart` and `σ = x + σ_tip` for `y = x − yShift` (module doc). -/
def SA_theorem_statementT (K : SAConsts) : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHypT S D B τ' N2 →
    (∀ j : Fin 3, shellE (B.vA B.τ₁) j 14 60 ≤ H2thr j) →
    (∀ j : Fin 3, shellE (B.vA B.τ₁) j 60 700 ≤ H2fthr j) →
    (∀ j : Fin 3, ∀ τ ∈ Icc B.τ₁ τ', EA B j τ ≤ K.EhVec N2 HOdat j) ∧
    (∀ k : Fin 3, IntervalIntegrable (XA B k) volume B.τ₁ τ' ∧
      ∀ τa T : ℝ, Window B.τ₁ τ' τa T →
        (∫ τ in τa..τa + T, XA B k τ) ≤ K.C0of N2 HOdat k + K.C1of N2 HOdat k * T) ∧
    (∀ τ ∈ Icc B.τ₁ τ', ∀ y ∈ Icc (28 : ℝ) 60,
      |B.vA τ y| ≤ S0core (K.EhVec N2 HOdat) ∧ |sDer 1 (B.vA τ) (Real.log y)| ≤ S1core (K.EhVec N2 HOdat)) ∧
    (∀ τ ∈ Icc B.τ₁ τ', CoreChartT S D B τ → ∀ x ∈ Icc (34.25 : ℝ) 60,
      (x + S.sigmaTip) * |wD2 (B.w D τ) x| ≤ S1core (K.EhVec N2 HOdat) + dCore 1 + chiC1)

set_option pp.parens true in
#print SA_theorem_statementT

/-- **The open conjunct (c)-chart, true reading**, given (a): for data satisfying `SAHypT` with `E^A_j ≤ Ê_j`,
the core chart gives `σ|w″(x)| ≤ S^v_1(Ê) + sup_core|Dd| + sup|χ^add_1|` on `x ∈ [34.25, 60]`, `σ = x + σ_tip`. -/
def SA_coreChartT_statement (K : SAConsts) : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHypT S D B τ' N2 →
    (∀ j : Fin 3, ∀ τ ∈ Icc B.τ₁ τ', EA B j τ ≤ K.EhVec N2 HOdat j) →
    ∀ τ ∈ Icc B.τ₁ τ', CoreChartT S D B τ → ∀ x ∈ Icc (34.25 : ℝ) 60,
      (x + S.sigmaTip) * |wD2 (B.w D τ) x| ≤ S1core (K.EhVec N2 HOdat) + dCore 1 + chiC1

set_option pp.parens true in
#print SA_coreChartT_statement

/-- **Theorem (a), (b), (c)-core, true reading**: the first three conjuncts of `SA_theorem_statementT K` from
`SA_level_statementT K` (`SA_theorem_abT`, `SA_theorem_coreT`). -/
theorem SA_theorem_abcT (K : SAConsts) (hgp : ∀ j, 0 < K.gp j) (hG : ∀ i l, 0 ≤ K.Gh i l)
    (hkap : ∀ i l, 0 ≤ K.kap i l) (hF : ∀ j, 0 ≤ K.F2 j) (hlev : SA_level_statementT K) :
    ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHypT S D B τ' N2 →
      (∀ j : Fin 3, shellE (B.vA B.τ₁) j 14 60 ≤ H2thr j) →
      (∀ j : Fin 3, shellE (B.vA B.τ₁) j 60 700 ≤ H2fthr j) →
      (∀ j : Fin 3, ∀ τ ∈ Icc B.τ₁ τ', EA B j τ ≤ K.EhVec N2 HOdat j) ∧
      (∀ k : Fin 3, IntervalIntegrable (XA B k) volume B.τ₁ τ' ∧
        ∀ τa T : ℝ, Window B.τ₁ τ' τa T →
          (∫ τ in τa..τa + T, XA B k τ) ≤ K.C0of N2 HOdat k + K.C1of N2 HOdat k * T) ∧
      (∀ τ ∈ Icc B.τ₁ τ', ∀ y ∈ Icc (28 : ℝ) 60,
        |B.vA τ y| ≤ S0core (K.EhVec N2 HOdat) ∧ |sDer 1 (B.vA τ) (Real.log y)| ≤ S1core (K.EhVec N2 HOdat)) := by
  intro S D B τ' N2 hH h14 h60
  obtain ⟨ha, hb⟩ := SA_theorem_abT K hgp hG hkap hF hlev S D B τ' N2 hH h14 h60
  exact ⟨ha, hb, SA_theorem_coreT K hH ha⟩

/-- **Theorem A:thm:A, true reading, from (D1) and the (c)-chart part.** -/
theorem SA_theorem_statementT_of_level (K : SAConsts) (hgp : ∀ j, 0 < K.gp j) (hG : ∀ i l, 0 ≤ K.Gh i l)
    (hkap : ∀ i l, 0 ≤ K.kap i l) (hF : ∀ j, 0 ≤ K.F2 j) (hlev : SA_level_statementT K)
    (hchart : SA_coreChartT_statement K) : SA_theorem_statementT K := by
  intro S D B τ' N2 hH h14 h60
  obtain ⟨ha, hb, hc⟩ := SA_theorem_abcT K hgp hG hkap hF hlev S D B τ' N2 hH h14 h60
  exact ⟨ha, hb, hc, hchart S D B τ' N2 hH ha⟩

/-! ### Bridges to the consumers -/

/-- The factor between the verifier variable `y = x − yShift` and the true chart variable `σ = x + σ_tip`. -/
def kapY : ℝ := 1 / 10 ^ 12

/-- `y ≤ (1 + 10⁻¹²) σ` on `x ≥ 34.25` under the tip enclosure (`tipHi − yShift = 1.95·10⁻¹¹ ≤ 32·10⁻¹²`). -/
theorem yOf_le_tip {S : Shrinker} (ht : TipEncl S) {x : ℝ} (hx : 34.25 ≤ x) :
    yOf x ≤ (1 + kapY) * (x + S.sigmaTip) := by
  obtain ⟨_, h2⟩ := ht
  have htH : tipHi ≤ 9 / 4 := by norm_num [tipHi]
  have htY : tipHi - yShift ≤ 32 * kapY := by norm_num [tipHi, yShift, kapY]
  have hx' : (137 : ℝ) / 4 ≤ x := by norm_num at hx ⊢; linarith
  have hk : (0 : ℝ) ≤ kapY * (x + S.sigmaTip - 32) := mul_nonneg (by norm_num [kapY]) (by linarith)
  have e : (1 + kapY) * (x + S.sigmaTip) = x + S.sigmaTip + kapY * (x + S.sigmaTip - 32) + 32 * kapY := by ring
  rw [e, yOf]
  linarith

/-- When `−σ_tip ≤ yShift`, the true-reading (c)-chart bound gives the Lean-reading form (`y ≤ σ`). -/
theorem chart_oldForm_of_le {S : Shrinker} (hle : -S.sigmaTip ≤ yShift) {w : ℝ → ℝ} {R x : ℝ}
    (h : (x + S.sigmaTip) * |w x| ≤ R) : yOf x * |w x| ≤ R :=
  le_trans (mul_le_mul_of_nonneg_right (by rw [yOf]; linarith) (abs_nonneg _)) h

/-- **Bridge to member B2′ (`MemB2.s1`)**: `SA_theorem_statementT`, the true-reading core chart at `τ` and the leaf
`(1 + 10⁻¹²)(S^v_1(Ê) + sup_core|Dd| + sup|χ^add_1|) ≤ 0.6` give `y|w″| ≤ 0.6` on `x ∈ [34.25, 60]`. -/
theorem memB2_s1_of_thmT {K : SAConsts} (hT : SA_theorem_statementT K) {S : Shrinker} {D : SlowData}
    {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ} (hH : SAHypT S D B τ' N2)
    (h14 : ∀ j : Fin 3, shellE (B.vA B.τ₁) j 14 60 ≤ H2thr j)
    (h60 : ∀ j : Fin 3, shellE (B.vA B.τ₁) j 60 700 ≤ H2fthr j) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ')
    (hcc : CoreChartT S D B τ) (hleaf : (1 + kapY) * (S1core (K.EhVec N2 HOdat) + dCore 1 + chiC1) ≤ 0.6) :
    ∀ x ∈ Icc (34.25 : ℝ) 60, yOf x * |wD2 (B.w D τ) x| ≤ 0.6 := by
  intro x hx
  have h := (hT S D B τ' N2 hH h14 h60).2.2.2 τ hτ hcc x hx
  have hy := yOf_le_tip hH.tip hx.1
  have hk : (0 : ℝ) ≤ 1 + kapY := by norm_num [kapY]
  calc yOf x * |wD2 (B.w D τ) x| ≤ (1 + kapY) * (x + S.sigmaTip) * |wD2 (B.w D τ) x| :=
        mul_le_mul_of_nonneg_right hy (abs_nonneg _)
    _ = (1 + kapY) * ((x + S.sigmaTip) * |wD2 (B.w D τ) x|) := by ring
    _ ≤ (1 + kapY) * (S1core (K.EhVec N2 HOdat) + dCore 1 + chiC1) := mul_le_mul_of_nonneg_left h hk
    _ ≤ 0.6 := hleaf

/-- The bridge has exactly the type of the field `MemB2.s1` (type check only). -/
example {K : SAConsts} (hT : SA_theorem_statementT K) {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ}
    {N2 : Fin 3 → ℝ} {KB : BSConsts} (hH : SAHypT S D B τ' N2)
    (h14 : ∀ j : Fin 3, shellE (B.vA B.τ₁) j 14 60 ≤ H2thr j)
    (h60 : ∀ j : Fin 3, shellE (B.vA B.τ₁) j 60 700 ≤ H2fthr j) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ')
    (hcc : CoreChartT S D B τ) (hleaf : (1 + kapY) * (S1core (K.EhVec N2 HOdat) + dCore 1 + chiC1) ≤ 0.6)
    (m : MemB2 D B KB τ) : MemB2 D B KB τ :=
  { m with s1 := memB2_s1_of_thmT hT hH h14 h60 hτ hcc hleaf }

/-- **Bridge, core-sup part** (members B2′ `s0`/`f0`/`f1` and Lemma A:lem:z1 consume these): the (c)-core conjunct of
`SA_theorem_statementT` at `τ`, as stated (no shift enters). -/
theorem coreSup_of_thmT {K : SAConsts} (hT : SA_theorem_statementT K) {S : Shrinker} {D : SlowData}
    {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ} (hH : SAHypT S D B τ' N2)
    (h14 : ∀ j : Fin 3, shellE (B.vA B.τ₁) j 14 60 ≤ H2thr j)
    (h60 : ∀ j : Fin 3, shellE (B.vA B.τ₁) j 60 700 ≤ H2fthr j) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    ∀ y ∈ Icc (28 : ℝ) 60,
      |B.vA τ y| ≤ S0core (K.EhVec N2 HOdat) ∧ |sDer 1 (B.vA τ) (Real.log y)| ≤ S1core (K.EhVec N2 HOdat) :=
  (hT S D B τ' N2 hH h14 h60).2.2.1 τ hτ

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.coreChartC_yShift_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms coreChartC_yShift_iff
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.SA_theorem_abcT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SA_theorem_abcT
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.SA_theorem_statementT_of_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SA_theorem_statementT_of_level
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.yOf_le_tip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms yOf_le_tip
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.chart_oldForm_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chart_oldForm_of_le
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.memB2_s1_of_thmT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms memB2_s1_of_thmT
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.coreSup_of_thmT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms coreSup_of_thmT

end CWFlow.Hairclip.Step3.SA.D1
