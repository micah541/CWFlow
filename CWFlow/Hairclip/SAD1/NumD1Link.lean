import CWFlow.Hairclip.SAD1.NumD1
import CWFlow.Hairclip.SAD1.Xi3
import CWFlow.Hairclip.SAD1.ChartTrue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# NUMD1: links from the `NumD1` field functions to the (D1) objects of `SAD1/`

Records `writeup/lean_wp/NUMD1/` (`LOG.md` lists, per field, which link is proved here and which is owed).

What the fields bound, and what is proved here:

* **F1** (`NumFab`): the fields are stated on Lean's own `coefA, coefA1, coefA2, Coef.coefA3`, `coefB, coefB1,
  coefC4, Coef.coefB3` (the derivative chain is `LemmaO.hasDerivAt_coefA` … `Coef.hasDerivAt_coefC4`). No link needed.
* **Basis on the ramp** `s = sR t = ln 14 + t ln 2`, `t ∈ [0, 1]` (`eta_sR`, …): `η = S(t)`, `η′ = S′/ln 2`, `η″ = S″/ln²2`,
  `η‴ = S‴/ln³2` (`t ∈ (0, 1)`), hence `DR_1_0 = rem₁ = 2ηη′` (`Cut.rem1`), `DR_2_0 = rem₂` (`Cut.rem2`),
  `DR_1_1 = rem₁′ − rem₁`, `DR_2_1 = rem₂′ − rem₂`, `DR_3_0 = ∂³(η²) − 3∂²(η²) + 3∂(η²)`, with the derivatives
  `HasDerivAt Cut.rem1` (everywhere) and `HasDerivAt Cut.rem2` (off `Cut.brk`) proved (`hasDerivAt_rem1`,
  `hasDerivAt_rem2`); `rhoR = (η²)″ − 10(η²)′`; `dS2/ln 2 = rem₁`. **Outer** `s = sO t = ln 350 + t ln 2`: the same with
  `η = 1 − S(t)` (`DO_1_0`, `DO_2_0`, `DO_3_0`, `rhoO`).
* **Young / T3 forms** (`prof_DR_eq`, `prof_DO_eq`): `Σc|D[m,0]| = t³ Σc|D3[m,0]|`, `S = t³(10 − 15t + 6t²)`;
  `Σc|Do[1,0]| = (1−t)³ Σc|Do3[1,0]|`, `1 − S = (1−t)³(1 + 3t + 6t²)`; so the Young field is `(Σc|D|/S)²εω…` on `(0, 1]`
  (`rampYoung_ratio`) and the T3 field is `(Σc|Do|/(1 − S))²εω` on `[0, 1)` (`outerT3_ratio`).
* **Weights** (`yR_eq_exp`, `epsOm_sR`, `W2_eq_wW`): `yR t = e^{sR t}`, `SA.epsOm s = epsOmY (e^s)`, `W2 = wW` on `[0, 30.25]`.
* **The table hypothesis of the conversion lemma** (`tab_of_field`, `rampTab_link`, `rampQ_link`, `rampYoung_link`):
  any field `∀ t ∈ [0,1], g t · convY (yR t) M ≤ lit` gives, for every weight `F` with `F y ≤ g(log(y/14)/ln 2)` on
  `[14, 28]`, exactly the hypothesis `F y · y^(2M−1)/wW(y + yShift) ≤ tab M` of `Conv.ConvRampStatementT`.
* **Majorisation by the literal list** (`prof_major`): if the true coefficients come in the same keys with
  `|c_true| ≤ c_lit` entry by entry, `|Σ c_true D| ≤ prof D l`. **Owed** (no Lean object yet): the true coefficient lists
  of the (D1) ramp/outer classes (jets of `A_i` × table rationals, U3/U7) and the proofs `|c_true| ≤ c_lit` from `NumFab`
  and `SA/Consts`; see `LOG.md`.
* **F5** (`sliver_link`, `sliver_link_tip`): the four `NumSliver` fields give the sliver hypothesis of
  `Conv.ConvRampStatementT` (`i ≤ 3`, `σ ∈ [14 − eR, 28 + 2⁻¹⁹]`, shift `c = −σ_tip`), using `ζ = 1` on `[16.25, 57]`.
* **F6** (`Rforc_split`): `UEq.Rforc = (non-ε part) + RepsF α`; `I_int` closed form (`I_int_eq`). **Owed**: the
  assembly `F2_j ≤ (r₀′p^j√I_int + √Feps2_j)²` (Minkowski + the non-ε bound) feeding `LevelBound.forcing_le`.
* **F7** (`Uprof_abs_le`): `|U(α, y)| ≤ U(α₁, y)` for `|α| ≤ α₁`, `y ≥ 0`.
* **F3, F2 `frm`/`infl` beyond `tab_of_field`, F4 class sups**: the zone coefficient and the outer class weights are
  not Lean objects yet; owed (`LOG.md`).
-/

open Set Real Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.NumD1

open LemmaO (sstep sstep1 sstep2 sPoly sPoly1 sPoly2 clamp01)

/-! ### Ramp and outer `s`-coordinates -/

/-- `s = ln 14 + t ln 2` (ramp). -/
def sR (t : ℝ) : ℝ := Real.log 14 + t * Real.log 2
/-- `s = ln 350 + t ln 2` (outer annulus). -/
def sO (t : ℝ) : ℝ := Real.log 350 + t * Real.log 2

theorem L2pos : 0 < Real.log 2 := Cut.log2_pos

theorem tin_sR (t : ℝ) : Cut.tin (sR t) = t := by
  unfold Cut.tin sR; rw [div_eq_iff L2pos.ne']; ring

theorem tout_sO (t : ℝ) : Cut.tout (sO t) = t := by
  unfold Cut.tout sO; rw [div_eq_iff L2pos.ne']; ring

theorem log28_lt_log350 : Real.log 28 < Real.log 350 := Real.log_lt_log (by norm_num) (by norm_num)
theorem log25_gt_log2 : Real.log 2 < Real.log 350 - Real.log 14 := by
  rw [← Real.log_div (by norm_num) (by norm_num)]; exact Real.log_lt_log (by norm_num) (by norm_num)

theorem tout_sR_neg {t : ℝ} (ht : t ≤ 1) : Cut.tout (sR t) < 0 := by
  unfold Cut.tout sR
  have h28 := Cut.log28_eq
  have := log28_lt_log350
  refine div_neg_of_neg_of_pos ?_ L2pos
  nlinarith [L2pos]

theorem tin_sO_gt {t : ℝ} (ht : 0 ≤ t) : 1 < Cut.tin (sO t) := by
  unfold Cut.tin sO
  rw [lt_div_iff₀ L2pos, one_mul]
  have := log25_gt_log2
  nlinarith [L2pos]

theorem sstep_mem {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) :
    sstep t = sPoly t ∧ sstep1 t = sPoly1 t ∧ sstep2 t = sPoly2 t := by
  have e := LemmaO.clamp01_of_mem h.1 h.2
  exact ⟨by rw [sstep, e], by rw [sstep1, e], by rw [sstep2, e]⟩

theorem sstep3_mem {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 1) : Cut.sstep3 t = Cut.sPoly3 t := by
  simp [Cut.sstep3, Set.indicator_of_mem h]

theorem sstep3_neg {t : ℝ} (h : t < 0) : Cut.sstep3 t = 0 := by
  simp [Cut.sstep3, Set.indicator_of_notMem (fun hm : t ∈ Ioo (0 : ℝ) 1 => absurd hm.1 (not_lt.2 h.le))]

theorem sstep3_gt {t : ℝ} (h : 1 < t) : Cut.sstep3 t = 0 := by
  simp [Cut.sstep3, Set.indicator_of_notMem (fun hm : t ∈ Ioo (0 : ℝ) 1 => absurd hm.2 (not_lt.2 h.le))]

/-! ### The cutoff jets on the ramp and the outer annulus -/

/-- On the ramp: `η = S(t)`, `η′ = S′(t)/ln 2`, `η″ = S″(t)/ln²2` at `s = sR t`, `t ∈ [0, 1]`. -/
theorem eta_sR {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) :
    Cut.eta (sR t) = sPoly t ∧ Cut.eta1 (sR t) = sPoly1 t / Real.log 2 ∧
      Cut.eta2 (sR t) = sPoly2 t / Real.log 2 ^ 2 := by
  obtain ⟨a0, a1, a2⟩ := sstep_mem h
  have b := (tout_sR_neg h.2).le
  refine ⟨?_, ?_, ?_⟩
  · simp only [Cut.eta, tin_sR, a0, Cut.sstep_le_zero b]; ring
  · simp only [Cut.eta1, tin_sR, a0, a1, Cut.sstep_le_zero b, Cut.sstep1_le_zero b]; ring
  · simp only [Cut.eta2, tin_sR, a0, a1, a2, Cut.sstep_le_zero b, Cut.sstep1_le_zero b, Cut.sstep2_le_zero b]; ring

/-- On the ramp: `η‴ = S‴(t)/ln³2`, `t ∈ (0, 1)`. -/
theorem eta3_sR {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 1) : Cut.eta3 (sR t) = Cut.sPoly3 t / Real.log 2 ^ 3 := by
  obtain ⟨a0, a1, a2⟩ := sstep_mem (Ioo_subset_Icc_self h)
  have b := tout_sR_neg h.2.le
  simp only [Cut.eta3, tin_sR, a0, a1, a2, sstep3_mem h, sstep3_neg b, Cut.sstep_le_zero b.le,
    Cut.sstep1_le_zero b.le, Cut.sstep2_le_zero b.le]; ring

/-- On the outer annulus: `η = 1 − S(t)`, `η′ = −S′/ln 2`, `η″ = −S″/ln²2` at `s = sO t`, `t ∈ [0, 1]`. -/
theorem eta_sO {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) :
    Cut.eta (sO t) = 1 - sPoly t ∧ Cut.eta1 (sO t) = -(sPoly1 t / Real.log 2) ∧
      Cut.eta2 (sO t) = -(sPoly2 t / Real.log 2 ^ 2) := by
  obtain ⟨a0, a1, a2⟩ := sstep_mem h
  have b := (tin_sO_gt h.1).le
  refine ⟨?_, ?_, ?_⟩
  · simp only [Cut.eta, tout_sO, a0, Cut.sstep_ge_one b]; ring
  · simp only [Cut.eta1, tout_sO, a0, a1, Cut.sstep_ge_one b, Cut.sstep1_ge_one b]; ring
  · simp only [Cut.eta2, tout_sO, a0, a1, a2, Cut.sstep_ge_one b, Cut.sstep1_ge_one b, Cut.sstep2_ge_one b]; ring

/-- On the outer annulus: `η‴ = −S‴/ln³2`, `t ∈ (0, 1)`. -/
theorem eta3_sO {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 1) : Cut.eta3 (sO t) = -(Cut.sPoly3 t / Real.log 2 ^ 3) := by
  obtain ⟨a0, a1, a2⟩ := sstep_mem (Ioo_subset_Icc_self h)
  have b := tin_sO_gt h.1.le
  simp only [Cut.eta3, tout_sO, a0, a1, a2, sstep3_mem h, sstep3_gt b, Cut.sstep_ge_one b.le,
    Cut.sstep1_ge_one b.le, Cut.sstep2_ge_one b.le]; ring

/-! ### Derivatives of `rem₁`, `rem₂` -/

/-- `rem₁′ = 2η′² + 2ηη″` (everywhere). -/
theorem hasDerivAt_rem1 (s : ℝ) :
    HasDerivAt Cut.rem1 (2 * Cut.eta1 s ^ 2 + 2 * Cut.eta s * Cut.eta2 s) s := by
  have h := ((Cut.hasDerivAt_eta s).const_mul 2).mul (Cut.hasDerivAt_eta1 s)
  have e : Cut.rem1 = fun s => 2 * Cut.eta s * Cut.eta1 s := by funext x; rfl
  rw [e]; exact h.congr_deriv (by ring)

/-- `rem₂′ = −4η′² − 4ηη″ + 6η′η″ + 2ηη‴` (off `brk`). -/
theorem hasDerivAt_rem2 {s : ℝ} (hs : s ∉ Cut.brk) :
    HasDerivAt Cut.rem2 (-4 * Cut.eta1 s ^ 2 - 4 * Cut.eta s * Cut.eta2 s + 6 * Cut.eta1 s * Cut.eta2 s
      + 2 * Cut.eta s * Cut.eta3 s) s := by
  have e0 := Cut.hasDerivAt_eta s; have e1 := Cut.hasDerivAt_eta1 s; have e2 := Cut.hasDerivAt_eta2 hs
  have h := ((((e0.const_mul (-4)).mul e1).add ((e1.pow 2).const_mul 2)).add ((e0.const_mul 2).mul e2))
  have e : Cut.rem2 = fun s => -4 * Cut.eta s * Cut.eta1 s + 2 * Cut.eta1 s ^ 2 + 2 * Cut.eta s * Cut.eta2 s := by
    funext x; rfl
  rw [e]; refine h.congr_deriv ?_
  simp only [Nat.cast_ofNat]; ring

theorem sR_not_mem_brk {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 1) : sR t ∉ Cut.brk := by
  have h28 := Cut.log28_eq; have h700 := Cut.log700_eq; have := log28_lt_log350
  have a : Real.log 14 < sR t := by unfold sR; nlinarith [L2pos, h.1]
  have b : sR t < Real.log 28 := by unfold sR; nlinarith [L2pos, h.2]
  simp only [Cut.brk, Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨a.ne', b.ne, ?_, ?_⟩ <;> intro e <;> linarith [L2pos]

theorem sO_not_mem_brk {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 1) : sO t ∉ Cut.brk := by
  have h28 := Cut.log28_eq; have h700 := Cut.log700_eq; have := log28_lt_log350
  have h14 : Real.log 14 < Real.log 28 := Real.log_lt_log (by norm_num) (by norm_num)
  have a : Real.log 350 < sO t := by unfold sO; nlinarith [L2pos, h.1]
  have b : sO t < Real.log 700 := by unfold sO; nlinarith [L2pos, h.2]
  simp only [Cut.brk, Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨?_, ?_, a.ne', b.ne⟩ <;> intro e <;> linarith [L2pos]

/-! ### The basis is the cutoff calculus of `SAD1/Cutoff.lean` -/

theorem DR_1_0_eq {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : DR_1_0 t = Cut.rem1 (sR t) := by
  obtain ⟨e0, e1, -⟩ := eta_sR h
  simp only [Cut.rem1, e0, e1, DR_1_0, sPoly, sPoly1]; field_simp; ring

theorem DR_2_0_eq {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : DR_2_0 t = Cut.rem2 (sR t) := by
  obtain ⟨e0, e1, e2⟩ := eta_sR h
  simp only [Cut.rem2, e0, e1, e2, DR_2_0, sPoly, sPoly1, sPoly2]; field_simp; ring

/-- `DR_1_1 = rem₁′ − rem₁` (with `hasDerivAt_rem1`). -/
theorem DR_1_1_eq {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) :
    DR_1_1 t = (2 * Cut.eta1 (sR t) ^ 2 + 2 * Cut.eta (sR t) * Cut.eta2 (sR t)) - Cut.rem1 (sR t) := by
  obtain ⟨e0, e1, e2⟩ := eta_sR h
  simp only [Cut.rem1, e0, e1, e2, DR_1_1, sPoly, sPoly1, sPoly2]; field_simp; ring

/-- `DR_2_1 = rem₂′ − rem₂` on `(0, 1)` (with `hasDerivAt_rem2`). -/
theorem DR_2_1_eq {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 1) :
    DR_2_1 t = (-4 * Cut.eta1 (sR t) ^ 2 - 4 * Cut.eta (sR t) * Cut.eta2 (sR t)
      + 6 * Cut.eta1 (sR t) * Cut.eta2 (sR t) + 2 * Cut.eta (sR t) * Cut.eta3 (sR t)) - Cut.rem2 (sR t) := by
  obtain ⟨e0, e1, e2⟩ := eta_sR (Ioo_subset_Icc_self h)
  simp only [Cut.rem2, e0, e1, e2, eta3_sR h, DR_2_1, sPoly, sPoly1, sPoly2, Cut.sPoly3]; field_simp; ring

/-- `DR_3_0 = rem₃ = ∂³(η²) − 3∂²(η²) + 3∂(η²)` on `(0, 1)`. -/
theorem DR_3_0_eq {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 1) :
    DR_3_0 t = (6 * Cut.eta1 (sR t) * Cut.eta2 (sR t) + 2 * Cut.eta (sR t) * Cut.eta3 (sR t))
      - 3 * (2 * Cut.eta1 (sR t) ^ 2 + 2 * Cut.eta (sR t) * Cut.eta2 (sR t)) + 3 * Cut.rem1 (sR t) := by
  obtain ⟨e0, e1, e2⟩ := eta_sR (Ioo_subset_Icc_self h)
  simp only [Cut.rem1, e0, e1, e2, eta3_sR h, DR_3_0, sPoly, sPoly1, sPoly2, Cut.sPoly3]; field_simp; ring

theorem rhoR_eq {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) :
    rhoR t = (2 * Cut.eta1 (sR t) ^ 2 + 2 * Cut.eta (sR t) * Cut.eta2 (sR t)) - 10 * Cut.rem1 (sR t) := by
  obtain ⟨e0, e1, e2⟩ := eta_sR h
  simp only [Cut.rem1, e0, e1, e2, rhoR, sPoly, sPoly1, sPoly2]; field_simp; ring

theorem dS2_eq {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : dS2 t / Real.log 2 = Cut.rem1 (sR t) := by
  obtain ⟨e0, e1, -⟩ := eta_sR h
  simp only [Cut.rem1, e0, e1, dS2, sPoly, sPoly1]; field_simp; ring

theorem DO_1_0_eq {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : DO_1_0 t = Cut.rem1 (sO t) := by
  obtain ⟨e0, e1, -⟩ := eta_sO h
  simp only [Cut.rem1, e0, e1, DO_1_0, sPoly, sPoly1]; field_simp; ring

theorem DO_2_0_eq {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : DO_2_0 t = Cut.rem2 (sO t) := by
  obtain ⟨e0, e1, e2⟩ := eta_sO h
  simp only [Cut.rem2, e0, e1, e2, DO_2_0, sPoly, sPoly1, sPoly2]; field_simp; ring

theorem DO_3_0_eq {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 1) :
    DO_3_0 t = (6 * Cut.eta1 (sO t) * Cut.eta2 (sO t) + 2 * Cut.eta (sO t) * Cut.eta3 (sO t))
      - 3 * (2 * Cut.eta1 (sO t) ^ 2 + 2 * Cut.eta (sO t) * Cut.eta2 (sO t)) + 3 * Cut.rem1 (sO t) := by
  obtain ⟨e0, e1, e2⟩ := eta_sO (Ioo_subset_Icc_self h)
  simp only [Cut.rem1, e0, e1, e2, eta3_sO h, DO_3_0, sPoly, sPoly1, sPoly2, Cut.sPoly3]; field_simp; ring

theorem rhoO_eq {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) :
    rhoO t = (2 * Cut.eta1 (sO t) ^ 2 + 2 * Cut.eta (sO t) * Cut.eta2 (sO t)) - 10 * Cut.rem1 (sO t) := by
  obtain ⟨e0, e1, e2⟩ := eta_sO h
  simp only [Cut.rem1, e0, e1, e2, rhoO, sPoly, sPoly1, sPoly2]; field_simp; ring

/-- `HF`'s integrand is `4εω η_o′²` (`η_o′ = Cut.eta1` on the outer annulus). -/
theorem HF_eq {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) :
    4 * epsOmY (yO t) * (sPoly1 t / Real.log 2) ^ 2 = 4 * epsOmY (yO t) * Cut.eta1 (sO t) ^ 2 := by
  rw [(eta_sO h).2.1]; ring

/-! ### Young / T3 forms -/

theorem DR_eq_t3 (t : ℝ) : DR 1 0 t = t ^ 3 * D3R 1 0 t ∧ DR 2 0 t = t ^ 3 * D3R 2 0 t := by
  constructor <;> simp only [DR, D3R, DR_1_0, D3R_1_0, DR_2_0, D3R_2_0] <;> ring

theorem DO_eq_t3 (t : ℝ) : DO 1 0 t = (1 - t) ^ 3 * DO3 1 0 t := by
  simp only [DO, DO3, DO_1_0, DO3_1_0]; ring

theorem sPoly_eq (t : ℝ) : sPoly t = t ^ 3 * (10 - 15 * t + 6 * t ^ 2) := by unfold sPoly; ring
theorem one_sub_sPoly_eq (t : ℝ) : 1 - sPoly t = (1 - t) ^ 3 * (1 + 3 * t + 6 * t ^ 2) := by unfold sPoly; ring

/-- `Σc|D[m,0]| = t³ Σc|D3[m,0]|` for lists with keys in `{(1,0), (2,0)}`, `t ≥ 0`. -/
theorem prof_DR_eq {l : Comps} (hl : ∀ c ∈ l, (c.1 = 1 ∧ c.2.1 = 0) ∨ (c.1 = 2 ∧ c.2.1 = 0)) {t : ℝ} (ht : 0 ≤ t) :
    prof DR l t = t ^ 3 * prof D3R l t := by
  induction l with
  | nil => simp [prof]
  | cons c l ih =>
    have hc := hl c (by simp)
    have ih' := ih fun c' hc' => hl c' (by simp [hc'])
    simp only [prof, List.map_cons, List.sum_cons] at ih' ⊢
    rw [ih', mul_add]
    have h3 : 0 ≤ t ^ 3 := pow_nonneg ht 3
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · rw [(DR_eq_t3 t).1, abs_mul, abs_of_nonneg h3]; ring
    · rw [(DR_eq_t3 t).2, abs_mul, abs_of_nonneg h3]; ring

/-- `Σc|Do[1,0]| = (1−t)³ Σc|Do3[1,0]|` for lists with keys `(1,0)`, `t ≤ 1`. -/
theorem prof_DO_eq {l : Comps} (hl : ∀ c ∈ l, c.1 = 1 ∧ c.2.1 = 0) {t : ℝ} (ht : t ≤ 1) :
    prof DO l t = (1 - t) ^ 3 * prof DO3 l t := by
  induction l with
  | nil => simp [prof]
  | cons c l ih =>
    have hc := hl c (by simp)
    have ih' := ih fun c' hc' => hl c' (by simp [hc'])
    simp only [prof, List.map_cons, List.sum_cons] at ih' ⊢
    rw [ih', mul_add, hc.1, hc.2, DO_eq_t3, abs_mul, abs_of_nonneg (pow_nonneg (by linarith) 3)]; ring

/-- The Young field is `((Σc|D|)/S)²·εω·y^(2M−1)/W` (the `w²/Θ` of the chain) on `(0, 1]`. -/
theorem rampYoung_ratio {l : Comps} (hl : ∀ c ∈ l, (c.1 = 1 ∧ c.2.1 = 0) ∨ (c.1 = 2 ∧ c.2.1 = 0)) {M : ℕ} {lit : ℝ}
    (h : RampYoung l M lit) : ∀ t ∈ Ioc (0 : ℝ) 1,
      (prof DR l t / sPoly t) ^ 2 * epsOmY (yR t) * convY (yR t) M ≤ lit := by
  intro t ht
  have hq : 0 < 10 - 15 * t + 6 * t ^ 2 := by nlinarith [ht.1, ht.2]
  have e : prof DR l t / sPoly t = prof D3R l t / (10 - 15 * t + 6 * t ^ 2) := by
    rw [prof_DR_eq hl ht.1.le, sPoly_eq, mul_div_mul_left _ _ (pow_ne_zero 3 ht.1.ne')]
  rw [e]; exact h t (Ioc_subset_Icc_self ht)

/-- The T3 field is `((Σc|Do|)/(1 − S))²·εω` on `[0, 1)`. -/
theorem outerT3_ratio {l : Comps} (hl : ∀ c ∈ l, c.1 = 1 ∧ c.2.1 = 0) {lit : ℝ} (h : OuterT3 l lit) :
    ∀ t ∈ Ico (0 : ℝ) 1, (prof DO l t / (1 - sPoly t)) ^ 2 * epsOmY (yO t) ≤ lit := by
  intro t ht
  have h1 : 0 < 1 - t := by linarith [ht.2]
  have e : prof DO l t / (1 - sPoly t) = prof DO3 l t / (1 + 3 * t + 6 * t ^ 2) := by
    rw [prof_DO_eq hl ht.2.le, one_sub_sPoly_eq, mul_div_mul_left _ _ (pow_ne_zero 3 h1.ne')]
  rw [e]; exact h t (Ico_subset_Icc_self ht)

/-! ### Weights -/

theorem yR_eq_exp (t : ℝ) : yR t = Real.exp (sR t) := by
  rw [yR, sR, Real.exp_add, Real.exp_log (by norm_num)]

theorem yO_eq_exp (t : ℝ) : yO t = Real.exp (sO t) := by
  rw [yO, sO, Real.exp_add, Real.exp_log (by norm_num)]

theorem epsOm_eq (s : ℝ) : epsOm s = epsOmY (Real.exp s) := by
  unfold epsOm epsOmY
  rw [show -(4 * s) = -((4 : ℕ) * s) by norm_num, Real.exp_neg, Real.exp_nat_mul]

theorem epsOm_sR (t : ℝ) : epsOm (sR t) = epsOmY (yR t) := by rw [epsOm_eq, yR_eq_exp]

theorem om_eq (s : ℝ) : Cut.om s = 28 / Real.exp s := by
  unfold Cut.om; rw [Real.exp_neg, div_eq_mul_inv]

/-- `W2 = wW` on `[0, 30.25]` (`ψ = 2 log(1 + x²)` there, `DefsCutoff.psi_eq_log`). -/
theorem W2_eq_wW {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 30.25) : W2 x = wW x := by
  rw [wW, psi_eq_log h0 h1, W2, show 2 * Real.log (1 + x ^ 2) = ((2 : ℕ) : ℝ) * Real.log (1 + x ^ 2) by norm_num,
    Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity)]

/-! ### The table hypothesis of the conversion lemma -/

/-- `t(y) = log(y/14)/ln 2`, the inverse of `yR`. -/
def tOfR (y : ℝ) : ℝ := Real.log (y / 14) / Real.log 2

theorem yR_tOfR {y : ℝ} (hy : 0 < y) : yR (tOfR y) = y := by
  rw [yR, tOfR, div_mul_cancel₀ _ L2pos.ne', Real.exp_log (by positivity)]; ring

theorem tOfR_mem {y : ℝ} (hy : y ∈ Icc (14 : ℝ) 28) : tOfR y ∈ Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ Real.log (y / 14) := Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith [hy.1])
  have h1 : Real.log (y / 14) ≤ Real.log 2 := Real.log_le_log (by linarith [hy.1]) (by linarith [hy.2])
  exact ⟨div_nonneg h0 L2pos.le, (div_le_one L2pos).2 h1⟩

/-- **Field ⇒ conversion-table hypothesis.** A field `∀ t ∈ [0,1], g t·y^(2M−1)/W(y + yShift) ≤ lit` (`y = 14·2^t`)
gives, for any weight `F` with `F y ≤ g(t(y))` on `[14, 28]`, the hypothesis
`F y·y^(2M−1)/wW(y + yShift) ≤ lit` of `Conv.ConvRampStatementT` (with `tab M = lit`). -/
theorem tab_of_field {g : ℝ → ℝ} {M : ℕ} {lit : ℝ} (hg : ∀ t ∈ Icc (0 : ℝ) 1, g t * convY (yR t) M ≤ lit)
    {F : ℝ → ℝ} (hF : ∀ y ∈ Icc (14 : ℝ) 28, F y ≤ g (tOfR y)) :
    ∀ y ∈ Icc (14 : ℝ) 28, F y * y ^ (2 * (M : ℤ) - 1) / wW (y + yShift) ≤ lit := by
  intro y hy
  have hy0 : 0 < y := by linarith [hy.1]
  have hsh : yShift = 22490776515 / 10000000000 := rfl
  have hW : W2 (y + yShift) = wW (y + yShift) := W2_eq_wW (by rw [hsh]; linarith) (by rw [hsh]; norm_num; linarith [hy.2])
  have hpos : 0 ≤ y ^ (2 * (M : ℤ) - 1) / wW (y + yShift) :=
    div_nonneg (zpow_nonneg hy0.le _) (Real.exp_pos _).le
  have := hg (tOfR y) (tOfR_mem hy)
  rw [convY, yR_tOfR hy0, hW] at this
  calc F y * y ^ (2 * (M : ℤ) - 1) / wW (y + yShift) = F y * (y ^ (2 * (M : ℤ) - 1) / wW (y + yShift)) := by ring
    _ ≤ g (tOfR y) * (y ^ (2 * (M : ℤ) - 1) / wW (y + yShift)) := mul_le_mul_of_nonneg_right (hF y hy) hpos
    _ ≤ lit := this

theorem rampTab_link {l : Comps} {M : ℕ} {lit : ℝ} (h : RampTab l M lit) {F : ℝ → ℝ}
    (hF : ∀ y ∈ Icc (14 : ℝ) 28, F y ≤ prof DR l (tOfR y) * epsOmY y) :
    ∀ y ∈ Icc (14 : ℝ) 28, F y * y ^ (2 * (M : ℤ) - 1) / wW (y + yShift) ≤ lit :=
  tab_of_field (g := fun t => prof DR l t * epsOmY (yR t)) h fun y hy => by
    simpa only [yR_tOfR (by linarith [hy.1] : (0 : ℝ) < y)] using hF y hy

theorem rampQ_link {l : Comps} {Ghat YC : ℝ} {M : ℕ} {lit : ℝ} (h : RampQ l Ghat YC M lit) {F : ℝ → ℝ}
    (hF : ∀ y ∈ Icc (14 : ℝ) 28, F y ≤ prof DR l (tOfR y) * epsOmY y
      + (Ghat * (epsOmY y * sPoly (tOfR y) ^ 2) + YC * (epsOmY y * |rhoR (tOfR y)| / 2))) :
    ∀ y ∈ Icc (14 : ℝ) 28, F y * y ^ (2 * (M : ℤ) - 1) / wW (y + yShift) ≤ lit :=
  tab_of_field (g := fun t => prof DR l t * epsOmY (yR t)
      + (Ghat * (epsOmY (yR t) * sPoly t ^ 2) + YC * (epsOmY (yR t) * |rhoR t| / 2))) h fun y hy => by
    simpa only [yR_tOfR (by linarith [hy.1] : (0 : ℝ) < y)] using hF y hy

theorem rampYoung_link {l : Comps} {M : ℕ} {lit : ℝ} (h : RampYoung l M lit) {F : ℝ → ℝ}
    (hF : ∀ y ∈ Icc (14 : ℝ) 28, F y ≤ (prof D3R l (tOfR y) / (10 - 15 * tOfR y + 6 * tOfR y ^ 2)) ^ 2 * epsOmY y) :
    ∀ y ∈ Icc (14 : ℝ) 28, F y * y ^ (2 * (M : ℤ) - 1) / wW (y + yShift) ≤ lit :=
  tab_of_field (g := fun t => (prof D3R l t / (10 - 15 * t + 6 * t ^ 2)) ^ 2 * epsOmY (yR t)) h fun y hy => by
    simpa only [yR_tOfR (by linarith [hy.1] : (0 : ℝ) < y)] using hF y hy

/-! ### Majorisation by the literal coefficient list -/

/-- If the true coefficients `lt` come in the same keys as the literal list `l` and `|c_true| ≤ c_lit` entry by entry,
then `|Σ c_true·B| ≤ prof B l`. -/
theorem prof_major (B : ℕ → ℕ → ℝ → ℝ) {lt l : Comps}
    (h : List.Forall₂ (fun a e => a.1 = e.1 ∧ a.2.1 = e.2.1 ∧ |a.2.2| ≤ e.2.2) lt l) (t : ℝ) :
    |(lt.map fun c => c.2.2 * B c.1 c.2.1 t).sum| ≤ prof B l t := by
  induction h with
  | nil => simp [prof]
  | @cons a e lt l hae _ ih =>
    obtain ⟨h1, h2, h3⟩ := hae
    simp only [prof, List.map_cons, List.sum_cons] at ih ⊢
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul, h1, h2]
    exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)

/-! ### F5: the sliver hypothesis of the conversion lemma -/

/-- The four sliver literals. -/
def Glit : ℕ → ℝ
  | 0 => 1.9538373523638e-14
  | 1 => 1.1862371793419e-9
  | 2 => 5.4012672378048e-5
  | 3 => 1.6394134304207e0
  | _ => 0

theorem sDer_one_of_far {c σ : ℝ} (i : ℕ) (hσ : 0 < σ) (h1 : 16.25 < σ + c) (h2 : σ + c < 57) :
    sDer i (fun σ' => (Step3.zeta (σ' + c))⁻¹) (Real.log σ) = if i = 0 then 1 else 0 := by
  unfold sDer
  have hc : Continuous fun s : ℝ => Real.exp s + c := by fun_prop
  have hx : Real.exp (Real.log σ) + c = σ + c := by rw [Real.exp_log hσ]
  have ev1 : ∀ᶠ s in 𝓝 (Real.log σ), (16.25 : ℝ) < Real.exp s + c :=
    continuousAt_const.eventually_lt hc.continuousAt (by rw [hx]; exact h1)
  have ev2 : ∀ᶠ s in 𝓝 (Real.log σ), Real.exp s + c < 57 :=
    hc.continuousAt.eventually_lt continuousAt_const (by rw [hx]; exact h2)
  have hev : (fun s => (Step3.zeta (Real.exp s + c))⁻¹) =ᶠ[𝓝 (Real.log σ)] fun _ => (1 : ℝ) := by
    filter_upwards [ev1, ev2] with s a b
    rw [zeta_Z1 ⟨a.le, b.le⟩, inv_one]
  rw [hev.iteratedDeriv_eq i, iteratedDeriv_const]

/-- **F5 ⇒ the sliver hypothesis of `Conv.ConvRampStatementT`**, for every shift `X0lo ≤ c ≤ 26` and `i ≤ 3`, on the
whole chart range `σ ∈ [14 − eR, 28 + 2⁻¹⁹]` (`ζ = 1` beyond the certified domain). -/
theorem sliver_link (h : NumSliver) {c : ℝ} (hc0 : X0lo ≤ c) (hc1 : c ≤ 26) :
    ∀ i : ℕ, i ≤ 3 → ∀ σ ∈ Icc (14 - eR) (28 + ws19),
      |sDer i (fun σ' => (Step3.zeta (σ' + c))⁻¹) (Real.log σ) - (if i = 0 then 1 else 0)| ≤ Glit i := by
  intro i hi σ hσ
  have heR : eR ≤ 1 := by norm_num [eR]
  have hws : ws19 ≤ 1 := by norm_num [ws19]
  have hX : (2 : ℝ) ≤ X0lo := by norm_num [X0lo]
  by_cases hs : σ ≤ 16.25 - X0lo
  · have hm : σ ∈ Icc (14 - eR) (16.25 - X0lo) := ⟨hσ.1, hs⟩
    interval_cases i
    · simpa [Glit] using h.G0 c hc0 σ hm
    · simpa [Glit] using h.G1 c hc0 σ hm
    · simpa [Glit] using h.G2 c hc0 σ hm
    · simpa [Glit] using h.G3 c hc0 σ hm
  · replace hs := not_le.mp hs
    have hσ0 : 0 < σ := by linarith [hσ.1]
    rw [sDer_one_of_far i hσ0 (by linarith) (by linarith [hσ.2]), sub_self, abs_zero]
    interval_cases i <;> norm_num [Glit]

/-- `sliver_link` at the true chart shift `c = −σ_tip` (`TR.TipEncl`). -/
theorem sliver_link_tip (h : NumSliver) {S : Shrinker} (hT : TR.TipEncl S) :
    ∀ i : ℕ, i ≤ 3 → ∀ σ ∈ Icc (14 - eR) (28 + ws19),
      |sDer i (fun σ' => (Step3.zeta (σ' + -S.sigmaTip))⁻¹) (Real.log σ) - (if i = 0 then 1 else 0)| ≤ Glit i :=
  sliver_link h (le_trans (by norm_num [X0lo, TR.tipLo]) hT.1) (hT.2.trans (by norm_num [TR.tipHi]))

/-! ### F6, F7 -/

/-- `UEq.Rforc` = its non-`ε` part + `RepsF (α(τ))`. -/
theorem Rforc_split (B : BSData) (cθ τ s : ℝ) :
    Rforc B cθ τ s = (-(cU * deriv B.alpha τ * Real.exp s ^ pExp) - cOf (B.a τ) (B.b τ) cθ s * deriv (Usl B τ) s)
      + RepsF (B.alpha τ) s := by
  unfold Rforc RepsF; rfl

/-- `I_int = 28∫₁₄⁷⁰⁰ y^{2p−2} dy = 28(700^{2p−1} − 14^{2p−1})/(2p − 1)` (the export's closed form). -/
theorem I_int_eq : 28 * (∫ y in (14 : ℝ)..700, y ^ (2 * pExp - 2))
    = 28 * ((700 ^ (2 * pExp - 1) - 14 ^ (2 * pExp - 1)) / (2 * pExp - 1)) := by
  have hr : (-1 : ℝ) < 2 * pExp - 2 := by norm_num [pExp]
  rw [integral_rpow (Or.inl hr)]
  congr 2 <;> ring_nf

/-- F7 use: `|U(α, y)| ≤ U(α₁, y)` for `|α| ≤ α₁`, `y ≥ 0`. -/
theorem Uprof_abs_le {α y : ℝ} (hα : |α| ≤ alpha1) (hy : 0 ≤ y) : |Uprof α y| ≤ Uprof alpha1 y := by
  unfold Uprof
  have hc : (0 : ℝ) ≤ cU := by norm_num [cU]
  have hp : 0 ≤ y ^ pExp := Real.rpow_nonneg hy _
  rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα hc) hp

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.NumD1.tab_of_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tab_of_field
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.NumD1.sliver_link_tip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sliver_link_tip
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.NumD1.DR_3_0_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms DR_3_0_eq
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.NumD1.DR_2_1_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms DR_2_1_eq
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.NumD1.hasDerivAt_rem2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasDerivAt_rem2
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.NumD1.DO_3_0_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms DO_3_0_eq
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.NumD1.prof_major' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms prof_major
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.NumD1.rampYoung_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rampYoung_ratio
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.NumD1.outerT3_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms outerT3_ratio
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.NumD1.rampQ_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rampQ_link
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.NumD1.I_int_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms I_int_eq
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.NumD1.Rforc_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rforc_split
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.NumD1.Uprof_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Uprof_abs_le
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.NumD1.HF_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HF_eq

end CWFlow.Hairclip.Step3.SA.D1.NumD1
