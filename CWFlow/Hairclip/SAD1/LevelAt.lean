import CWFlow.Hairclip.SAD1.Jets
import CWFlow.Hairclip.SAProof.CoreSobolev
import CWFlow.Hairclip.SAProof.LeafCore

/-!
# WP-23a unit U1: the per-level target `SA_level_at K j`, and Theorem A:thm:A (a), (b), (c)-core from it

Design `writeup/lean_wp/WP23a_DESIGN/DESIGN_D1.md` §4 ("Per-level statements"). **New statement file; to be
reviewed** (its `#print` is at the end and recorded in `lean_wp/WP23a_L/L_LOG.md`). The RC1-reviewed
`SA/Statement.lean` is unchanged.

* `SA_level_at K j`: the body of `SA_level_statement K` for one level `j` (verbatim, `j` fixed outside);
  `SA_level_statement_iff`: `SA_level_statement K ↔ ∀ j, SA_level_at K j` (one line each way).
* `SA_theorem_ab_upto`: conclusions (a) and (b) of `SA_theorem_statement` for the levels `≤ k`, from `SA_level_at K i`
  for `i ≤ k` **only** (so levels 0, 1 can be consumed before level 2 exists), under exactly the hypotheses of
  `SA_theorem_statement` (`SAHyp` and the two shell data bounds). Finding F-1 of `WP23a_REPORT.md` is closed here:
  `hcont` is `Jets.EA_continuousOn`, `hdat` is `Jets.EA_datum_split` plus the shell bounds, and `N̄² ≥ 0` follows
  from `SAHyp.outer` (`outerL2 ≥ 0`), so no extra hypothesis is left.
* `SA_theorem_core_upto`: the core-sup part of (c) at levels 0, 1 (`|v_A| ≤ S^v_0(Ê)`, `|z^A_1| ≤ S^v_1(Ê)`) from
  (a) at levels 0, 1, 2 — F-2 closed by `Jets.core_contDiffOn`, `Jets.core_energy_le`. The chart part of (c)
  (`CoreChart`) is not treated.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1

/-- **(D1) at one level `j`** (the body of `SA_level_statement`, `SA/Statement.lean`, with `j` fixed). -/
def SA_level_at (K : SAConsts) (j : Fin 3) : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHyp S D B τ' N2 →
    ∃ (E' 𝔰 : ℝ → ℝ),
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

theorem SA_level_statement_iff (K : SAConsts) : SA_level_statement K ↔ ∀ j, SA_level_at K j :=
  ⟨fun h j S D B τ' N2 hH => h S D B τ' N2 hH j, fun h S D B τ' N2 hH j => h j S D B τ' N2 hH⟩

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

/-- **Reduction of `SA_level_at` to the inequality.** The regularity conjuncts are discharged by U1 with
`E′ = EAd` (`EA_hasDerivAt`, `EAd_intervalIntegrable`, `XA_intervalIntegrable`); what is left is a source `𝔰` and
(D1) with this `E′`, the damped bound and (D2). -/
theorem SA_level_at_of_D1 (K : SAConsts) (j : Fin 3)
    (h : ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHyp S D B τ' N2 →
      ∃ 𝔰 : ℝ → ℝ, IntervalIntegrable 𝔰 volume B.τ₁ τ' ∧ (∀ τ ∈ Icc B.τ₁ τ', 0 ≤ 𝔰 τ) ∧
        (∀ τ ∈ Ioo B.τ₁ τ',
          EAd B τ' j τ + K.gp j * EA B j τ + rExp j * ac * XA B j τ
            ≤ 𝔰 τ + 2 * √(EA B j τ) * √(K.F2 j) + coupOf K.Gh (fun i => EA B i τ) j + ohOf K.kap N2 j) ∧
        (∀ τ ∈ Icc B.τ₁ τ', damped (K.gp j) 𝔰 B.τ₁ τ ≤ K.Dsrc j) ∧
        (∀ τa T : ℝ, Window B.τ₁ τ' τa T → (∫ τ in τa..τa + T, 𝔰 τ) ≤ K.Dsrc j + K.Ds j * T)) :
    SA_level_at K j := by
  intro S D B τ' N2 hH
  obtain ⟨𝔰, hs, hs0, hD1, hdamp, hwin⟩ := h S D B τ' N2 hH
  exact ⟨EAd B τ' j, 𝔰, fun τ hτ => EA_hasDerivAt hH j hτ, EAd_intervalIntegrable hH j,
    XA_intervalIntegrable hH j, hs, hs0, hD1, hdamp, hwin⟩


theorem outerL2_nonneg (v : ℝ → ℝ) (k : ℕ) : 0 ≤ outerL2 v k := by
  unfold outerL2
  exact intervalIntegral.integral_nonneg (Real.log_le_log (by norm_num) (by norm_num)) fun s _ => sq_nonneg _

/-- `N̄² ≥ 0` from H-O2′ (`SAHyp.outer`). -/
theorem N2_nonneg (hH : SAHyp S D B τ' N2) (k : Fin 3) : 0 ≤ N2 k :=
  (outerL2_nonneg _ _).trans (hH.outer B.τ₁ (left_mem_Icc.2 hH.le) k)

/-- The datum `E^A_j(τ₁) ≤ H_{2,j} + H^f_{2,j}` (`SA:312`) from the two shell bounds (F-1 (ii)). -/
theorem EA_datum (hH : SAHyp S D B τ' N2)
    (h14 : ∀ j : Fin 3, shellE (B.vA B.τ₁) j 14 60 ≤ H2thr j)
    (h60 : ∀ j : Fin 3, shellE (B.vA B.τ₁) j 60 700 ≤ H2fthr j) (j : Fin 3) : EA B j B.τ₁ ≤ HOdat j := by
  have := EA_datum_split hH (left_mem_Icc.2 hH.le) j
  unfold HOdat; linarith [h14 j, h60 j]

/-- One level of (a), from `SA_level_at K j` (the proof of `SAProof.level_bound`, with F-1 discharged). -/
theorem level_bound_at (K : SAConsts) (hgp : ∀ j, 0 < K.gp j) (hG : ∀ i l, 0 ≤ K.Gh i l)
    (hkap : ∀ i l, 0 ≤ K.kap i l) (hF : ∀ j, 0 ≤ K.F2 j) {j : Fin 3} (hlev : SA_level_at K j)
    (hH : SAHyp S D B τ' N2) (hdat : ∀ j, EA B j B.τ₁ ≤ HOdat j)
    (hlow : ∀ i : Fin 3, i < j → ∀ τ ∈ Icc B.τ₁ τ', EA B i τ ≤ K.EhVec N2 HOdat i) :
    ∀ τ ∈ Icc B.τ₁ τ', EA B j τ ≤ K.EhVec N2 HOdat j := by
  obtain ⟨E', 𝔰, hd, hi, _hX, hs, _hs0, hD1, hdamp, _hwin⟩ := hlev S D B τ' N2 hH
  have hN := N2_nonneg hH
  have hcont := EA_continuousOn hH
  have hle := hH.le
  have h1 : B.τ₁ ∈ Icc B.τ₁ τ' := left_mem_Icc.mpr hle
  have hEhlow : ∀ i : Fin 3, i < j → 0 ≤ K.EhVec N2 HOdat i := fun i hi =>
    (EA_nonneg B i _).trans (hlow i hi _ h1)
  have hchat : 0 ≤ coupOf K.Gh (K.EhVec N2 HOdat) j := by
    unfold coupOf
    refine Finset.sum_nonneg fun k _ => ?_
    split_ifs with hk
    · exact mul_nonneg (mul_nonneg (hG j k) (by unfold e28; positivity)) (hEhlow k hk)
    · exact le_rfl
  have hoh : 0 ≤ ohOf K.kap N2 j := Finset.sum_nonneg fun k _ => mul_nonneg (hkap j k) (hN k)
  have hqc : ContinuousOn (fun τ => coupOf K.Gh (fun i => EA B i τ) j + ohOf K.kap N2 j) (Icc B.τ₁ τ') := by
    unfold coupOf
    refine ContinuousOn.add ?_ continuousOn_const
    refine continuousOn_finsetSum _ fun k _ => ?_
    by_cases hk : k < j
    · simp only [hk, if_true]; exact continuousOn_const.mul (hcont k)
    · simp only [hk, if_false]; exact continuousOn_const
  have hq : IntervalIntegrable (fun τ => coupOf K.Gh (fun i => EA B i τ) j + ohOf K.kap N2 j) volume B.τ₁ τ' :=
    hqc.intervalIntegrable_of_Icc hle
  intro τ hτ
  have h := SA_int_holds B.τ₁ τ' (EA B j) E' 𝔰 (fun τ => coupOf K.Gh (fun i => EA B i τ) j + ohOf K.kap N2 j)
    (K.gp j) (K.F2 j) (K.Dsrc j) (coupOf K.Gh (K.EhVec N2 HOdat) j) (ohOf K.kap N2 j) (HOdat j) hle (hgp j)
    (hF j) (by linarith) (hcont j) hd hi (fun τ _ => EA_nonneg B j τ) hs hq
    (fun τ hτ => by
      have h1 := hD1 τ hτ
      have h2 : 0 ≤ rExp j * ac * XA B j τ := mul_nonneg (rExp_ac_pos j).le (XA_nonneg B j τ)
      linarith)
    (fun τ hτ => by
      have := coupOf_le (E := fun i => EA B i τ) (Eh := K.EhVec N2 HOdat) (k := j) hG
        (fun i hi => hlow i hi τ hτ)
      linarith)
    hdamp (hdat j) τ hτ
  rw [EhVec_eq_step]
  convert h using 3

/-- **Theorem A:thm:A (a), (b) for the levels `≤ k`, from `SA_level_at K i`, `i ≤ k`**, under the hypotheses of
`SA_theorem_statement` only (F-1 closed). -/
theorem SA_theorem_ab_upto (K : SAConsts) (hgp : ∀ j, 0 < K.gp j) (hG : ∀ i l, 0 ≤ K.Gh i l)
    (hkap : ∀ i l, 0 ≤ K.kap i l) (hF : ∀ j, 0 ≤ K.F2 j) (k : Fin 3)
    (hlev : ∀ i : Fin 3, i ≤ k → SA_level_at K i) :
    ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHyp S D B τ' N2 →
      (∀ j : Fin 3, shellE (B.vA B.τ₁) j 14 60 ≤ H2thr j) →
      (∀ j : Fin 3, shellE (B.vA B.τ₁) j 60 700 ≤ H2fthr j) →
      (∀ j : Fin 3, j ≤ k → ∀ τ ∈ Icc B.τ₁ τ', EA B j τ ≤ K.EhVec N2 HOdat j) ∧
      (∀ i : Fin 3, i ≤ k → IntervalIntegrable (XA B i) volume B.τ₁ τ' ∧
        ∀ τa T : ℝ, Window B.τ₁ τ' τa T →
          (∫ τ in τa..τa + T, XA B i τ) ≤ K.C0of N2 HOdat i + K.C1of N2 HOdat i * T) := by
  intro S D B τ' N2 hH h14 h60
  have hdat := EA_datum hH h14 h60
  have L : ∀ j : Fin 3, j ≤ k → (∀ i : Fin 3, i < j → ∀ τ ∈ Icc B.τ₁ τ', EA B i τ ≤ K.EhVec N2 HOdat i) →
      ∀ τ ∈ Icc B.τ₁ τ', EA B j τ ≤ K.EhVec N2 HOdat j := fun j hj hlow =>
    level_bound_at K hgp hG hkap hF (hlev j hj) hH hdat hlow
  have ha : ∀ j : Fin 3, j ≤ k → ∀ τ ∈ Icc B.τ₁ τ', EA B j τ ≤ K.EhVec N2 HOdat j := by
    intro j hj
    have hk0 : (0 : Fin 3) ≤ k := Fin.zero_le _
    have a0 := L 0 hk0 (fun i hi => by simp at hi)
    fin_cases j
    · exact a0
    · exact L 1 hj (fun i hi => by fin_cases i; exacts [a0, absurd hi (by decide), absurd hi (by decide)])
    · have hk1 : (1 : Fin 3) ≤ k := le_trans (by decide) hj
      have a1 := L 1 hk1 (fun i hi => by fin_cases i; exacts [a0, absurd hi (by decide), absurd hi (by decide)])
      exact L 2 hj (fun i hi => by fin_cases i; exacts [a0, a1, absurd hi (by decide)])
  refine ⟨ha, fun i hi => ?_⟩
  obtain ⟨E', 𝔰, hd, hint, hX, hs, _hs0, hD1, _hdamp, hwin⟩ := hlev i hi S D B τ' N2 hH
  refine ⟨hX, fun τa T hW => ?_⟩
  have hle := hH.le
  have hcont := EA_continuousOn hH
  have h := SA_lemmaD_holds B.τ₁ τ' (fun l => EA B l) (fun l => if l = i then E' else fun _ => 0) (XA B i) 𝔰 i
    K.Gh K.kap N2 (K.EhVec N2 HOdat) (K.gp i) (rExp i) ac (K.F2 i) (K.Dsrc i) (K.Ds i) hle (hgp i)
    (by fin_cases i <;> norm_num [rExp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons])
    (by unfold ac; positivity) (hF i) hG (hcont i) (by simpa using hd) (by simpa using hint)
    (fun τ _ => EA_nonneg B i τ) (fun l => (hcont l).intervalIntegrable_of_Icc hle) hX hs
    (fun τ hτ => by simpa using hD1 τ hτ) hwin (fun l hl τ hτ => ha l (le_trans hl hi) τ hτ) τa T hW
  unfold SAConsts.C0of SAConsts.C1of
  convert h using 2

/-! ### Theorem (c), core-sup part -/

theorem ellCore_pos : 0 < ellCore := Real.log_pos (by norm_num)

theorem S0core_mono {E E' : Fin 3 → ℝ} (h0 : ∀ j, 0 ≤ E j) (h : ∀ j, E j ≤ E' j) : S0core E ≤ S0core E' := by
  have hl := ellCore_pos
  have a0 := h0 0; have a1 := h0 1; have b0 := h 0; have b1 := h 1
  unfold S0core
  refine Real.sqrt_le_sqrt ?_
  refine add_le_add (div_le_div_of_nonneg_right (by linarith) hl.le) ?_
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
  exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)

theorem S1core_mono {E E' : Fin 3 → ℝ} (h0 : ∀ j, 0 ≤ E j) (h : ∀ j, E j ≤ E' j) : S1core E ≤ S1core E' := by
  have hl := ellCore_pos
  have a1 := h0 1; have a2 := h0 2; have b1 := h 1; have b2 := h 2
  unfold S1core
  refine Real.sqrt_le_sqrt ?_
  refine add_le_add (div_le_div_of_nonneg_right (by linarith) hl.le) ?_
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
  exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)

/-- **Theorem A:thm:A (c), core-sup part** (`SA:108, 331`): from (a) at levels `0, 1, 2`,
`|v_A| ≤ S^v_0(Ê)` and `|z^A_1| ≤ S^v_1(Ê)` on `[28, 60]` (F-2 closed by `core_contDiffOn`, `core_energy_le`). -/
theorem SA_theorem_core (K : SAConsts) (hH : SAHyp S D B τ' N2)
    (ha : ∀ j : Fin 3, ∀ τ ∈ Icc B.τ₁ τ', EA B j τ ≤ K.EhVec N2 HOdat j) :
    ∀ τ ∈ Icc B.τ₁ τ', ∀ y ∈ Icc (28 : ℝ) 60,
      |B.vA τ y| ≤ S0core (K.EhVec N2 HOdat) ∧ |sDer 1 (B.vA τ) (Real.log y)| ≤ S1core (K.EhVec N2 HOdat) := by
  intro τ hτ y hy
  have hc := SA_coreSobolev_holds (B.vA τ) (fun j => EA B j τ) (core_contDiffOn hH hτ)
    (fun j => core_energy_le hH hτ j) y hy
  have h0 : ∀ j, 0 ≤ EA B j τ := fun j => EA_nonneg B j τ
  exact ⟨hc.1.trans (S0core_mono h0 fun j => ha j τ hτ), hc.2.trans (S1core_mono h0 fun j => ha j τ hτ)⟩

theorem SAlit_F2_nonneg : ∀ j, 0 ≤ SAlit.F2 j := by
  intro j; fin_cases j <;> norm_num [SAlit, F2_0, F2_1, F2_2]

set_option pp.parens true in
#print SA_level_at

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.SA_level_statement_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SA_level_statement_iff
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.SA_theorem_ab_upto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SA_theorem_ab_upto
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.SA_theorem_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SA_theorem_core
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.SA_level_at_of_D1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SA_level_at_of_D1

end CWFlow.Hairclip.Step3.SA.D1
