import CWFlow.Hairclip.SAProof.Int
import CWFlow.Hairclip.SAProof.LemmaD

/-!
# WP-23a: Theorem A:thm:A (a), (b) from Proposition A:prop:level (interface check)

`writeup/lean_plan/PLAN_CORE_v2.md`, WP-23a. Text `lemmaU/bulk/fix27_texts_v44/lemmaS_A_v44.tex:130–139, 300–330`.

`SA_theorem_ab_of_level`: **if** `SA_level_statement K` holds (the (D1) inequality with its data bounds, *not proved
here*), then for every bootstrap datum satisfying `SAHyp` and two further hypotheses, (a) `E^A_j ≤ Ê_j = EhVec`
(Lemma A:lem:int, by `SA_int_holds`, level by level with `ĉ_j` from the lower levels) and (b) the window export
`∫ X_k ≤ C0_k + C1_k T` (Lemma D, by `SA_lemmaD_holds`) hold, with exactly the constants `EhVec`, `C0of`, `C1of` of
`SA_theorem_statement`.

**The two further hypotheses (finding F-1 of `WP23a_REPORT.md`).**
* `hcont`: `E^A_j` continuous on the closed interval `[τ₁, τ′]`. `SA_level_statement` gives differentiability only
  on the open interval; the endpoints must come from (P1) (`SAHyp.smooth`) through a parametric-integral lemma,
  which is not written (WP-19 / WP-23b). Suggested fix: add `ContinuousOn (EA B j) (Icc B.τ₁ τ')` to the conclusion
  of `SA_level_statement` (the same proof gives it).
* `hdat`: the datum `E^A_j(τ₁) ≤ H_{2,j} + H^f_{2,j}` (`SA:312`). `SA_theorem_statement` assumes the shell bounds
  `shellE … ≤ H2thr`, `≤ H2fthr` instead; the step `η_A ≤ 1`, split at `y = 60` needs the integrability of
  `ω(z^A_j)²` on `[ln 14, ln 700]` at `τ₁`, again from (P1).
Also used: the signs `γ′ > 0`, `Ĝ ≥ 0`, `κᵒ ≥ 0`, `F2 ≥ 0`, `N̄² ≥ 0` (true for `SAlit`, `LeafCore.lean`).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA

theorem XA_nonneg (B : BSData) (j : Fin 3) (τ : ℝ) : 0 ≤ XA B j τ := by
  unfold XA Xd
  refine intervalIntegral.integral_nonneg (Real.log_le_log (by norm_num) (by norm_num)) fun s _ => ?_
  unfold epsOm; positivity

theorem EA_nonneg (B : BSData) (j : Fin 3) (τ : ℝ) : 0 ≤ EA B j τ := energyA_nonneg _ _

/-- `coupOf` reads only the levels below `j`. -/
theorem coupOf_congr {Gh : Fin 3 → Fin 3 → ℝ} {E E' : Fin 3 → ℝ} {j : Fin 3} (h : ∀ k, k < j → E k = E' k) :
    coupOf Gh E j = coupOf Gh E' j := by
  unfold coupOf
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · rw [h k hk]
  · rfl

theorem rExp_ac_pos (k : Fin 3) : 0 < rExp k * ac := by
  have ha : 0 < ac := by unfold ac; positivity
  refine mul_pos ?_ ha
  fin_cases k <;> norm_num [rExp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

/-- `EhVec j` is `EhStep` with the energy vector `EhVec` itself (only the lower levels are read). -/
theorem EhVec_eq_step (K : SAConsts) (N2 HO : Fin 3 → ℝ) (j : Fin 3) :
    K.EhVec N2 HO j = rsup (K.gp j) (K.F2 j)
      (HO j + K.Dsrc j + (coupOf K.Gh (K.EhVec N2 HO) j + ohOf K.kap N2 j) / K.gp j) := by
  fin_cases j
  · show rsup (K.gp 0) (K.F2 0) (K.Aof N2 HO (fun _ => 0) 0) = _
    unfold SAConsts.Aof
    rw [coupOf_congr (E' := K.EhVec N2 HO) (fun k hk => by simp at hk)]
    rfl
  · show rsup (K.gp 1) (K.F2 1) (K.Aof N2 HO ![K.EhVec N2 HO 0, 0, 0] 1) = _
    unfold SAConsts.Aof
    rw [coupOf_congr (E' := K.EhVec N2 HO) (fun k hk => by
      fin_cases k
      · rfl
      · exact absurd hk (by decide)
      · exact absurd hk (by decide))]
    rfl
  · show rsup (K.gp 2) (K.F2 2) (K.Aof N2 HO ![K.EhVec N2 HO 0, K.EhVec N2 HO 1, 0] 2) = _
    unfold SAConsts.Aof
    rw [coupOf_congr (E' := K.EhVec N2 HO) (fun k hk => by
      fin_cases k
      · rfl
      · rfl
      · exact absurd hk (by decide))]
    rfl

/-- One level of (a): if the lower levels are bounded by `EhVec`, so is level `j`. -/
theorem level_bound (K : SAConsts) (hgp : ∀ j, 0 < K.gp j) (hG : ∀ i l, 0 ≤ K.Gh i l)
    (hkap : ∀ i l, 0 ≤ K.kap i l) (hF : ∀ j, 0 ≤ K.F2 j) (hlev : SA_level_statement K)
    {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ} (hH : SAHyp S D B τ' N2)
    (hN : ∀ k, 0 ≤ N2 k) (hcont : ∀ j, ContinuousOn (EA B j) (Icc B.τ₁ τ'))
    (hdat : ∀ j, EA B j B.τ₁ ≤ HOdat j) (j : Fin 3)
    (hlow : ∀ i : Fin 3, i < j → ∀ τ ∈ Icc B.τ₁ τ', EA B i τ ≤ K.EhVec N2 HOdat i) :
    ∀ τ ∈ Icc B.τ₁ τ', EA B j τ ≤ K.EhVec N2 HOdat j := by
  obtain ⟨E', 𝔰, hd, hi, _hX, hs, _hs0, hD1, hdamp, _hwin⟩ := hlev S D B τ' N2 hH j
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

/-- **Theorem A:thm:A (a), (b) from Proposition A:prop:level** (module doc; `hcont`, `hdat` are finding F-1). -/
theorem SA_theorem_ab_of_level (K : SAConsts) (hgp : ∀ j, 0 < K.gp j) (hG : ∀ i l, 0 ≤ K.Gh i l)
    (hkap : ∀ i l, 0 ≤ K.kap i l) (hF : ∀ j, 0 ≤ K.F2 j) (hlev : SA_level_statement K) :
    ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHyp S D B τ' N2 →
      (∀ k, 0 ≤ N2 k) → (∀ j, ContinuousOn (EA B j) (Icc B.τ₁ τ')) → (∀ j, EA B j B.τ₁ ≤ HOdat j) →
      (∀ j : Fin 3, ∀ τ ∈ Icc B.τ₁ τ', EA B j τ ≤ K.EhVec N2 HOdat j) ∧
      (∀ k : Fin 3, IntervalIntegrable (XA B k) volume B.τ₁ τ' ∧
        ∀ τa T : ℝ, Window B.τ₁ τ' τa T →
          (∫ τ in τa..τa + T, XA B k τ) ≤ K.C0of N2 HOdat k + K.C1of N2 HOdat k * T) := by
  intro S D B τ' N2 hH hN hcont hdat
  have L := level_bound K hgp hG hkap hF hlev hH hN hcont hdat
  have a0 := L 0 (fun i hi => by simp at hi)
  have a1 := L 1 (fun i hi => by fin_cases i; exacts [a0, absurd hi (by decide), absurd hi (by decide)])
  have a2 := L 2 (fun i hi => by fin_cases i; exacts [a0, a1, absurd hi (by decide)])
  have ha : ∀ j : Fin 3, ∀ τ ∈ Icc B.τ₁ τ', EA B j τ ≤ K.EhVec N2 HOdat j := by
    intro j; fin_cases j; exacts [a0, a1, a2]
  refine ⟨ha, fun k => ?_⟩
  obtain ⟨E', 𝔰, hd, hi, hX, hs, _hs0, hD1, _hdamp, hwin⟩ := hlev S D B τ' N2 hH k
  refine ⟨hX, fun τa T hW => ?_⟩
  have hle := hH.le
  have h := SA_lemmaD_holds B.τ₁ τ' (fun i => EA B i) (fun i => if i = k then E' else fun _ => 0) (XA B k) 𝔰 k
    K.Gh K.kap N2 (K.EhVec N2 HOdat) (K.gp k) (rExp k) ac (K.F2 k) (K.Dsrc k) (K.Ds k) hle (hgp k)
    (by fin_cases k <;> norm_num [rExp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons])
    (by unfold ac; positivity) (hF k) hG (hcont k) (by simpa using hd) (by simpa using hi)
    (fun τ _ => EA_nonneg B k τ) (fun i => (hcont i).intervalIntegrable_of_Icc hle) hX hs
    (fun τ hτ => by simpa using hD1 τ hτ) hwin (fun i _ τ hτ => ha i τ hτ) τa T hW
  unfold SAConsts.C0of SAConsts.C1of
  convert h using 2

/-- info: 'CWFlow.Hairclip.Step3.SA.SA_theorem_ab_of_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SA_theorem_ab_of_level

end CWFlow.Hairclip.Step3.SA
