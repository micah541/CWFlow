import CWFlow.Hairclip.ModM.NlPairRed
import CWFlow.Hairclip.ModM.NlPairLin2

/-!
# Unit M6a (cleanup, reviews RM3 F-4 / RM4 F-5): `nlPair_reduction` through `lam_gram2`

`nlPair_reduction2` has the same statement as `nlPair_reduction` (`nlPair_reduction_statement`, unchanged); its
proof is the proof in `NlPairRed.lean` with `lam_gram2` (no unused hypothesis `0 ≤ A`) in place of `lam_gram`.
`NlPairRed.lean` is left unchanged (review-frozen), so its consumers (`NlPairQRC`, `NlPairFinal`, …) still use
`nlPair_reduction`; the two theorems are interchangeable. Records: `writeup/lean_wp/UNITM_CLEAN/`.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S
  CWFlow.Hairclip.Toolkit CWFlow.Hairclip.K6 CWFlow.Hairclip.E02S.NlJ

/-- **M6a: `nlPair_reduction`, via `lam_gram2`.** -/
theorem nlPair_reduction2 : nlPair_reduction_statement := by
  intro S D C B hlo hhi hm2 hN hI hQ α w S0 S1 S2 S3 hreg htip hcons hbox
  have hα : |α| ≤ 5e-4 := hbox.1
  obtain ⟨h0, h01, h1⟩ := geoX hlo hhi
  obtain ⟨iL0, iQ0, e0⟩ := hI α w S0 S1 S2 S3 hreg htip hcons hbox 0
  obtain ⟨iL1, iQ1, e1⟩ := hI α w S0 S1 S2 S3 hreg htip hcons hbox 1
  obtain ⟨iL2, iQ2, e2⟩ := hI α w S0 S1 S2 S3 hreg htip hcons hbox 2
  have cw : ContinuousOn w (Icc 0 S.xChi0) := by
    have := (contOnX hreg hlo hhi (j := 0) (by norm_num)).mono (Icc_subset_Icc le_rfl h01.le)
    simpa [iteratedDeriv_zero] using this
  have hA : 0 ≤ (normsOf S w).A := Real.sqrt_nonneg _
  have hwA : ∫ x in (0 : ℝ)..S.xChi0, rho x * w x ^ 2 ≤ (normsOf S w).A ^ 2 :=
    wl2_sq_le h0.le (fun x _ => (rho_pos x).le) (core_normsX hreg hlo hhi).1
  have hoff : 0 ≤ C.offab := by
    have h := (hN.off 5e-4 (by norm_num)).2
    have : 0 ≤ C.offab * (5e-4 : ℝ) ^ 2 := (abs_nonneg _).trans h
    exact le_of_mul_le_mul_right (by simpa using this) (by norm_num)
  unfold NlPairV
  refine ⟨∫ x in (0 : ℝ)..S.xChi0, w x * Lam S D (PsiI S D 0) α x,
    ∫ x in (0 : ℝ)..S.xChi0, w x * Lam S D (PsiI S D 1) α x,
    ∫ x in (0 : ℝ)..S.xChi0, w x * Lam S D (PsiI S D 2) α x, ?_, ?_, ?_, ?_, ?_⟩
  · exact lam_gram2 hoff h0.le cw hwA (hN.lin0 α hα) (hN.lin1 α hα) (hN.off α hα)
  · exact lam_one hm2 h0.le cw hA hwA (hN.lin2 α hα)
  · rw [psiPair_eq0, e0]
    refine (comp_bound hlo hhi hreg hbox (fun x hx => hQ 0 α hα x hx) (hN.gq0 α hα) (hN.mc0 α hα) (hN.sg0 α hα)
      (hN.sm0 α hα) (hN.sl0 α hα) iL0 iQ0).trans (le_of_eq ?_)
    simp only [qfN, pcq, Jq0, nlS00, nlS01, nlS02, msOf]
  · rw [psiPair_eq1, e1]
    refine (comp_bound hlo hhi hreg hbox (fun x hx => hQ 1 α hα x hx) (hN.gq1 α hα) (hN.mc1 α hα) (hN.sg1 α hα)
      (hN.sm1 α hα) (hN.sl1 α hα) iL1 iQ1).trans (le_of_eq ?_)
    simp only [qfN, pcq, Jq1, nlS10, nlS11, nlS12, msOf]
  · rw [psiPair_eq2, e2]
    refine (comp_bound hlo hhi hreg hbox (fun x hx => hQ 2 α hα x hx) (hN.gq2 α hα) (hN.mc2 α hα) (hN.sg2 α hα)
      (hN.sm2 α hα) (hN.sl2 α hα) iL2 iQ2).trans (le_of_eq ?_)
    simp only [qfN, pcq, Jq2, nlS20, nlS21, nlS22, msOf]

/-- info: 'CWFlow.Hairclip.ModM.nlPair_reduction2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nlPair_reduction2

end CWFlow.Hairclip.ModM
