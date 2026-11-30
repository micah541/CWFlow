import CWFlow.Hairclip.ModM.E0Num

/-!
# Unit M (M3b, task 1 at the state): the lead-exact `β` row for the true state

`rest_lead_U` at `v = gvOf S D G′`, `m = msOf … (min P.S0s 0.02) (min P.sI1r 0.02) (min P.sI2r 0.02) P.supv2`
(the strip sups of `ModFine`), with `u_{aj} = −⟨χA₁(u₀), f_j⟩`, `u_{bj} = −⟨χB₁(u₀), f_j⟩` and the `w`-parts from
`EAw_of_FF`/`EBw_of_FF` (`NumModFF`, RM5 F-1). The right side is converted to the `EIC` state form
(`BT_s`, `Q`, `F_n(α)`), as `Exports.modFine_of_pieces` does.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

variable {S : Shrinker} {D : SlowData}

/-- The strip sups of `ModFine`. -/
def mOf (S : Shrinker) (D : SlowData) (α a b β : ℝ) (w : ℝ → ℝ) (P : EISup) : MS :=
  msOf S D α a b β w (min P.S0s 0.02) (min P.sI1r 0.02) (min P.sI2r 0.02) P.supv2

/-- **The lead-exact `β` row at the state.** -/
theorem beta_state {B : Finset ℝ} {α a b β : ℝ} {w : ℝ → ℝ} {P : EISup}
    (H : ModHyp S D modC eiC e02C B α a b β w) (F : NumModFF S D modC) (hP : SupHyp w P) (hα : |α| ≤ 2.5e-4) :
    ∃ G' : ℝ × ℝ × ℝ, StatePieces S D modC e02C α a b β w (min P.S0s 0.02) (min P.sI1r 0.02) (min P.sI2r 0.02)
        P.supv2 G' ∧
      ∃ la : ℝ, |la| ≤ modC.mI2 * (|α| * (normsOf S w).A) ∧
        |β - Lin2 (gvOf S D G') (mOf S D α a b β w P) - la
          + ELoop (gvOf S D G') (mOf S D α a b β w P)
              (-ipRho S (chiA0 S D α) (f1 S)) (-ipRho S (chiA0 S D α) (f2 S)) (-ipRho S (chiA0 S D α) D.f3)
              (-ipRho S (chiB0 S D α) (f1 S)) (-ipRho S (chiB0 S D α) (f2 S)) (-ipRho S (chiB0 S D α) D.f3)|
          ≤ eiC.BETA0_dlead * (normsOf S w).A + eiC.QB * Qs (normsOf S w) + BTs eiC |α| P
            + eiC.BETAF * Fn eiC |α| := by
  have hlo := H.tipLo; have hhi := H.tipHi
  obtain ⟨n0, n1, n2, n3⟩ := supHyp_nonneg hP
  have hs := stripSup_of hlo hhi H.valid hP
  obtain ⟨G', sp, NL⟩ := pieces_of_hyp H hs (le_min n0 (by norm_num))
    (min_le_right _ _) (le_min n1 (by norm_num)) (min_le_right _ _) (le_min n2 (by norm_num)) (min_le_right _ _) n3
  refine ⟨G', sp, ?_⟩
  have h := modArith_hair
  have hS1 : ∀ x ∈ Icc S.xChi0 S.xChi1, |deriv w x| ≤ min P.sI1r 0.02 := fun x hx => (hs x hx).2.1
  have hc := H.cons
  have ea : ∀ j : Fin 3, ipRho S (wTilde S w) (fJ S D j) = 0 →
      |ipRho S (chiA1 S D α w) (fJ S D j) - ipRho S (chiA0 S D α) (fJ S D j)|
        ≤ Pq1V modC j * (normsOf S w).W1 + ISqV modC j * min P.sI1r 0.02
          + e02C.CA0 * (normsOf S w).A * nrm S (fJ S D j) :=
    fun j hj => EAw_of_FF h F hlo hhi H.f3c j H.ebox H.reg H.e0t H.e0box hS1 hj
  have eb : ∀ j : Fin 3,
      |ipRho S (chiB1 S D α w) (fJ S D j) - ipRho S (chiB0 S D α) (fJ S D j)|
        ≤ Pc1V modC j * (normsOf S w).W1 + IScV modC j * min P.sI1r 0.02
          + e02C.CB0 * (normsOf S w).A * nrm S (fJ S D j) :=
    fun j => EBw_of_FF h F hlo hhi H.f3c j H.ebox H.reg H.e0t H.e0box hS1
  have nf1 : nrm S (f1 S) ≤ modC.nfc0 := nrm_f1_le h H.num
  have nf2 : nrm S (f2 S) ≤ modC.nfc1 := nrm_f2_le h H.num
  have nf3 : nrm S D.f3 ≤ modC.nf3 := H.num.nf3
  have flip : ∀ x y : ℝ, |-x - -y| = |x - y| := fun x y => by rw [show -x - -y = -(x - y) by ring, abs_neg]
  have wA0 := ea 0 hc.1; have wA1 := ea 1 hc.2.1; have wA2 := ea 2 hc.2.2
  have wB0 := eb 0; have wB1 := eb 1; have wB2 := eb 2
  have hA0 : 0 ≤ (normsOf S w).A := Real.sqrt_nonneg _
  have cA : (0 : ℝ) ≤ e02C.CA0 := by norm_num [e02C]
  have cB : (0 : ℝ) ≤ e02C.CB0 := by norm_num [e02C]
  have hm20 : (0 : ℝ) ≤ modC.Hm20 := by norm_num [modC]
  have hm21 : (0 : ℝ) ≤ modC.Hm21 := by norm_num [modC]
  have hm22 : (0 : ℝ) ≤ modC.Hm22 := by norm_num [modC]
  have hkA : modC.Hm20 * (e02C.CA0 * nrm S (f1 S)) + modC.Hm21 * (e02C.CA0 * nrm S (f2 S))
      + modC.Hm22 * (e02C.CA0 * nrm S D.f3) ≤ KvA0 := by
    unfold KvA0
    have := mul_le_mul_of_nonneg_left nf1 (mul_nonneg hm20 cA)
    have := mul_le_mul_of_nonneg_left nf2 (mul_nonneg hm21 cA)
    have := mul_le_mul_of_nonneg_left nf3 (mul_nonneg hm22 cA)
    nlinarith
  have hkB : modC.Hm20 * (e02C.CB0 * nrm S (f1 S)) + modC.Hm21 * (e02C.CB0 * nrm S (f2 S))
      + modC.Hm22 * (e02C.CB0 * nrm S D.f3) ≤ KvB0 := by
    unfold KvB0
    have := mul_le_mul_of_nonneg_left nf1 (mul_nonneg hm20 cB)
    have := mul_le_mul_of_nonneg_left nf2 (mul_nonneg hm21 cB)
    have := mul_le_mul_of_nonneg_left nf3 (mul_nonneg hm22 cB)
    nlinarith
  have r := rest_lead_U h sp.gram sp.box sp.pcs sp.stripU NL
    (u00 := -ipRho S (chiA0 S D α) (f1 S)) (u01 := -ipRho S (chiA0 S D α) (f2 S))
    (u02 := -ipRho S (chiA0 S D α) D.f3) (u10 := -ipRho S (chiB0 S D α) (f1 S))
    (u11 := -ipRho S (chiB0 S D α) (f2 S)) (u12 := -ipRho S (chiB0 S D α) D.f3)
    (kA0 := e02C.CA0 * nrm S (f1 S)) (kA1 := e02C.CA0 * nrm S (f2 S)) (kA2 := e02C.CA0 * nrm S D.f3)
    (kB0 := e02C.CB0 * nrm S (f1 S)) (kB1 := e02C.CB0 * nrm S (f2 S)) (kB2 := e02C.CB0 * nrm S D.f3)
    (by simp only [msOf]; rw [flip]; exact wA0.trans_eq (by simp [Pq1V, ISqV, fJ]; ring))
    (by simp only [msOf]; rw [flip]; exact wA1.trans_eq (by simp [Pq1V, ISqV, fJ]; ring))
    (by simp only [msOf]; rw [flip]; exact wA2.trans_eq (by simp [Pq1V, ISqV, fJ]; ring))
    (by simp only [msOf]; rw [flip]; exact wB0.trans_eq (by simp [Pc1V, IScV, fJ]; ring))
    (by simp only [msOf]; rw [flip]; exact wB1.trans_eq (by simp [Pc1V, IScV, fJ]; ring))
    (by simp only [msOf]; rw [flip]; exact wB2.trans_eq (by simp [Pc1V, IScV, fJ]; ring))
    hkA hkB g_KvA g_KvB g_R1 g_R2
  obtain ⟨la, hla, hr⟩ := r
  refine ⟨la, hla, ?_⟩
  refine hr.trans ?_
  have bx := sp.box
  have hFn := hFn_of H hα
  have m1 := mul_le_mul_of_nonneg_left (min_le_left P.S0s 0.02)
    (add_nonneg h.CE_SF_beta_0_nn (mul_nonneg h.CE_SF_beta_al_nn (abs_nonneg α)))
  have m2 := mul_le_mul_of_nonneg_left (min_le_left P.sI1r 0.02) h.CE_SF_beta_1_nn
  have m3 := mul_le_mul_of_nonneg_left (min_le_left P.sI2r 0.02) h.CE_SF_beta_2_nn
  have m5 := mul_le_mul_of_nonneg_left hFn h.CE_BETAF_nn
  simp only [msOf, MS.Q]
  unfold BTs Qs
  linarith

/-- info: 'CWFlow.Hairclip.ModM.beta_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms beta_state

end CWFlow.Hairclip.ModM
