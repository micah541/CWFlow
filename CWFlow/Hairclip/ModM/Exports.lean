import CWFlow.Hairclip.ModM.Statement

/-!
# Unit M stage 1: the exports from the pieces, `NlPair`, `Num.Mod` (Gram part) and `ModArith`

`StatePieces`: the piece bounds of the true state (`Core.MPieces`, both strip forms, the box `MBox`, the Gram boxes
`GramMem`) for strip bounds `S₀ … S₃`. Given them and `NlPair`:

* `modBounds_of_pieces`: **`EIS.ModBounds`** (the U-3 state form) for any `P : EISup` dominating the strip bounds;
* `modBoundsR2_of_pieces`: the closure form with `STRIP_BETA_R2`, `STRIP_AB_R2`;
* `modFine_of_pieces`: the fine forms (`β − betaLead`, `(a, b) − y`).

`F_n`: the pieces use `‖χΦ_F‖_ρ`; the exports use `EIS.Fn CE |α|` through `NumT.FN` (as a hypothesis `hFn`).
`StatePieces` and the `NlBox` are proved from `ModHyp` in `FromHyp.lean` (`pieces_of_hyp`; UNITM_S1b), which also
proves the three export statements (`modBounds_holds`, `modBoundsR2_holds`, `modFine_holds`).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

variable {S : Shrinker} {D : SlowData}

/-- The piece bounds of the true state, for the strip bounds `S₀ … S₃` and a G-b witness `G′`. -/
structure StatePieces (S : Shrinker) (D : SlowData) (C : ModC) (C2 : E02C) (α a b β : ℝ) (w : ℝ → ℝ)
    (S0 S1 S2 S3 : ℝ) (G' : ℝ × ℝ × ℝ) : Prop where
  gram : GramMem C (gvOf S D G')
  box : MBox (msOf S D α a b β w S0 S1 S2 S3)
  pcs : MPieces C C2 (gvOf S D G') (msOf S D α a b β w S0 S1 S2 S3)
  stripU : MStripU C (msOf S D α a b β w S0 S1 S2 S3)
  stripR : MStripR C (msOf S D α a b β w S0 S1 S2 S3)

/-- `NlPair` at the true state, with the true `H` (the G-b witness does not enter `H`). -/
theorem nlpairV_of {C : ModC} {B : Finset ℝ} (NL : NlPair S D C B) {α a b β : ℝ} {w : ℝ → ℝ} {S0 S1 S2 S3 : ℝ}
    (G' : ℝ × ℝ × ℝ) (hr : EIReg D B w) (ht : E02Tip w) (hc : Constraints S D w) (hb : NlBox S α w S0 S1 S2 S3) :
    NlPairV C (gvOf S D G') (msOf S D α a b β w S0 S1 S2 S3) :=
  NL α w S0 S1 S2 S3 hr ht hc hb

theorem ipRho_comm (S : Shrinker) (f g : ℝ → ℝ) : ipRho S f g = ipRho S g f := by
  unfold ipRho; congr 1; funext x; ring

theorem Fn_nonneg (CE : EIC) (h0 : 0 ≤ CE.FN0) (h1 : 0 ≤ CE.FN1) (h3 : 0 ≤ CE.C3) {al : ℝ} (hal : 0 ≤ al) :
    0 ≤ Fn CE al := by unfold Fn; positivity

/-- **`EIS.ModBounds` from the pieces** (U-3 form). -/
theorem modBounds_of_pieces {C : ModC} {C2 : E02C} {α a b β : ℝ} {w : ℝ → ℝ} {S0 S1 S2 S3 : ℝ} {P : EISup}
    (h : ModArith C eiC C2) {G' : ℝ × ℝ × ℝ} (sp : StatePieces S D C C2 α a b β w S0 S1 S2 S3 G')
    (NL : NlPairV C (gvOf S D G') (msOf S D α a b β w S0 S1 S2 S3))
    (hS0 : S0 ≤ P.S0s) (hS1 : S1 ≤ P.sI1r) (hS2 : S2 ≤ P.sI2r) (hS3 : S3 ≤ P.supv2)
    (hFn : nrm S (pForc S D α) ≤ Fn eiC |α|) :
    ModBounds eiC α a b β (normsOf S w) P := by
  have hb := beta_U h sp.gram sp.box sp.pcs sp.stripU NL
  have ha := ab_U h sp.gram sp.box sp.pcs sp.stripU NL
  have bx := sp.box
  simp only [msOf] at hb ha bx
  have aS := mul_nonneg (abs_nonneg α) bx.S00
  have m1 := mul_le_mul_of_nonneg_left hS0 (add_nonneg h.CE_SF_beta_0_nn (mul_nonneg h.CE_SF_beta_al_nn (abs_nonneg α)))
  have m2 := mul_le_mul_of_nonneg_left hS1 h.CE_SF_beta_1_nn
  have m3 := mul_le_mul_of_nonneg_left hS2 h.CE_SF_beta_2_nn
  have m4 := mul_le_mul_of_nonneg_left hS3 h.CE_SF_beta_3_nn
  have m5 := mul_le_mul_of_nonneg_left hFn h.CE_BETAF_nn
  have n1 := mul_le_mul_of_nonneg_left hS0 (add_nonneg h.CE_SF_ab_0_nn (mul_nonneg h.CE_SF_ab_al_nn (abs_nonneg α)))
  have n2 := mul_le_mul_of_nonneg_left hS1 h.CE_SF_ab_1_nn
  have n3 := mul_le_mul_of_nonneg_left hS2 h.CE_SF_ab_2_nn
  have n4 := mul_le_mul_of_nonneg_left hS3 h.CE_SF_ab_3_nn
  have n5 := mul_le_mul_of_nonneg_left hFn h.CE_PHIAB_nn
  refine ⟨?_, ?_⟩
  · unfold AB ABx ABc ABs Qs; unfold MS.Q at ha; linarith
  · unfold BTx BTc BTs Qs; unfold MS.Q at hb; linarith

/-- **The closure form (`ModBoundsR2`) from the pieces** (R-2 strip form). -/
theorem modBoundsR2_of_pieces {C : ModC} {C2 : E02C} {α a b β : ℝ} {w : ℝ → ℝ} {S0 S1 S2 S3 : ℝ}
    (h : ModArith C eiC C2) {G' : ℝ × ℝ × ℝ} (sp : StatePieces S D C C2 α a b β w S0 S1 S2 S3 G')
    (NL : NlPairV C (gvOf S D G') (msOf S D α a b β w S0 S1 S2 S3))
    (hFn : nrm S (pForc S D α) ≤ Fn eiC |α|) :
    |β| ≤ (eiC.BETA0 + eiC.BETA0_dlead + eiC.BETA1 * |α|) * (normsOf S w).A + eiC.QB * Qs (normsOf S w)
        + eiC.BETAF * Fn eiC |α| + C.stripBR2 ∧
      Real.sqrt (a ^ 2 + b ^ 2) ≤ (eiC.CAB0 + eiC.CAB0_dlead + eiC.MAB * |α|) * (normsOf S w).A
        + eiC.QAB * Qs (normsOf S w) + eiC.PHIAB * Fn eiC |α| + C.stripABR2 := by
  have hb := beta_R h sp.gram sp.box sp.pcs sp.stripR NL
  have ha := ab_R h sp.gram sp.box sp.pcs sp.stripR NL
  simp only [msOf] at hb ha
  have m5 := mul_le_mul_of_nonneg_left hFn h.CE_BETAF_nn
  have n5 := mul_le_mul_of_nonneg_left hFn h.CE_PHIAB_nn
  unfold MS.Q at ha hb
  refine ⟨?_, ?_⟩ <;> (unfold Qs; linarith)

/-- **`ModFine` from the pieces** (U-3 form). -/
theorem modFine_of_pieces {C : ModC} {α a b β : ℝ} {w : ℝ → ℝ} {S0 S1 S2 S3 : ℝ} {P : EISup} {y1 y2 : ℝ}
    (h : ModArith C eiC e02C) {G' : ℝ × ℝ × ℝ} (sp : StatePieces S D C e02C α a b β w S0 S1 S2 S3 G')
    (NL : NlPairV C (gvOf S D G') (msOf S D α a b β w S0 S1 S2 S3))
    (hS0 : S0 ≤ P.S0s) (hS1 : S1 ≤ P.sI1r) (hS2 : S2 ≤ P.sI2r) (hS3 : S3 ≤ P.supv2)
    (hFn : nrm S (pForc S D α) ≤ Fn eiC |α|)
    (hy1 : y1 * ipRho S (f1 S) (f1 S) + y2 * ipRho S (f2 S) (f1 S) = ipRho S (LAt S (wTilde S w)) (f1 S))
    (hy2 : y1 * ipRho S (f1 S) (f2 S) + y2 * ipRho S (f2 S) (f2 S) = ipRho S (LAt S (wTilde S w)) (f2 S)) :
    |β - Lin2 (gvOf S D G') (msOf S D α a b β w S0 S1 S2 S3)|
        ≤ (eiC.BETA0_dlead + eiC.BETA1 * |α|) * (normsOf S w).A + eiC.QB * Qs (normsOf S w) + BTs eiC |α| P
          + eiC.BETAF * Fn eiC |α| ∧
      Real.sqrt ((a - y1) ^ 2 + (b - y2) ^ 2)
        ≤ (e02C.DAB + eiC.CAB0_dlead + eiC.MAB * |α|) * (normsOf S w).A + eiC.QAB * Qs (normsOf S w)
          + ABs eiC |α| P + eiC.PHIAB * Fn eiC |α| := by
  have hy1' : y1 * (gvOf S D G').m00 + y2 * (gvOf S D G').m01 = (msOf S D α a b β w S0 S1 S2 S3).l0 := by
    have e := ipRho_comm S (f2 S) (f1 S)
    show y1 * ipRho S (f1 S) (f1 S) + y2 * ipRho S (f1 S) (f2 S) = ipRho S (pLin S w) (f1 S)
    rw [← e]; exact hy1
  have hy2' : y1 * (gvOf S D G').m01 + y2 * (gvOf S D G').m11 = (msOf S D α a b β w S0 S1 S2 S3).l1 := hy2
  have hb := betaFine_U h sp.gram sp.box sp.pcs sp.stripU NL
  have ha := abFine_U h sp.gram sp.box sp.pcs sp.stripU NL hy1' hy2'
  have bx := sp.box
  simp only [msOf] at ha bx
  have hb' := hb
  simp only [msOf] at hb'
  have m1 := mul_le_mul_of_nonneg_left hS0 (add_nonneg h.CE_SF_beta_0_nn (mul_nonneg h.CE_SF_beta_al_nn (abs_nonneg α)))
  have m2 := mul_le_mul_of_nonneg_left hS1 h.CE_SF_beta_1_nn
  have m3 := mul_le_mul_of_nonneg_left hS2 h.CE_SF_beta_2_nn
  have m4 := mul_le_mul_of_nonneg_left hS3 h.CE_SF_beta_3_nn
  have m5 := mul_le_mul_of_nonneg_left hFn h.CE_BETAF_nn
  have n1 := mul_le_mul_of_nonneg_left hS0 (add_nonneg h.CE_SF_ab_0_nn (mul_nonneg h.CE_SF_ab_al_nn (abs_nonneg α)))
  have n2 := mul_le_mul_of_nonneg_left hS1 h.CE_SF_ab_1_nn
  have n3 := mul_le_mul_of_nonneg_left hS2 h.CE_SF_ab_2_nn
  have n4 := mul_le_mul_of_nonneg_left hS3 h.CE_SF_ab_3_nn
  have n5 := mul_le_mul_of_nonneg_left hFn h.CE_PHIAB_nn
  refine ⟨?_, ?_⟩
  · refine hb.trans ?_
    simp only [msOf]
    unfold BTs Qs MS.Q; unfold MS.Q at hb'; linarith
  · unfold ABs Qs; unfold MS.Q at ha; linarith

/-! ### M5: `(A + W₁ + B)² ≤ qblSup·Λ` (R_WP22 D-2; AM–GM at `λ = 58`) -/

/-- **`qbl`**: from `W₁² ≤ A(B + c₁A)` (WP-21d `interp`) and `A² + εB² ≤ Λ` (`ε = 10⁻⁵`), `Q ≤ qblSup·Λ`
(`K(58) = p² + r²/ε ≤ qblSup`, `p = 30 + c₁/116`, `r = 117/116`, room 5.095e-5). -/
theorem qbl_le {C : ModC} {CE : EIC} {C2 : E02C} (h : ModArith C CE C2) {A W B Λ : ℝ} (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hB : 0 ≤ B) (hint : W ^ 2 ≤ A * (B + CE.c1 * A)) (hΛ : A ^ 2 + 1 / 100000 * B ^ 2 ≤ Λ) :
    (A + W + B) ^ 2 ≤ C.qblSup * Λ := by
  have c1 := h.CE_c1_nn
  -- AM–GM: W ≤ ½(58A + (B + c₁A)/58)
  have hW' : W ≤ 29 * A + (B + CE.c1 * A) / 116 := by
    have hs : 0 ≤ 29 * A + (B + CE.c1 * A) / 116 := by positivity
    have hm : W ^ 2 ≤ (29 * A + (B + CE.c1 * A) / 116) * (29 * A + (B + CE.c1 * A) / 116) := by
      nlinarith [sq_nonneg (58 * A - (B + CE.c1 * A) / 58)]
    exact (le_abs_self W).trans (abs_le_of_sq_le hs le_rfl hm)
  -- A + W + B ≤ pA + rB, then Cauchy–Schwarz with weights (1, ε)
  have hs : A + W + B ≤ (30 + CE.c1 / 116) * A + (117 / 116) * B := by linarith
  have hpos : 0 ≤ A + W + B := by positivity
  have hcs : ((30 + CE.c1 / 116) * A + (117 / 116) * B) ^ 2
      ≤ ((30 + CE.c1 / 116) * (30 + CE.c1 / 116) + 85556250 / 841) * (A ^ 2 + 1 / 100000 * B ^ 2) := by
    nlinarith [sq_nonneg ((30 + CE.c1 / 116) * (1 / 100000) * B - (117 / 116) * A)]
  have hq := h.qbl_ub
  have hK : 0 ≤ (30 + CE.c1 / 116) * (30 + CE.c1 / 116) + 85556250 / 841 := by positivity
  have h1 : (A + W + B) ^ 2 ≤ ((30 + CE.c1 / 116) * A + (117 / 116) * B) ^ 2 := by
    exact pow_le_pow_left₀ hpos hs 2
  have h2 := mul_le_mul_of_nonneg_left hΛ hK
  have h3 : ((30 + CE.c1 / 116) * (30 + CE.c1 / 116) + 85556250 / 841) * Λ ≤ C.qblSup * Λ := by
    apply mul_le_mul_of_nonneg_right hq
    nlinarith [sq_nonneg A, sq_nonneg B]
  linarith

end CWFlow.Hairclip.ModM
