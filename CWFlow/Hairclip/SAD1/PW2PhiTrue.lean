import CWFlow.Hairclip.SAD1.PW2PhiCore
import CWFlow.Hairclip.SAD1.Asm2Time
import CWFlow.Hairclip.SAD1.Asm1Src
import CWFlow.Hairclip.SAD1.Asm2Stmt

/-!
# D1_L2 fork D2: the cubic ramp density in the true reading, at one time

Records `writeup/lean_wp/D1_L2/LOG_D2.md`. New file. `cube_core` at the chart shift `c = −σ_tip`, table shift
`ct = yShift`, `ρ = rhoT c` (as `ConvTrue.conv_true`), with the `frm` tables (`NumD1.rampAux.frm_1..3`, `a₀ = T₁/196`),
`s_d = dRamp 2` (`DProfFactsC.ramp`), `s_χ = chiRamp 2` (`RampChartC`).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW2.D2

open Conv TR
open Asm0 (tab1 htab1_of)
open Asm1 (tab2 htab2_of)

/-- A `k = 3` table from the `M = 1, 2, 3` fields: `a₀ = T₁/196`. -/
def tab3 (T1 T2 T3 : ℝ) : ℕ → ℝ := fun m => if m = 3 then T3 else Asm1.tab2 T1 T2 m

theorem tab3_nonneg {T1 T2 T3 : ℝ} (h1 : 0 ≤ T1) (h2 : 0 ≤ T2) (h3 : 0 ≤ T3) (m : ℕ) : 0 ≤ tab3 T1 T2 T3 m := by
  unfold tab3; split_ifs
  · exact h3
  · exact Asm1.tab2_nonneg h1 h2 m

theorem htab3_of {F : ℝ → ℝ} {T1 T2 T3 : ℝ} (hF0 : ∀ y ∈ Icc (14 : ℝ) 28, 0 ≤ F y)
    (h1 : ∀ y ∈ Icc (14 : ℝ) 28, F y * y ^ (2 * ((1 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ T1)
    (h2 : ∀ y ∈ Icc (14 : ℝ) 28, F y * y ^ (2 * ((2 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ T2)
    (h3 : ∀ y ∈ Icc (14 : ℝ) 28, F y * y ^ (2 * ((3 : ℕ) : ℤ) - 1) / wW (y + yShift) ≤ T3) :
    ∀ y ∈ Icc (14 : ℝ) 28, ∀ m : ℕ, m ≤ 3 → F y * y ^ (2 * (m : ℤ) - 1) / wW (y + yShift) ≤ tab3 T1 T2 T3 m := by
  intro y hy m hm
  rcases Nat.lt_or_ge m 3 with hlt | hge
  · have := htab2_of hF0 h1 h2 y hy m (by omega)
    simpa [tab3, show m ≠ 3 by omega] using this
  · have hm3 : m = 3 := by omega
    subst hm3; simpa [tab3] using h3 y hy

/-- The `frm` table (`εω`, `M = 1, 2, 3`). -/
def FR : ℕ → ℝ := tab3 5.1592067778111e1 3.0227651245118e4 2.3698478625e7

theorem FR_nonneg (m : ℕ) : 0 ≤ FR m := tab3_nonneg (by norm_num) (by norm_num) (by norm_num) m

theorem FR_htab (hN : NumD1.NumD1) :
    ∀ y ∈ Icc (14 : ℝ) 28, ∀ m : ℕ, m ≤ 3 → NumD1.epsOmY y * y ^ (2 * (m : ℤ) - 1) / wW (y + yShift) ≤ FR m :=
  htab3_of (fun y hy => Asm0.epsOmY_nonneg (by linarith [hy.1])) (Asm1.Ffrm_tab1 hN) (Asm1.Ffrm_tab2 hN)
    (NumD1.tab_of_field (g := fun t => NumD1.epsOmY (NumD1.yR t)) hN.rampAux.frm_3
      fun y hy => by simp only [NumD1.yR_tOfR (by linarith [hy.1] : (0 : ℝ) < y), le_refl])

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

/-- `∫_ramp εω|z^A_2|³` at one time `τ` (cube split, true reading). -/
def rampC3 (B : BSData) (τ : ℝ) : ℝ := Asm2.rampC3 B NumD1.epsOmY τ

/-- **The cubic ramp density at one time, true reading.** -/
theorem cube_true (h : SAHypT S D B τ' N2) (hN : NumD1.NumD1) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') {η : ℝ} (hη : 0 < η) :
    rampC3 B τ ≤ (1 + η) ^ 2 * (1 + b22R) ^ 3 *
        (√((1 + kapP) * ((1 + rhoT (-S.sigmaTip)) * convK FR (fun m => VSq (B.w D τ) m) NumD1.Glit 2) / ellLo
          + 2 * ((1 + kapP) * √(((1 + rhoT (-S.sigmaTip)) * convK FR (fun m => VSq (B.w D τ) m) NumD1.Glit 2)
            * (2 * ((1 + rhoT (-S.sigmaTip)) * convK FR (fun m => VSq (B.w D τ) m) NumD1.Glit 3)
              + 25 / 2 * ((1 + rhoT (-S.sigmaTip)) * convK FR (fun m => VSq (B.w D τ) m) NumD1.Glit 2))))) / √mLo)
        * ((1 + rhoT (-S.sigmaTip)) * convK FR (fun m => VSq (B.w D τ) m) NumD1.Glit 2)
      + (1 + η⁻¹) ^ 2 * (dRamp 2 + chiRamp 2) * convDg (rhoT (-S.sigmaTip)) dW XRamp FR 2 := by
  obtain ⟨W, hcov, hpt, hX, hXi⟩ := h.chart τ hτ
  obtain ⟨hc0, hc1⟩ := h.tip
  have hG := NumD1.sliver_link_tip hN.sliver h.tip
  unfold rampC3 Asm2.rampC3
  refine cube_core (c := -S.sigmaTip) (ct := yShift) (d := dProfC D (B.alpha τ) (-S.sigmaTip)) (W := W)
    (by norm_num [xIR0, tipLo] at hc0 ⊢; linarith) (by norm_num [xOR1, tipHi] at hc1 ⊢; linarith) (FR_htab hN)
    (fun i hi σ hσ h14 => hG i hi σ ⟨Conv.sigma_ge_of_Y (hpt σ hσ).2.2.2.1 h14, hσ.2⟩) hcov (fun σ hσ => ?_)
    (hXi 2) (hX 2)
    ((dProfC_contDiffOn D (B.alpha τ) _).mono fun y hy => by have := hy.1; show (0 : ℝ) < y; linarith)
    (fun m hm => ?_) (h.w_contDiffOn hτ) hη
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := hpt σ hσ
    exact ⟨h1, h2, h3, h4, h5, fun m hm => transfer_mix m hc0 hc1 hσ h4 h2 (h6 m hm), h8, h7 2,
      h.dprof.ramp (B.alpha τ) (h.alpha_le τ hτ) 2 σ hσ⟩
  · have hm4 : m < 4 := by omega
    have := h.dprof.wnorm (B.alpha τ) (h.alpha_le τ hτ) ⟨m, hm4⟩
    simpa [dW, hm4] using this

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.D2.cube_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cube_true

end CWFlow.Hairclip.Step3.SA.D1.PW2.D2
