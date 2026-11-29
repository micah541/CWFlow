import CWFlow.Hairclip.SAD1.Asm1Forc
import CWFlow.Hairclip.SAD1.Asm2LBId
import CWFlow.Hairclip.SAD1.Asm2Stmt

/-!
# D1_L2 fork A, level 2: the forcing node `forc/2/F2` (`SA:281–290`)

Records `writeup/lean_wp/D1_L2/LOG_A.md` (pre-check `tools/a_forc2.py`, room 1.0006e-9 rel). New file. Level-2 analogue of
`Asm1Forc.lean`: `F2 = (p² r₀′ √I_int + √Feps2₂)² ≤ SAlit.F2 2`.

* `d2nonEps_eq`: `NonEps″ = p²·A + (p − 1)²·B`; `d2nonEps_abs_le`: `|NonEps″| ≤ p² r₀′ e^{ps}` on `s ≥ ln 14` (`(p − 1)² ≤ p²`);
* `rforc_d2`: `∂²R = NonEps″ + ∂²R_ε`;
* `forcing2_le_lit`, `forcing2Spec_holds : Asm2.Forcing2Spec` (Minkowski in `L²(ω)` with `NumForc.I_int`, `NumForc2.Feps2_2`).
-/

open Set Real MeasureTheory intervalIntegral
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.Asm2.A

open CWFlow.Hairclip.K6 (wl2 wl2_nonneg wl2_sq)
open CWFlow.Hairclip.Toolkit (wl2_add_le wl2_le_mul_of_abs_le)
open Asm0 (NonEps r0F r0F_nonneg qI sqrt_I_le int_om_exp2p om_nonneg lo_le_hi rforc_split')
open Asm1 (Kbr nA nB hasDerivAt_nonEps deriv_nonEps rforc_deriv continuous_dnonEps)

theorem hasDerivAt_nA (B : BSData) (τ lt s : ℝ) : HasDerivAt (nA B τ lt) (pExp * nA B τ lt s) s := by
  have h1 : HasDerivAt (fun s => Real.exp (s * pExp)) (Real.exp (s * pExp) * (1 * pExp)) s :=
    ((hasDerivAt_id s).mul_const pExp).exp
  have hA := ((h1.const_mul cU).mul_const (Kbr B τ lt)).neg
  exact hA.congr_deriv (by unfold nA; ring)

theorem hasDerivAt_nB (B : BSData) (cθ τ s : ℝ) : HasDerivAt (nB B cθ τ) ((pExp - 1) * nB B cθ τ s) s := by
  have h2 : HasDerivAt (fun s => Real.exp (s * (pExp - 1))) (Real.exp (s * (pExp - 1)) * (1 * (pExp - 1))) s :=
    ((hasDerivAt_id s).mul_const (pExp - 1)).exp
  have hB := h2.const_mul (cU * pExp * B.b τ * cθ * B.alpha τ)
  exact hB.congr_deriv (by unfold nB; ring)

theorem d2nonEps_eq (B : BSData) (cθ τ lt s : ℝ) :
    deriv (deriv (NonEps B cθ τ)) s = pExp ^ 2 * nA B τ lt s + (pExp - 1) ^ 2 * nB B cθ τ s := by
  have e : deriv (NonEps B cθ τ) = fun s => pExp * nA B τ lt s + (pExp - 1) * nB B cθ τ s := by
    funext s; exact deriv_nonEps B cθ τ lt s
  rw [e]
  exact (((hasDerivAt_nA B τ lt s).const_mul pExp).add ((hasDerivAt_nB B cθ τ s).const_mul (pExp - 1))).deriv.trans
    (by ring)

/-- **`|NonEps″| ≤ p² r₀′ e^{ps}`** for `s ≥ ln 14`. -/
theorem d2nonEps_abs_le (B : BSData) {cθ τ lt s : ℝ} (hcθ : |cθ| ≤ 1) (hα : |B.alpha τ| ≤ alpha1)
    (hmod : |deriv B.alpha τ - lt * B.alpha τ| ≤ betabar) (hlt : |lt + pExp / 4| ≤ DL)
    (ha : |B.a τ| ≤ abar) (hb : |B.b τ| ≤ abar) (hs : Real.log 14 ≤ s) :
    |deriv (deriv (NonEps B cθ τ)) s| ≤ pExp ^ 2 * r0F * Real.exp s ^ pExp := by
  rw [d2nonEps_eq B cθ τ lt s]
  set E := Real.exp s ^ pExp with hE
  have hEe : Real.exp (s * pExp) = E := by rw [hE, Real.exp_mul]
  have hE0 : 0 ≤ E := Real.rpow_nonneg (Real.exp_pos s).le _
  have hes : Real.exp (-s) ≤ 1 / 14 := by
    rw [Real.exp_neg, one_div]
    have : (14 : ℝ) ≤ Real.exp s := by
      calc (14 : ℝ) = Real.exp (Real.log 14) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp s := Real.exp_le_exp.2 hs
    exact inv_anti₀ (by norm_num) this
  have hes0 : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
  have hEB : Real.exp (s * (pExp - 1)) = E * Real.exp (-s) := by
    rw [← hEe, ← Real.exp_add]; ring_nf
  have hp : (0 : ℝ) ≤ pExp := by unfold pExp; norm_num
  have hp2 : 0 ≤ pExp ^ 2 := sq_nonneg _
  have hp1 : |(pExp - 1) ^ 2| ≤ pExp ^ 2 := by unfold pExp; norm_num [abs_of_nonneg]
  have hcU : (0 : ℝ) ≤ cU := by unfold cU; norm_num
  have hα0 : 0 ≤ alpha1 := by unfold alpha1; norm_num
  have hab0 : 0 ≤ abar := by unfold abar; norm_num
  have hX : |Kbr B τ lt| ≤ betabar + DL * alpha1 + pExp * abar * alpha1 := by
    unfold Kbr
    have h1 : |(lt + pExp / 4) * B.alpha τ| ≤ DL * alpha1 := by
      rw [abs_mul]; exact mul_le_mul hlt hα (abs_nonneg _) ((abs_nonneg _).trans hlt)
    have h2 : |pExp * B.a τ * B.alpha τ| ≤ pExp * abar * alpha1 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hp]
      exact mul_le_mul (mul_le_mul_of_nonneg_left ha hp) hα (abs_nonneg _) (mul_nonneg hp hab0)
    calc _ ≤ |(deriv B.alpha τ - lt * B.alpha τ) + (lt + pExp / 4) * B.alpha τ| + |pExp * B.a τ * B.alpha τ| :=
          abs_sub _ _
      _ ≤ (|deriv B.alpha τ - lt * B.alpha τ| + |(lt + pExp / 4) * B.alpha τ|) + |pExp * B.a τ * B.alpha τ| := by
          gcongr; exact abs_add_le _ _
      _ ≤ _ := by linarith
  have hT1 : |nA B τ lt s| ≤ cU * E * (betabar + DL * alpha1 + pExp * abar * alpha1) := by
    unfold nA; rw [hEe, abs_neg, abs_mul, abs_mul, abs_of_nonneg hcU, abs_of_nonneg hE0]
    exact mul_le_mul_of_nonneg_left hX (mul_nonneg hcU hE0)
  have hT2 : |nB B cθ τ s| ≤ cU * pExp * abar * alpha1 * E * (1 / 14) := by
    unfold nB; rw [hEB]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hcU, abs_of_nonneg hp,
      abs_of_nonneg hE0, abs_of_nonneg hes0]
    have hbc : |B.b τ| * |cθ| ≤ abar := by
      calc |B.b τ| * |cθ| ≤ abar * 1 := mul_le_mul hb hcθ (abs_nonneg _) hab0
        _ = abar := mul_one _
    have : |B.b τ| * |cθ| * |B.alpha τ| ≤ abar * alpha1 :=
      mul_le_mul hbc hα (abs_nonneg _) hab0
    calc cU * pExp * |B.b τ| * |cθ| * |B.alpha τ| * (E * Real.exp (-s))
        = cU * pExp * (|B.b τ| * |cθ| * |B.alpha τ|) * E * Real.exp (-s) := by ring
      _ ≤ cU * pExp * (abar * alpha1) * E * (1 / 14) := by gcongr
      _ = cU * pExp * abar * alpha1 * E * (1 / 14) := by ring
  have h1 : |pExp ^ 2 * nA B τ lt s| ≤ pExp ^ 2 * (cU * E * (betabar + DL * alpha1 + pExp * abar * alpha1)) := by
    rw [abs_mul, abs_of_nonneg hp2]; exact mul_le_mul_of_nonneg_left hT1 hp2
  have h2 : |(pExp - 1) ^ 2 * nB B cθ τ s| ≤ pExp ^ 2 * (cU * pExp * abar * alpha1 * E * (1 / 14)) := by
    rw [abs_mul]; exact mul_le_mul hp1 hT2 (abs_nonneg _) hp2
  calc _ ≤ _ + _ := abs_add_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ = pExp ^ 2 * r0F * E := by unfold r0F; ring

theorem continuous_d2nonEps (B : BSData) (cθ τ lt : ℝ) : Continuous (deriv (deriv (NonEps B cθ τ))) := by
  have e : deriv (deriv (NonEps B cθ τ)) = fun s => pExp ^ 2 * nA B τ lt s + (pExp - 1) ^ 2 * nB B cθ τ s := by
    funext s; exact d2nonEps_eq B cθ τ lt s
  rw [e]; unfold nA nB; fun_prop

theorem differentiable_drepsF (B : BSData) (cθ τ lt : ℝ) : Differentiable ℝ (deriv (NumD1.RepsF (B.alpha τ))) := by
  have hRd : ContDiff ℝ ∞ (deriv (Rforc B cθ τ)) := by
    simpa using (Rforc_contDiff B cθ τ).iterate_deriv 1
  have e : deriv (NumD1.RepsF (B.alpha τ)) = fun s => deriv (Rforc B cθ τ) s - deriv (NonEps B cθ τ) s := by
    funext s; rw [rforc_deriv B cθ τ lt]; ring
  rw [e]
  have hN : Differentiable ℝ (deriv (NonEps B cθ τ)) := fun s =>
    (((hasDerivAt_nA B τ lt s).const_mul pExp).add ((hasDerivAt_nB B cθ τ s).const_mul (pExp - 1))).differentiableAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => deriv_nonEps B cθ τ lt x)
  exact (hRd.differentiable (by simp)).sub hN

/-- `∂²R = NonEps″ + ∂²R_ε`. -/
theorem rforc_d2 (B : BSData) (cθ τ lt : ℝ) :
    iteratedDeriv 2 (Rforc B cθ τ) = fun s =>
      deriv (deriv (NonEps B cθ τ)) s + iteratedDeriv 2 (NumD1.RepsF (B.alpha τ)) s := by
  funext s
  rw [iteratedDeriv_two_eq, iteratedDeriv_two_eq, rforc_deriv B cθ τ lt]
  have hN : DifferentiableAt ℝ (deriv (NonEps B cθ τ)) s :=
    (((hasDerivAt_nA B τ lt s).const_mul pExp).add ((hasDerivAt_nB B cθ τ s).const_mul (pExp - 1))).differentiableAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => deriv_nonEps B cθ τ lt x)
  exact deriv_add hN (differentiable_drepsF B cθ τ lt s)

theorem continuous_d2repsF (B : BSData) (cθ τ lt : ℝ) :
    Continuous (iteratedDeriv 2 (NumD1.RepsF (B.alpha τ))) := by
  have hRd : ContDiff ℝ ∞ (deriv (Rforc B cθ τ)) := by
    simpa using (Rforc_contDiff B cθ τ).iterate_deriv 1
  have e : iteratedDeriv 2 (NumD1.RepsF (B.alpha τ)) = fun s =>
      iteratedDeriv 2 (Rforc B cθ τ) s - deriv (deriv (NonEps B cθ τ)) s := by
    funext s; rw [rforc_d2 B cθ τ lt]; ring
  rw [e]
  have hc : Continuous (iteratedDeriv 2 (Rforc B cθ τ)) := by
    have e2 : iteratedDeriv 2 (Rforc B cθ τ) = deriv (deriv (Rforc B cθ τ)) := funext (iteratedDeriv_two_eq _)
    rw [e2]; exact hRd.continuous_deriv (by simp)
  exact hc.sub (continuous_d2nonEps B cθ τ lt)

/-- Rational square-root witness `q_F2² ≥ Feps2₂` literal (pre-check `tools/a_forc2.py`). -/
def qF2 : ℝ := 1.7565568892e-8

theorem sqrt_F2_le : √(3.0854921048677e-16 : ℝ) ≤ qF2 := by
  rw [Real.sqrt_le_left (by unfold qF2; norm_num)]; unfold qF2; norm_num

/-- The literal arithmetic of the node `forc/2/F2` (room 1.0006e-9 rel). -/
theorem forc2_arith : (pExp ^ 2 * r0F * qI + qF2) ^ 2 ≤ F2_2 := by
  unfold r0F qI qF2 F2_2 cU betabar DL alpha1 pExp abar; norm_num

/-- **The forcing node `forc/2/F2`**, from explicit bounds at one time `τ`. -/
theorem forcing2_le_lit (hN : NumD1.NumForc) (hN2 : NumD1L2.NumForc2) (B : BSData) {cθ τ lt : ℝ} (hcθ : |cθ| ≤ 1)
    (hα : |B.alpha τ| ≤ alpha1) (hmod : |deriv B.alpha τ - lt * B.alpha τ| ≤ betabar) (hlt : |lt + pExp / 4| ≤ DL)
    (ha : |B.a τ| ≤ abar) (hb : |B.b τ| ≤ abar) :
    (∫ s in Real.log 14..Real.log 700, Cut.om s * iteratedDeriv 2 (Rforc B cθ τ) s ^ 2) ≤ F2_2 := by
  have hab := lo_le_hi
  have hW : ∀ x ∈ Icc (Real.log 14) (Real.log 700), 0 ≤ Cut.om x := fun x _ => om_nonneg x
  have cN := continuous_d2nonEps B cθ τ lt
  have cR := continuous_d2repsF B cθ τ lt
  have cO := Cut.continuous_om
  have cE : Continuous fun s : ℝ => Real.exp s ^ pExp := by
    have : (fun s : ℝ => Real.exp s ^ pExp) = fun s => Real.exp (s * pExp) := by
      funext s; rw [Real.exp_mul]
    rw [this]; fun_prop
  have iN : IntervalIntegrable (fun s => Cut.om s * deriv (deriv (NonEps B cθ τ)) s ^ 2) volume
      (Real.log 14) (Real.log 700) :=
    (by fun_prop : Continuous fun s => Cut.om s * deriv (deriv (NonEps B cθ τ)) s ^ 2).intervalIntegrable _ _
  have iR : IntervalIntegrable (fun s => Cut.om s * iteratedDeriv 2 (NumD1.RepsF (B.alpha τ)) s ^ 2) volume
      (Real.log 14) (Real.log 700) :=
    (by fun_prop : Continuous fun s => Cut.om s * iteratedDeriv 2 (NumD1.RepsF (B.alpha τ)) s ^ 2).intervalIntegrable _ _
  have iNR : IntervalIntegrable (fun s => Cut.om s * deriv (deriv (NonEps B cθ τ)) s
      * iteratedDeriv 2 (NumD1.RepsF (B.alpha τ)) s) volume (Real.log 14) (Real.log 700) :=
    (by fun_prop : Continuous fun s => Cut.om s * deriv (deriv (NonEps B cθ τ)) s
      * iteratedDeriv 2 (NumD1.RepsF (B.alpha τ)) s).intervalIntegrable _ _
  have iE : IntervalIntegrable (fun s => Cut.om s * (Real.exp s ^ pExp) ^ 2) volume (Real.log 14) (Real.log 700) :=
    (by fun_prop : Continuous fun s => Cut.om s * (Real.exp s ^ pExp) ^ 2).intervalIntegrable _ _
  have hM := wl2_add_le hab hW iN iR iNR
  rw [← rforc_d2 B cθ τ lt] at hM
  have hp : (0 : ℝ) ≤ pExp ^ 2 * r0F := mul_nonneg (sq_nonneg _) r0F_nonneg
  have hNw : wl2 Cut.om (Real.log 14) (Real.log 700) (deriv (deriv (NonEps B cθ τ)))
      ≤ pExp ^ 2 * r0F * wl2 Cut.om (Real.log 14) (Real.log 700) (fun s => Real.exp s ^ pExp) := by
    refine wl2_le_mul_of_abs_le hab hW hp (fun s hs => ?_) iN iE
    have hpos : 0 ≤ Real.exp s ^ pExp := Real.rpow_nonneg (Real.exp_pos s).le _
    rw [abs_of_nonneg hpos]
    exact d2nonEps_abs_le B hcθ hα hmod hlt ha hb hs.1
  have hEw : wl2 Cut.om (Real.log 14) (Real.log 700) (fun s => Real.exp s ^ pExp) ≤ qI := by
    unfold wl2; rw [int_om_exp2p]
    exact (Real.sqrt_le_sqrt hN.I_int).trans sqrt_I_le
  have hRw : wl2 Cut.om (Real.log 14) (Real.log 700) (iteratedDeriv 2 (NumD1.RepsF (B.alpha τ))) ≤ qF2 := by
    unfold wl2
    exact (Real.sqrt_le_sqrt (hN2.Feps2_2 (B.alpha τ) hα)).trans sqrt_F2_le
  have htot : wl2 Cut.om (Real.log 14) (Real.log 700) (iteratedDeriv 2 (Rforc B cθ τ)) ≤ pExp ^ 2 * r0F * qI + qF2 := by
    have := mul_le_mul_of_nonneg_left hEw hp
    linarith
  rw [← wl2_sq hab hW]
  calc wl2 Cut.om (Real.log 14) (Real.log 700) (iteratedDeriv 2 (Rforc B cθ τ)) ^ 2
        ≤ (pExp ^ 2 * r0F * qI + qF2) ^ 2 := pow_le_pow_left₀ (wl2_nonneg _ _ _ _) htot 2
    _ ≤ F2_2 := forc2_arith

/-- **`Forcing2Spec`** (`Asm2Stmt.lean`): node `forc/2/F2` under `SAHypT`. -/
theorem forcing2Spec_holds : Forcing2Spec := by
  intro S D B τ' N2 h hN hN2 cθ hcθ τ hτ
  obtain ⟨lt, hlt, hmod⟩ := h.alpha_mod
  have hτI : τ ∈ Icc B.τ₁ τ' := ⟨hτ.1.le, hτ.2.le⟩
  have hab := h.ab τ hτI
  show _ ≤ F2_2
  exact forcing2_le_lit hN hN2 B hcθ (h.alpha_le τ hτI) (hmod τ hτ) hlt hab.1 hab.2

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm2.A.d2nonEps_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms d2nonEps_abs_le
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm2.A.forc2_arith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms forc2_arith
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm2.A.forcing2_le_lit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms forcing2_le_lit
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm2.A.forcing2Spec_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms forcing2Spec_holds

end CWFlow.Hairclip.Step3.SA.D1.Asm2.A
