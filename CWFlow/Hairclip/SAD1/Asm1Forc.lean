import CWFlow.Hairclip.SAD1.Asm0Forc
import CWFlow.Hairclip.SAD1.Asm1Stmt

/-!
# D1_L1, level 1: the forcing node `forc/1/F2` (`SA:281–290`)

Records `writeup/lean_wp/D1_L1/`. New file; nothing existing is edited.

d1_tree node `forc/1/F2`: `F2 = (r₀′ p √I_int + √Feps2₁)²`, target `SAlit.F2 1` (room 9.98e-10, `D1_L1/tools/pw1_base.py`).

* `nonEps_split`: `NonEps = A + B` with `A = −c_U e^{ps}·K` (`K` the bracket of `forcing_nonEps`), `B = c_U p b cθ α e^{(p−1)s}`;
* `hasDerivAt_nonEps`: `NonEps′ = p·A + (p − 1)·B`;
* `dnonEps_abs_le`: `|NonEps′| ≤ p r₀′ e^{ps}` on `s ≥ ln 14` (`|p − 1| ≤ p`);
* `forcing1_le_lit`, `forcing1_le`: Minkowski in `L²(ω)` with `NumForc.Feps2_1`, `NumForc.I_int`; the hypothesis `hF` of
  `level_bound_1T` with `F2 = SAlit.F2 1`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.Asm1

open CWFlow.Hairclip.K6 (wl2 wl2_nonneg wl2_sq)
open CWFlow.Hairclip.Toolkit (wl2_add_le wl2_le_mul_of_abs_le)
open Asm0 (NonEps r0F r0F_nonneg qI sqrt_I_le int_om_exp2p om_nonneg lo_le_hi rforc_split' continuous_nonEps
  continuous_repsF)

/-- The bracket `K = (α′ − λ̃α) + (λ̃ + p/4)α − p a α`. -/
def Kbr (B : BSData) (τ lt : ℝ) : ℝ :=
  (deriv B.alpha τ - lt * B.alpha τ) + (lt + pExp / 4) * B.alpha τ - pExp * B.a τ * B.alpha τ

def nA (B : BSData) (τ lt s : ℝ) : ℝ := -(cU * Real.exp (s * pExp) * Kbr B τ lt)
def nB (B : BSData) (cθ τ s : ℝ) : ℝ := cU * pExp * B.b τ * cθ * B.alpha τ * Real.exp (s * (pExp - 1))

theorem nonEps_split (B : BSData) (cθ τ lt : ℝ) :
    NonEps B cθ τ = fun s => nA B τ lt s + nB B cθ τ s := by
  funext s
  unfold NonEps
  rw [forcing_nonEps B cθ τ s lt]
  unfold nA nB Kbr
  rw [← Real.exp_mul, mul_assoc (cU * pExp * B.b τ * cθ * B.alpha τ), ← Real.exp_add]
  ring_nf

theorem hasDerivAt_nonEps (B : BSData) (cθ τ lt s : ℝ) :
    HasDerivAt (NonEps B cθ τ) (pExp * nA B τ lt s + (pExp - 1) * nB B cθ τ s) s := by
  rw [nonEps_split B cθ τ lt]
  have h1 : HasDerivAt (fun s => Real.exp (s * pExp)) (Real.exp (s * pExp) * (1 * pExp)) s :=
    ((hasDerivAt_id s).mul_const pExp).exp
  have h2 : HasDerivAt (fun s => Real.exp (s * (pExp - 1))) (Real.exp (s * (pExp - 1)) * (1 * (pExp - 1))) s :=
    ((hasDerivAt_id s).mul_const (pExp - 1)).exp
  have hA := ((h1.const_mul cU).mul_const (Kbr B τ lt)).neg
  have hB := h2.const_mul (cU * pExp * B.b τ * cθ * B.alpha τ)
  exact (hA.add hB).congr_deriv (by unfold nA nB; ring)

theorem deriv_nonEps (B : BSData) (cθ τ lt s : ℝ) :
    deriv (NonEps B cθ τ) s = pExp * nA B τ lt s + (pExp - 1) * nB B cθ τ s :=
  (hasDerivAt_nonEps B cθ τ lt s).deriv

/-- **`|NonEps′| ≤ p r₀′ e^{ps}`** for `s ≥ ln 14`. -/
theorem dnonEps_abs_le (B : BSData) {cθ τ lt s : ℝ} (hcθ : |cθ| ≤ 1) (hα : |B.alpha τ| ≤ alpha1)
    (hmod : |deriv B.alpha τ - lt * B.alpha τ| ≤ betabar) (hlt : |lt + pExp / 4| ≤ DL)
    (ha : |B.a τ| ≤ abar) (hb : |B.b τ| ≤ abar) (hs : Real.log 14 ≤ s) :
    |deriv (NonEps B cθ τ) s| ≤ pExp * r0F * Real.exp s ^ pExp := by
  rw [deriv_nonEps B cθ τ lt s]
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
  have hp1 : |pExp - 1| ≤ pExp := by unfold pExp; norm_num [abs_of_nonneg]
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
  have h1 : |pExp * nA B τ lt s| ≤ pExp * (cU * E * (betabar + DL * alpha1 + pExp * abar * alpha1)) := by
    rw [abs_mul, abs_of_nonneg hp]; exact mul_le_mul_of_nonneg_left hT1 hp
  have h2 : |(pExp - 1) * nB B cθ τ s| ≤ pExp * (cU * pExp * abar * alpha1 * E * (1 / 14)) := by
    rw [abs_mul]; exact mul_le_mul hp1 hT2 (abs_nonneg _) hp
  calc _ ≤ _ + _ := abs_add_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ = pExp * r0F * E := by unfold r0F; ring

theorem rforc_deriv (B : BSData) (cθ τ lt : ℝ) :
    deriv (Rforc B cθ τ) = fun s => deriv (NonEps B cθ τ) s + deriv (NumD1.RepsF (B.alpha τ)) s := by
  funext s
  have hR : DifferentiableAt ℝ (NumD1.RepsF (B.alpha τ)) s := by
    have e : NumD1.RepsF (B.alpha τ) = fun s => Rforc B cθ τ s - NonEps B cθ τ s := by
      funext s; rw [rforc_split' B cθ τ]; ring
    rw [e]
    exact ((Rforc_contDiff B cθ τ).differentiable (by simp) s).sub (hasDerivAt_nonEps B cθ τ lt s).differentiableAt
  rw [rforc_split' B cθ τ]
  exact deriv_add (hasDerivAt_nonEps B cθ τ lt s).differentiableAt hR

theorem continuous_dnonEps (B : BSData) (cθ τ lt : ℝ) : Continuous (deriv (NonEps B cθ τ)) := by
  have e : deriv (NonEps B cθ τ) = fun s => pExp * nA B τ lt s + (pExp - 1) * nB B cθ τ s := by
    funext s; exact deriv_nonEps B cθ τ lt s
  rw [e]; unfold nA nB; fun_prop

theorem continuous_drepsF (B : BSData) (cθ τ lt : ℝ) : Continuous (deriv (NumD1.RepsF (B.alpha τ))) := by
  have e : deriv (NumD1.RepsF (B.alpha τ)) = fun s => deriv (Rforc B cθ τ) s - deriv (NonEps B cθ τ) s := by
    funext s; rw [rforc_deriv B cθ τ lt]; ring
  rw [e]
  exact ((Rforc_contDiff B cθ τ).continuous_deriv (by simp)).sub (continuous_dnonEps B cθ τ lt)

/-- Rational square-root witness `q_F1² ≥ Feps2₁` literal. -/
def qF1 : ℝ := 5.903445526e-9

theorem sqrt_F1_le : √(3.4850669069932e-17 : ℝ) ≤ qF1 := by
  rw [Real.sqrt_le_left (by unfold qF1; norm_num)]; unfold qF1; norm_num

/-- The literal arithmetic of the node `forc/1/F2` (room 9.98e-10). -/
theorem forc1_arith : (pExp * r0F * qI + qF1) ^ 2 ≤ F2_1 := by
  unfold r0F qI qF1 F2_1 cU betabar DL alpha1 pExp abar; norm_num

/-- **The forcing node `forc/1/F2`**, from explicit bounds at one time `τ`. -/
theorem forcing1_le_lit (hN : NumD1.NumForc) (B : BSData) {cθ τ lt : ℝ} (hcθ : |cθ| ≤ 1)
    (hα : |B.alpha τ| ≤ alpha1) (hmod : |deriv B.alpha τ - lt * B.alpha τ| ≤ betabar) (hlt : |lt + pExp / 4| ≤ DL)
    (ha : |B.a τ| ≤ abar) (hb : |B.b τ| ≤ abar) :
    (∫ s in Real.log 14..Real.log 700, Cut.om s * deriv (Rforc B cθ τ) s ^ 2) ≤ F2_1 := by
  have hab := lo_le_hi
  have hW : ∀ x ∈ Icc (Real.log 14) (Real.log 700), 0 ≤ Cut.om x := fun x _ => om_nonneg x
  have cN := continuous_dnonEps B cθ τ lt
  have cR := continuous_drepsF B cθ τ lt
  have cO := Cut.continuous_om
  have cE : Continuous fun s : ℝ => Real.exp s ^ pExp := by
    have : (fun s : ℝ => Real.exp s ^ pExp) = fun s => Real.exp (s * pExp) := by
      funext s; rw [Real.exp_mul]
    rw [this]; fun_prop
  have iN : IntervalIntegrable (fun s => Cut.om s * deriv (NonEps B cθ τ) s ^ 2) volume (Real.log 14) (Real.log 700) :=
    (by fun_prop : Continuous fun s => Cut.om s * deriv (NonEps B cθ τ) s ^ 2).intervalIntegrable _ _
  have iR : IntervalIntegrable (fun s => Cut.om s * deriv (NumD1.RepsF (B.alpha τ)) s ^ 2) volume
      (Real.log 14) (Real.log 700) :=
    (by fun_prop : Continuous fun s => Cut.om s * deriv (NumD1.RepsF (B.alpha τ)) s ^ 2).intervalIntegrable _ _
  have iNR : IntervalIntegrable (fun s => Cut.om s * deriv (NonEps B cθ τ) s * deriv (NumD1.RepsF (B.alpha τ)) s)
      volume (Real.log 14) (Real.log 700) :=
    (by fun_prop : Continuous fun s => Cut.om s * deriv (NonEps B cθ τ) s
      * deriv (NumD1.RepsF (B.alpha τ)) s).intervalIntegrable _ _
  have iE : IntervalIntegrable (fun s => Cut.om s * (Real.exp s ^ pExp) ^ 2) volume (Real.log 14) (Real.log 700) :=
    (by fun_prop : Continuous fun s => Cut.om s * (Real.exp s ^ pExp) ^ 2).intervalIntegrable _ _
  have hM := wl2_add_le hab hW iN iR iNR
  rw [← rforc_deriv B cθ τ lt] at hM
  have hp : (0 : ℝ) ≤ pExp * r0F := mul_nonneg (by unfold pExp; norm_num) r0F_nonneg
  have hNw : wl2 Cut.om (Real.log 14) (Real.log 700) (deriv (NonEps B cθ τ))
      ≤ pExp * r0F * wl2 Cut.om (Real.log 14) (Real.log 700) (fun s => Real.exp s ^ pExp) := by
    refine wl2_le_mul_of_abs_le hab hW hp (fun s hs => ?_) iN iE
    have hpos : 0 ≤ Real.exp s ^ pExp := Real.rpow_nonneg (Real.exp_pos s).le _
    rw [abs_of_nonneg hpos]
    exact dnonEps_abs_le B hcθ hα hmod hlt ha hb hs.1
  have hEw : wl2 Cut.om (Real.log 14) (Real.log 700) (fun s => Real.exp s ^ pExp) ≤ qI := by
    unfold wl2; rw [int_om_exp2p]
    exact (Real.sqrt_le_sqrt hN.I_int).trans sqrt_I_le
  have hRw : wl2 Cut.om (Real.log 14) (Real.log 700) (deriv (NumD1.RepsF (B.alpha τ))) ≤ qF1 := by
    unfold wl2
    have h0 := hN.Feps2_1 (B.alpha τ) hα
    simp only [iteratedDeriv_one] at h0
    exact (Real.sqrt_le_sqrt h0).trans sqrt_F1_le
  have htot : wl2 Cut.om (Real.log 14) (Real.log 700) (deriv (Rforc B cθ τ)) ≤ pExp * r0F * qI + qF1 := by
    have := mul_le_mul_of_nonneg_left hEw hp
    linarith
  rw [← wl2_sq hab hW]
  calc wl2 Cut.om (Real.log 14) (Real.log 700) (deriv (Rforc B cθ τ)) ^ 2 ≤ (pExp * r0F * qI + qF1) ^ 2 :=
        pow_le_pow_left₀ (wl2_nonneg _ _ _ _) htot 2
    _ ≤ F2_1 := forc1_arith

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

/-- **`forc/1/F2` under `SAHypT`**: the hypothesis `hF` of `level_bound_1T` with `F2 = SAlit.F2 1`. -/
theorem forcing1_le (h : SAHypT S D B τ' N2) (hN : NumD1.NumForc) {cθ : ℝ} (hcθ : |cθ| ≤ 1)
    {τ : ℝ} (hτ : τ ∈ Ioo B.τ₁ τ') :
    (∫ s in Real.log 14..Real.log 700, Cut.om s * deriv (Rforc B cθ τ) s ^ 2) ≤ SAlit.F2 1 := by
  obtain ⟨lt, hlt, hmod⟩ := h.alpha_mod
  have hτI : τ ∈ Icc B.τ₁ τ' := ⟨hτ.1.le, hτ.2.le⟩
  have hab := h.ab τ hτI
  show _ ≤ F2_1
  exact forcing1_le_lit hN B hcθ (h.alpha_le τ hτI) (hmod τ hτ) hlt hab.1 hab.2

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm1.dnonEps_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dnonEps_abs_le
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm1.forc1_arith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms forc1_arith
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm1.forcing1_le_lit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms forcing1_le_lit
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm1.forcing1_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms forcing1_le

end CWFlow.Hairclip.Step3.SA.D1.Asm1
