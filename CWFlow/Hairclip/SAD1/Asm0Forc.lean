import CWFlow.Hairclip.SAD1.NumD1Link
import CWFlow.Hairclip.SAD1.EnergyId
import CWFlow.Hairclip.SAD1.HypT
import CWFlow.Hairclip.Toolkit.WL2

/-!
# D1_ASM, level 0: the forcing node `forc/0/F2` (unit U10, `SA:281–290`)

Records `writeup/lean_wp/D1_ASM/`. New file; nothing existing is edited.

d1_tree node `forc/0/F2` (`step3nl_v4c_d1export/d1_replay_v3.py`, section 4): `F2 = (r₀′ p⁰ √I_int + √Feps2₀)²`,
`r₀′ = R3.r0_honest(β̄, α₁, ā, ā) = c_U(β̄ + D_L α₁) + c_U p α₁ (ā + ā/14)` (`SA:286`), target `SAlit.F2 0`.

* `nonEps_abs_le`: the non-`ε` part `−c_U α′ y^p − c U_s` of `UEq.Rforc` (`forcing_nonEps`) is `≤ r₀′ y^p` in absolute
  value on `y ≥ 14`, under `|α| ≤ α₁`, `|α′ − λ̃α| ≤ β̄`, `|λ̃ + p/4| ≤ D_L`, `|a|, |b| ≤ ā`, `|cθ| ≤ 1` (`SA:285–286`).
* `int_om_exp2p`: `∫_{ln 14}^{ln 700} ω (e^{s})^{2p} ds = 28∫₁₄⁷⁰⁰ y^{2p−2} dy` (change of variables `y = e^s`).
* `forcing0_le_lit`: Minkowski in `L²(ω)` with `NumForc.Feps2_0`, `NumForc.I_int`, and the literal arithmetic
  `(r₀′ q_I + q_F)² ≤ F2_0` with rational square-root witnesses `q_I² ≥ I_int`, `q_F² ≥ Feps2₀` (room 1.0027e-9).
* `forcing0_le`: the same under `SAHypT` — exactly the hypothesis `hF` of `level_bound_0T` with `F2 = SAlit.F2 0`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.Asm0

open CWFlow.Hairclip.K6 (wl2 wl2_nonneg wl2_sq)
open CWFlow.Hairclip.Toolkit (wl2_add_le wl2_le_mul_of_abs_le)

/-- `r₀′` of `SA:286` from the `SA/Consts` literals (`R3.r0_honest(β̄, α₁, ā, ā)`). -/
def r0F : ℝ := cU * (betabar + DL * alpha1) + cU * pExp * alpha1 * (abar + abar / 14)

theorem r0F_nonneg : 0 ≤ r0F := by
  unfold r0F cU betabar DL alpha1 pExp abar; norm_num

/-- The non-`ε` part of the forcing (`NumD1.Rforc_split`). -/
def NonEps (B : BSData) (cθ τ s : ℝ) : ℝ :=
  -(cU * deriv B.alpha τ * Real.exp s ^ pExp) - cOf (B.a τ) (B.b τ) cθ s * deriv (Usl B τ) s

/-- **The non-`ε` bound** (`SA:285–286`): `|NonEps| ≤ r₀′ e^{ps}` for `s ≥ ln 14`. -/
theorem nonEps_abs_le (B : BSData) {cθ τ lt s : ℝ} (hcθ : |cθ| ≤ 1) (hα : |B.alpha τ| ≤ alpha1)
    (hmod : |deriv B.alpha τ - lt * B.alpha τ| ≤ betabar) (hlt : |lt + pExp / 4| ≤ DL)
    (ha : |B.a τ| ≤ abar) (hb : |B.b τ| ≤ abar) (hs : Real.log 14 ≤ s) :
    |NonEps B cθ τ s| ≤ r0F * Real.exp s ^ pExp := by
  unfold NonEps
  rw [forcing_nonEps B cθ τ s lt]
  set E := Real.exp s ^ pExp with hE
  have hE0 : 0 ≤ E := Real.rpow_nonneg (Real.exp_pos s).le _
  have hes : Real.exp (-s) ≤ 1 / 14 := by
    rw [Real.exp_neg, one_div]
    have : (14 : ℝ) ≤ Real.exp s := by
      calc (14 : ℝ) = Real.exp (Real.log 14) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp s := Real.exp_le_exp.2 hs
    exact inv_anti₀ (by norm_num) this
  have hes0 : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
  have hp : (0 : ℝ) ≤ pExp := by unfold pExp; norm_num
  have hcU : (0 : ℝ) ≤ cU := by unfold cU; norm_num
  have hα0 : 0 ≤ alpha1 := by unfold alpha1; norm_num
  have hab0 : 0 ≤ abar := by unfold abar; norm_num
  -- the bracket
  have hX : |(deriv B.alpha τ - lt * B.alpha τ) + (lt + pExp / 4) * B.alpha τ - pExp * B.a τ * B.alpha τ|
      ≤ betabar + DL * alpha1 + pExp * abar * alpha1 := by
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
  have hT1 : |-(cU * E * ((deriv B.alpha τ - lt * B.alpha τ) + (lt + pExp / 4) * B.alpha τ
      - pExp * B.a τ * B.alpha τ))| ≤ cU * E * (betabar + DL * alpha1 + pExp * abar * alpha1) := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hcU, abs_of_nonneg hE0]
    exact mul_le_mul_of_nonneg_left hX (mul_nonneg hcU hE0)
  have hT2 : |cU * pExp * B.b τ * cθ * B.alpha τ * E * Real.exp (-s)| ≤ cU * pExp * abar * alpha1 * E * (1 / 14) := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hcU, abs_of_nonneg hp,
      abs_of_nonneg hE0, abs_of_nonneg hes0]
    have hbc : |B.b τ| * |cθ| ≤ abar := by
      calc |B.b τ| * |cθ| ≤ abar * 1 := mul_le_mul hb hcθ (abs_nonneg _) hab0
        _ = abar := mul_one _
    have : |B.b τ| * |cθ| * |B.alpha τ| ≤ abar * alpha1 :=
      mul_le_mul hbc hα (abs_nonneg _) hab0
    calc cU * pExp * |B.b τ| * |cθ| * |B.alpha τ| * E * Real.exp (-s)
        = cU * pExp * (|B.b τ| * |cθ| * |B.alpha τ|) * E * Real.exp (-s) := by ring
      _ ≤ cU * pExp * (abar * alpha1) * E * (1 / 14) := by
          gcongr
      _ = cU * pExp * abar * alpha1 * E * (1 / 14) := by ring
  calc _ ≤ _ + _ := abs_add_le _ _
    _ ≤ cU * E * (betabar + DL * alpha1 + pExp * abar * alpha1) + cU * pExp * abar * alpha1 * E * (1 / 14) :=
        add_le_add hT1 hT2
    _ = r0F * E := by unfold r0F; ring

theorem continuous_nonEps (B : BSData) (cθ τ : ℝ) : Continuous (NonEps B cθ τ) := by
  have e : NonEps B cθ τ = fun s => -(cU * deriv B.alpha τ * Real.exp (s * pExp))
      - (1 / 4 - B.a τ - B.b τ * cθ * Real.exp (-s)) * (pExp * (cU * B.alpha τ * Real.exp (s * pExp))) := by
    funext s; simp only [NonEps, deriv_Usl]; simp only [Usl_eq, cOf, ← Real.exp_mul]
  rw [e]; fun_prop

theorem rforc_split' (B : BSData) (cθ τ : ℝ) :
    Rforc B cθ τ = fun s => NonEps B cθ τ s + NumD1.RepsF (B.alpha τ) s := by
  funext s; exact NumD1.Rforc_split B cθ τ s

theorem continuous_repsF (B : BSData) (cθ τ : ℝ) : Continuous (NumD1.RepsF (B.alpha τ)) := by
  have e : NumD1.RepsF (B.alpha τ) = fun s => Rforc B cθ τ s - NonEps B cθ τ s := by
    funext s; rw [rforc_split' B cθ τ]; ring
  rw [e]; exact (Rforc_contDiff B cθ τ).continuous.sub (continuous_nonEps B cθ τ)

theorem om_nonneg (s : ℝ) : 0 ≤ Cut.om s := by unfold Cut.om; positivity

theorem lo_le_hi : Real.log 14 ≤ Real.log 700 := Real.log_le_log (by norm_num) (by norm_num)

/-- `∫_{ln 14}^{ln 700} ω (e^s)^{2p} ds = 28∫₁₄⁷⁰⁰ y^{2p−2} dy`. -/
theorem int_om_exp2p :
    (∫ s in Real.log 14..Real.log 700, Cut.om s * (Real.exp s ^ pExp) ^ 2)
      = 28 * ∫ y in (14 : ℝ)..700, y ^ (2 * pExp - 2) := by
  have hcv := intervalIntegral.integral_comp_mul_deriv' (a := Real.log 14) (b := Real.log 700)
    (f := Real.exp) (f' := Real.exp) (g := fun y => 28 * y ^ (2 * pExp - 2))
    (fun x _ => Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn ?_
  · rw [Real.exp_log (by norm_num), Real.exp_log (by norm_num)] at hcv
    rw [← intervalIntegral.integral_const_mul, ← hcv]
    congr 1; funext s
    simp only [Function.comp, Cut.om, ← Real.exp_mul]
    rw [pow_two, ← Real.exp_add, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2; ring
  · refine ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.rpow_const continuousOn_id fun y hy => Or.inl ?_
    obtain ⟨x, -, rfl⟩ := hy; exact (Real.exp_pos x).ne'

/-- Rational square-root witnesses (`q_I² ≥ I_int` literal, `q_F² ≥ Feps2₀` literal). -/
def qI : ℝ := 159.2486838184386
def qF0 : ℝ := 1.983978480666915e-9

theorem sqrt_I_le : √(2.5360143297905e4 : ℝ) ≤ qI := by
  rw [Real.sqrt_le_left (by unfold qI; norm_num)]; unfold qI; norm_num

theorem sqrt_F0_le : √(3.9361706117494e-18 : ℝ) ≤ qF0 := by
  rw [Real.sqrt_le_left (by unfold qF0; norm_num)]; unfold qF0; norm_num

/-- The literal arithmetic of the node `forc/0/F2` (room 1.0027e-9). -/
theorem forc0_arith : (r0F * qI + qF0) ^ 2 ≤ F2_0 := by
  unfold r0F qI qF0 F2_0 cU betabar DL alpha1 pExp abar; norm_num

/-- **The forcing node `forc/0/F2`**, from explicit bounds at one time `τ`. -/
theorem forcing0_le_lit (hN : NumD1.NumForc) (B : BSData) {cθ τ lt : ℝ} (hcθ : |cθ| ≤ 1)
    (hα : |B.alpha τ| ≤ alpha1) (hmod : |deriv B.alpha τ - lt * B.alpha τ| ≤ betabar) (hlt : |lt + pExp / 4| ≤ DL)
    (ha : |B.a τ| ≤ abar) (hb : |B.b τ| ≤ abar) :
    (∫ s in Real.log 14..Real.log 700, Cut.om s * Rforc B cθ τ s ^ 2) ≤ F2_0 := by
  have hab := lo_le_hi
  have hW : ∀ x ∈ Icc (Real.log 14) (Real.log 700), 0 ≤ Cut.om x := fun x _ => om_nonneg x
  have cN := continuous_nonEps B cθ τ
  have cR := continuous_repsF B cθ τ
  have cO := Cut.continuous_om
  have cE : Continuous fun s : ℝ => Real.exp s ^ pExp := by
    have : (fun s : ℝ => Real.exp s ^ pExp) = fun s => Real.exp (s * pExp) := by
      funext s; rw [Real.exp_mul]
    rw [this]; fun_prop
  have iN : IntervalIntegrable (fun s => Cut.om s * NonEps B cθ τ s ^ 2) volume (Real.log 14) (Real.log 700) :=
    (by fun_prop : Continuous fun s => Cut.om s * NonEps B cθ τ s ^ 2).intervalIntegrable _ _
  have iR : IntervalIntegrable (fun s => Cut.om s * NumD1.RepsF (B.alpha τ) s ^ 2) volume
      (Real.log 14) (Real.log 700) :=
    (by fun_prop : Continuous fun s => Cut.om s * NumD1.RepsF (B.alpha τ) s ^ 2).intervalIntegrable _ _
  have iNR : IntervalIntegrable (fun s => Cut.om s * NonEps B cθ τ s * NumD1.RepsF (B.alpha τ) s) volume
      (Real.log 14) (Real.log 700) :=
    (by fun_prop : Continuous fun s => Cut.om s * NonEps B cθ τ s * NumD1.RepsF (B.alpha τ) s).intervalIntegrable _ _
  have iE : IntervalIntegrable (fun s => Cut.om s * (Real.exp s ^ pExp) ^ 2) volume (Real.log 14) (Real.log 700) :=
    (by fun_prop : Continuous fun s => Cut.om s * (Real.exp s ^ pExp) ^ 2).intervalIntegrable _ _
  -- Minkowski
  have hM := wl2_add_le hab hW iN iR iNR
  have eR : (fun s => NonEps B cθ τ s + NumD1.RepsF (B.alpha τ) s) = Rforc B cθ τ := (rforc_split' B cθ τ).symm
  rw [eR] at hM
  -- the non-ε norm
  have hNw : wl2 Cut.om (Real.log 14) (Real.log 700) (NonEps B cθ τ)
      ≤ r0F * wl2 Cut.om (Real.log 14) (Real.log 700) (fun s => Real.exp s ^ pExp) := by
    refine wl2_le_mul_of_abs_le hab hW r0F_nonneg (fun s hs => ?_) iN iE
    have hpos : 0 ≤ Real.exp s ^ pExp := Real.rpow_nonneg (Real.exp_pos s).le _
    rw [abs_of_nonneg hpos]
    exact nonEps_abs_le B hcθ hα hmod hlt ha hb hs.1
  have hEw : wl2 Cut.om (Real.log 14) (Real.log 700) (fun s => Real.exp s ^ pExp) ≤ qI := by
    unfold wl2; rw [int_om_exp2p]
    exact (Real.sqrt_le_sqrt hN.I_int).trans sqrt_I_le
  have hRw : wl2 Cut.om (Real.log 14) (Real.log 700) (NumD1.RepsF (B.alpha τ)) ≤ qF0 := by
    unfold wl2
    have h0 := hN.Feps2_0 (B.alpha τ) hα
    simp only [iteratedDeriv_zero] at h0
    exact (Real.sqrt_le_sqrt h0).trans sqrt_F0_le
  have htot : wl2 Cut.om (Real.log 14) (Real.log 700) (Rforc B cθ τ) ≤ r0F * qI + qF0 := by
    have := mul_le_mul_of_nonneg_left hEw r0F_nonneg
    linarith
  rw [← wl2_sq hab hW]
  calc wl2 Cut.om (Real.log 14) (Real.log 700) (Rforc B cθ τ) ^ 2 ≤ (r0F * qI + qF0) ^ 2 :=
        pow_le_pow_left₀ (wl2_nonneg _ _ _ _) htot 2
    _ ≤ F2_0 := forc0_arith

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

/-- **`forc/0/F2` under `SAHypT`**: the hypothesis `hF` of `level_bound_0T` with `F2 = SAlit.F2 0`, at every
`τ ∈ (τ₁, τ′)` and every `|cθ| ≤ 1`. -/
theorem forcing0_le (h : SAHypT S D B τ' N2) (hN : NumD1.NumForc) {cθ : ℝ} (hcθ : |cθ| ≤ 1)
    {τ : ℝ} (hτ : τ ∈ Ioo B.τ₁ τ') :
    (∫ s in Real.log 14..Real.log 700, Cut.om s * Rforc B cθ τ s ^ 2) ≤ SAlit.F2 0 := by
  obtain ⟨lt, hlt, hmod⟩ := h.alpha_mod
  have hτI : τ ∈ Icc B.τ₁ τ' := ⟨hτ.1.le, hτ.2.le⟩
  have hab := h.ab τ hτI
  show _ ≤ F2_0
  exact forcing0_le_lit hN B hcθ (h.alpha_le τ hτI) (hmod τ hτ) hlt hab.1 hab.2

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm0.nonEps_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nonEps_abs_le
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm0.int_om_exp2p' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms int_om_exp2p
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm0.forc0_arith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms forc0_arith
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm0.forcing0_le_lit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms forcing0_le_lit
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm0.forcing0_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms forcing0_le

end CWFlow.Hairclip.Step3.SA.D1.Asm0
