import CWFlow.Hairclip.SAD1.EnergyId

/-!
# WP-23a: the (D1) skeleton at levels 0, 1 — Step 1 and Step 6 applied to the energy identity

Design `writeup/lean_wp/WP23a_DESIGN/DESIGN_D1.md` §2.5 (`transport_j`), §2.7 (`forcing_j`); text `SA:205–206`,
`SA:281–282` (`lemmaU/bulk/fix27_texts_v44/lemmaS_A_v44.tex`). Records `lean_wp/WP23a_L2/`.

* `forcing_le` (Step 6, `SA:282`, **field-parametric**): for any `F2` with `∫_{14}^{700} ω |∂_s^jR|² ds ≤ F2`,
  `∫ ωη_A² · 2z_j ∂_s^jR ≤ 2 √(E^A_j) √F2` (Cauchy–Schwarz, `η_A² ≤ 1`). The bound `F2_j` itself
  (`F_j ≤ r₀′p^j√I_int + √F^ε_j`, `SA:290`) is **not** proved here: it needs the F6 fields (`d1_export`, not approved).
* `level_bound_0`, `level_bound_1`: `d/dτ E^A_j ≤ −(c_min − b̄/14) E^A_j + c̄ ∫_{ln 14}^{ln 28} ω rem₁ z_j²
  + Σ_i ∫ CZ_{j,i} + 2√(E^A_j)√F2`, with `c_min = ¼ − ā − ā/14`, `c̄ = ¼ + ā + ā/14` (`ā = b̄ = abar`, `SA/Consts`),
  from `energy_id_j`, `Cut.transport_le` (`|1 − 2j| = 1` at `j = 0, 1`) and `forcing_le`.
  What is left for (D1) is the bound of the divergence-form sum `Σ_i ∫ CZ_{j,i}` (base, ramp and outer classes,
  units U6–U9) and the time integration (U11).
-/

open Set Real MeasureTheory intervalIntegral Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1

open Cut (JetOn XiJ epsF)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700

theorem eta_mem (s : ℝ) : 0 ≤ Cut.eta s ∧ Cut.eta s ≤ 1 := by
  unfold Cut.eta
  have a0 := LemmaO.sstep_nonneg (Cut.tin s); have a1 := LemmaO.sstep_le_one (Cut.tin s)
  have b0 := LemmaO.sstep_nonneg (Cut.tout s); have b1 := LemmaO.sstep_le_one (Cut.tout s)
  constructor
  · exact mul_nonneg a0 (by linarith)
  · nlinarith

theorem wA_le_om (s : ℝ) : wA s ≤ Cut.om s := by
  rw [Cut.wA_eq]
  obtain ⟨h0, h1⟩ := eta_mem s
  have : Cut.eta s ^ 2 ≤ 1 := by nlinarith
  calc Cut.om s * Cut.eta s ^ 2 ≤ Cut.om s * 1 := mul_le_mul_of_nonneg_left this (Cut.om_nonneg s)
    _ = Cut.om s := mul_one _

/-- **Step 6, field-parametric** (`SA:282`): `∫ Ξ·2zR ≤ 2√(∫Ξz²)√F2` whenever `∫ ω R² ≤ F2`. -/
theorem forcing_le {z R : ℝ → ℝ} (hz : ContinuousOn z (Icc lo hi)) (hR : ContinuousOn R (Icc lo hi)) {F2 : ℝ}
    (hF : (∫ s in lo..hi, Cut.om s * R s ^ 2) ≤ F2) :
    (∫ s in lo..hi, wA s * (2 * z s * R s)) ≤ 2 * √(∫ s in lo..hi, wA s * z s ^ 2) * √F2 := by
  have hab : lo ≤ hi := log14_lt_log700.le
  have hW : ∀ x ∈ Icc lo hi, 0 ≤ wA x := fun x _ => Cut.wA_nonneg x
  have hWc := continuous_wA.continuousOn (s := Icc lo hi)
  have hom := Cut.continuous_om.continuousOn (s := Icc lo hi)
  have CS := K6.integral_W_abs_mul_le hab hW hWc hz hR
  have i1 : IntervalIntegrable (fun s => wA s * (2 * z s * R s)) volume lo hi :=
    (hWc.mul ((continuousOn_const.mul hz).mul hR)).intervalIntegrable_of_Icc hab
  have i2 : IntervalIntegrable (fun s => 2 * (wA s * |z s * R s|)) volume lo hi :=
    (continuousOn_const.mul (hWc.mul (hz.mul hR).abs)).intervalIntegrable_of_Icc hab
  have m1 : (∫ s in lo..hi, wA s * (2 * z s * R s)) ≤ ∫ s in lo..hi, 2 * (wA s * |z s * R s|) := by
    refine intervalIntegral.integral_mono_on hab i1 i2 fun s hs => ?_
    have := mul_le_mul_of_nonneg_left (le_abs_self (z s * R s)) (hW s hs)
    nlinarith
  rw [intervalIntegral.integral_const_mul] at m1
  have hRR : K6.wl2 wA lo hi R ≤ √F2 := by
    unfold K6.wl2
    refine Real.sqrt_le_sqrt (le_trans ?_ hF)
    refine intervalIntegral.integral_mono_on hab ((hWc.mul (hR.pow 2)).intervalIntegrable_of_Icc hab)
      ((hom.mul (hR.pow 2)).intervalIntegrable_of_Icc hab) fun s _ => ?_
    exact mul_le_mul_of_nonneg_right (wA_le_om s) (sq_nonneg _)
  have hzz : K6.wl2 wA lo hi z = √(∫ s in lo..hi, wA s * z s ^ 2) := rfl
  calc (∫ s in lo..hi, wA s * (2 * z s * R s)) ≤ 2 * (K6.wl2 wA lo hi z * K6.wl2 wA lo hi R) := by linarith
    _ ≤ 2 * (K6.wl2 wA lo hi z * √F2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRR (K6.wl2_nonneg _ _ _ _)) (by norm_num)
    _ = 2 * √(∫ s in lo..hi, wA s * z s ^ 2) * √F2 := by rw [hzz]; ring

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

theorem abar_small : abar + abar / 14 ≤ 1 / 4 := by norm_num [abar]

/-- `E^A_j = ∫ Ξ z_j²` in the jets `zJ`. -/
theorem EA_eq_zJ (h : SAHyp S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Ioo B.τ₁ τ') (j : Fin 3) :
    EA B j τ = ∫ s in lo..hi, wA s * zJ B τ' τ j s ^ 2 :=
  EA_eq_zeta h (hτ.1.trans hτ.2) j ⟨hτ.1.le, hτ.2.le⟩

/-- **(D1) skeleton, level 0**: Step 1 and Step 6 applied to `energy_id_0` (`F2` field-parametric). -/
theorem level_bound_0 (h : SAHyp S D B τ' N2) {cθ : ℝ} (hcθ : |cθ| ≤ 1)
    (hsl : ∀ τ ∈ Ioo B.τ₁ τ', ∀ s ∈ Ioo lo hi,
      SlopeEqAt (B.a τ) (B.b τ) cθ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2)) τ s)
    {τ : ℝ} (hτ : τ ∈ Ioo B.τ₁ τ') {F2 : ℝ}
    (hF : (∫ s in lo..hi, Cut.om s * Rforc B cθ τ s ^ 2) ≤ F2) :
    EAd B τ' 0 τ ≤
      -((1 / 4 - abar - abar / 14) - abar / 14) * EA B 0 τ
      + (1 / 4 + abar + abar / 14) * (∫ s in lo..Real.log 28, Cut.om s * Cut.rem1 s * zJ B τ' τ 0 s ^ 2)
      + ((∫ s in lo..hi, Div.CZ_0_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s) (fun k => zJ B τ' τ k s))
        + (∫ s in lo..hi, Div.CZ_0_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s) (fun k => zJ B τ' τ k s))
        + (∫ s in lo..hi, Div.CZ_0_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s)))
      + 2 * √(EA B 0 τ) * √F2 := by
  have hlt : B.τ₁ < τ' := hτ.1.trans hτ.2
  have hτI : τ ∈ Icc B.τ₁ τ' := ⟨hτ.1.le, hτ.2.le⟩
  have hz := jetOn_zJ h hlt hτI 1
  obtain ⟨ha, hb⟩ := h.ab τ hτI
  have hT := Cut.transport_le (k := 1) ha hb hcθ abar_small (by norm_num) (hz.1 0 (by norm_num))
  have hFo := forcing_le (hz.1 0 (by norm_num)) (Rforc_contDiff B cθ τ).continuous.continuousOn hF
  have e0 : EA B 0 τ = ∫ s in lo..hi, wA s * zJ B τ' τ 0 s ^ 2 := EA_eq_zJ h hτ 0
  have eT : (∫ s in lo..hi, (-(cOf (B.a τ) (B.b τ) cθ s * wA s) + cOf (B.a τ) (B.b τ) cθ s * Cut.om s * Cut.rem1 s
      + wA s * Cut.c1Of (B.b τ) cθ s) * zJ B τ' τ 0 s ^ 2)
      = ∫ s in lo..hi, (-(cOf (B.a τ) (B.b τ) cθ s * wA s) + cOf (B.a τ) (B.b τ) cθ s * Cut.om s * Cut.rem1 s
      + 1 * (wA s * Cut.c1Of (B.b τ) cθ s)) * zJ B τ' τ 0 s ^ 2 :=
    intervalIntegral.integral_congr fun s _ => by ring
  rw [← eT, abs_one, one_mul, ← e0] at hT
  rw [← e0] at hFo
  rw [energy_id_0 h hsl hτ]
  linarith

/-- **(D1) skeleton, level 1**: Step 1 and Step 6 applied to `energy_id_1` (`F2` field-parametric). -/
theorem level_bound_1 (h : SAHyp S D B τ' N2) {cθ : ℝ} (hcθ : |cθ| ≤ 1)
    (hsl : ∀ τ ∈ Ioo B.τ₁ τ', ∀ s ∈ Ioo lo hi,
      SlopeEqAt (B.a τ) (B.b τ) cθ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2)) τ s)
    {τ : ℝ} (hτ : τ ∈ Ioo B.τ₁ τ') {F2 : ℝ}
    (hF : (∫ s in lo..hi, Cut.om s * deriv (Rforc B cθ τ) s ^ 2) ≤ F2) :
    EAd B τ' 1 τ ≤
      -((1 / 4 - abar - abar / 14) - abar / 14) * EA B 1 τ
      + (1 / 4 + abar + abar / 14) * (∫ s in lo..Real.log 28, Cut.om s * Cut.rem1 s * zJ B τ' τ 1 s ^ 2)
      + ((∫ s in lo..hi, Div.CZ_1_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s) (fun k => zJ B τ' τ k s))
        + (∫ s in lo..hi, Div.CZ_1_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s) (fun k => zJ B τ' τ k s))
        + (∫ s in lo..hi, Div.CZ_1_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s)))
      + 2 * √(EA B 1 τ) * √F2 := by
  have hlt : B.τ₁ < τ' := hτ.1.trans hτ.2
  have hτI : τ ∈ Icc B.τ₁ τ' := ⟨hτ.1.le, hτ.2.le⟩
  have hz := jetOn_zJ h hlt hτI 1
  obtain ⟨ha, hb⟩ := h.ab τ hτI
  have hT := Cut.transport_le (k := -1) ha hb hcθ abar_small (by norm_num) (hz.1 1 (by norm_num))
  have hFo := forcing_le (hz.1 1 (by norm_num))
    ((Rforc_contDiff B cθ τ).continuous_deriv (by simp)).continuousOn hF
  have e1 : EA B 1 τ = ∫ s in lo..hi, wA s * zJ B τ' τ 1 s ^ 2 := EA_eq_zJ h hτ 1
  have eT : (∫ s in lo..hi, (-(cOf (B.a τ) (B.b τ) cθ s * wA s) + cOf (B.a τ) (B.b τ) cθ s * Cut.om s * Cut.rem1 s
      - wA s * Cut.c1Of (B.b τ) cθ s) * zJ B τ' τ 1 s ^ 2)
      = ∫ s in lo..hi, (-(cOf (B.a τ) (B.b τ) cθ s * wA s) + cOf (B.a τ) (B.b τ) cθ s * Cut.om s * Cut.rem1 s
      + -1 * (wA s * Cut.c1Of (B.b τ) cθ s)) * zJ B τ' τ 1 s ^ 2 :=
    intervalIntegral.integral_congr fun s _ => by ring
  rw [← eT, abs_neg, abs_one, one_mul, ← e1] at hT
  rw [← e1] at hFo
  rw [energy_id_1 h hsl hτ]
  linarith

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.forcing_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms forcing_le
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.level_bound_0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms level_bound_0
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.level_bound_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms level_bound_1

end CWFlow.Hairclip.Step3.SA.D1
