import CWFlow.Hairclip.SAD1.ConvCore
import CWFlow.Hairclip.SAD1.ConvStatement3

/-!
# WP-23a unit U7, version 3: proof of `ConvCoreStatement3` and `ConvRampStatement3` (REVIEW_CONV R-1, R-4)

Records `writeup/lean_wp/CONV_FIX2/`. `ConvCore.lean` is unchanged; all its lemmas (`cov`, `mu_table`, `dom_base`,
`leibniz_split`, `chart_split`, `sqrt_convK`, …) are reused. `conv_core3` is the text of `conv_core` with the sliver
hypothesis used only at chart points with `14 ≤ Y(σ)` (two lines: `hG0` at `σ_a`, `Y(σ_a) = 14`; `domP` on
`(σ_a, σ_b]`, `14 < Y`). `conv_ramp3` is its Lean-reading instance (`c = ct = yShift`), with the existential chart's
`|Y − σ| ≤ eR` turning `14 ≤ Y(σ)` into `σ ≥ 14 − eR`.
-/

open Set Real MeasureTheory intervalIntegral Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.Conv

/-- At a chart point with `|Y − σ| ≤ eR` and `14 ≤ Y`, `σ ≥ 14 − eR`. -/
theorem sigma_ge_of_Y {Y σ : ℝ} (he : |Y - σ| ≤ eR) (h14 : 14 ≤ Y) : 14 - eR ≤ σ := by
  have := (abs_le.mp he).2; linarith

/-- **`ConvCoreStatement3` holds** (A:lem:conv, shift-parametric, `G` only where `14 ≤ Y`). The proof of `conv_core`
with two changes (R-1): `hG0` uses `G` at `σ_a` (`Y(σ_a) = 14`), `domP` uses it on `(σ_a, σ_b]` with `14 < Y`. -/
theorem conv_core3 : ConvCoreStatement3 := by
  intro c ct ρ b22 b32 b33 dWv X k F tab G η z w d W hc0 hc1 hF0 hFc htab hG hcov hpt hχi hχ hd hdW hw hη
  -- the chart range and its sub-interval `(σa, σb]`
  set R := Icc (14 - ws19) (28 + ws19) with hR
  have hRO : R ⊆ Ioo (13 : ℝ) 29 := R_sub_O
  have hR0 : ∀ σ ∈ R, 0 < σ := fun σ hσ => by have := (hRO hσ).1; linarith
  obtain ⟨hYc, hYm⟩ := chart_strictMono (a := 14 - ws19) (b := 28 + ws19) (Y := W.Y) (dY := W.dY)
    fun σ hσ => ⟨(hpt σ hσ).1, (hpt σ hσ).2.1⟩
  obtain ⟨σa, hσaR, hYa⟩ := hcov 14 ⟨le_rfl, by norm_num⟩
  obtain ⟨σb, hσbR, hYb⟩ := hcov 28 ⟨by norm_num, le_rfl⟩
  have hab : σa < σb := by
    by_contra hcon
    have := hYm.monotoneOn hσbR hσaR (not_lt.mp hcon)
    rw [hYa, hYb] at this; norm_num at this
  have hIcc : Icc σa σb ⊆ R := Icc_subset_Icc hσaR.1 hσbR.2
  have hIoc : ∀ σ ∈ Ioc σa σb, σ ∈ R := fun σ hσ => hIcc (Ioc_subset_Icc_self hσ)
  have hY14 : ∀ σ ∈ Ioc σa σb, 14 < W.Y σ := fun σ hσ => by
    have := hYm hσaR (hIoc σ hσ) hσ.1; rwa [hYa] at this
  have hY28 : ∀ σ ∈ Ioc σa σb, W.Y σ ≤ 28 := fun σ hσ => by
    have := hYm.monotoneOn (hIoc σ hσ) hσbR hσ.2; rwa [hYb] at this
  have hYpos : ∀ σ ∈ Icc σa σb, 0 < W.Y σ := fun σ hσ => by
    have := hYm.monotoneOn hσaR (hIcc hσ) hσ.1; rw [hYa] at this; linarith
  have hsub : ∀ σ ∈ Ioc σa σb, σ ∈ Ioo (13 : ℝ) 29 := fun σ hσ => hRO (hIoc σ hσ)
  -- constants are nonnegative
  have hk3 : (k : ℕ) ≤ 3 := Nat.lt_succ_iff.mp k.isLt
  have htab0 : ∀ m : ℕ, m ≤ k → 0 ≤ tab m := fun m hm =>
    le_trans (div_nonneg (mul_nonneg (hF0 14 ⟨le_rfl, by norm_num⟩) (zpow_nonneg (by norm_num) _))
      (wW_pos _).le) (htab 14 ⟨le_rfl, by norm_num⟩ m hm)
  have hρ : 0 ≤ 1 + ρ := by
    obtain ⟨-, hdY, -, htr, -⟩ := hpt σa hσaR
    refine le_trans ?_ (htr 0 (Nat.zero_le _))
    exact div_nonneg (mul_nonneg (mul_nonneg hdY.le (pow_nonneg (div_nonneg (hR0 σa hσaR).le
      (hYpos σa ⟨le_rfl, hab.le⟩).le) _)) (wW_pos _).le) (wW_pos _).le
  have hG0 : ∀ l : ℕ, l ≤ k → 0 ≤ G l := fun l hl => (abs_nonneg _).trans (hG l hl σa hσaR hYa.ge)
  obtain ⟨-, -, -, -, h22a, h32a, h33a⟩ := hpt σa hσaR
  have hb22 : 0 ≤ b22 := (abs_nonneg _).trans h22a
  have hb32 : 0 ≤ b32 := (abs_nonneg _).trans h32a
  have hb33 : 0 ≤ b33 := (abs_nonneg _).trans h33a
  -- the weight `μ = F(Y)Y′/Y`
  set μ : ℝ → ℝ := fun σ => F (W.Y σ) * W.dY σ / W.Y σ with hμdef
  have hμ : ∀ σ ∈ Ioc σa σb, 0 ≤ μ σ := fun σ hσ =>
    div_nonneg (mul_nonneg (hF0 _ ⟨(hY14 σ hσ).le, hY28 σ hσ⟩) (hpt σ (hIoc σ hσ)).2.1.le)
      (hYpos σ (Ioc_subset_Icc_self hσ)).le
  have hμt : ∀ σ ∈ Ioc σa σb, ∀ m : ℕ, m ≤ k → μ σ * σ ^ (2 * m) ≤ (1 + ρ) * tab m * wW (σ + c) :=
    fun σ hσ m hm => mu_table m (hF0 _ ⟨(hY14 σ hσ).le, hY28 σ hσ⟩) (hYpos σ (Ioc_subset_Icc_self hσ))
      (hpt σ (hIoc σ hσ)).2.1 (hR0 σ (hIoc σ hσ)) (wW_pos _) (wW_pos _)
      (htab _ ⟨(hY14 σ hσ).le, hY28 σ hσ⟩ m hm) ((hpt σ (hIoc σ hσ)).2.2.2.1 m hm)
  -- shifts stay inside `[xIR0, xOR1]`
  have hxa : xIR0 ≤ σa + c := by have := (hRO hσaR).1; linarith
  have hxb : σb + c ≤ xOR1 := by have := (hRO hσbR).2; linarith
  -- the `E_I` part: `‖D^j v‖ ≤ √(1+ρ)√(base_j(tab; V²))`
  set V : ℕ → ℝ := fun m => VSq w m with hV
  have domV : ∀ j : ℕ, j ≤ k →
      Dom σa σb μ (fun σ => sDer j (fun σ' => vOf w (σ' + c)) (Real.log σ)) (√(1 + ρ) * √(convBase tab V j)) :=
    fun j hj => dom_base hab.le (hj.trans hk3) (vt_contDiffOn hw hc0 hc1) hsub hμ
      (fun σ hσ m hm => hμt σ hσ m (hm.trans hj)) (fun m hm => htab0 m (hm.trans hj)) hρ
      (fun m hm => vt_int hw hab.le hxa hxb (hm.trans (hj.trans hk3)))
      (fun m hm => vt_le hw hab.le hxa hxb (hm.trans (hj.trans hk3)))
  -- `‖D^i w′‖ ≤ √(1+ρ)√(convK_i)`
  have domP : ∀ i : ℕ, i ≤ k →
      Dom σa σb μ (fun σ => sDer i (fun σ' => deriv w (σ' + c)) (Real.log σ))
        (√(1 + ρ) * √(convK tab V G i)) := by
    intro i hi
    have hsplit := fun σ (hσ : σ ∈ Ioc σa σb) => (leibniz_split hw hc0 hc1 (hsub σ hσ) (hi.trans hk3)).symm
    refine dom_mono (le_of_eq ?_) (dom_congr hsplit (dom_add hμ (by positivity)
      (Finset.sum_nonneg fun l hl => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (hG0 l ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)).trans hi))) (by positivity))
      (domV i hi) (dom_sum hμ _ _ _ (fun l hl => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (hG0 l ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)).trans hi))) (by positivity))
        fun l hl => dom_smul hμ (mul_nonneg (Nat.cast_nonneg _)
          (hG0 l ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)).trans hi)))
          (fun σ hσ => by
            rw [abs_mul, Nat.abs_cast]
            exact mul_le_mul_of_nonneg_left (hG l ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)).trans hi) σ
              (hIoc σ hσ) (hY14 σ hσ).le) (Nat.cast_nonneg _))
          (domV (i - l) ((Nat.sub_le i l).trans hi)))))
    rw [sqrt_convK tab V G i (fun l hl => hG0 l (hl.trans hi)), mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by ring
  -- `A = D^k w′ + Σ_i β_{ki} D^i w′`
  have domA : Dom σa σb μ (fun σ => sDer k (fun σ' => deriv w (σ' + c)) (Real.log σ)
        + ∑ i ∈ Finset.range (k + 1), betaF W k i σ * sDer i (fun σ' => deriv w (σ' + c)) (Real.log σ))
      (√(1 + ρ) * √(convK tab V G k)
        + ∑ i ∈ Finset.range (k + 1), betaKg b22 b32 b33 k i * (√(1 + ρ) * √(convK tab V G i))) :=
    dom_add hμ (by positivity) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (betaKg_nonneg hb22 hb32 hb33 _ _) (by positivity))
      (domP k le_rfl)
      (dom_sum hμ _ _ _ (fun i _ => mul_nonneg (betaKg_nonneg hb22 hb32 hb33 _ _) (by positivity))
        fun i hi => dom_smul hμ (betaKg_nonneg hb22 hb32 hb33 _ _)
          (fun σ hσ => by
            obtain ⟨-, -, -, -, h22, h32, h33⟩ := hpt σ (hIoc σ hσ)
            exact betaF_bound W h22 h32 h33 _ _)
          (domP i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
  -- `B = D^k d + χ_k`
  have hdcont : ∀ m : ℕ, m ≤ 3 → ContinuousOn (fun σ => wW (σ + c) * iteratedDeriv m d σ ^ 2) R := fun m hm =>
    ((K6.continuous_wW.comp (continuous_id.add continuous_const)).continuousOn).mul
      (((continuousOn_iD isOpen_Ioo hd hm).mono hRO).pow 2)
  have hRle : 14 - ws19 ≤ 28 + ws19 := by rw [ws19_eq]; norm_num
  have domD : Dom σa σb μ (fun σ => sDer k d (Real.log σ)) (√(1 + ρ) * √(convBase tab dWv k)) :=
    dom_base hab.le hk3 hd hsub hμ hμt htab0 hρ
      (fun m hm => ((hdcont m (hm.trans hk3)).mono hIcc).intervalIntegrable_of_Icc hab.le)
      (fun m hm => le_trans (intervalIntegral.integral_mono_interval hσaR.1 hab.le hσbR.2
        ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x _ =>
          mul_nonneg (wW_pos _).le (sq_nonneg _)))
        ((hdcont m (hm.trans hk3)).intervalIntegrable_of_Icc hRle)) (hdW m hm))
  have hX0 : 0 ≤ X k := le_trans (intervalIntegral.integral_nonneg hRle fun σ _ =>
    mul_nonneg (wW_pos _).le (sq_nonneg _)) hχ
  have domX : Dom σa σb μ (fun σ => W.χ k σ) (√(1 + ρ) * √(tab 0 * X k)) := by
    refine dom_of_le (h := fun σ => (1 + ρ) * tab 0 * (wW (σ + c) * W.χ k σ ^ 2)) (by positivity) ?_ ?_ ?_
    · intro σ hσ
      have h0 := hμt σ hσ 0 (Nat.zero_le _)
      simp only [mul_zero, pow_zero, mul_one] at h0
      calc μ σ * W.χ k σ ^ 2 ≤ ((1 + ρ) * tab 0 * wW (σ + c)) * W.χ k σ ^ 2 :=
            mul_le_mul_of_nonneg_right h0 (sq_nonneg _)
        _ = (1 + ρ) * tab 0 * (wW (σ + c) * W.χ k σ ^ 2) := by ring
    · exact (hχi.mono_set (by rw [uIcc_of_le hab.le, uIcc_of_le hRle]; exact hIcc)).const_mul _
    · rw [intervalIntegral.integral_const_mul, mul_pow, Real.sq_sqrt hρ,
        Real.sq_sqrt (mul_nonneg (htab0 0 (Nat.zero_le _)) hX0)]
      have hsubI : (∫ σ in σa..σb, wW (σ + c) * W.χ k σ ^ 2) ≤ X k :=
        le_trans (intervalIntegral.integral_mono_interval hσaR.1 hab.le hσbR.2
          ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x _ =>
            mul_nonneg (wW_pos _).le (sq_nonneg _))) hχi) hχ
      calc (1 + ρ) * tab 0 * (∫ σ in σa..σb, wW (σ + c) * W.χ k σ ^ 2) ≤ (1 + ρ) * tab 0 * X k :=
            mul_le_mul_of_nonneg_left hsubI (mul_nonneg hρ (htab0 0 (Nat.zero_le _)))
        _ = (1 + ρ) * (tab 0 * X k) := by ring
  have domB := dom_add hμ (by positivity) (by positivity) domD domX
  -- change of variables and the final step
  rw [cov hab (fun σ hσ => (hpt σ (hIcc hσ)).1) (hYm.mono hIcc) hYpos hYa hYb]
  refine le_trans (integral_le_of_dom hab.le hη hμ (fun σ hσ => ⟨?_, le_of_eq ?_⟩) domA domB) (le_of_eq ?_)
  · exact mul_nonneg (abs_nonneg _) (mul_nonneg (hF0 _ (by
      rw [Real.exp_log (hYpos σ (Ioc_subset_Icc_self hσ))]; exact ⟨(hY14 σ hσ).le, hY28 σ hσ⟩)) (sq_nonneg _))
  · have hYσ := hYpos σ (Ioc_subset_Icc_self hσ)
    rw [Real.exp_log hYσ, abs_of_pos (div_pos (hpt σ (hIoc σ hσ)).2.1 hYσ),
      chart_split k (p_contDiffOn hw hc0 hc1) hd (hsub σ hσ) (hpt σ (hIoc σ hσ)).2.2.1 (hY14 σ hσ)]
    simp only [hμdef]
    ring
  · have hNA : (√(1 + ρ) * √(convK tab V G k)
          + ∑ i ∈ Finset.range (k + 1), betaKg b22 b32 b33 k i * (√(1 + ρ) * √(convK tab V G i))) ^ 2
        = convWg ρ b22 b32 b33 tab V G k := by
      unfold convWg
      have e : √(1 + ρ) * √(convK tab V G k)
          + ∑ i ∈ Finset.range (k + 1), betaKg b22 b32 b33 k i * (√(1 + ρ) * √(convK tab V G i))
          = √(1 + ρ) * (√(convK tab V G k)
            + ∑ i ∈ Finset.range (k + 1), betaKg b22 b32 b33 k i * √(convK tab V G i)) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e, mul_pow, Real.sq_sqrt hρ]
    have hNB : (√(1 + ρ) * √(convBase tab dWv k) + √(1 + ρ) * √(tab 0 * X k)) ^ 2 = convDg ρ dWv X tab k := by
      unfold convDg
      rw [← mul_add, mul_pow, Real.sq_sqrt hρ]
    rw [hNA, hNB]

/-- **`ConvRampStatement3` holds** (Lean reading, `c = ct = yShift`; R-1, R-4). -/
theorem conv_ramp3 : ConvRampStatement3 := by
  intro D B τ k F tab G η hF0 hFc htab hG hRC hDP hα hw hη
  obtain ⟨W, hcov, hpt, hX, hXi⟩ := hRC
  have hk3 : (k : ℕ) ≤ 3 := Nat.lt_succ_iff.mp k.isLt
  rw [convW_eq, convD_eq]
  refine conv_core3 yShift yShift rhoR b22R b32R b33R dW XRamp k F tab G η (B.vA τ) (B.w D τ)
    (dProf D (B.alpha τ)) W (by norm_num [xIR0, yShift]) (by norm_num [xOR1, yShift]) hF0 hFc htab
    (fun i hi σ hσ h14 => hG i hi σ ⟨sigma_ge_of_Y (hpt σ hσ).2.2.2.1 h14, hσ.2⟩) hcov (fun σ hσ => ?_) (hXi k) (hX k)
    ((dProf_contDiffOn D (B.alpha τ)).mono fun y hy => by have := hy.1; show (0 : ℝ) < y; linarith)
    (fun m hm => ?_) hw hη
  · obtain ⟨h1, h2, h3, -, -, h6, -, h8, h9, h10, -⟩ := hpt σ hσ
    exact ⟨h1, h2, (chartIdAt_iff D B τ W σ).1 h3, fun m hm => h6 m (hm.trans hk3), h8, h9, h10⟩
  · have hm4 : m < 4 := by omega
    have := hDP.wnorm (B.alpha τ) hα ⟨m, hm4⟩
    simpa [dW, hm4] using this

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Conv.conv_core3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms conv_core3
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Conv.conv_ramp3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms conv_ramp3

end CWFlow.Hairclip.Step3.SA.D1.Conv
