import CWFlow.Hairclip.SAD1.PW2PhiAux

/-!
# D1_L2 fork D2: the cubic ramp density at one time (Lemma Φ, the chain's cube split; shift-parametric core)

Records `writeup/lean_wp/D1_L2/LOG_D2.md`. New file. The chain (`assembly_rep.py:151–163`, `trc`) bounds
`∫_ramp εω|z₂|³` by splitting `z₂ ∘ Y = A + B` (`A = D²w′ + β₂₂D²w′`, `B = D²d + χ₂`) **before** cubing:
`|A + B|³ ≤ (1+η)²|A|³ + (1+η⁻¹)²|B|³`, the `d`-part by `sup|B| ∫μB²`, the `w`-part by the sup-free cubic
bound. Here the sup of `P = D²w′` is taken in the smooth variable `s′ = ln σ` (no derivative of the chart `Y⁻¹` or of
`β₂₂` is needed), with the reverse weight transfer `εω(σ)/σ ≤ (1+κ)μ` (`rev_transfer`). Proof setup = `conv_core3`.

`cube_core`: at one time, with `K₂ = (1+ρ)convK(tab; V)₂`, `GG = 2(1+ρ)convK(tab; V)₃ + (25/2)K₂`,
`∫_{ln14}^{ln28} εω(e^s)|D²z|³ ≤ (1+η)²(1+β)³ S K₂ + (1+η⁻¹)²(s_d + s_χ) convDg(tab)₂`,
`S = √((1+κ)K₂/ℓ_lo + 2(1+κ)√(K₂ GG))/√m_lo`.
-/

open Set Real MeasureTheory intervalIntegral Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW2.D2

open Conv

/-- `εω(e^s) = 28 e^{−5s}`. -/
theorem epsOm_exp (s : ℝ) : NumD1.epsOmY (Real.exp s) = 28 * Real.exp (-(5 * s)) := by
  unfold NumD1.epsOmY
  have e5 : Real.exp s ^ 5 * Real.exp (-(5 * s)) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have hpos := Real.exp_pos s
  field_simp
  nlinarith [e5]

theorem hasDerivAt_epsOm (s : ℝ) :
    HasDerivAt (fun s => NumD1.epsOmY (Real.exp s)) (-5 * NumD1.epsOmY (Real.exp s)) s := by
  have h : (fun s => NumD1.epsOmY (Real.exp s)) = fun s => 28 * Real.exp (-(5 * s)) := funext epsOm_exp
  have e : (fun s : ℝ => 28 * Real.exp (-(5 * s))) = fun s => 28 * Real.exp (-5 * s) := by
    funext x; ring_nf
  rw [h, e, epsOm_exp s]
  have := (((hasDerivAt_id' s).const_mul (-5)).exp).const_mul 28
  refine this.congr_deriv ?_
  ring_nf

theorem epsOm_exp_pos (s : ℝ) : 0 < NumD1.epsOmY (Real.exp s) := by rw [epsOm_exp]; positivity

/-- **Substitution `s′ = ln σ`**: `∫_{ln a}^{ln b} g = ∫_a^b g(ln σ)/σ` for `g` continuous on `[ln a, ln b]`. -/
theorem subst_log {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (Real.log a) (Real.log b))) :
    (∫ s in Real.log a..Real.log b, g s) = ∫ σ in a..b, g (Real.log σ) * σ⁻¹ := by
  have hpos : ∀ x ∈ uIcc a b, 0 < x := fun x hx => by rw [uIcc_of_le hab] at hx; linarith [hx.1]
  have h := intervalIntegral.integral_comp_mul_deriv'' (f := Real.log) (f' := fun x => x⁻¹) (g := g) (a := a) (b := b)
    (fun x hx => (Real.continuousAt_log (hpos x hx).ne').continuousWithinAt)
    (fun x hx => by
      have hx' : x ∈ uIcc a b := by
        rw [uIcc_of_le hab]; rw [min_eq_left hab, max_eq_right hab] at hx; exact Ioo_subset_Icc_self hx
      exact (Real.hasDerivAt_log (hpos x hx').ne').hasDerivWithinAt)
    (fun x hx => (continuousAt_inv₀ (hpos x hx).ne').continuousWithinAt)
    (hg.mono (by
      rintro _ ⟨x, hx, rfl⟩
      rw [uIcc_of_le hab] at hx
      exact ⟨Real.log_le_log ha hx.1, Real.log_le_log (by linarith [hx.1]) hx.2⟩))
  rw [← h]; rfl

variable {c ct ρ b22 sd sχ η : ℝ} {dWv : ℕ → ℝ} {X : Fin 4 → ℝ} {tab G : ℕ → ℝ} {z w d : ℝ → ℝ} {W : ChartW}

/-- **The cubic ramp density at one time** (shift-parametric core of Lemma Φ, the chain's cube split). -/
theorem cube_core (hc0 : xIR0 ≤ 13 + c) (hc1 : 29 + c ≤ xOR1)
    (htab : ∀ y ∈ Icc (14 : ℝ) 28, ∀ m : ℕ, m ≤ 3 → NumD1.epsOmY y * y ^ (2 * (m : ℤ) - 1) / wW (y + ct) ≤ tab m)
    (hG : ∀ i : ℕ, i ≤ 3 → ∀ σ ∈ Icc (14 - ws19) (28 + ws19), 14 ≤ W.Y σ →
      |sDer i (fun σ' => (Step3.zeta (σ' + c))⁻¹) (Real.log σ) - (if i = 0 then 1 else 0)| ≤ G i)
    (hcov : ∀ y ∈ Icc (14 : ℝ) 28, ∃ σ ∈ Icc (14 - ws19) (28 + ws19), W.Y σ = y)
    (hpt : ∀ σ ∈ Icc (14 - ws19) (28 + ws19),
      HasDerivAt W.Y (W.dY σ) σ ∧ 0 < W.dY σ ∧ ChartIdC c z w d W σ ∧ |W.Y σ - σ| ≤ eR ∧
      |W.Y σ / (σ * W.dY σ) - 1| ≤ epsR ∧
      (∀ m : ℕ, m ≤ 3 → W.dY σ * (σ / W.Y σ) ^ (2 * m) * wW (W.Y σ + ct) / wW (σ + c) ≤ 1 + ρ) ∧
      |W.β22 σ| ≤ b22 ∧ |W.χ 2 σ| ≤ sχ ∧ |sDer 2 d (Real.log σ)| ≤ sd)
    (hχi : IntervalIntegrable (fun σ => wW (σ + c) * W.χ 2 σ ^ 2) volume (14 - ws19) (28 + ws19))
    (hχ : (∫ σ in (14 - ws19)..(28 + ws19), wW (σ + c) * W.χ 2 σ ^ 2) ≤ X 2)
    (hd : ContDiffOn ℝ 3 d (Ioo 13 29))
    (hdW : ∀ m : ℕ, m ≤ 2 → (∫ σ in (14 - ws19)..(28 + ws19), wW (σ + c) * iteratedDeriv m d σ ^ 2) ≤ dWv m)
    (hw : ContDiffOn ℝ 4 w (Icc xIR0 xOR1)) (hη : 0 < η) :
    (∫ s in (Real.log 14)..(Real.log 28), NumD1.epsOmY (Real.exp s) * |sDer 2 z s| ^ 3)
      ≤ (1 + η) ^ 2 * (1 + b22) ^ 3 *
          (√((1 + kapP) * ((1 + ρ) * convK tab (fun m => VSq w m) G 2) / ellLo
            + 2 * ((1 + kapP) * √(((1 + ρ) * convK tab (fun m => VSq w m) G 2)
              * (2 * ((1 + ρ) * convK tab (fun m => VSq w m) G 3)
                + 25 / 2 * ((1 + ρ) * convK tab (fun m => VSq w m) G 2))))) / √mLo)
          * ((1 + ρ) * convK tab (fun m => VSq w m) G 2)
        + (1 + η⁻¹) ^ 2 * (sd + sχ) * convDg ρ dWv X tab 2 := by
  -- the chart range and its sub-interval `(σa, σb]` (as `conv_core3`)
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
  -- ends: `σa ≤ 14 + e`, `σb ≥ 28 − e`
  have hσa_le : σa ≤ 14 + eR := by have := (abs_le.mp (hpt σa hσaR).2.2.2.1).1; rw [hYa] at this; linarith
  have hσb_ge : 28 - eR ≤ σb := by have := (abs_le.mp (hpt σb hσbR).2.2.2.1).2; rw [hYb] at this; linarith
  have hσb_le : σb ≤ 28 + eR := by have := (abs_le.mp (hpt σb hσbR).2.2.2.1).1; rw [hYb] at this; linarith
  have hσa13 : 13 < σa := (hRO hσaR).1
  have hσb29 : σb < 29 := (hRO hσbR).2
  have hσa0 : 0 < σa := by linarith
  -- constants are nonnegative
  have htab0 : ∀ m : ℕ, m ≤ 3 → 0 ≤ tab m := fun m hm =>
    le_trans (div_nonneg (mul_nonneg (by unfold NumD1.epsOmY; positivity) (zpow_nonneg (by norm_num) _))
      (wW_pos _).le) (htab 14 ⟨le_rfl, by norm_num⟩ m hm)
  have hρ : 0 ≤ 1 + ρ := by
    obtain ⟨-, hdY, -, -, -, htr, -⟩ := hpt σa hσaR
    refine le_trans ?_ (htr 0 (Nat.zero_le _))
    exact div_nonneg (mul_nonneg (mul_nonneg hdY.le (pow_nonneg (div_nonneg (hR0 σa hσaR).le
      (hYpos σa ⟨le_rfl, hab.le⟩).le) _)) (wW_pos _).le) (wW_pos _).le
  have hG0 : ∀ l : ℕ, l ≤ 3 → 0 ≤ G l := fun l hl => (abs_nonneg _).trans (hG l hl σa hσaR hYa.ge)
  have hb22 : 0 ≤ b22 := (abs_nonneg _).trans (hpt σa hσaR).2.2.2.2.2.2.1
  have hsχ : 0 ≤ sχ := (abs_nonneg _).trans (hpt σa hσaR).2.2.2.2.2.2.2.1
  have hsd : 0 ≤ sd := (abs_nonneg _).trans (hpt σa hσaR).2.2.2.2.2.2.2.2
  -- the weight `μ = εω(Y)Y′/Y`
  set μ : ℝ → ℝ := fun σ => NumD1.epsOmY (W.Y σ) * W.dY σ / W.Y σ with hμdef
  have hFY : ∀ σ ∈ Ioc σa σb, 0 ≤ NumD1.epsOmY (W.Y σ) := fun σ hσ => by
    have := hYpos σ (Ioc_subset_Icc_self hσ); unfold NumD1.epsOmY; positivity
  have hμ : ∀ σ ∈ Ioc σa σb, 0 ≤ μ σ := fun σ hσ =>
    div_nonneg (mul_nonneg (hFY σ hσ) (hpt σ (hIoc σ hσ)).2.1.le) (hYpos σ (Ioc_subset_Icc_self hσ)).le
  have hμt : ∀ σ ∈ Ioc σa σb, ∀ m : ℕ, m ≤ 3 → μ σ * σ ^ (2 * m) ≤ (1 + ρ) * tab m * wW (σ + c) :=
    fun σ hσ m hm => mu_table m (hFY σ hσ) (hYpos σ (Ioc_subset_Icc_self hσ))
      (hpt σ (hIoc σ hσ)).2.1 (hR0 σ (hIoc σ hσ)) (wW_pos _) (wW_pos _)
      (htab _ ⟨(hY14 σ hσ).le, hY28 σ hσ⟩ m hm) ((hpt σ (hIoc σ hσ)).2.2.2.2.2.1 m hm)
  have hxa : xIR0 ≤ σa + c := by have := (hRO hσaR).1; linarith
  have hxb : σb + c ≤ xOR1 := by have := (hRO hσbR).2; linarith
  -- `‖D^j v‖ ≤ √(1+ρ)√(base_j)`, `j ≤ 3`
  set V : ℕ → ℝ := fun m => VSq w m with hV
  have domV : ∀ j : ℕ, j ≤ 3 →
      Dom σa σb μ (fun σ => sDer j (fun σ' => vOf w (σ' + c)) (Real.log σ)) (√(1 + ρ) * √(convBase tab V j)) :=
    fun j hj => dom_base hab.le hj (vt_contDiffOn hw hc0 hc1) hsub hμ
      (fun σ hσ m hm => hμt σ hσ m (hm.trans hj)) (fun m hm => htab0 m (hm.trans hj)) hρ
      (fun m hm => vt_int hw hab.le hxa hxb (hm.trans hj))
      (fun m hm => vt_le hw hab.le hxa hxb (hm.trans hj))
  -- `‖D^i w′‖ ≤ √(1+ρ)√(convK_i)`, `i ≤ 3`
  have domP : ∀ i : ℕ, i ≤ 3 →
      Dom σa σb μ (fun σ => sDer i (fun σ' => deriv w (σ' + c)) (Real.log σ))
        (√(1 + ρ) * √(convK tab V G i)) := by
    intro i hi
    have hsplit := fun σ (hσ : σ ∈ Ioc σa σb) => (leibniz_split hw hc0 hc1 (hsub σ hσ) hi).symm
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
  -- `B = D²d + χ₂`
  have hdcont : ∀ m : ℕ, m ≤ 3 → ContinuousOn (fun σ => wW (σ + c) * iteratedDeriv m d σ ^ 2) R := fun m hm =>
    ((K6.continuous_wW.comp (continuous_id.add continuous_const)).continuousOn).mul
      (((continuousOn_iD isOpen_Ioo hd hm).mono hRO).pow 2)
  have hRle : 14 - ws19 ≤ 28 + ws19 := by rw [ws19_eq]; norm_num
  have domD : Dom σa σb μ (fun σ => sDer 2 d (Real.log σ)) (√(1 + ρ) * √(convBase tab dWv 2)) :=
    dom_base hab.le (by norm_num) hd hsub hμ (fun σ hσ m hm => hμt σ hσ m (hm.trans (by norm_num)))
      (fun m hm => htab0 m (hm.trans (by norm_num))) hρ
      (fun m hm => ((hdcont m (hm.trans (by norm_num))).mono hIcc).intervalIntegrable_of_Icc hab.le)
      (fun m hm => le_trans (intervalIntegral.integral_mono_interval hσaR.1 hab.le hσbR.2
        ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x _ =>
          mul_nonneg (wW_pos _).le (sq_nonneg _)))
        ((hdcont m (hm.trans (by norm_num))).intervalIntegrable_of_Icc hRle)) (hdW m hm))
  have hX0 : 0 ≤ X 2 := le_trans (intervalIntegral.integral_nonneg hRle fun σ _ =>
    mul_nonneg (wW_pos _).le (sq_nonneg _)) hχ
  have domX : Dom σa σb μ (fun σ => W.χ 2 σ) (√(1 + ρ) * √(tab 0 * X 2)) := by
    refine dom_of_le (h := fun σ => (1 + ρ) * tab 0 * (wW (σ + c) * W.χ 2 σ ^ 2)) (by positivity) ?_ ?_ ?_
    · intro σ hσ
      have h0 := hμt σ hσ 0 (Nat.zero_le _)
      simp only [mul_zero, pow_zero, mul_one] at h0
      calc μ σ * W.χ 2 σ ^ 2 ≤ ((1 + ρ) * tab 0 * wW (σ + c)) * W.χ 2 σ ^ 2 :=
            mul_le_mul_of_nonneg_right h0 (sq_nonneg _)
        _ = (1 + ρ) * tab 0 * (wW (σ + c) * W.χ 2 σ ^ 2) := by ring
    · exact (hχi.mono_set (by rw [uIcc_of_le hab.le, uIcc_of_le hRle]; exact hIcc)).const_mul _
    · rw [intervalIntegral.integral_const_mul, mul_pow, Real.sq_sqrt hρ,
        Real.sq_sqrt (mul_nonneg (htab0 0 (Nat.zero_le _)) hX0)]
      have hsubI : (∫ σ in σa..σb, wW (σ + c) * W.χ 2 σ ^ 2) ≤ X 2 :=
        le_trans (intervalIntegral.integral_mono_interval hσaR.1 hab.le hσbR.2
          ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x _ =>
            mul_nonneg (wW_pos _).le (sq_nonneg _))) hχi) hχ
      calc (1 + ρ) * tab 0 * (∫ σ in σa..σb, wW (σ + c) * W.χ 2 σ ^ 2) ≤ (1 + ρ) * tab 0 * X 2 :=
            mul_le_mul_of_nonneg_left hsubI (mul_nonneg hρ (htab0 0 (Nat.zero_le _)))
        _ = (1 + ρ) * (tab 0 * X 2) := by ring
  have domB := dom_add hμ (by positivity) (by positivity) domD domX
  -- the sup of `P = D²w′` on `[σa, σb]` (variable `s′ = ln σ`)
  set K2 := (1 + ρ) * convK tab V G 2 with hK2
  set K3 := (1 + ρ) * convK tab V G 3 with hK3
  have hK2n : 0 ≤ K2 := mul_nonneg hρ (by unfold convK; positivity)
  have hK3n : 0 ≤ K3 := mul_nonneg hρ (by unfold convK; positivity)
  have hN2 : (√(1 + ρ) * √(convK tab V G 2)) ^ 2 = K2 := by
    rw [mul_pow, Real.sq_sqrt hρ, Real.sq_sqrt (by unfold convK; positivity)]
  have hN3 : (√(1 + ρ) * √(convK tab V G 3)) ^ 2 = K3 := by
    rw [mul_pow, Real.sq_sqrt hρ, Real.sq_sqrt (by unfold convK; positivity)]
  set u : ℝ → ℝ := fun s => deriv w (Real.exp s + c) with hu
  set O : Set ℝ := Ioo (Real.log 13) (Real.log 29) with hO
  have hOo : IsOpen O := isOpen_Ioo
  have huC : ContDiffOn ℝ 3 u O := by
    have hp := p_contDiffOn hw hc0 hc1
    refine hp.comp Real.contDiff_exp.contDiffOn fun s hs => ?_
    have h1 := Real.exp_lt_exp.2 hs.1; have h2 := Real.exp_lt_exp.2 hs.2
    rw [Real.exp_log (by norm_num)] at h1 h2; exact ⟨h1, h2⟩
  set v : ℝ → ℝ := iteratedDeriv 2 u with hv
  set v1 : ℝ → ℝ := iteratedDeriv 3 u with hv1
  set la := Real.log σa; set lb := Real.log σb
  have hlab : la < lb := Real.log_lt_log hσa0 hab
  have hIO : Icc la lb ⊆ O := fun s hs =>
    ⟨lt_of_lt_of_le (Real.log_lt_log (by norm_num) hσa13) hs.1,
     lt_of_le_of_lt hs.2 (Real.log_lt_log (by linarith) hσb29)⟩
  set Ξ : ℝ → ℝ := fun s => NumD1.epsOmY (Real.exp s) with hΞ
  have hΞc : Continuous Ξ := by
    have : Ξ = fun s => 28 * Real.exp (-(5 * s)) := funext epsOm_exp
    rw [this]; fun_prop
  set Gf : ℝ → ℝ := fun s => √(Ξ s) * v s
  set G1 : ℝ → ℝ := fun s => √(Ξ s) * (v1 s + -5 * Ξ s / (2 * Ξ s) * v s)
  have hvc : ContinuousOn v (Icc la lb) := (continuousOn_iD hOo huC (by norm_num)).mono hIO
  have hv1c : ContinuousOn v1 (Icc la lb) := (continuousOn_iD hOo huC (by norm_num)).mono hIO
  have hGc : ContinuousOn Gf (Icc la lb) := (hΞc.continuousOn.sqrt).mul hvc
  have hq5 : ∀ s, -5 * Ξ s / (2 * Ξ s) = -5 / 2 := fun s => by
    have h0 := epsOm_exp_pos s
    rw [show -5 * Ξ s / (2 * Ξ s) = (-5 / 2) * (Ξ s / Ξ s) by ring, div_self h0.ne']; ring
  have hG1c : ContinuousOn G1 (Icc la lb) := by
    have e : G1 = fun s => √(Ξ s) * (v1 s + -5 / 2 * v s) := funext fun s => by simp only [G1, hq5]
    rw [e]; exact (hΞc.continuousOn.sqrt).mul (hv1c.add (continuousOn_const.mul hvc))
  have dG : ∀ s ∈ Ioo la lb, HasDerivAt Gf (G1 s) s := fun s hs =>
    Toolkit2.hasDerivAt_sqrt_mul (Ξ := Ξ) (Ξ1 := fun s => -5 * Ξ s) (u := v) (u1 := v1) (epsOm_exp_pos s)
      (hasDerivAt_epsOm s) (hasDerivAt_iD hOo huC (hIO (Ioo_subset_Icc_self hs)) (by norm_num))
  -- `∫ G² = ∫ εω(σ)/σ P²` and `∫ G1² ≤ 2∫ εω/σ P₃² + 25/2 ∫ εω/σ P²`
  have hPv : ∀ σ ∈ Icc σa σb, sDer 2 (fun σ' => deriv w (σ' + c)) (Real.log σ) = v (Real.log σ) := fun _ _ => rfl
  set ν : ℝ → ℝ := fun σ => NumD1.epsOmY σ / σ
  have hν : ∀ σ ∈ Ioc σa σb, 0 ≤ ν σ ∧ ν σ ≤ (1 + kapP) * μ σ := fun σ hσ => by
    have hσ0 : 0 < σ := hR0 σ (hIoc σ hσ)
    obtain ⟨-, hdY, -, hYe, hep, -⟩ := hpt σ (hIoc σ hσ)
    refine ⟨div_nonneg (by unfold NumD1.epsOmY; positivity) hσ0.le, ?_⟩
    exact rev_transfer (hsub σ hσ).1.le hYe hdY (hYpos σ (Ioc_subset_Icc_self hσ)) hep
  have hkap : 0 ≤ 1 + kapP := by have := kapP_nonneg; linarith
  have hsubG : (∫ s in la..lb, Gf s ^ 2) = ∫ σ in σa..σb, ν σ * sDer 2 (fun σ' => deriv w (σ' + c)) (Real.log σ) ^ 2 := by
    rw [subst_log (g := fun s => Gf s ^ 2) hσa0 hab.le (hGc.pow 2)]
    refine intervalIntegral.integral_congr fun σ hσ => ?_
    rw [uIcc_of_le hab.le] at hσ
    have hσ0 : 0 < σ := by linarith [hσ.1]
    simp only [Gf, ν, mul_pow, Real.exp_log hσ0, Ξ]
    show _ = NumD1.epsOmY σ / σ * v (Real.log σ) ^ 2
    have hE : 0 ≤ NumD1.epsOmY σ := by unfold NumD1.epsOmY; positivity
    rw [Real.sq_sqrt hE]; field_simp
  have hB0 : (∫ s in la..lb, Gf s ^ 2) ≤ (1 + kapP) * K2 := by
    rw [hsubG, ← hN2]; exact integral_le_of_dom_weight hab.le hkap hν (domP 2 (by norm_num))
  have hL5 : ∀ s, |-5 * Ξ s| ≤ 5 * Ξ s := fun s => by
    have h0 : 0 < Ξ s := epsOm_exp_pos s
    rw [abs_mul, abs_of_pos h0]; norm_num
  have hG1le : ∀ s ∈ Icc la lb, G1 s ^ 2 ≤ 2 * (Ξ s * v1 s ^ 2) + 5 ^ 2 / 2 * (Ξ s * v s ^ 2) := fun s _ =>
    Toolkit2.sq_G1_le (epsOm_exp_pos s) (hL5 s)
  have hc2 : ContinuousOn (fun s => Ξ s * v s ^ 2) (Icc la lb) := hΞc.continuousOn.mul (hvc.pow 2)
  have hc3 : ContinuousOn (fun s => Ξ s * v1 s ^ 2) (Icc la lb) := hΞc.continuousOn.mul (hv1c.pow 2)
  have hs2 : (∫ s in la..lb, Ξ s * v s ^ 2) ≤ (1 + kapP) * K2 := by
    rw [subst_log hσa0 hab.le hc2, ← hN2]
    have := integral_le_of_dom_weight hab.le hkap hν (domP 2 (by norm_num))
    refine le_trans (le_of_eq (intervalIntegral.integral_congr fun σ hσ => ?_)) this
    rw [uIcc_of_le hab.le] at hσ
    have hσ0 : 0 < σ := by linarith [hσ.1]
    simp only [ν, Ξ, Real.exp_log hσ0]; show _ = NumD1.epsOmY σ / σ * v (Real.log σ) ^ 2; field_simp
  have hs3 : (∫ s in la..lb, Ξ s * v1 s ^ 2) ≤ (1 + kapP) * K3 := by
    rw [subst_log hσa0 hab.le hc3, ← hN3]
    have := integral_le_of_dom_weight hab.le hkap hν (domP 3 le_rfl)
    refine le_trans (le_of_eq (intervalIntegral.integral_congr fun σ hσ => ?_)) this
    rw [uIcc_of_le hab.le] at hσ
    have hσ0 : 0 < σ := by linarith [hσ.1]
    simp only [ν, Ξ, Real.exp_log hσ0]; show _ = NumD1.epsOmY σ / σ * v1 (Real.log σ) ^ 2; field_simp
  set GG := 2 * K3 + 25 / 2 * K2 with hGG
  have hB1 : (∫ s in la..lb, G1 s ^ 2) ≤ (1 + kapP) * GG := by
    have i1 : IntervalIntegrable (fun s => G1 s ^ 2) volume la lb := (hG1c.pow 2).intervalIntegrable_of_Icc hlab.le
    have i2 : IntervalIntegrable (fun s => 2 * (Ξ s * v1 s ^ 2) + 5 ^ 2 / 2 * (Ξ s * v s ^ 2)) volume la lb :=
      ((hc3.const_smul (2 : ℝ)).add (hc2.const_smul (5 ^ 2 / 2 : ℝ))).intervalIntegrable_of_Icc hlab.le
    refine (intervalIntegral.integral_mono_on hlab.le i1 i2 hG1le).trans ?_
    rw [intervalIntegral.integral_add ((hc3.intervalIntegrable_of_Icc hlab.le).const_mul _)
      ((hc2.intervalIntegrable_of_Icc hlab.le).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have := mul_le_mul_of_nonneg_left hs3 (by norm_num : (0 : ℝ) ≤ 2)
    have := mul_le_mul_of_nonneg_left hs2 (by norm_num : (0 : ℝ) ≤ 5 ^ 2 / 2)
    rw [hGG]; nlinarith
  set Ssup := √((1 + kapP) * K2 / ellLo + 2 * ((1 + kapP) * √(K2 * GG))) / √mLo with hSsup
  have hGG0 : 0 ≤ GG := by positivity
  have hsupP : ∀ σ ∈ Icc σa σb, |sDer 2 (fun σ' => deriv w (σ' + c)) (Real.log σ)| ≤ Ssup := by
    intro σ hσ
    have hσ0 : 0 < σ := by linarith [hσ.1]
    have hs : Real.log σ ∈ Icc la lb := ⟨Real.log_le_log hσa0 hσ.1, Real.log_le_log hσ0 hσ.2⟩
    have hE := Toolkit2.abs_le_of_energy hlab hGc hG1c dG hB0 hB1 (Real.log σ) hs
    have hl : ellLo ≤ lb - la := ell_ge hσa0 hσa_le hσb_ge
    have hS : √((1 + kapP) * K2 / (lb - la) + 2 * √((1 + kapP) * K2 * ((1 + kapP) * GG)))
        ≤ √((1 + kapP) * K2 / ellLo + 2 * ((1 + kapP) * √(K2 * GG))) := by
      apply Real.sqrt_le_sqrt
      have e : √((1 + kapP) * K2 * ((1 + kapP) * GG)) = (1 + kapP) * √(K2 * GG) := by
        rw [show (1 + kapP) * K2 * ((1 + kapP) * GG) = (1 + kapP) ^ 2 * (K2 * GG) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hkap]
      rw [e]
      have : (1 + kapP) * K2 / (lb - la) ≤ (1 + kapP) * K2 / ellLo :=
        div_le_div_of_nonneg_left (mul_nonneg hkap hK2n) ellLo_pos hl
      linarith
    have hm : mLo ≤ Ξ (Real.log σ) := by
      simp only [Ξ, Real.exp_log hσ0]; exact epsOm_ge hσ0 (hσ.2.trans hσb_le)
    exact Toolkit2.abs_le_div_sqrt mLo_pos hm (hE.trans hS)
  have hSsup0 : 0 ≤ Ssup := by positivity
  -- change of variables and the final step
  rw [cov hab (fun σ hσ => (hpt σ (hIcc hσ)).1) (hYm.mono hIcc) hYpos hYa hYb]
  set C1 := (1 + η) ^ 2 * (1 + b22) ^ 3 * Ssup
  set C2 := (1 + η⁻¹) ^ 2 * (sd + sχ)
  have hC1 : 0 ≤ C1 := by positivity
  have hC2 : 0 ≤ C2 := by positivity
  have key := integral_le_of_dom_lin (q := fun σ => |W.dY σ / W.Y σ| *
      (NumD1.epsOmY (Real.exp (Real.log (W.Y σ))) * |sDer 2 z (Real.log (W.Y σ))| ^ 3))
    hab.le hC1 hC2 (fun σ hσ => ?_) (domP 2 (by norm_num)) domB
  · rw [hN2] at key
    have hNB : (√(1 + ρ) * √(convBase tab dWv 2) + √(1 + ρ) * √(tab 0 * X 2)) ^ 2 = convDg ρ dWv X tab 2 := by
      unfold convDg; rw [← mul_add, mul_pow, Real.sq_sqrt hρ]; rfl
    rw [hNB] at key
    refine key.trans (le_of_eq ?_)
    simp only [C1, C2, hSsup]
  -- the pointwise bound
  have hσR := hIoc σ hσ
  have hYσ := hYpos σ (Ioc_subset_Icc_self hσ)
  obtain ⟨-, hdY, hid, -, -, -, h22, hχσ, hdσ⟩ := hpt σ hσR
  have hsplit := chart_split 2 (p_contDiffOn hw hc0 hc1) hd (hsub σ hσ) hid (hY14 σ hσ)
  set P := sDer 2 (fun σ' => deriv w (σ' + c)) (Real.log σ)
  set Bv := sDer 2 d (Real.log σ) + W.χ 2 σ
  have hA : |P + ∑ i ∈ Finset.range (2 + 1), betaF W 2 i σ * sDer i (fun σ' => deriv w (σ' + c)) (Real.log σ)|
      ≤ (1 + b22) * |P| := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [betaF_20, betaF_21, betaF_22, zero_mul, zero_add]
    calc |P + W.β22 σ * P| ≤ |P| + |W.β22 σ| * |P| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |P| + b22 * |P| := by gcongr
      _ = (1 + b22) * |P| := by ring
  have hB : |Bv| ≤ sd + sχ := (abs_add_le _ _).trans (add_le_add hdσ hχσ)
  have hPs : |P| ≤ Ssup := hsupP σ (Ioc_subset_Icc_self hσ)
  have hμσ : |W.dY σ / W.Y σ| * NumD1.epsOmY (Real.exp (Real.log (W.Y σ))) = μ σ := by
    rw [Real.exp_log hYσ, abs_of_pos (div_pos hdY hYσ)]; simp only [hμdef]; ring
  have hq0 : 0 ≤ NumD1.epsOmY (Real.exp (Real.log (W.Y σ))) := by
    rw [Real.exp_log hYσ]; unfold NumD1.epsOmY; positivity
  refine ⟨mul_nonneg (abs_nonneg _) (mul_nonneg hq0 (by positivity)), ?_⟩
  rw [← mul_assoc, hμσ]
  have hz : |sDer 2 z (Real.log (W.Y σ))| ≤ (1 + b22) * |P| + |Bv| := by
    rw [show ((2 : Fin 4) : ℕ) = 2 from rfl] at hsplit
    rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add hA le_rfl)
  have hcube : |sDer 2 z (Real.log (W.Y σ))| ^ 3
      ≤ (1 + η) ^ 2 * ((1 + b22) * |P|) ^ 3 + (1 + η⁻¹) ^ 2 * |Bv| ^ 3 :=
    (pow_le_pow_left₀ (abs_nonneg _) hz 3).trans (cube_split (by positivity) (abs_nonneg _) hη)
  have h1 : ((1 + b22) * |P|) ^ 3 ≤ (1 + b22) ^ 3 * Ssup * P ^ 2 := by
    rw [mul_pow, show |P| ^ 3 = |P| * P ^ 2 by rw [pow_succ, sq_abs]; ring]
    have := mul_le_mul_of_nonneg_right hPs (sq_nonneg P)
    have h3 : 0 ≤ (1 + b22) ^ 3 := by positivity
    calc (1 + b22) ^ 3 * (|P| * P ^ 2) ≤ (1 + b22) ^ 3 * (Ssup * P ^ 2) := mul_le_mul_of_nonneg_left this h3
      _ = (1 + b22) ^ 3 * Ssup * P ^ 2 := by ring
  have h2 : |Bv| ^ 3 ≤ (sd + sχ) * Bv ^ 2 := by
    rw [show |Bv| ^ 3 = |Bv| * Bv ^ 2 by rw [pow_succ, sq_abs]; ring]
    exact mul_le_mul_of_nonneg_right hB (sq_nonneg _)
  have hμ0 := hμ σ hσ
  calc μ σ * |sDer 2 z (Real.log (W.Y σ))| ^ 3
      ≤ μ σ * ((1 + η) ^ 2 * ((1 + b22) ^ 3 * Ssup * P ^ 2) + (1 + η⁻¹) ^ 2 * ((sd + sχ) * Bv ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (hcube.trans ?_) hμ0
        exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
          (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = C1 * (μ σ * P ^ 2) + C2 * (μ σ * Bv ^ 2) := by simp only [C1, C2]; ring

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.D2.cube_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cube_core

end CWFlow.Hairclip.Step3.SA.D1.PW2.D2
