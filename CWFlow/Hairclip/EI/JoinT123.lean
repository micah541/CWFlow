import CWFlow.Hairclip.EI.JoinReg

/-!
# WP-21 join (level 0), part 2: `T₁`, `T₃`, `T₂(IR)` at a general `C : EIC`

K6 proved `T₁`, `T₃`, `T₂` generically (`K6.t1_level0_mu`, `K6.t3_level0`, `K6.t2_IR_hair`) and instantiated them with
the literals of `NumK6`. `EIS.EI_level0_statement` quantifies over `C : EIC` with `NumEIW S C`, `NumEIT S D B C`,
`EIArith C`; here the generic K6 theorems are instantiated with the `C` fields:

* `T₁`: `μ₁ ≥ C.MU1` (`NumEIW.MU1`);
* `T₃`: `c = 1 − J⁻⁴` at the state, `|c| ≤ c̄ = cbar C`, `|c′| ≤ C₁ = C1 C P` from the zone tables `IR/ZA/ZB_c*`
  of `NumEIT` (`1 − ku ≠ 0` from the `kU` fields), `|w″| ≤ s_{g1}` from WP-21d `sups_tier3`; `2Ψ₁ ≤ two_PSI1`
  (`EIArith`);
* `T₂(IR)`: `A_z ≤ C.AF ρ`, `B_z ≤ C.BF ρ` (`NumEIW.AF/BF`); `C.AF, C.BF ≥ 0` follow from these fields at
  `x = 10.25`, where `A_z = B_z = 0` (the cutoff jets `ζ, …, ζ‴` vanish there).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EIJoin

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.K6 CWFlow.Hairclip.K6.NumK6

section

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : EIC} {α : ℝ} {w : ℝ → ℝ} {P : EISup}

/-! ### `T₁` -/

theorem t1_C (hW : NumEIW S C) (hr : EIReg D B w) :
    ∫ x in xIR0..xOR1, wW x * iteratedDeriv 0 (vOf w) x * L1Hair S x (iteratedDeriv 0 (vOf w) x)
        (iteratedDeriv 1 (vOf w) x) (iteratedDeriv 2 (vOf w) x) (iteratedDeriv 4 (vOf w) x)
      ≤ -C.MU1 * (normsOf S w).V0 ^ 2 - (1 / 2) * (normsOf S w).V2 ^ 2 :=
  t1_level0_mu K6.xIR0_le_xOR1 (wJet4_wW _ _) (c1j_a2 S _ _) (c1j_a2' S _ _) (c1j_a1 S _ _)
    (continuousOn_e0 S _ _) (EI.reg_jet4_v hr) (EI.v_jet_zero_left hr (by norm_num))
    (EI.v_jet_zero_left hr (by norm_num)) (EI.v_jet_zero_right hr (by norm_num))
    (EI.v_jet_zero_right hr (by norm_num)) hW.MU1

/-! ### The coefficient `c` and `T₃` -/

/-- `c` and its partials along the state, bounded by the zone tables of `C`. -/
theorem coefC (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) {x : ℝ} (hx : x ∈ Icc xIR0 xOR1) :
    Qc (S.k x) (u0j D α x 0 + w x) (u0j D α x 1 + deriv w x) ≠ 0 ∧
    |cQ (S.k x) (u0j D α x 0 + w x) (u0j D α x 1 + deriv w x)| ≤ cbar C ∧
    |cA (S.k x) (S.m x) (u0j D α x 0 + w x) (u0j D α x 1 + deriv w x) (u0j D α x 2)|
      ≤ max (max C.ZA_c_a C.ZB_c_a) C.IR_c_a ∧
    |cU1 (S.k x) (u0j D α x 0 + w x) (u0j D α x 1 + deriv w x)| ≤ max (max C.ZA_c_b C.ZB_c_b) C.IR_c_b := by
  unfold cbar
  rcases le_total x xIR1 with h1 | h1
  · have hxI : x ∈ Icc xIR0 xIR1 := ⟨hx.1, h1⟩
    have bI : BoxIR α (w x) (deriv w x) := ⟨hb.Ba, (hb.Bb x hxI).1, (hb.Bb x hxI).2⟩
    have hQ := EI.Qc_ne_of_atKU (U1 := u0j D α x 1 + deriv w x) (hT.IR_kU x hxI α _ _ bI) hA.2.1
    have c1 := hT.IR_c x hxI α _ _ bI
    have c2 := hT.IR_c_a x hxI α _ _ bI
    have c3 := hT.IR_c_b x hxI α _ _ bI
    simp only [atB, atBa, atBb, cC, EI.u0d_eq_u0j] at c1 c2 c3
    rw [EI.dtot_cC hQ] at c2; rw [EI.dU1_cC hQ] at c3
    exact ⟨hQ, c1.trans (le_max_right _ _), c2.trans (le_max_right _ _), c3.trans (le_max_right _ _)⟩
  rcases le_total x 34.25 with h2 | h2
  · have hxA : x ∈ Icc xIR1 34.25 := ⟨h1, h2⟩
    have bF : BoxF x α (w x) (deriv w x) := EI.boxF_of_EIBox hb ⟨h1, hx.2⟩ le_rfl le_rfl
    have hQ := EI.Qc_ne_of_atKU (U1 := u0j D α x 1 + deriv w x) (hT.ZA_kU x hxA α _ _ bF) hA.2.2.2.1
    have c1 := hT.ZA_c x hxA α _ _ bF
    have c2 := hT.ZA_c_a x hxA α _ _ bF
    have c3 := hT.ZA_c_b x hxA α _ _ bF
    simp only [atB, atBa, atBb, cC, EI.u0d_eq_u0j] at c1 c2 c3
    rw [EI.dtot_cC hQ] at c2; rw [EI.dU1_cC hQ] at c3
    exact ⟨hQ, c1.trans ((le_max_left _ _).trans (le_max_left _ _)),
      c2.trans ((le_max_left _ _).trans (le_max_left _ _)), c3.trans ((le_max_left _ _).trans (le_max_left _ _))⟩
  · have hxB : x ∈ Icc 34.25 xOR1 := ⟨h2, hx.2⟩
    have bF : BoxF x α (w x) (deriv w x) :=
      EI.boxF_of_EIBox hb ⟨le_trans (by norm_num [xIR1]) h2, hx.2⟩ le_rfl le_rfl
    have hQ := EI.Qc_ne_of_atKU (U1 := u0j D α x 1 + deriv w x) (hT.ZB_kU x hxB α _ _ bF) hA.2.2.2.2.1
    have c1 := hT.ZB_c x hxB α _ _ bF
    have c2 := hT.ZB_c_a x hxB α _ _ bF
    have c3 := hT.ZB_c_b x hxB α _ _ bF
    simp only [atB, atBa, atBb, cC, EI.u0d_eq_u0j] at c1 c2 c3
    rw [EI.dtot_cC hQ] at c2; rw [EI.dU1_cC hQ] at c3
    exact ⟨hQ, c1.trans ((le_max_right _ _).trans (le_max_left _ _)),
      c2.trans ((le_max_right _ _).trans (le_max_left _ _)), c3.trans ((le_max_right _ _).trans (le_max_left _ _))⟩

/-- `c′ = c^a + c^b w″` along the state. -/
def cS' (S : Shrinker) (D : SlowData) (α : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  cA (S.k x) (S.m x) (u0j D α x 0 + w x) (u0j D α x 1 + deriv w x) (u0j D α x 2)
    + cU1 (S.k x) (u0j D α x 0 + w x) (u0j D α x 1 + deriv w x) * iteratedDeriv 2 w x

theorem c1j_cAt (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (hr : EIReg D B w) :
    C1J xIR0 xOR1 (cAt S D α w) (cS' S D α w) := by
  have hQ : ∀ x ∈ Icc xIR0 xOR1, Qc (S.k x) (u0j D α x 0 + w x) (u0j D α x 1 + deriv w x) ≠ 0 :=
    fun x hx => (coefC hT hA hb hx).1
  have he : cAt S D α w = fun x => cQ (S.k x) (u0j D α x 0 + w x) (u0j D α x 1 + deriv w x) :=
    funext (K6.cAt_eq S D α w)
  have cw0 : ContinuousOn w (Icc xIR0 xOR1) := by simpa using cont_wd hr 0 (by norm_num)
  have cw1 : ContinuousOn (deriv w) (Icc xIR0 xOR1) := by simpa [iteratedDeriv_one] using cont_wd hr 1 (by norm_num)
  have cw2 : ContinuousOn (iteratedDeriv 2 w) (Icc xIR0 xOR1) := cont_wd hr 2 (by norm_num)
  have cu0 := (K6.continuous_u0j D α 0 (by norm_num)).continuousOn (s := Icc xIR0 xOR1)
  have cu1 := (K6.continuous_u0j D α 1 (by norm_num)).continuousOn (s := Icc xIR0 xOR1)
  have cu2 := (K6.continuous_u0j D α 2 (by norm_num)).continuousOn (s := Icc xIR0 xOR1)
  have ck := (K6.continuous_k S).continuousOn (s := Icc xIR0 xOR1)
  have cm := (K6.continuous_m S).continuousOn (s := Icc xIR0 xOR1)
  have cQc : ContinuousOn (fun x => Qc (S.k x) (u0j D α x 0 + w x) (u0j D α x 1 + deriv w x)) (Icc xIR0 xOR1) := by
    unfold Qc; fun_prop
  have ci2 : ContinuousOn (fun x => (Qc (S.k x) (u0j D α x 0 + w x) (u0j D α x 1 + deriv w x) ^ 2)⁻¹)
      (Icc xIR0 xOR1) := (cQc.pow 2).inv₀ fun x hx => pow_ne_zero _ (hQ x hx)
  have ci3 : ContinuousOn (fun x => (Qc (S.k x) (u0j D α x 0 + w x) (u0j D α x 1 + deriv w x) ^ 3)⁻¹)
      (Icc xIR0 xOR1) := (cQc.pow 3).inv₀ fun x hx => pow_ne_zero _ (hQ x hx)
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · rw [he]; unfold cQ; fun_prop
  · unfold cS' cA cK cU0 cU1; fun_prop
  · exact EI.hasDerivAt_cAt hr (mem_O61 (Ioo_subset_Icc_self hx)) (hQ x (Ioo_subset_Icc_self hx))

theorem cbar_nonneg (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) : 0 ≤ cbar C :=
  (abs_nonneg _).trans (coefC hT hA hb (x := xIR0) ⟨le_rfl, by norm_num [xIR0, xOR1]⟩).2.1

/-- **`T₃` at a general `C`** (`ei:131`, the first line of `I₀`). -/
theorem t3_C (hW : NumEIW S C) (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (hr : EIReg D B w)
    (hP : SupHyp w P) (hBe : BeBox C w) :
    ∫ x in xIR0..xOR1, wW x * iteratedDeriv 0 (vOf w) x
        * (cS' S D α w x * iteratedDeriv 3 (vOf w) x + cAt S D α w x * iteratedDeriv 4 (vOf w) x)
      ≤ cbar C * (normsOf S w).V2 ^ 2 + (C1 C P + C.two_PSI1 * cbar C) * ((normsOf S w).V1 * (normsOf S w).V2)
        + (C.PSI1 * C1 C P + C.PSI2 * cbar C) * ((normsOf S w).V0 * (normsOf S w).V2) := by
  have hg := (EI.sups_tier3 S D B C w P hW hr hP hBe).2.2.1
  have hc'b : ∀ x ∈ Icc xIR0 xOR1, |cS' S D α w x| ≤ C1 C P := by
    intro x hx
    obtain ⟨-, -, h2, h3⟩ := coefC hT hA hb hx
    unfold cS' C1
    refine (abs_add_le _ _).trans (add_le_add h2 ?_)
    rw [abs_mul]
    exact mul_le_mul h3 (hg x hx) (abs_nonneg _) ((abs_nonneg _).trans h3)
  have hcb : ∀ x ∈ Icc xIR0 xOR1, |cAt S D α w x| ≤ cbar C := fun x hx => by
    rw [K6.cAt_eq]; exact (coefC hT hA hb hx).2.1
  have h := t3_level0 xIR0 xOR1 B wW dpsi psiP2 (cAt S D α w) (cS' S D α w) (iteratedDeriv 0 (vOf w))
    (iteratedDeriv 1 (vOf w)) (iteratedDeriv 2 (vOf w)) (iteratedDeriv 3 (vOf w)) (iteratedDeriv 4 (vOf w))
    (cbar C) (C1 C P) C.PSI1 C.PSI2 K6.xIR0_le_xOR1 (wJet4_wW _ _).toWJet2 (c1j_cAt hT hA hb hr)
    (EI.reg_jet4_v hr) (EI.v_jet_zero_left hr (by norm_num)) (EI.v_jet_zero_left hr (by norm_num))
    (EI.v_jet_zero_right hr (by norm_num)) (EI.v_jet_zero_right hr (by norm_num)) hcb hc'b
    (fun x hx => ⟨dpsi_nonneg (le_trans (by norm_num [xIR0]) hx.1), hW.PSI1 x hx⟩) hW.PSI2
  have hc0 := cbar_nonneg hT hA hb
  have e0 : (normsOf S w).V0 = wl2 wW xIR0 xOR1 (iteratedDeriv 0 (vOf w)) := rfl
  have e1 : (normsOf S w).V1 = wl2 wW xIR0 xOR1 (iteratedDeriv 1 (vOf w)) := rfl
  have e2 : (normsOf S w).V2 = wl2 wW xIR0 xOR1 (iteratedDeriv 2 (vOf w)) := rfl
  rw [e0, e1, e2]
  have hV : 0 ≤ wl2 wW xIR0 xOR1 (iteratedDeriv 1 (vOf w)) * wl2 wW xIR0 xOR1 (iteratedDeriv 2 (vOf w)) :=
    mul_nonneg (wl2_nonneg _ _ _ _) (wl2_nonneg _ _ _ _)
  have key := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA.1 hc0) hV
  nlinarith [key, h]

/-! ### `T₂` on IR -/

theorem zP_IR0 : zP xIR0 = 0 ∧ zP1 xIR0 = 0 ∧ zP2 xIR0 = 0 ∧ zP3 xIR0 = 0 := by
  refine ⟨?_, zP_ends.1, zP_ends.2.1, zP_ends.2.2.1⟩
  simp [zP, tIR, smooth7Poly]

theorem AzHair_IR0 (S : Shrinker) : AzHair S xIR0 = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := zP_IR0
  simp only [AzHair, AzForm, G1H''', G2H'', G3H', KH', h0, h1, h2, h3]
  ring

theorem BzHair_IR0 : BzHair xIR0 = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := zP_IR0
  simp only [BzHair, BzForm, G1H', G2H, h0, h1, h2]
  ring

theorem AF_nonneg (hW : NumEIW S C) : 0 ≤ C.AF := by
  have h := hW.AF xIR0 ⟨le_rfl, by norm_num [xIR0, xIR1]⟩
  rw [AzHair_IR0] at h
  have hr := rho_pos xIR0
  by_contra hc; push_neg at hc; nlinarith

theorem BF_nonneg (hW : NumEIW S C) : 0 ≤ C.BF := by
  have h := hW.BF xIR0 ⟨le_rfl, by norm_num [xIR0, xIR1]⟩
  rw [BzHair_IR0] at h
  have hr := rho_pos xIR0
  by_contra hc; push_neg at hc; nlinarith

/-- **`T₂` on IR at a general `C`** (`ei:130`): `−⟨ζg, [L₁, ζ]g⟩_{W,IR} ≤ a_f W₁² + b_f B²`, `g = w′`. -/
theorem t2_C (hW : NumEIW S C) (hr : EIReg D B w) (hσ : -2.25 ≤ S.sigmaTip) (hσ' : S.sigmaTip ≤ -2.249) :
    -∫ x in xIR0..xIR1, wW x * (zeta x * iteratedDeriv 1 w x)
        * commHair S x (iteratedDeriv 1 w x) (iteratedDeriv 2 w x) (iteratedDeriv 3 w x) (iteratedDeriv 4 w x)
      ≤ C.AF * (normsOf S w).W1 ^ 2 + C.BF * (normsOf S w).B ^ 2 := by
  have hab : xIR0 ≤ xIR1 := by norm_num [xIR0, xIR1]
  have mI : ∀ x ∈ Icc xIR0 xIR1, x ∈ Ioo (-1 : ℝ) 61 := fun x hx =>
    ⟨by unfold xIR0 at hx; linarith [hx.1], by unfold xIR1 at hx; linarith [hx.2]⟩
  have hc : ∀ m ≤ 4, ContinuousOn (iteratedDeriv m w) (Icc xIR0 xIR1) := fun m hm =>
    EI.continuousOn_iteratedDeriv_of_forall (n := 4) (fun x hx => EI.reg_cd4 hr (mI x hx)) hm
  have hd : ∀ m < 4, ∀ x ∈ Ioo xIR0 xIR1, HasDerivAt (iteratedDeriv m w) (iteratedDeriv (m + 1) w x) x :=
    fun m hm x hx => EI.hasDerivAt_iteratedDeriv_of_contDiffAt (EI.reg_cd4 hr (mI x (Ioo_subset_Icc_self hx))) hm
  have hJ : Jet3 xIR0 xIR1 (iteratedDeriv 1 w) (iteratedDeriv 2 w) (iteratedDeriv 3 w) (iteratedDeriv 4 w) :=
    ⟨hc 1 (by norm_num), hc 2 (by norm_num), hc 3 (by norm_num), hc 4 le_rfl, hd 1 (by norm_num),
      hd 2 (by norm_num), hd 3 (by norm_num)⟩
  have hlt : ∀ x ∈ Icc xIR0 xIR1, x < S.xChi0 := fun x hx => by
    unfold Shrinker.xChi0; unfold xIR1 at hx; linarith [hx.2]
  have hX0 : (0 : ℝ) ≤ S.xChi1 := by linarith [EI.xChi1_ge S hσ']
  have i1 := Toolkit.ii_W_sq_of_continuousOn hX0 EI.continuous_rho.continuousOn (EI.wt_cont S hr hσ (j := 1) (by norm_num))
  have i2 := Toolkit.ii_W_sq_of_continuousOn hX0 EI.continuous_rho.continuousOn (EI.wt_cont S hr hσ (j := 2) (by norm_num))
  have e1 := rho_IR_le_half_line S (by linarith) (fun x hx => EI.iteratedDeriv_wTilde_of_lt S w (hlt x hx) 1) i1
  have e2 := rho_IR_le_half_line S (by linarith) (fun x hx => EI.iteratedDeriv_wTilde_of_lt S w (hlt x hx) 2) i2
  have j1 : IntervalIntegrable (fun x => rho x * iteratedDeriv 1 w x ^ 2) volume xIR0 xIR1 :=
    ContinuousOn.intervalIntegrable_of_Icc hab (EI.continuous_rho.continuousOn.mul ((hc 1 (by norm_num)).pow 2))
  have j2 : IntervalIntegrable (fun x => rho x * iteratedDeriv 2 w x ^ 2) volume xIR0 xIR1 :=
    ContinuousOn.intervalIntegrable_of_Icc hab (EI.continuous_rho.continuousOn.mul ((hc 2 (by norm_num)).pow 2))
  have n1 : 0 ≤ ∫ x in xIR0..xIR1, rho x * iteratedDeriv 1 w x ^ 2 :=
    intervalIntegral.integral_nonneg hab fun x _ => mul_nonneg (rho_pos x).le (sq_nonneg _)
  have n2 : 0 ≤ ∫ x in xIR0..xIR1, rho x * iteratedDeriv 2 w x ^ 2 :=
    intervalIntegral.integral_nonneg hab fun x _ => mul_nonneg (rho_pos x).le (sq_nonneg _)
  have hW1 : (normsOf S w).W1 ^ 2 = shapeRhoSq S w 1 := Real.sq_sqrt (n1.trans e1)
  have hB2 : (normsOf S w).B ^ 2 = shapeRhoSq S w 2 := Real.sq_sqrt (n2.trans e2)
  rw [hW1, hB2, t2_IR_hair S hJ]
  have hAF := AF_nonneg hW; have hBF := BF_nonneg hW
  have hcz : ContinuousOn (fun x => AzHair S x * iteratedDeriv 1 w x ^ 2 + BzHair x * iteratedDeriv 2 w x ^ 2)
      (Icc xIR0 xIR1) := by
    have := continuous_zP; have := continuous_zP1; have := continuous_zP2; have := continuous_zP3
    have := continuous_zP4; have := continuous_dpsi; have := continuous_psiP2; have := continuous_psiP3
    have := continuous_wW; have := K6.continuous_k S; have := K6.continuous_m S; have := K6.continuous_q S
    have c1 := hc 1 (by norm_num); have c2 := hc 2 (by norm_num)
    unfold AzHair BzHair AzForm BzForm G1H''' G2H'' G3H' KH' ccH G1H' G2H; fun_prop
  calc ∫ x in xIR0..xIR1, (AzHair S x * iteratedDeriv 1 w x ^ 2 + BzHair x * iteratedDeriv 2 w x ^ 2)
      ≤ ∫ x in xIR0..xIR1, (C.AF * (rho x * iteratedDeriv 1 w x ^ 2) + C.BF * (rho x * iteratedDeriv 2 w x ^ 2)) := by
        refine intervalIntegral.integral_mono_on hab (hcz.intervalIntegrable_of_Icc hab)
          ((j1.const_mul _).add (j2.const_mul _)) fun x hx => ?_
        have ha := mul_le_mul_of_nonneg_right (hW.AF x hx) (sq_nonneg (iteratedDeriv 1 w x))
        have hb := mul_le_mul_of_nonneg_right (hW.BF x hx) (sq_nonneg (iteratedDeriv 2 w x))
        nlinarith
    _ = C.AF * (∫ x in xIR0..xIR1, rho x * iteratedDeriv 1 w x ^ 2)
          + C.BF * ∫ x in xIR0..xIR1, rho x * iteratedDeriv 2 w x ^ 2 := by
        rw [intervalIntegral.integral_add (j1.const_mul _) (j2.const_mul _), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
    _ ≤ C.AF * shapeRhoSq S w 1 + C.BF * shapeRhoSq S w 2 :=
        add_le_add (mul_le_mul_of_nonneg_left e1 hAF) (mul_le_mul_of_nonneg_left e2 hBF)

end

/-- info: 'CWFlow.Hairclip.EIJoin.t1_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t1_C
/-- info: 'CWFlow.Hairclip.EIJoin.t3_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t3_C
/-- info: 'CWFlow.Hairclip.EIJoin.t2_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t2_C

end CWFlow.Hairclip.EIJoin
