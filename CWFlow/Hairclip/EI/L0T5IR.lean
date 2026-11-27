import CWFlow.Hairclip.EI.L0T5Common

/-!
# WP-21a: `T₅` on IR at level 0 (`ei:134`, item (vi))

`−∫_IR (Wζv)′N_low ≤ (V₁ + κ_IR V₀) r_{Wρ}(d^{IR}_{010}W₃ + d^{IR}_{100}B + A^{IR}_1W₁ + A^{IR}_0A + d^{IR}_{200}S_{2r}B
+ d^{IR}_{110}S_{2r}W₃ + d^{IR}_{300}S_{2r}²B)` (`rhs_iv.py:163–164`). Proof: `(Wζv)′ = W(ζv′ + (ζ′ − ψ′ζ)v)`
(`deriv_Wzv`); pointwise `|N_low| ≤ M` with the stage-C2 IR table at the jet box `10⁻³` ((B-a), (B-b)), `|w″| ≤ S_{2r}`
and the mean value step for `d₀₀₀` (`abs_NlowAt_le`); `√W|N_low| ≤ √ρ · r_{Wρ}M` (`(W/ρ)^{1/2} ≤ r_{Wρ}` on IR); then
`pair_le_mixed`, the cutoff norm `‖ζv′ + (ζ′ − ψ′ζ)v‖_{W,IR} ≤ V₁ + κ_{IR}V₀`, Minkowski monomial by monomial, and
`‖w⁽ʲ⁾‖_{ρ,IR} ≤ ‖w̃⁽ʲ⁾‖_ρ` (`w̃ = w` on IR).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EI

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS
  CWFlow.Hairclip.Toolkit

theorem wl2_neg_fun (W : ℝ → ℝ) (a b : ℝ) (f : ℝ → ℝ) : wl2 W a b (fun x => -f x) = wl2 W a b f := by
  unfold wl2; simp only [neg_sq]

theorem t5IR_level0 : T5IR_level0_statement := by
  intro S D B C hWn hT hA hσ0 hσ1 α w P hw hP hB
  have hab : xIR0 ≤ xIR1 := hIRle
  have sAB : Icc xIR0 xIR1 ⊆ O61 := Icc_sub_O61 (by norm_num [xIR0]) (by norm_num [xIR1])
  have hbox : ∀ x ∈ Icc xIR0 xIR1, BoxIR α (w x) (deriv w x) :=
    fun x hx => ⟨hB.Ba, (hB.Bb x hx).1, (hB.Bb x hx).2⟩
  have hx0 : xIR0 ∈ Icc xIR0 xIR1 := ⟨le_rfl, hab⟩
  have b00 : BoxIR α 0 0 := ⟨hB.Ba, by norm_num, by norm_num⟩
  have n010 : 0 ≤ C.IR_d010 := (abs_nonneg _).trans (hT.IR_d010 _ hx0 α 0 0 b00)
  have n100 : 0 ≤ C.IR_d100 := (abs_nonneg _).trans (hT.IR_d100 _ hx0 α 0 0 b00)
  have n200 : 0 ≤ C.IR_d200 := (abs_nonneg _).trans (hT.IR_d200 _ hx0 α 0 0 b00)
  have n110 : 0 ≤ C.IR_d110 := (abs_nonneg _).trans (hT.IR_d110 _ hx0 α 0 0 b00)
  have n300 : 0 ≤ C.IR_d300 := (abs_nonneg _).trans (hT.IR_d300 _ hx0 α 0 0 b00)
  have nA0 : 0 ≤ C.IR_A0 := (abs_nonneg _).trans (hT.IR_A0 _ hx0 α 0 0 b00)
  have nA1 : 0 ≤ C.IR_A1 := (abs_nonneg _).trans (hT.IR_A1 _ hx0 α 0 0 b00)
  have nS : 0 ≤ P.S2r := (abs_nonneg _).trans (hP.S2r _ hx0)
  have nR : 0 ≤ C.RWR := (Real.sqrt_nonneg _).trans (hWn.RWR _ hx0)
  -- the pointwise majorant of `N_low` on IR
  set M : ℝ → ℝ := fun x => C.IR_d010 * |iteratedDeriv 3 w x| + C.IR_d100 * |iteratedDeriv 2 w x|
    + C.IR_d200 * P.S2r * |iteratedDeriv 2 w x| + C.IR_d110 * P.S2r * |iteratedDeriv 3 w x|
    + C.IR_d300 * P.S2r ^ 2 * |iteratedDeriv 2 w x| + (C.IR_A0 * |w x| + C.IR_A1 * |deriv w x|) with hM
  have hN : ∀ x ∈ Icc xIR0 xIR1, |NlowAt S D α w x| ≤ M x := fun x hx =>
    abs_NlowAt_le (Box := BoxIR α) (hbox x hx) (fun t ht => boxIR_of_le (hbox x hx) ht le_rfl)
      (fun t ht => boxIR_of_le (hbox x hx) (by rw [abs_zero]; exact abs_nonneg _) ht)
      (fun ω0 ω1 h => hT.IR_d010 x hx α ω0 ω1 h) (fun ω0 ω1 h => hT.IR_d100 x hx α ω0 ω1 h)
      (fun ω0 ω1 h => hT.IR_d200 x hx α ω0 ω1 h) (fun ω0 ω1 h => hT.IR_d110 x hx α ω0 ω1 h)
      (fun ω0 ω1 h => hT.IR_d300 x hx α ω0 ω1 h) (fun ω0 ω1 h => hT.IR_A0 x hx α ω0 ω1 h)
      (fun ω0 ω1 h => hT.IR_A1 x hx α ω0 ω1 h) (fun ω0 ω1 h => hT.IR_kU x hx α ω0 ω1 h) hA.2.1 (hP.S2r x hx)
  have cj : ∀ j ≤ 4, ContinuousOn (iteratedDeriv j w) (Icc xIR0 xIR1) := fun j hj =>
    (continuousOn_wj hw hj).mono sAB
  have c0 : ContinuousOn w (Icc xIR0 xIR1) := (continuousOn_w hw).mono sAB
  have c1 : ContinuousOn (deriv w) (Icc xIR0 xIR1) := (continuousOn_w1 hw).mono sAB
  have cM : ContinuousOn M (Icc xIR0 xIR1) := by
    have := cj 2 (by norm_num); have := cj 3 (by norm_num)
    simp only [hM]; fun_prop
  set G : ℝ → ℝ := fun x => C.RWR * M x with hG
  have cG : ContinuousOn G (Icc xIR0 xIR1) := by simp only [hG]; fun_prop
  have hpt : ∀ x ∈ Icc xIR0 xIR1, √(wW x) * |NlowAt S D α w x| ≤ √(rho x) * G x := by
    intro x hx
    rw [sqrt_wW_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hWn.RWR x hx) (hN x hx) (abs_nonneg _) nR) (Real.sqrt_nonneg _)
  have ch : ContinuousOn (fun x => -cutoffDer dpsi zeta (zj 1) (vOf w) (vd1 w) x) (Icc xIR0 xIR1) :=
    ((continuousOn_cutoffDer hw).mono sAB).neg
  have h1 : (∫ x in xIR0..xIR1, wW x * (-cutoffDer dpsi zeta (zj 1) (vOf w) (vd1 w) x) * NlowAt S D α w x)
      ≤ wl2 wW xIR0 xIR1 (fun x => -cutoffDer dpsi zeta (zj 1) (vOf w) (vd1 w) x) * wl2 rho xIR0 xIR1 G :=
    pair_le_mixed hab continuous_wW.continuousOn (fun x _ => (wW_pos x).le) continuous_rhoL0.continuousOn
      (fun x _ => (rho_pos x).le) ch cG hpt
  have e : -(∫ x in xIR0..xIR1, deriv (fun y => wW y * zeta y * vOf w y) x * NlowAt S D α w x)
      = ∫ x in xIR0..xIR1, wW x * (-cutoffDer dpsi zeta (zj 1) (vOf w) (vd1 w) x) * NlowAt S D α w x := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    simp only [deriv_Wzv hw (sAB hx)]; ring
  -- the cutoff norm
  have hhn : wl2 wW xIR0 xIR1 (fun x => -cutoffDer dpsi zeta (zj 1) (vOf w) (vd1 w) x)
      ≤ (normsOf S w).V1 + C.KAP_IR * (normsOf S w).V0 := by
    rw [wl2_neg_fun]
    exact wl2_cutoffDer_zone_le S hw le_rfl hab (by norm_num [xIR1, xOR1]) hWn.KAP_IR
  -- the `ρ`-norm of the majorant, monomial by monomial
  have r0 : ∀ x ∈ Icc xIR0 xIR1, 0 ≤ rho x := fun x _ => (rho_pos x).le
  set Ssum : ℝ := C.IR_d010 * (normsOf S w).W3 + C.IR_d100 * (normsOf S w).B
    + C.IR_d200 * P.S2r * (normsOf S w).B + C.IR_d110 * P.S2r * (normsOf S w).W3
    + C.IR_d300 * P.S2r ^ 2 * (normsOf S w).B + (C.IR_A0 * (normsOf S w).A + C.IR_A1 * (normsOf S w).W1) with hS
  have hMn : wl2 rho xIR0 xIR1 M ≤ Ssum := by
    set cs : Fin 7 → ℝ := ![C.IR_d010, C.IR_d100, C.IR_d200 * P.S2r, C.IR_d110 * P.S2r, C.IR_d300 * P.S2r ^ 2,
      C.IR_A0, C.IR_A1]
    set fs : Fin 7 → ℝ → ℝ := ![iteratedDeriv 3 w, iteratedDeriv 2 w, iteratedDeriv 2 w, iteratedDeriv 3 w,
      iteratedDeriv 2 w, iteratedDeriv 0 w, iteratedDeriv 1 w]
    have eM : M = fun x => ∑ i, cs i * |fs i x| := by
      funext x; simp [hM, cs, fs, Fin.sum_univ_succ, iteratedDeriv_one] <;> ring
    have hcs : ∀ i ∈ Finset.univ, 0 ≤ cs i := by
      intro i _; fin_cases i <;> simp [cs] <;> positivity
    have hfs : ∀ i ∈ Finset.univ, ContinuousOn (fs i) (Icc xIR0 xIR1) := by
      intro i _; fin_cases i <;> simp [fs] <;> first | exact cj _ (by norm_num) | exact c0 | exact c1
    have hm := wl2_sum_le Finset.univ hab r0 continuous_rhoL0.continuousOn cs fs hcs hfs
    rw [eM]
    refine hm.trans ?_
    have m0 : wl2 rho xIR0 xIR1 (iteratedDeriv 0 w) ≤ (normsOf S w).A := wl2_rho_IR_le S hw hσ0 hσ1 (by norm_num)
    have m1 : wl2 rho xIR0 xIR1 (iteratedDeriv 1 w) ≤ (normsOf S w).W1 := wl2_rho_IR_le S hw hσ0 hσ1 (by norm_num)
    have m2 : wl2 rho xIR0 xIR1 (iteratedDeriv 2 w) ≤ (normsOf S w).B := wl2_rho_IR_le S hw hσ0 hσ1 (by norm_num)
    have m3 : wl2 rho xIR0 xIR1 (iteratedDeriv 3 w) ≤ (normsOf S w).W3 := wl2_rho_IR_le S hw hσ0 hσ1 (by norm_num)
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cs, fs, Matrix.cons_val_zero, Matrix.cons_val_succ,
      add_zero]
    have e1 := mul_le_mul_of_nonneg_left m3 n010
    have e2 := mul_le_mul_of_nonneg_left m2 n100
    have e3 := mul_le_mul_of_nonneg_left m2 (mul_nonneg n200 nS)
    have e4 := mul_le_mul_of_nonneg_left m3 (mul_nonneg n110 nS)
    have e5 := mul_le_mul_of_nonneg_left m2 (mul_nonneg n300 (pow_nonneg nS 2))
    have e6 := mul_le_mul_of_nonneg_left m0 nA0
    have e7 := mul_le_mul_of_nonneg_left m1 nA1
    rw [hS]
    linarith
  have hGn : wl2 rho xIR0 xIR1 G ≤ C.RWR * Ssum := by
    rw [hG, wl2_const_mul, abs_of_nonneg nR]; exact mul_le_mul_of_nonneg_left hMn nR
  rw [e]
  calc (∫ x in xIR0..xIR1, wW x * (-cutoffDer dpsi zeta (zj 1) (vOf w) (vd1 w) x) * NlowAt S D α w x)
      ≤ wl2 wW xIR0 xIR1 (fun x => -cutoffDer dpsi zeta (zj 1) (vOf w) (vd1 w) x) * wl2 rho xIR0 xIR1 G := h1
    _ ≤ ((normsOf S w).V1 + C.KAP_IR * (normsOf S w).V0) * (C.RWR * Ssum) :=
        mul_le_mul hhn hGn (wl2_nonneg _ _ _ _) ((wl2_nonneg _ _ _ _).trans hhn)
    _ = rowIR C (normsOf S w) P := by unfold rowIR; rw [hS]; ring

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.EI.t5IR_level0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t5IR_level0

end CWFlow.Hairclip.EI
