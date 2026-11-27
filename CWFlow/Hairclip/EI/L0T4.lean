import CWFlow.Hairclip.EI.L0Coef
import CWFlow.Hairclip.EI.L0Sum

/-!
# WP-21a: `T₄` at level 0 on IR (`ei:132`, item (iv))

`T₄ = −cK₄ − c′K₃` with `K₃ = [∂³, ζ]g`, `K₄ = [∂⁴, ζ]g` (`ei:70`), supported on IR ∪ OR. On IR, "directly in
`ρ`-norms with `(W/ρ)^{1/2}` inside the sups `k₄ⱼ`, `k₃ⱼ`" (`ei:132`): pointwise
`√W|cK₄ + c′K₃| ≤ √ρ(c^{IR}Σⱼk₄ⱼ|g^{(4−j)}| + (c_a^{IR} + c_b^{IR}S_{2r})Σⱼk₃ⱼ|g^{(3−j)}|)` with
`|c| ≤ c^{IR}`, `|c′| ≤ c_a^{IR} + c_b^{IR}|w″| ≤ c_a^{IR} + c_b^{IR}S_{2r}` (stage-C2 IR table at `(w, w′)`, box
(B-a), (B-b)), then Cauchy–Schwarz and `‖g^{(j)}‖_{ρ,IR} ≤ ‖w̃^{(j+1)}‖_ρ`: `≤ V₀R_Q` (`rhs_iv.py:145, 160`).
The OR part is in `K₀^OR`.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EI

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS NumK6
  CWFlow.Hairclip.Toolkit

theorem continuous_rhoL0 : Continuous rho := by
  have : Continuous fun x : ℝ => (1 + x ^ 2) ^ (2 / 3 : ℝ) :=
    Continuous.rpow_const (by fun_prop) (fun x => Or.inl (by positivity))
  unfold rho phi; fun_prop

/-- `√W = √ρ · (W/ρ)^{1/2}`. -/
theorem sqrt_wW_eq (x : ℝ) : √(wW x) = √(rho x) * sqWR x := by
  unfold sqWR
  rw [← Real.sqrt_mul (rho_pos x).le, mul_div_cancel₀ _ (rho_pos x).ne']

theorem abs_add4 (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| :=
  (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)

theorem abs_add3 (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

/-- `‖w⁽ʲ⁾‖_{ρ,IR} ≤ √(shapeRhoSq j)` (the shape norms `A, W₁, B, W₃, D₄`). -/
theorem wl2_rho_IR_le (S : Shrinker) {D : SlowData} {B : Finset ℝ} {w : ℝ → ℝ} (hw : EIReg D B w)
    (hσ0 : -2.25 ≤ S.sigmaTip) (hσ1 : S.sigmaTip ≤ -2.249) {j : ℕ} (hj : j ≤ 4) :
    wl2 rho xIR0 xIR1 (iteratedDeriv j w) ≤ √(shapeRhoSq S w j) :=
  Real.sqrt_le_sqrt (rho_IR_le_shape S hw hσ0 hσ1 hj)

theorem t4_level0 : T4_level0_statement := by
  intro S D B C hWn hT hA hσ0 hσ1 α w P hw hP hB
  have hab : xIR0 ≤ xIR1 := hIRle
  have sAB : Icc xIR0 xIR1 ⊆ O61 := Icc_sub_O61 (by norm_num [xIR0]) (by norm_num [xIR1])
  have hxx : ∀ x ∈ Icc xIR0 xIR1, x ∈ Icc xIR0 xOR1 := fun x hx => ⟨hx.1, hx.2.trans (by norm_num [xIR1, xOR1])⟩
  have hbox : ∀ x ∈ Icc xIR0 xIR1, BoxIR α (w x) (deriv w x) :=
    fun x hx => ⟨hB.Ba, (hB.Bb x hx).1, (hB.Bb x hx).2⟩
  have hQ : ∀ x ∈ Icc xIR0 xIR1, Qc (S.k x) (u0j D α x 0 + w x) (u0j D α x 1 + deriv w x) ≠ 0 :=
    fun x hx => Qc_ne_of_atKU (hT.IR_kU x hx α (w x) (deriv w x) (hbox x hx)) hA.2.1
  -- `|c| ≤ c^{IR}`, `|c′| ≤ c_a^{IR} + c_b^{IR} S_{2r}`
  have hc : ∀ x ∈ Icc xIR0 xIR1, |cAt S D α w x| ≤ C.IR_c := by
    intro x hx
    have h := hT.IR_c x hx α (w x) (deriv w x) (hbox x hx)
    simp only [atB, cC, u0d_eq_u0j] at h
    rw [K6.cAt_eq]; exact h
  have hc' : ∀ x ∈ Icc xIR0 xIR1, |deriv (cAt S D α w) x| ≤ C.IR_c_a + C.IR_c_b * P.S2r := by
    intro x hx
    rw [(hasDerivAt_cAt hw (sAB hx) (hQ x hx)).deriv]
    have h2 := hT.IR_c_a x hx α (w x) (deriv w x) (hbox x hx)
    have h3 := hT.IR_c_b x hx α (w x) (deriv w x) (hbox x hx)
    simp only [atBa, atBb, u0d_eq_u0j] at h2 h3
    rw [dtot_cC (hQ x hx)] at h2
    rw [dU1_cC (hQ x hx)] at h3
    refine (abs_add_le _ _).trans (add_le_add h2 ?_)
    rw [abs_mul]
    exact mul_le_mul h3 (hP.S2r x hx) (abs_nonneg _) ((abs_nonneg _).trans h3)
  -- nonnegativity of the constants
  have hx0 : xIR0 ∈ Icc xIR0 xIR1 := ⟨le_rfl, hab⟩
  have c0 : 0 ≤ C.IR_c := (abs_nonneg _).trans (hc _ hx0)
  set Cp := C.IR_c_a + C.IR_c_b * P.S2r with hCp
  have cp0 : 0 ≤ Cp := (abs_nonneg _).trans (hc' _ hx0)
  have sq0 : 0 ≤ sqWR xIR0 := Real.sqrt_nonneg _
  have k41 : 0 ≤ C.k4_1 := le_trans (by positivity) (hWn.k4_1 _ hx0)
  have k42 : 0 ≤ C.k4_2 := le_trans (by positivity) (hWn.k4_2 _ hx0)
  have k43 : 0 ≤ C.k4_3 := le_trans (by positivity) (hWn.k4_3 _ hx0)
  have k44 : 0 ≤ C.k4_4 := le_trans (by positivity) (hWn.k4_4 _ hx0)
  have k31 : 0 ≤ C.k3_1 := le_trans (by positivity) (hWn.k3_1 _ hx0)
  have k32 : 0 ≤ C.k3_2 := le_trans (by positivity) (hWn.k3_2 _ hx0)
  have k33 : 0 ≤ C.k3_3 := le_trans (by positivity) (hWn.k3_3 _ hx0)
  -- the majorant
  set G : ℝ → ℝ := fun x => C.IR_c * C.k4_1 * |gj w 3 x| + C.IR_c * C.k4_2 * |gj w 2 x|
    + C.IR_c * C.k4_3 * |gj w 1 x| + C.IR_c * C.k4_4 * |gj w 0 x| + Cp * C.k3_1 * |gj w 2 x|
    + Cp * C.k3_2 * |gj w 1 x| + Cp * C.k3_3 * |gj w 0 x| with hG
  have cg : ∀ j ≤ 3, ContinuousOn (gj w j) (Icc xIR0 xIR1) := fun j hj =>
    (continuousOn_wj hw (j := j + 1) (by omega)).mono sAB
  have cG : ContinuousOn G (Icc xIR0 xIR1) := by
    have := cg 0 (by norm_num); have := cg 1 (by norm_num); have := cg 2 (by norm_num)
    have := cg 3 (by norm_num)
    simp only [hG]; fun_prop
  have hpt : ∀ x ∈ Icc xIR0 xIR1,
      √(wW x) * |-(cAt S D α w x * K4 w x) - deriv (cAt S D α w) x * K3 w x| ≤ √(rho x) * G x := by
    intro x hx
    set s := sqWR x
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have hK4 : s * |K4 w x| ≤ C.k4_1 * |gj w 3 x| + C.k4_2 * |gj w 2 x| + C.k4_3 * |gj w 1 x|
        + C.k4_4 * |gj w 0 x| := by
      have t1 := hWn.k4_1 x hx; have t2 := hWn.k4_2 x hx; have t3 := hWn.k4_3 x hx; have t4 := hWn.k4_4 x hx
      unfold K4
      calc s * |4 * zj 1 x * gj w 3 x + 6 * zj 2 x * gj w 2 x + 4 * zj 3 x * gj w 1 x + zj 4 x * gj w 0 x|
          ≤ s * (|4 * zj 1 x * gj w 3 x| + |6 * zj 2 x * gj w 2 x| + |4 * zj 3 x * gj w 1 x|
              + |zj 4 x * gj w 0 x|) := mul_le_mul_of_nonneg_left (abs_add4 _ _ _ _) hs
        _ = (4 * |zj 1 x| * s) * |gj w 3 x| + (6 * |zj 2 x| * s) * |gj w 2 x|
              + (4 * |zj 3 x| * s) * |gj w 1 x| + (1 * |zj 4 x| * s) * |gj w 0 x| := by
            simp only [abs_mul]; norm_num; ring
        _ ≤ _ := by
            gcongr
    have hK3 : s * |K3 w x| ≤ C.k3_1 * |gj w 2 x| + C.k3_2 * |gj w 1 x| + C.k3_3 * |gj w 0 x| := by
      have t1 := hWn.k3_1 x hx; have t2 := hWn.k3_2 x hx; have t3 := hWn.k3_3 x hx
      unfold K3
      calc s * |3 * zj 1 x * gj w 2 x + 3 * zj 2 x * gj w 1 x + zj 3 x * gj w 0 x|
          ≤ s * (|3 * zj 1 x * gj w 2 x| + |3 * zj 2 x * gj w 1 x| + |zj 3 x * gj w 0 x|) :=
            mul_le_mul_of_nonneg_left (abs_add3 _ _ _) hs
        _ = (3 * |zj 1 x| * s) * |gj w 2 x| + (3 * |zj 2 x| * s) * |gj w 1 x|
              + (1 * |zj 3 x| * s) * |gj w 0 x| := by
            simp only [abs_mul]; norm_num; ring
        _ ≤ _ := by
            gcongr
    have hcx := hc x hx
    have hcx' := hc' x hx
    have hF : s * |-(cAt S D α w x * K4 w x) - deriv (cAt S D α w) x * K3 w x|
        ≤ C.IR_c * (s * |K4 w x|) + Cp * (s * |K3 w x|) := by
      have e : -(cAt S D α w x * K4 w x) - deriv (cAt S D α w) x * K3 w x
          = -(cAt S D α w x * K4 w x + deriv (cAt S D α w) x * K3 w x) := by ring
      rw [e, abs_neg]
      calc s * |cAt S D α w x * K4 w x + deriv (cAt S D α w) x * K3 w x|
          ≤ s * (|cAt S D α w x| * |K4 w x| + |deriv (cAt S D α w) x| * |K3 w x|) := by
            rw [← abs_mul, ← abs_mul]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hs
        _ = |cAt S D α w x| * (s * |K4 w x|) + |deriv (cAt S D α w) x| * (s * |K3 w x|) := by ring
        _ ≤ C.IR_c * (s * |K4 w x|) + Cp * (s * |K3 w x|) := by
            gcongr
    have hR : C.IR_c * (s * |K4 w x|) + Cp * (s * |K3 w x|) ≤ G x := by
      have a1 := mul_le_mul_of_nonneg_left hK4 c0
      have a2 := mul_le_mul_of_nonneg_left hK3 cp0
      simp only [hG]; nlinarith [a1, a2]
    rw [sqrt_wW_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hF.trans hR) (Real.sqrt_nonneg _)
  have h1 := pair_le_mixed hab continuous_wW.continuousOn (fun x _ => (wW_pos x).le)
    continuous_rhoL0.continuousOn (fun x _ => (rho_pos x).le) ((continuousOn_v hw).mono sAB) cG hpt
  -- the norms
  have hv : wl2 wW xIR0 xIR1 (vOf w) ≤ (normsOf S w).V0 := by
    rw [V0_eq]; exact wl2_zone_le le_rfl hab (by norm_num [xIR1, xOR1]) (continuousOn_v hw)
  have r0 : ∀ x ∈ Icc xIR0 xIR1, 0 ≤ rho x := fun x _ => (rho_pos x).le
  have hGn : wl2 rho xIR0 xIR1 G ≤ C.IR_c * C.k4_1 * (normsOf S w).D4 + C.IR_c * C.k4_2 * (normsOf S w).W3
      + C.IR_c * C.k4_3 * (normsOf S w).B + C.IR_c * C.k4_4 * (normsOf S w).W1
      + Cp * C.k3_1 * (normsOf S w).W3 + Cp * C.k3_2 * (normsOf S w).B + Cp * C.k3_3 * (normsOf S w).W1 := by
    set cs : Fin 7 → ℝ := ![C.IR_c * C.k4_1, C.IR_c * C.k4_2, C.IR_c * C.k4_3, C.IR_c * C.k4_4, Cp * C.k3_1,
      Cp * C.k3_2, Cp * C.k3_3]
    set fs : Fin 7 → ℝ → ℝ := ![gj w 3, gj w 2, gj w 1, gj w 0, gj w 2, gj w 1, gj w 0]
    have eG : G = fun x => ∑ i, cs i * |fs i x| := by
      funext x; simp [hG, cs, fs, Fin.sum_univ_succ]; ring
    have hcs : ∀ i ∈ Finset.univ, 0 ≤ cs i := by
      intro i _; fin_cases i <;> simp [cs] <;> positivity
    have hfs : ∀ i ∈ Finset.univ, ContinuousOn (fs i) (Icc xIR0 xIR1) := by
      intro i _; fin_cases i <;> simp [fs] <;> exact cg _ (by norm_num)
    have hm := wl2_sum_le Finset.univ hab r0 continuous_rhoL0.continuousOn cs fs hcs hfs
    rw [eG]
    refine hm.trans ?_
    have n1 := wl2_rho_IR_le S hw hσ0 hσ1 (j := 1) (by norm_num)
    have n2 := wl2_rho_IR_le S hw hσ0 hσ1 (j := 2) (by norm_num)
    have n3 := wl2_rho_IR_le S hw hσ0 hσ1 (j := 3) (by norm_num)
    have n4 := wl2_rho_IR_le S hw hσ0 hσ1 (j := 4) (by norm_num)
    have m1 : wl2 rho xIR0 xIR1 (gj w 0) ≤ √(shapeRhoSq S w 1) := n1
    have m2 : wl2 rho xIR0 xIR1 (gj w 1) ≤ √(shapeRhoSq S w 2) := n2
    have m3 : wl2 rho xIR0 xIR1 (gj w 2) ≤ √(shapeRhoSq S w 3) := n3
    have m4 : wl2 rho xIR0 xIR1 (gj w 3) ≤ √(shapeRhoSq S w 4) := n4
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cs, fs, Matrix.cons_val_zero, Matrix.cons_val_succ,
      add_zero]
    simp only [normsOf]
    have e1 := mul_le_mul_of_nonneg_left m4 (mul_nonneg c0 k41)
    have e2 := mul_le_mul_of_nonneg_left m3 (mul_nonneg c0 k42)
    have e3 := mul_le_mul_of_nonneg_left m2 (mul_nonneg c0 k43)
    have e4 := mul_le_mul_of_nonneg_left m1 (mul_nonneg c0 k44)
    have e5 := mul_le_mul_of_nonneg_left m3 (mul_nonneg cp0 k31)
    have e6 := mul_le_mul_of_nonneg_left m2 (mul_nonneg cp0 k32)
    have e7 := mul_le_mul_of_nonneg_left m1 (mul_nonneg cp0 k33)
    linarith
  have hV0 : 0 ≤ (normsOf S w).V0 := Real.sqrt_nonneg _
  calc ∫ x in xIR0..xIR1, wW x * vOf w x * (-(cAt S D α w x * K4 w x) - deriv (cAt S D α w) x * K3 w x)
      ≤ wl2 wW xIR0 xIR1 (vOf w) * wl2 rho xIR0 xIR1 G := h1
    _ ≤ (normsOf S w).V0 * (C.IR_c * C.k4_1 * (normsOf S w).D4 + C.IR_c * C.k4_2 * (normsOf S w).W3
      + C.IR_c * C.k4_3 * (normsOf S w).B + C.IR_c * C.k4_4 * (normsOf S w).W1
      + Cp * C.k3_1 * (normsOf S w).W3 + Cp * C.k3_2 * (normsOf S w).B + Cp * C.k3_3 * (normsOf S w).W1) :=
        mul_le_mul hv hGn (wl2_nonneg _ _ _ _) hV0
    _ = (normsOf S w).V0 * RQ C (normsOf S w) P := by unfold RQ; rw [hCp]; ring

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.EI.t4_level0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t4_level0

end CWFlow.Hairclip.EI
