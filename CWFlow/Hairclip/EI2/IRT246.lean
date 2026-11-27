import CWFlow.Hairclip.EI2.HairT138

/-!
# WP-21c: `T₂`, `T₄` on IR and `T₆` on `[10.25, 57]` at level 2

`ei:130` (ii), `ei:132` (iv), `ei:135` (vii), level 2; `rhs_iv.py:182` ("4.2"), `:184` ("4.4"), `:187` ("4.7"):

* `T₂` on IR: `⟨D₂v, −[L₁,ζ]g⟩_{W,IR} ≤ (c₃D₄ + c₂W₃ + c₁B + c₀W₁)𝒟_V`, `c_j = sup_IR |coef_j|(W/ρ)^{1/2}` (the fields
  `CF0..CF3` of `NumEIW`, `coef_j = commCoef j`; `[L₁,ζ]g = −Σⱼ coef_j g^{(j)}`, `g^{(j)} = w^{(j+1)}` on IR);
* `T₄` on IR: `⟨D₂v, −cK₄ − c′K₃⟩_{W,IR} ≤ R_Q𝒟_V` with the majorant of `EI.t4_level0` (copied; level 0 pairs it with
  `v`, here with `D₂v`);
* `T₆`: `⟨D₂v, ζc₀′w⟩_{W,[10.25,57]} ≤ C_{0W}𝒟_V` with the norm bound of `EI.t6_level0` (copied).

The OR parts are in `K₂^OR`.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EI2

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.Toolkit
  CWFlow.Hairclip.EI NumK6

/-! ### `T₂` on IR -/

theorem commG_eq (S : Shrinker) (w : ℝ → ℝ) (x : ℝ) :
    commG S w x = -(commCoef S 3 x * gj w 3 x + commCoef S 2 x * gj w 2 x + commCoef S 1 x * gj w 1 x
      + commCoef S 0 x * gj w 0 x) := by
  have e3 : commCoef S 3 x = 4 * zj 1 x := rfl
  have e2 : commCoef S 2 x = 6 * zj 2 x := rfl
  have e1 : commCoef S 1 x = 4 * zj 3 x + 2 * S.k x ^ 2 * zj 1 x := rfl
  have e0 : commCoef S 0 x = zj 4 x + S.k x ^ 2 * zj 2 x + ccH S x * zj 1 x := rfl
  rw [e3, e2, e1, e0]; unfold commG commL1; ring

section
variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : EIC} {α : ℝ} {w : ℝ → ℝ} {P : EISup}

theorem t2L2_IR (hWn : NumEIW S C) (hA : EIArith C) (hσ0 : -2.25 ≤ S.sigmaTip) (hσ1 : S.sigmaTip ≤ -2.249)
    (hw : EIReg D B w) :
    ∫ x in xIR0..xIR1, wW x * D2v w x * (-commG S w x)
      ≤ DV C (normsOf S w) * (C.CF0 * (normsOf S w).D4 + C.CF1 * (normsOf S w).W3 + C.CF2 * (normsOf S w).B
          + C.CF3 * (normsOf S w).W1) := by
  have hab : xIR0 ≤ xIR1 := hIRle
  have sAB : Icc xIR0 xIR1 ⊆ O61 := Icc_sub_O61 (by norm_num [xIR0]) (by norm_num [xIR1])
  have hx0 : xIR0 ∈ Icc xIR0 xIR1 := ⟨le_rfl, hab⟩
  have f0 : 0 ≤ C.CF0 := le_trans (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (hWn.CF0 _ hx0)
  have f1 : 0 ≤ C.CF1 := le_trans (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (hWn.CF1 _ hx0)
  have f2 : 0 ≤ C.CF2 := le_trans (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (hWn.CF2 _ hx0)
  have f3 : 0 ≤ C.CF3 := le_trans (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (hWn.CF3 _ hx0)
  set G : ℝ → ℝ := fun x => C.CF0 * |gj w 3 x| + C.CF1 * |gj w 2 x| + C.CF2 * |gj w 1 x| + C.CF3 * |gj w 0 x|
    with hG
  have cg : ∀ j ≤ 3, ContinuousOn (gj w j) (Icc xIR0 xIR1) := fun j hj =>
    (continuousOn_wj hw (j := j + 1) (by omega)).mono sAB
  have cG : ContinuousOn G (Icc xIR0 xIR1) := by
    have := cg 0 (by norm_num); have := cg 1 (by norm_num); have := cg 2 (by norm_num)
    have := cg 3 (by norm_num)
    simp only [hG]; fun_prop
  have hpt : ∀ x ∈ Icc xIR0 xIR1, √(wW x) * |-commG S w x| ≤ √(rho x) * G x := by
    intro x hx
    set s := sqWR x
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have t0 := hWn.CF0 x hx; have t1 := hWn.CF1 x hx; have t2 := hWn.CF2 x hx; have t3 := hWn.CF3 x hx
    have key : s * |-commG S w x| ≤ G x := by
      rw [abs_neg, commG_eq, abs_neg]
      calc s * |commCoef S 3 x * gj w 3 x + commCoef S 2 x * gj w 2 x + commCoef S 1 x * gj w 1 x
            + commCoef S 0 x * gj w 0 x|
          ≤ s * (|commCoef S 3 x * gj w 3 x| + |commCoef S 2 x * gj w 2 x| + |commCoef S 1 x * gj w 1 x|
            + |commCoef S 0 x * gj w 0 x|) := mul_le_mul_of_nonneg_left (abs_add4 _ _ _ _) hs
        _ = (|commCoef S 3 x| * s) * |gj w 3 x| + (|commCoef S 2 x| * s) * |gj w 2 x|
              + (|commCoef S 1 x| * s) * |gj w 1 x| + (|commCoef S 0 x| * s) * |gj w 0 x| := by
            simp only [abs_mul]; ring
        _ ≤ G x := by simp only [hG]; gcongr
    rw [sqrt_wW_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left key (Real.sqrt_nonneg _)
  have h1 := pairD2_rho hWn hA hw le_rfl hab (by norm_num [xIR1, xOR1]) cG hpt
  have r0 : ∀ x ∈ Icc xIR0 xIR1, 0 ≤ rho x := fun x _ => (rho_pos x).le
  have hGn : wl2 rho xIR0 xIR1 G ≤ C.CF0 * (normsOf S w).D4 + C.CF1 * (normsOf S w).W3 + C.CF2 * (normsOf S w).B
      + C.CF3 * (normsOf S w).W1 := by
    set cs : Fin 4 → ℝ := ![C.CF0, C.CF1, C.CF2, C.CF3]
    set fs : Fin 4 → ℝ → ℝ := ![gj w 3, gj w 2, gj w 1, gj w 0]
    have eG : G = fun x => ∑ i, cs i * |fs i x| := by
      funext x; simp [hG, cs, fs, Fin.sum_univ_succ]; ring
    have hcs : ∀ i ∈ Finset.univ, 0 ≤ cs i := by
      intro i _; fin_cases i <;> simp [cs] <;> assumption
    have hfs : ∀ i ∈ Finset.univ, ContinuousOn (fs i) (Icc xIR0 xIR1) := by
      intro i _; fin_cases i <;> simp [fs] <;> exact cg _ (by norm_num)
    have hm := wl2_sum_le Finset.univ hab r0 continuous_rhoL0.continuousOn cs fs hcs hfs
    rw [eG]
    refine hm.trans ?_
    have m1 : wl2 rho xIR0 xIR1 (gj w 0) ≤ √(shapeRhoSq S w 1) := wl2_rho_IR_le S hw hσ0 hσ1 (j := 1) (by norm_num)
    have m2 : wl2 rho xIR0 xIR1 (gj w 1) ≤ √(shapeRhoSq S w 2) := wl2_rho_IR_le S hw hσ0 hσ1 (j := 2) (by norm_num)
    have m3 : wl2 rho xIR0 xIR1 (gj w 2) ≤ √(shapeRhoSq S w 3) := wl2_rho_IR_le S hw hσ0 hσ1 (j := 3) (by norm_num)
    have m4 : wl2 rho xIR0 xIR1 (gj w 3) ≤ √(shapeRhoSq S w 4) := wl2_rho_IR_le S hw hσ0 hσ1 (j := 4) (by norm_num)
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cs, fs, Matrix.cons_val_zero, Matrix.cons_val_succ,
      add_zero]
    simp only [normsOf]
    have e1 := mul_le_mul_of_nonneg_left m4 f0
    have e2 := mul_le_mul_of_nonneg_left m3 f1
    have e3 := mul_le_mul_of_nonneg_left m2 f2
    have e4 := mul_le_mul_of_nonneg_left m1 f3
    linarith
  have hDV : 0 ≤ DV C (normsOf S w) := (wl2_nonneg _ _ _ _).trans (wl2_D2v_le hWn hA hw)
  exact h1.trans (mul_le_mul_of_nonneg_left hGn hDV)

/-! ### `T₄` on IR -/

theorem t4L2_IR (hWn : NumEIW S C) (hT : NumEIT S D B C) (hA : EIArith C) (hσ0 : -2.25 ≤ S.sigmaTip)
    (hσ1 : S.sigmaTip ≤ -2.249) (hw : EIReg D B w) (hP : SupHyp w P) (hB : EIBox S α w) :
    ∫ x in xIR0..xIR1, wW x * D2v w x * (-(cAt S D α w x * K4 w x) - deriv (cAt S D α w) x * K3 w x)
      ≤ DV C (normsOf S w) * RQ C (normsOf S w) P := by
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
  have h1 := pairD2_rho hWn hA hw le_rfl hab (by norm_num [xIR1, xOR1]) cG hpt
  -- the norms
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
  have hDV : 0 ≤ DV C (normsOf S w) := (wl2_nonneg _ _ _ _).trans (wl2_D2v_le hWn hA hw)
  calc ∫ x in xIR0..xIR1, wW x * D2v w x * (-(cAt S D α w x * K4 w x) - deriv (cAt S D α w) x * K3 w x)
      ≤ DV C (normsOf S w) * wl2 rho xIR0 xIR1 G := h1
    _ ≤ DV C (normsOf S w) * (C.IR_c * C.k4_1 * (normsOf S w).D4 + C.IR_c * C.k4_2 * (normsOf S w).W3
      + C.IR_c * C.k4_3 * (normsOf S w).B + C.IR_c * C.k4_4 * (normsOf S w).W1
      + Cp * C.k3_1 * (normsOf S w).W3 + Cp * C.k3_2 * (normsOf S w).B + Cp * C.k3_3 * (normsOf S w).W1) :=
        mul_le_mul_of_nonneg_left hGn hDV
    _ = DV C (normsOf S w) * RQ C (normsOf S w) P := by unfold RQ; rw [hCp]; ring

/-! ### `T₆` on `[10.25, 57]` -/

theorem t6L2 (hWn : NumEIW S C) (hT : NumEIT S D B C) (hA : EIArith C) (hσ0 : -2.25 ≤ S.sigmaTip)
    (hσ1 : S.sigmaTip ≤ -2.249) (hw : EIReg D B w) (hP : SupHyp w P) (hB : EIBox S α w) :
    ∫ x in xIR0..xOR0, wW x * D2v w x * (zeta x * c0x' S x * w x) ≤ DV C (normsOf S w) * C0W C (normsOf S w) P := by
  set a : ℝ := xIR0
  set b : ℝ := 34.25
  set c : ℝ := xOR0
  have hab : a ≤ b := by norm_num [a, b, xIR0]
  have hbc : b ≤ c := by norm_num [b, c, xOR0]
  have hac : a ≤ c := hab.trans hbc
  have hcO : c ≤ xOR1 := by norm_num [c, xOR0, xOR1]
  have sAC : Icc a c ⊆ O61 := Icc_sub_O61 (by norm_num [a, xIR0]) (by norm_num [c, xOR0])
  have W0 : ∀ x ∈ Icc a c, 0 ≤ wW x := fun x _ => (wW_pos x).le
  have cW := continuous_wW.continuousOn (s := Icc a c)
  set F : ℝ → ℝ := fun x => zeta x * c0x' S x * w x with hF
  set Z : ℝ → ℝ := fun x => zeta x * c0x' S x with hZ
  have cz : Continuous zeta := by rw [← zj_zero]; exact continuous_zj (by norm_num)
  have cZ : Continuous Z := cz.mul (continuous_c0x' S)
  have cF : ContinuousOn F (Icc a c) := cZ.continuousOn.mul ((continuousOn_w hw).mono sAC)
  have cv : ContinuousOn (vOf w) (Icc a c) := (continuousOn_v hw).mono sAC
  -- the two zone norms of `F`
  have hS0 : 0 ≤ P.Sall34 := (abs_nonneg _).trans (hP.Sall34 0 ⟨le_rfl, by norm_num⟩)
  have cFab : ContinuousOn F (Icc a b) := cF.mono (Icc_subset_Icc le_rfl hbc)
  have cFbc : ContinuousOn F (Icc b c) := cF.mono (Icc_subset_Icc hab le_rfl)
  have x1le : wl2 wW a b F ≤ P.Sall34 * wl2 wW a b Z := by
    refine wl2_le_mul_of_abs_le hab (fun x _ => (wW_pos x).le) hS0 (fun x hx => ?_)
      (ii_W_sq_of_continuousOn hab continuous_wW.continuousOn cFab)
      (ii_W_sq_of_continuousOn hab continuous_wW.continuousOn cZ.continuousOn)
    have hw0 := hP.Sall34 x ⟨by have := hx.1; norm_num [a, xIR0] at this ⊢; linarith, hx.2⟩
    simp only [hF, hZ]
    rw [abs_mul (zeta x * c0x' S x), mul_comm P.Sall34]
    exact mul_le_mul_of_nonneg_left hw0 (abs_nonneg _)
  -- Hardy on `[b, c]`
  have sBC : Icc b c ⊆ Icc xIR1 xOR0 := Icc_subset_Icc (by norm_num [b, xIR1]) le_rfl
  have hC0Hb := hT.C0Hb
  set X : ℝ := ∫ x in (34.25 : ℝ)..xOR0, wW x * c0x' S x ^ 2 * (PhiH x - PhiH 34.25)
  have hX0 : 0 ≤ X := by
    refine intervalIntegral.integral_nonneg hbc fun x hx => ?_
    have := hardyPhi_nonneg hx.1 fun t _ => wW_pos t
    rw [hardyPhi_eq_PhiH] at this
    exact mul_nonneg (mul_nonneg (wW_pos x).le (sq_nonneg _)) this
  have hH0 : 0 ≤ C.C0Hb := (Real.sqrt_nonneg _).trans hC0Hb
  have hXle : X ≤ C.C0Hb ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg X) hC0Hb 2
    rwa [Real.sq_sqrt hX0] at this
  have x2le : wl2 wW b c F ≤ wl2 wW b c Z * |w b| + C.C0Hb * wl2 wW b c (vOf w) := by
    refine wl2_le_hardy hbc (fun t _ => wW_pos t) continuous_wW.continuousOn ((continuousOn_w hw).mono
      (fun x hx => sAC ⟨hab.trans hx.1, hx.2⟩)) (cv.mono (Icc_subset_Icc hab le_rfl)) ?_
      (A := fun x => |c0x' S x|) (fun t _ => abs_nonneg _) ?_
      ((continuous_wW.mul ((continuous_c0x' S).abs.pow 2)).intervalIntegrable _ _)
      (ii_W_sq_of_continuousOn hbc continuous_wW.continuousOn cFbc) (wl2_nonneg _ _ _ _) hH0 ?_ ?_
    · intro t ht
      have htZ : t ∈ Icc xIR1 xOR0 := sBC (Ioo_subset_Icc_self ht)
      rw [(v_Z1 hw htZ).1]
      exact hasDerivAt_w hw (sAC ⟨hab.trans (Ioo_subset_Icc_self ht).1, (Ioo_subset_Icc_self ht).2⟩)
    · intro t ht
      simp only [hF, zeta_Z1' (sBC ht), one_mul, abs_mul, le_refl]
    · rw [wl2_sq hbc (fun x _ => (wW_pos x).le)]
      refine le_of_eq (integral_congr fun t ht => ?_)
      rw [uIcc_of_le hbc] at ht
      simp only [hZ, zeta_Z1' (sBC ht), one_mul, sq_abs]
    · refine le_trans (le_of_eq (integral_congr fun t ht => ?_)) hXle
      rw [sq_abs, hardyPhi_eq_PhiH]
  have hwb : |w b| ≤ P.Sall34 := hP.Sall34 b ⟨by norm_num [b], le_rfl⟩
  have hvbc : wl2 wW b c (vOf w) ≤ (normsOf S w).V0 := by
    rw [V0_eq]; exact wl2_zone_le (by norm_num [b, xIR0]) hbc hcO (continuousOn_v hw)
  have x2le' : wl2 wW b c F ≤ P.Sall34 * wl2 wW b c Z + C.C0Hb * (normsOf S w).V0 := by
    have := mul_le_mul_of_nonneg_left hwb (wl2_nonneg wW b c Z)
    have := mul_le_mul_of_nonneg_left hvbc hH0
    linarith
  -- combine
  have hV0 : 0 ≤ (normsOf S w).V0 := Real.sqrt_nonneg _
  have iFac := ii_W_sq_of_continuousOn hac continuous_wW.continuousOn cF
  have iZac := ii_W_sq_of_continuousOn hac continuous_wW.continuousOn cZ.continuousOn
  have hsF := wl2_sq_add_adjacent hab hbc W0 iFac
  have hsZ := wl2_sq_add_adjacent hab hbc W0 iZac
  have hZle : wl2 wW a c Z ≤ C.C0P := by
    refine le_trans ?_ hT.C0P
    exact wl2_mono_interval le_rfl hac hcO wW_nonneg'
      (ii_W_sq_of_continuousOn (hIRle.trans (hZ1le.trans hORle)) continuous_wW.continuousOn cZ.continuousOn)
  have hFac : wl2 wW a c F ≤ P.Sall34 * C.C0P + C.C0Hb * (normsOf S w).V0 := by
    have e : wl2 wW a c F = √(wl2 wW a b F ^ 2 + wl2 wW b c F ^ 2) := by
      rw [← hsF, Real.sqrt_sq (wl2_nonneg _ _ _ _)]
    have eZ : wl2 wW a c Z = √(wl2 wW a b Z ^ 2 + wl2 wW b c Z ^ 2) := by
      rw [← hsZ, Real.sqrt_sq (wl2_nonneg _ _ _ _)]
    rw [e]
    refine (sqrt_two_le (wl2_nonneg _ _ _ _) (wl2_nonneg _ _ _ _) hS0 (wl2_nonneg _ _ _ _)
      (wl2_nonneg _ _ _ _) (mul_nonneg hH0 hV0) x1le x2le').trans ?_
    rw [← eZ]
    have := mul_le_mul_of_nonneg_left hZle hS0
    linarith
  have hDV : 0 ≤ DV C (normsOf S w) := (wl2_nonneg _ _ _ _).trans (wl2_D2v_le hWn hA hw)
  have h1 := pairD2_W hWn hA hw le_rfl hac hcO (F := F) (G := fun x => |F x|)
    (ii_W_sq_of_continuousOn hac continuous_wW.continuousOn cF.abs) (fun x _ => le_refl _)
  rw [wl2_abs] at h1
  calc ∫ x in xIR0..xOR0, wW x * D2v w x * (zeta x * c0x' S x * w x)
        ≤ DV C (normsOf S w) * wl2 wW a c F := h1
    _ ≤ DV C (normsOf S w) * (P.Sall34 * C.C0P + C.C0Hb * (normsOf S w).V0) := mul_le_mul_of_nonneg_left hFac hDV
    _ = DV C (normsOf S w) * C0W C (normsOf S w) P := by unfold C0W; ring

end

/-- info: 'CWFlow.Hairclip.EI2.t2L2_IR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t2L2_IR
/-- info: 'CWFlow.Hairclip.EI2.t4L2_IR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t4L2_IR
/-- info: 'CWFlow.Hairclip.EI2.t6L2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t6L2

end CWFlow.Hairclip.EI2
