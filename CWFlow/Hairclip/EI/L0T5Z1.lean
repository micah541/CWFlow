import CWFlow.Hairclip.EI.L0T5IR

/-!
# WP-21a: `T₅` on `Z₁` at level 0 (`ei:133`, item (v))

`−∫_{Z₁}(Wζv)′N_low ≤ (V₁ + κ_{Z1}V₀)(d^F_{010}V₂ + d^F_{100}V₁ + A^F_1V₀ + d^F_{200}s_ZV₁ + d^F_{110}s_ZV₂
+ d^F_{300}s_Z²V₁ + h_{A0}s_{w16} + H_{A0}V₀)` (`rhs_iv.py:161–162`), `F(X) = max(X^{ZA}, X^{ZB})`.
Proof: on `Z₁ = [16.25, 57]`, `w′ = v`, `w″ = v′`, `w‴ = v″` (`v_Z1`); pointwise `|N_low| ≤ P + f|w|` with the far-box
tables (ZA on `[16.25, 34.25]`, ZB on `[34.25, 60]`; boxes (B-a), (B-c), (B-d)), `|w″| ≤ s_Z` (`s_{I2}` on
`[16.25, 34.25]`, `S^V_1/32` from (B-e) on `[34.25, 57]`, `y ≥ 32`), and `f` the certified per-box sup of `A₀`
(`hd_A0`); `pair_le_hardy`; Minkowski for `P`; the Hardy bound `‖fw‖_{W,Z₁} ≤ h_{A0}|w(16.25)| + H_{A0}‖w′‖_{W,Z₁}`
(`wl2_le_hardy`); the cutoff norm on `Z₁`.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EI

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS
  CWFlow.Hairclip.Toolkit

/-- A bound on `Z₁` from the ZA bound on `[16.25, 34.25]` and the ZB bound on `[34.25, 60]`. -/
theorem le_max_Z1 {x v A B : ℝ} (hx : x ∈ Icc xIR1 xOR0) (hA : x ∈ Icc xIR1 34.25 → v ≤ A)
    (hB : x ∈ Icc (34.25 : ℝ) xOR1 → v ≤ B) : v ≤ max A B := by
  by_cases h : x ≤ 34.25
  · exact (hA ⟨hx.1, h⟩).trans (le_max_left _ _)
  · exact (hB ⟨(not_le.1 h).le, hx.2.trans (by norm_num [xOR0, xOR1])⟩).trans (le_max_right _ _)

/-- `|w″| ≤ s_Z` on `Z₁`. -/
theorem abs_w2_le_sZ {C : EIC} {D : SlowData} {B : Finset ℝ} {w : ℝ → ℝ} {P : EISup} (hw : EIReg D B w)
    (hP : SupHyp w P) (hBe : BeBox C w) {x : ℝ} (hx : x ∈ Icc xIR1 xOR0) : |iteratedDeriv 2 w x| ≤ sZ C P := by
  unfold sZ
  by_cases h : x ≤ 34.25
  · refine le_max_of_le_left ?_
    rw [← (v_Z1 hw hx).2.1]
    exact hP.sI2r x ⟨hx.1, h⟩
  · refine le_max_of_le_right ?_
    have hx' : x ∈ Icc (34.25 : ℝ) xOR1 := ⟨(not_le.1 h).le, hx.2.trans (by norm_num [xOR0, xOR1])⟩
    have hy := (hBe x hx').2
    have y32 : (32 : ℝ) ≤ yOf x := by
      unfold yOf yShift; have := not_le.1 h; linarith
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < yOf x by linarith)] at hy
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [abs_nonneg (iteratedDeriv 2 w x)]

theorem t5Z1_level0 : T5Z1_level0_statement := by
  intro S D B C hWn hT hA hσ0 hσ1 α w P hw hP hB hBe
  have hab : xIR1 ≤ xOR0 := hZ1le
  have h1 : xIR0 ≤ xIR1 := hIRle
  have h3 : xOR0 ≤ xOR1 := hORle
  have sZO : Icc xIR1 xOR0 ⊆ O61 := Icc_sub_O61 (by norm_num [xIR1]) (by norm_num [xOR0])
  have sZF : ∀ x ∈ Icc xIR1 xOR0, x ∈ Icc xIR1 xOR1 := fun x hx => ⟨hx.1, hx.2.trans h3⟩
  obtain ⟨f, hf, ifW, -, hh, hH⟩ := hT.hd_A0
  have hK : max C.ZA_kU C.ZB_kU < 1 := max_lt hA.2.2.2.1 hA.2.2.2.2.1
  have hA00 : 0 ≤ C.hA0 := hA.2.2.2.2.2.1
  have hHA0 : 0 ≤ C.HA0 := hA.2.2.2.2.2.2.1
  -- nonnegativity of the table constants
  have xz : xIR1 ∈ Icc xIR1 (34.25 : ℝ) := ⟨le_rfl, by norm_num [xIR1]⟩
  have b00 : BoxF xIR1 α 0 0 := boxF_zero hB.Ba
  have nmax : ∀ {A B : ℝ}, 0 ≤ A → 0 ≤ max A B := fun h => le_max_of_le_left h
  have n010 := nmax (B := C.ZB_d010) ((abs_nonneg _).trans (hT.ZA_d010 _ xz α 0 0 b00))
  have n100 := nmax (B := C.ZB_d100) ((abs_nonneg _).trans (hT.ZA_d100 _ xz α 0 0 b00))
  have n200 := nmax (B := C.ZB_d200) ((abs_nonneg _).trans (hT.ZA_d200 _ xz α 0 0 b00))
  have n110 := nmax (B := C.ZB_d110) ((abs_nonneg _).trans (hT.ZA_d110 _ xz α 0 0 b00))
  have n300 := nmax (B := C.ZB_d300) ((abs_nonneg _).trans (hT.ZA_d300 _ xz α 0 0 b00))
  have nA1 := nmax (B := C.ZB_A1) ((abs_nonneg _).trans (hT.ZA_A1 _ xz α 0 0 b00))
  have nS : 0 ≤ sZ C P := le_max_of_le_left ((abs_nonneg _).trans (hP.sI2r _ xz))
  have hf0 : ∀ x ∈ Icc xIR1 xOR0, 0 ≤ f x := fun x hx =>
    (abs_nonneg _).trans (hf x hx α 0 0 (boxF_zero hB.Ba))
  -- the pointwise bound `|N_low| ≤ P + f|w|` on `Z₁`
  set Pz : ℝ → ℝ := fun x => max C.ZA_d010 C.ZB_d010 * |iteratedDeriv 2 (vOf w) x|
    + max C.ZA_d100 C.ZB_d100 * |deriv (vOf w) x| + max C.ZA_d200 C.ZB_d200 * sZ C P * |deriv (vOf w) x|
    + max C.ZA_d110 C.ZB_d110 * sZ C P * |iteratedDeriv 2 (vOf w) x|
    + max C.ZA_d300 C.ZB_d300 * sZ C P ^ 2 * |deriv (vOf w) x| + max C.ZA_A1 C.ZB_A1 * |vOf w x| with hPz
  have hN : ∀ x ∈ Icc xIR1 xOR0, |NlowAt S D α w x| ≤ Pz x + f x * |w x| := by
    intro x hx
    have hxF := sZF x hx
    have hb := boxF_of_EIBox hB hxF le_rfl le_rfl
    have hN0 := abs_NlowAt_le (Box := BoxF x α) hb (fun t ht => boxF_of_EIBox hB hxF ht le_rfl)
      (fun t ht => boxF_of_EIBox hB hxF (by rw [abs_zero]; exact abs_nonneg _) ht)
      (fun ω0 ω1 h => le_max_Z1 hx (fun hx' => hT.ZA_d010 x hx' α ω0 ω1 h) (fun hx' => hT.ZB_d010 x hx' α ω0 ω1 h))
      (fun ω0 ω1 h => le_max_Z1 hx (fun hx' => hT.ZA_d100 x hx' α ω0 ω1 h) (fun hx' => hT.ZB_d100 x hx' α ω0 ω1 h))
      (fun ω0 ω1 h => le_max_Z1 hx (fun hx' => hT.ZA_d200 x hx' α ω0 ω1 h) (fun hx' => hT.ZB_d200 x hx' α ω0 ω1 h))
      (fun ω0 ω1 h => le_max_Z1 hx (fun hx' => hT.ZA_d110 x hx' α ω0 ω1 h) (fun hx' => hT.ZB_d110 x hx' α ω0 ω1 h))
      (fun ω0 ω1 h => le_max_Z1 hx (fun hx' => hT.ZA_d300 x hx' α ω0 ω1 h) (fun hx' => hT.ZB_d300 x hx' α ω0 ω1 h))
      (fun ω0 ω1 h => hf x hx α ω0 ω1 h)
      (fun ω0 ω1 h => le_max_Z1 hx (fun hx' => hT.ZA_A1 x hx' α ω0 ω1 h) (fun hx' => hT.ZB_A1 x hx' α ω0 ω1 h))
      (fun ω0 ω1 h => le_max_Z1 hx (fun hx' => hT.ZA_kU x hx' α ω0 ω1 h) (fun hx' => hT.ZB_kU x hx' α ω0 ω1 h))
      hK (abs_w2_le_sZ hw hP hBe hx)
    obtain ⟨e0, e1, e2⟩ := v_Z1 hw hx
    simp only [hPz]
    rw [e0, e1, e2]
    linarith
  -- continuity
  have cv := (continuousOn_v hw).mono sZO
  have cv1 := (continuousOn_v1 hw).mono sZO
  have cv2 := (continuousOn_v2 hw).mono sZO
  have cw := (continuousOn_w hw).mono sZO
  have cw1 := (continuousOn_w1 hw).mono sZO
  have cP : ContinuousOn Pz (Icc xIR1 xOR0) := by simp only [hPz]; fun_prop
  have ch : ContinuousOn (fun x => -cutoffDer dpsi zeta (zj 1) (vOf w) (vd1 w) x) (Icc xIR1 xOR0) :=
    ((continuousOn_cutoffDer hw).mono sZO).neg
  have hpair : (∫ x in xIR1..xOR0, wW x * (-cutoffDer dpsi zeta (zj 1) (vOf w) (vd1 w) x) * NlowAt S D α w x)
      ≤ wl2 wW xIR1 xOR0 (fun x => -cutoffDer dpsi zeta (zj 1) (vOf w) (vd1 w) x)
        * (wl2 wW xIR1 xOR0 Pz + wl2 wW xIR1 xOR0 (fun x => f x * w x)) :=
    pair_le_hardy hab continuous_wW.continuousOn (fun x _ => wW_pos x) ch cP cw hf0 ifW hN
  have e : -(∫ x in xIR1..xOR0, deriv (fun y => wW y * zeta y * vOf w y) x * NlowAt S D α w x)
      = ∫ x in xIR1..xOR0, wW x * (-cutoffDer dpsi zeta (zj 1) (vOf w) (vd1 w) x) * NlowAt S D α w x := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    simp only [deriv_Wzv hw (sZO hx)]; ring
  -- the cutoff norm on `Z₁`
  have hhn : wl2 wW xIR1 xOR0 (fun x => -cutoffDer dpsi zeta (zj 1) (vOf w) (vd1 w) x)
      ≤ (normsOf S w).V1 + C.KAP_Z1 * (normsOf S w).V0 := by
    rw [wl2_neg_fun]
    exact wl2_cutoffDer_zone_le S hw h1 hab h3 hWn.KAP_Z1
  -- the zone norms of `v, v′, v″`
  have m0 : wl2 wW xIR1 xOR0 (vOf w) ≤ (normsOf S w).V0 := by
    rw [V0_eq]; exact wl2_zone_le h1 hab h3 (continuousOn_v hw)
  have m1 : wl2 wW xIR1 xOR0 (deriv (vOf w)) ≤ (normsOf S w).V1 := by
    rw [V1_eq]; exact wl2_zone_le h1 hab h3 (continuousOn_v1 hw)
  have m2 : wl2 wW xIR1 xOR0 (iteratedDeriv 2 (vOf w)) ≤ (normsOf S w).V2 := by
    rw [V2_eq]; exact wl2_zone_le h1 hab h3 (continuousOn_v2 hw)
  -- Minkowski for `P`
  set Psum : ℝ := max C.ZA_d010 C.ZB_d010 * (normsOf S w).V2 + max C.ZA_d100 C.ZB_d100 * (normsOf S w).V1
    + max C.ZA_d200 C.ZB_d200 * sZ C P * (normsOf S w).V1 + max C.ZA_d110 C.ZB_d110 * sZ C P * (normsOf S w).V2
    + max C.ZA_d300 C.ZB_d300 * sZ C P ^ 2 * (normsOf S w).V1 + max C.ZA_A1 C.ZB_A1 * (normsOf S w).V0 with hPs
  have hPn : wl2 wW xIR1 xOR0 Pz ≤ Psum := by
    set cs : Fin 6 → ℝ := ![max C.ZA_d010 C.ZB_d010, max C.ZA_d100 C.ZB_d100, max C.ZA_d200 C.ZB_d200 * sZ C P,
      max C.ZA_d110 C.ZB_d110 * sZ C P, max C.ZA_d300 C.ZB_d300 * sZ C P ^ 2, max C.ZA_A1 C.ZB_A1]
    set fs : Fin 6 → ℝ → ℝ := ![iteratedDeriv 2 (vOf w), deriv (vOf w), deriv (vOf w), iteratedDeriv 2 (vOf w),
      deriv (vOf w), vOf w]
    have eP : Pz = fun x => ∑ i, cs i * |fs i x| := by
      funext x; simp [hPz, cs, fs, Fin.sum_univ_succ] <;> ring
    have hcs : ∀ i ∈ Finset.univ, 0 ≤ cs i := by
      intro i _
      fin_cases i
      exacts [n010, n100, mul_nonneg n200 nS, mul_nonneg n110 nS, mul_nonneg n300 (pow_nonneg nS 2), nA1]
    have hfs : ∀ i ∈ Finset.univ, ContinuousOn (fs i) (Icc xIR1 xOR0) := by
      intro i _; fin_cases i <;> simp [fs] <;> first | exact cv | exact cv1 | exact cv2
    have hm := wl2_sum_le Finset.univ hab (fun x _ => (wW_pos x).le) continuous_wW.continuousOn cs fs hcs hfs
    rw [eP]
    refine hm.trans ?_
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cs, fs, Matrix.cons_val_zero, Matrix.cons_val_succ,
      add_zero]
    have e1 := mul_le_mul_of_nonneg_left m2 n010
    have e2 := mul_le_mul_of_nonneg_left m1 n100
    have e3 := mul_le_mul_of_nonneg_left m1 (mul_nonneg n200 nS)
    have e4 := mul_le_mul_of_nonneg_left m2 (mul_nonneg n110 nS)
    have e5 := mul_le_mul_of_nonneg_left m1 (mul_nonneg n300 (pow_nonneg nS 2))
    have e6 := mul_le_mul_of_nonneg_left m0 nA1
    rw [hPs]
    linarith
  -- the Hardy part
  have hFn : wl2 wW xIR1 xOR0 (fun x => f x * w x) ≤ C.hA0 * P.sw16 + C.HA0 * (normsOf S w).V0 := by
    have eΦ : ∀ t, hardyPhi wW xIR1 t = PhiH t := fun t => by simp [hardyPhi, PhiH, one_div]
    have hHardy := wl2_le_hardy (W := wW) (w := w) (g := deriv w) (A := f) (F := fun x => f x * w x)
      hab (fun t _ => wW_pos t) continuous_wW.continuousOn cw cw1
      (fun t ht => hasDerivAt_w hw (sZO (Ioo_subset_Icc_self ht))) hf0
      (fun t ht => by show |f t * w t| ≤ f t * |w t|; rw [abs_mul, abs_of_nonneg (hf0 t ht)])
      ifW (by
        have := ifW.mul_continuousOn (g := fun t => w t ^ 2) (by rw [uIcc_of_le hab]; fun_prop)
        convert this using 1; funext t; ring)
      hA00 hHA0 hh (by simp only [eΦ]; exact hH)
    have hgv : wl2 wW xIR1 xOR0 (deriv w) = wl2 wW xIR1 xOR0 (vOf w) :=
      wl2_congr hab fun x hx => (v_Z1 hw hx).1.symm
    rw [hgv] at hHardy
    refine hHardy.trans (add_le_add (mul_le_mul_of_nonneg_left hP.sw16 hA00) (mul_le_mul_of_nonneg_left m0 hHA0))
  rw [e]
  calc (∫ x in xIR1..xOR0, wW x * (-cutoffDer dpsi zeta (zj 1) (vOf w) (vd1 w) x) * NlowAt S D α w x)
      ≤ wl2 wW xIR1 xOR0 (fun x => -cutoffDer dpsi zeta (zj 1) (vOf w) (vd1 w) x)
        * (wl2 wW xIR1 xOR0 Pz + wl2 wW xIR1 xOR0 (fun x => f x * w x)) := hpair
    _ ≤ ((normsOf S w).V1 + C.KAP_Z1 * (normsOf S w).V0) * (Psum + (C.hA0 * P.sw16 + C.HA0 * (normsOf S w).V0)) :=
        mul_le_mul hhn (add_le_add hPn hFn) (add_nonneg (wl2_nonneg _ _ _ _) (wl2_nonneg _ _ _ _))
          ((wl2_nonneg _ _ _ _).trans hhn)
    _ = rowZ1 C (normsOf S w) P := by unfold rowZ1; rw [hPs]; ring

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.EI.t5Z1_level0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t5Z1_level0

end CWFlow.Hairclip.EI
