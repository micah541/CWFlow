import CWFlow.Hairclip.EI2.JoinL2

/-!
# WP-21c join: **the `E_I` lemma, level 2** (`EIS.EI_level2_statement`), and the full hair-clip instance

`ei_lemma_v4c_v44.tex:96` (`ei`), level 2, assembled from the level-2 pieces of `EI2/`:

* `T₁`: `t1L2_C` (the D-4 form route of RC3 §4: one flux identity, no sixth derivative, no density);
* `T₂(IR)`: `t2L2_IR`; `T₃`: `t3L2_C`; `T₄(IR)`: `t4L2_IR`; `T₆`: `t6L2`;
* `T₅`: `t5IRL2`, `t5Z1L2` (the 12-monomial form of `N_low′`, `hasDerivAt_NlowD`), OR part in `K₂^OR`;
* `T₇–T₁₂`: `EIMod.L2.mod_level2`.

Zones as at level 0: the OR parts of `T₂, T₄, T₅, T₆` and of `T₉, T₁₂` (`orMod`) make up `K₂^OR`. The statement
`EIS.EI_level2_statement` is used exactly as written; nothing in `EIS/` was changed.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EI2

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.Toolkit

theorem I2_eq (C : EIC) (al : ℝ) (N : EINorms) (P : EISup) :
    I2 C al N P = (C.E1 * (N.V1 * N.V2) + C.E0 * (N.V0 * N.V2))
      + DV C N * (C.CF0 * N.D4 + C.CF1 * N.W3 + C.CF2 * N.B + C.CF3 * N.W1)
      + (cbar C * N.V4 * DV C N + C1 C P * N.V3 * DV C N) + DV C N * RQ C N P + DV C N * SigmaZ C N P
      + DV C N * (C.RWR * R5 C N P) + DV C N * C0W C N P + EIMod.L2.I2modB C al N P := by
  unfold I2 EIMod.L2.I2modB; ring

section

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : EIC} {α : ℝ} {w : ℝ → ℝ}

/-- The level-2 pieces. -/
def qL (S : Shrinker) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  wW x * D2v w x * L1Hair S x (iteratedDeriv 0 (vOf w) x) (iteratedDeriv 1 (vOf w) x) (iteratedDeriv 2 (vOf w) x)
    (iteratedDeriv 4 (vOf w) x)
def qC (S : Shrinker) (w : ℝ → ℝ) (x : ℝ) : ℝ := wW x * D2v w x * commG S w x
def q6 (S : Shrinker) (w : ℝ → ℝ) (x : ℝ) : ℝ := wW x * D2v w x * (zeta x * c0x' S x * w x)
def q3 (S : Shrinker) (D : SlowData) (α : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  wW x * D2v w x * (EIJoin.cS' S D α w x * iteratedDeriv 3 (vOf w) x + cAt S D α w x * iteratedDeriv 4 (vOf w) x)
def q4 (S : Shrinker) (D : SlowData) (α : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  wW x * D2v w x * (EIJoin.cS' S D α w x * K3 w x + cAt S D α w x * K4 w x)
def qN (S : Shrinker) (D : SlowData) (α : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  wW x * D2v w x * (zeta x * deriv (NlowAt S D α w) x)
def qP (S : Shrinker) (D : SlowData) (α : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  wW x * D2v w x * (zeta x * deriv (PhiF S D α) x)
def qM (S : Shrinker) (D : SlowData) (α a b β : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  wW x * D2v w x * (zeta x * deriv (MAt S D α a b β (uOf D α w)) x)

section ii

variable (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (hr : EIReg D B w)
include hT hA hb hr

theorem cont_bits :
    (∀ j ≤ 3, ContinuousOn (iteratedDeriv j (vOf w)) (Icc xIR0 xOR1)) ∧
    (∀ j ≤ 3, ContinuousOn (gj w j) (Icc xIR0 xOR1)) ∧ (∀ j ≤ 3, ContinuousOn (zj j) (Icc xIR0 xOR1)) :=
  ⟨fun j hj => cont_vj hr hj, fun j hj => EIJoin.cont_wd hr (j + 1) (by omega),
    fun j hj => (EI.continuous_zj hj).continuousOn⟩

theorem ii_qL : IntervalIntegrable (qL S w) volume xIR0 xOR1 := by
  obtain ⟨cv, -, -⟩ := cont_bits hT hA hb hr
  have a2 := (c1j_a2 S xIR0 xOR1).c; have a1 := (c1j_a1 S xIR0 xOR1).c; have e0 := continuousOn_e0 S xIR0 xOR1
  have c0 := cv 0 (by norm_num); have c1 := cv 1 (by norm_num); have c2 := cv 2 (by norm_num)
  have h := ii_D2v_lin hr (f0 := fun x => a2H S x * iteratedDeriv 2 (vOf w) x + a1H S x * iteratedDeriv 1 (vOf w) x
      + e0H S x * iteratedDeriv 0 (vOf w) x) (f1 := fun _ => -1) (by fun_prop) continuousOn_const
    (EI.measurable_iteratedDeriv_succ _ 3) (EI.reg_v4_bound hr)
  convert h using 1; funext x; unfold qL L1Hair; ring

theorem ii_qC : IntervalIntegrable (qC S w) volume xIR0 xOR1 := by
  obtain ⟨-, cg, cz⟩ := cont_bits hT hA hb hr
  have g0 := cg 0 (by norm_num); have g1 := cg 1 (by norm_num); have g2 := cg 2 (by norm_num)
  have g3 := cg 3 le_rfl
  have z1 := cz 1 (by norm_num); have z2 := cz 2 (by norm_num); have z3 := cz 3 le_rfl
  have ck := (K6.continuous_k S).continuousOn (s := Icc xIR0 xOR1)
  have cm := (K6.continuous_m S).continuousOn (s := Icc xIR0 xOR1)
  have cq := (K6.continuous_q S).continuousOn (s := Icc xIR0 xOR1)
  have h := ii_D2v_lin hr (f0 := fun x => -4 * zj 1 x * gj w 3 x - 6 * zj 2 x * gj w 2 x
      - (4 * zj 3 x + 2 * S.k x ^ 2 * zj 1 x) * gj w 1 x - (S.k x ^ 2 * zj 2 x + ccH S x * zj 1 x) * gj w 0 x)
    (f1 := fun x => -gj w 0 x) (u := zj 4) (by unfold ccH; fun_prop) (by fun_prop)
    (EI.measurable_iteratedDeriv_succ zeta 3) (zj4_bdd hr)
  convert h using 1; funext x; unfold qC commG commL1; ring

theorem ii_q6 : IntervalIntegrable (q6 S w) volume xIR0 xOR1 := by
  have cz := EI.contDiff_zeta.continuous.continuousOn (s := Icc xIR0 xOR1)
  have cc := (EI.continuous_c0x' S).continuousOn (s := Icc xIR0 xOR1)
  have cw : ContinuousOn w (Icc xIR0 xOR1) := by simpa using EIJoin.cont_wd hr 0 (by norm_num)
  exact EIMod.L2.ii_D2v_mul hr le_rfl hab0 le_rfl (by fun_prop)

theorem ii_q3 : IntervalIntegrable (q3 S D α w) volume xIR0 xOR1 := by
  obtain ⟨cv, -, -⟩ := cont_bits hT hA hb hr
  have hc := EIJoin.c1j_cAt hT hA hb hr
  have cc := hc.c; have cc' := hc.c'; have c3 := cv 3 le_rfl
  have h := ii_D2v_lin hr (f0 := fun x => EIJoin.cS' S D α w x * iteratedDeriv 3 (vOf w) x)
    (f1 := cAt S D α w) (u := iteratedDeriv 4 (vOf w)) (by fun_prop) cc
    (EI.measurable_iteratedDeriv_succ (vOf w) 3 : Measurable (iteratedDeriv 4 (vOf w))) (EI.reg_v4_bound hr)
  exact h

theorem ii_q4 : IntervalIntegrable (q4 S D α w) volume xIR0 xOR1 := by
  obtain ⟨-, cg, cz⟩ := cont_bits hT hA hb hr
  have g0 := cg 0 (by norm_num); have g1 := cg 1 (by norm_num); have g2 := cg 2 (by norm_num)
  have g3 := cg 3 le_rfl
  have z1 := cz 1 (by norm_num); have z2 := cz 2 (by norm_num); have z3 := cz 3 le_rfl
  have hc := EIJoin.c1j_cAt hT hA hb hr
  have cc := hc.c; have cc' := hc.c'
  have h := ii_D2v_lin hr (f0 := fun x => EIJoin.cS' S D α w x * K3 w x
      + cAt S D α w x * (4 * zj 1 x * gj w 3 x + 6 * zj 2 x * gj w 2 x + 4 * zj 3 x * gj w 1 x))
    (f1 := fun x => cAt S D α w x * gj w 0 x) (u := zj 4) (by unfold K3; fun_prop) (by fun_prop)
    (EI.measurable_iteratedDeriv_succ zeta 3) (zj4_bdd hr)
  convert h using 1; funext x; unfold q4 K4; ring

theorem ii_qN : IntervalIntegrable (qN S D α w) volume xIR0 xOR1 := by
  have cz := EI.contDiff_zeta.continuous.continuousOn (s := Icc xIR0 xOR1)
  have h := ii_D2v_lin hr (f0 := fun _ => 0) (f1 := zeta) (u := deriv (NlowAt S D α w)) continuousOn_const cz
    (measurable_deriv _) (nlow_bdd hT hA hb hr)
  convert h using 1; funext x; unfold qN; ring

theorem ii_qP : IntervalIntegrable (qP S D α w) volume xIR0 xOR1 := by
  have cz := EI.contDiff_zeta.continuous.continuousOn (s := Icc xIR0 xOR1)
  have h := ii_D2v_lin hr (f0 := fun _ => 0) (f1 := zeta) (u := deriv (PhiF S D α)) continuousOn_const cz
    (measurable_deriv _) (phiF_bdd' hT hA hb hr)
  convert h using 1; funext x; unfold qP; ring

theorem contOn_zM (a b β : ℝ) :
    ContinuousOn (fun x => zeta x * deriv (MAt S D α a b β (uOf D α w)) x) (Icc xIR0 xOR1) := by
  have c8 := EIMod.contOn_t8 (S := S) hr a b; have c9 := EIMod.contOn_t9 hT hA hb hr a b
  have c10 := EIMod.contOn_t10 (w := w) hT hA hb a b; have c11 := EIMod.contOn_t11 (S := S) (D := D) (α := α) a b β
  have c12 := EIMod.contOn_t12 hT hA hb hr a b
  have hc : ContinuousOn (fun x => EIMod.t8 S a b w x + EIMod.t9 S D α a b w x
      + EIMod.t10 S D α a b x + EIMod.t11 S D α a b β x + EIMod.t12 S D α a b w x) (Icc xIR0 xOR1) := by
    fun_prop
  exact hc.congr fun x hx => EIMod.mod_split hr hT hA hb a b β hx

theorem ii_qM (a b β : ℝ) : IntervalIntegrable (qM S D α a b β w) volume xIR0 xOR1 :=
  EIMod.L2.ii_D2v_mul hr le_rfl hab0 le_rfl (contOn_zM hT hA hb hr a b β)

theorem contOn_orMod (a b : ℝ) : ContinuousOn (EIMod.orMod S D α a b w) (Icc xIR0 xOR1) := by
  have c9 := EIMod.contOn_t9 hT hA hb hr a b
  have cw : ContinuousOn w (Icc xIR0 xOR1) := by simpa using EIJoin.cont_wd hr 0 (by norm_num)
  have cD : ContinuousOn (EIMod.kD S D α w a b) (Icc xIR0 xOR1) := by
    have := EI.contDiff_zeta.continuous
    have := EIMod.contOn_EA1x hT hA hb hr; have := EIMod.contOn_EB1x hT hA hb hr
    unfold EIMod.kD; fun_prop
  have hc : ContinuousOn (fun x => EIMod.t9 S D α a b w x + EIMod.kD S D α w a b x * w x) (Icc xIR0 xOR1) := by
    fun_prop
  exact hc.congr fun x hx => (EIMod.L2.t9kD_eq_orMod hT hA hb hr a b hx).symm

end ii

/-- **The level-2 pointwise split** at `x ∈ (10.25, 60) \ B`. -/
theorem pointwise2 (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (hr : EIReg D B w) (a b β : ℝ)
    {x : ℝ} (hx : x ∈ Ioo xIR0 xOR1) (hB : x ∉ B) :
    wW x * D2v w x * vtau S D α a b β w x
      = qL S w x - qC S w x + q6 S w x + q3 S D α w x - q4 S D α w x + qN S D α w x + qP S D α w x
        + qM S D α a b β w x := by
  rw [vtau_split hT hA hb hr a b β hx hB]
  unfold qL qC q6 q3 q4 qN qP qM; ring

end

/-- **`E_I` lemma, level 2** (`ei:96`), as stated in `EIS/EIStatement.lean`. -/
theorem ei_level2 : EI_level2_statement := by
  intro S D B C hW hT hA hσ0 hσ1 α a b β w P hr hP hb hBe hM
  have hIR : xIR0 ≤ xIR1 := by norm_num [xIR0, xIR1]
  have hZ1 : xIR1 ≤ xOR0 := by norm_num [xIR1, xOR0]
  have hOR : xOR0 ≤ xOR1 := by norm_num [xOR0, xOR1]
  have iL := ii_qL hT hA hb hr; have iC := ii_qC hT hA hb hr; have i6 := ii_q6 hT hA hb hr
  have i3 := ii_q3 hT hA hb hr; have i4 := ii_q4 hT hA hb hr; have iN := ii_qN hT hA hb hr
  have iP := ii_qP hT hA hb hr; have iM := ii_qM hT hA hb hr a b β
  have iOm : IntervalIntegrable (fun x => wW x * D2v w x * EIMod.orMod S D α a b w x) volume xOR0 xOR1 :=
    EIMod.L2.ii_D2v_mul hr (by norm_num [xIR0, xOR0]) hOR le_rfl
      ((contOn_orMod hT hA hb hr a b).mono (Icc_subset_Icc (by norm_num [xIR0, xOR0]) le_rfl))
  -- `pair2` as the sum of the eight pieces
  have hsum : pair2 S D α a b β w
      = (∫ x in xIR0..xOR1, qL S w x) - (∫ x in xIR0..xOR1, qC S w x) + (∫ x in xIR0..xOR1, q6 S w x)
        + (∫ x in xIR0..xOR1, q3 S D α w x) - (∫ x in xIR0..xOR1, q4 S D α w x)
        + (∫ x in xIR0..xOR1, qN S D α w x) + (∫ x in xIR0..xOR1, qP S D α w x)
        + (∫ x in xIR0..xOR1, qM S D α a b β w x) := by
    unfold pair2
    rw [EIJoin.integral_congr_off EIJoin.hab0 B fun x hx hB => pointwise2 hT hA hb hr a b β hx hB,
      intervalIntegral.integral_add ((((((iL.sub iC).add i6).add i3).sub i4).add iN).add iP) iM,
      intervalIntegral.integral_add (((((iL.sub iC).add i6).add i3).sub i4).add iN) iP,
      intervalIntegral.integral_add ((((iL.sub iC).add i6).add i3).sub i4) iN,
      intervalIntegral.integral_sub (((iL.sub iC).add i6).add i3) i4,
      intervalIntegral.integral_add ((iL.sub iC).add i6) i3,
      intervalIntegral.integral_add (iL.sub iC) i6, intervalIntegral.integral_sub iL iC]
  -- zones
  have sC := EIJoin.split3 iC
  have s4 := EIJoin.split3 i4
  have sN := EIJoin.split3 iN
  have s6 := EIJoin.split2 i6
  have hxI : ∀ x ∈ Icc xIR0 xIR1, x ∈ Icc xIR0 xOR1 := fun x hx => ⟨hx.1, hx.2.trans (by norm_num [xIR1, xOR1])⟩
  have hxO : ∀ x ∈ Icc xOR0 xOR1, x ∈ Icc xIR0 xOR1 := fun x hx => ⟨le_trans (by norm_num [xIR0, xOR0]) hx.1, hx.2⟩
  have hdc : ∀ x ∈ Icc xIR0 xOR1, deriv (cAt S D α w) x = EIJoin.cS' S D α w x := fun x hx =>
    (EI.hasDerivAt_cAt hr (EIJoin.mem_O61 hx) (EIJoin.coefC hT hA hb hx).1).deriv
  have cIR : ∫ x in xIR0..xIR1, qC S w x = -∫ x in xIR0..xIR1, wW x * D2v w x * (-commG S w x) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [qC]; ring
  have cZ1 : ∫ x in xIR1..xOR0, qC S w x = 0 := by
    rw [EIJoin.integral_congr_off hZ1 ∅ (g := fun _ => (0 : ℝ)) fun x hx _ => by
      obtain ⟨z1, z2, z3, z4⟩ := EIJoin.zj_Z1all hx
      simp only [qC, commG, commL1, z1, z2, z3, z4]; ring]
    simp
  have q4IR : ∫ x in xIR0..xIR1, q4 S D α w x
      = -∫ x in xIR0..xIR1, wW x * D2v w x * (-(cAt S D α w x * K4 w x) - deriv (cAt S D α w) x * K3 w x) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hIR] at hx
    simp only [q4]
    rw [hdc x (hxI x hx)]
    ring
  have q4Z1 : ∫ x in xIR1..xOR0, q4 S D α w x = 0 := by
    rw [EIJoin.integral_congr_off hZ1 ∅ (g := fun _ => (0 : ℝ)) fun x hx _ => by
      obtain ⟨z1, z2, z3, z4⟩ := EIJoin.zj_Z1all hx
      simp only [q4, K3, K4, z1, z2, z3, z4]; ring]
    simp
  have hK : K2OR S D α a b w
      = (∫ x in xOR0..xOR1, q6 S w x) - (∫ x in xOR0..xOR1, qC S w x) - (∫ x in xOR0..xOR1, q4 S D α w x)
        + (∫ x in xOR0..xOR1, wW x * D2v w x * EIMod.orMod S D α a b w x)
        + ∫ x in xOR0..xOR1, qN S D α w x := by
    have e : K2OR S D α a b w
        = ∫ x in xOR0..xOR1, (q6 S w x - qC S w x - q4 S D α w x
            + wW x * D2v w x * EIMod.orMod S D α a b w x + qN S D α w x) := by
      unfold K2OR
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hOR] at hx
      simp only [q6, qC, q4, qN]
      rw [EIMod.orRest_split, hdc x (hxO x hx)]
      ring
    rw [e, intervalIntegral.integral_add ((((EIJoin.ii_OR i6).sub (EIJoin.ii_OR iC)).sub (EIJoin.ii_OR i4)).add iOm)
        (EIJoin.ii_OR iN),
      intervalIntegral.integral_add (((EIJoin.ii_OR i6).sub (EIJoin.ii_OR iC)).sub (EIJoin.ii_OR i4)) iOm,
      intervalIntegral.integral_sub ((EIJoin.ii_OR i6).sub (EIJoin.ii_OR iC)) (EIJoin.ii_OR i4),
      intervalIntegral.integral_sub (EIJoin.ii_OR i6) (EIJoin.ii_OR iC)]
  -- the bounds
  have h1 := t1L2_C (B := B) (C := C) hW hr
  change ∫ x in xIR0..xOR1, qL S w x ≤ _ at h1
  have h2 := t2L2_IR hW hA hσ0 hσ1 hr
  have h3 := t3L2_C hW hT hA hb hr hP hBe
  change ∫ x in xIR0..xOR1, q3 S D α w x ≤ _ at h3
  have h4 := t4L2_IR hW hT hA hσ0 hσ1 hr hP hb
  have h5I := t5IRL2 hW hT hA hσ0 hσ1 hr hP hb hBe
  change ∫ x in xIR0..xIR1, qN S D α w x ≤ _ at h5I
  have h5Z := t5Z1L2 hW hT hA hσ0 hσ1 hr hP hb hBe
  change ∫ x in xIR1..xOR0, qN S D α w x ≤ _ at h5Z
  have h6 := t6L2 hW hT hA hσ0 hσ1 hr hP hb
  change ∫ x in xIR0..xOR0, q6 S w x ≤ _ at h6
  have hm := EIMod.L2.mod_level2 hW hT hA hσ0 hσ1 a b β hr hP hb hM
  change (∫ x in xIR0..xOR1, qP S D α w x) + (∫ x in xIR0..xOR1, qM S D α a b β w x) ≤ _ at hm
  have hI2 := I2_eq C |α| (normsOf S w) P
  rw [hsum, hK]
  linarith [sC, s4, sN, s6, cIR, cZ1, q4IR, q4Z1, h1, h2, h3, h4, h5I, h5Z, h6, hm, hI2]

/-- **The `E_I` lemma** (`EIS.EI_statement`): both levels. -/
theorem ei_lemma : EI_statement := ⟨EIJoin.ei_level0, ei_level2⟩

/-- **The hair-clip instance** (`EIS.EI_hair_statement`): `Num.EI` at `eiC`, with `EIArith eiC` (`eiArith_eiC`). -/
theorem ei_hair : EI_hair_statement :=
  EIJoin.ei_hair_of_level2 fun S D B hN h0 h1 α a b β w P hr hP hb hBe hM =>
    ei_level2 S D B eiC hN.W hN.T eiArith_eiC h0 h1 α a b β w P hr hP hb hBe hM

/-- info: 'CWFlow.Hairclip.EI2.ei_level2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ei_level2
/-- info: 'CWFlow.Hairclip.EI2.ei_lemma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ei_lemma
/-- info: 'CWFlow.Hairclip.EI2.ei_hair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ei_hair

end CWFlow.Hairclip.EI2
