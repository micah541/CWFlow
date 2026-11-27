import CWFlow.Hairclip.EI.JoinSplit

/-!
# WP-21 join: **the `E_I` lemma, level 0** (`EIS.EI_level0_statement`), and its hair-clip instance

`ei_lemma_v4c_v44.tex:95` (`ei`), level 0, assembled from

* K6 `T₁`, `T₃`, `T₂(IR)` (generic, instantiated at `C` in `JoinT123.lean`);
* WP-21a `T₄` (IR), `T₅` (IR, `Z₁`, the (I10) split), `T₆` (`EI.t4_level0`, `EI.t5IR_level0`, `EI.t5Z1_level0`,
  `EI.t5_split`, `EI.t6_level0`);
* WP-21b `T₇–T₁₂` (`EIMod.mod_level0`, `EIMod.orRest_split`);
* WP-21d `sups_tier3` (`|w″| ≤ s_{g1}`, through `t3_C`);
* the pointwise split and integrability (`JoinSplit.lean`, `JoinReg.lean`: closes WP-21b open item 1, the
  integrability of `ζΦ_F′`, and the integrability hypothesis of `T5_split_statement`).

`I0modB` (WP-21b) is `EI.I0mod` (WP-21a) by `rfl` (`I0modB_eq`). The statement `EIS.EI_level0_statement` is used
exactly as written (RC1 + fixes); nothing in `EIS/` was changed.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EIJoin

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.K6 CWFlow.Hairclip.K6.NumK6

theorem I0modB_eq (C : EIC) (al : ℝ) (N : EINorms) (P : EISup) : EIMod.I0modB C al N P = EI.I0mod C al N P := rfl

theorem I0_eq (C : EIC) (al : ℝ) (N : EINorms) (P : EISup) :
    I0 C al N P = EI.I0T23 C N P + N.V0 * RQ C N P + EI.rowZ1 C N P + EI.rowIR C N P + N.V0 * C0W C N P
      + EIMod.I0modB C al N P := by
  unfold I0 EI.I0T23 EI.rowZ1 EI.rowIR EIMod.I0modB; ring

/-- **`E_I` lemma, level 0** (`ei:95`), as stated in `EIS/EIStatement.lean`. -/
theorem ei_level0 : EI_level0_statement := by
  intro S D B C hW hT hA hσ0 hσ1 α a b β w P hr hP hb hBe hM
  have hIR : xIR0 ≤ xIR1 := by norm_num [xIR0, xIR1]
  have hZ1 : xIR1 ≤ xOR0 := by norm_num [xIR1, xOR0]
  have hOR : xOR0 ≤ xOR1 := by norm_num [xOR0, xOR1]
  have iL := ii_pL hT hA hb hr; have iC := ii_pC hT hA hb hr; have i6 := ii_p6 hT hA hb hr
  have i3 := ii_p3 hT hA hb hr; have i4 := ii_p4 hT hA hb hr; have iN := ii_pN hT hA hb hr
  have iP := ii_pP hT hA hb hr; have iM := ii_pM hT hA hb hr a b β
  have iOm := ii_orMod hT hA hb hr a b
  -- `pair0` as the sum of the eight pieces
  have hsum : pair0 S D α a b β w
      = (∫ x in xIR0..xOR1, pL S w x) - (∫ x in xIR0..xOR1, pC S w x) + (∫ x in xIR0..xOR1, p6 S w x)
        + (∫ x in xIR0..xOR1, p3 S D α w x) - (∫ x in xIR0..xOR1, p4 S D α w x)
        + (∫ x in xIR0..xOR1, pN S D α w x) + (∫ x in xIR0..xOR1, pP S D α w x)
        + (∫ x in xIR0..xOR1, pM S D α a b β w x) := by
    unfold pair0
    rw [integral_congr_off hab0 B fun x hx hB => pointwise hT hA hb hr a b β hx hB,
      intervalIntegral.integral_add ((((((iL.sub iC).add i6).add i3).sub i4).add iN).add iP) iM,
      intervalIntegral.integral_add (((((iL.sub iC).add i6).add i3).sub i4).add iN) iP,
      intervalIntegral.integral_add ((((iL.sub iC).add i6).add i3).sub i4) iN,
      intervalIntegral.integral_sub (((iL.sub iC).add i6).add i3) i4,
      intervalIntegral.integral_add ((iL.sub iC).add i6) i3,
      intervalIntegral.integral_add (iL.sub iC) i6, intervalIntegral.integral_sub iL iC]
  -- zones
  have sC := split3 iC
  have s4 := split3 i4
  have s6 := split2 i6
  have hxI : ∀ x ∈ Icc xIR0 xIR1, x ∈ Icc xIR0 xOR1 := fun x hx => ⟨hx.1, hx.2.trans (by norm_num [xIR1, xOR1])⟩
  have hxO : ∀ x ∈ Icc xOR0 xOR1, x ∈ Icc xIR0 xOR1 := fun x hx => ⟨le_trans (by norm_num [xIR0, xOR0]) hx.1, hx.2⟩
  have hdc : ∀ x ∈ Icc xIR0 xOR1, deriv (cAt S D α w) x = cS' S D α w x := fun x hx =>
    (EI.hasDerivAt_cAt hr (mem_O61 hx) (coefC hT hA hb hx).1).deriv
  have cIR : ∫ x in xIR0..xIR1, pC S w x
      = ∫ x in xIR0..xIR1, wW x * (zeta x * iteratedDeriv 1 w x)
          * commHair S x (iteratedDeriv 1 w x) (iteratedDeriv 2 w x) (iteratedDeriv 3 w x) (iteratedDeriv 4 w x) :=
    integral_congr_off hIR ∅ fun x hx _ => by
      unfold pC commG commHair vOf gj
      rw [zj_IR 1 hx, zj_IR 2 hx, zj_IR 3 hx, zj_IR 4 hx, iD_zP1, iD_zP2, iD_zP3, iD_zP4]
      simp only [Nat.reduceAdd, zero_add, iteratedDeriv_one]
  have cZ1 : ∫ x in xIR1..xOR0, pC S w x = 0 := by
    rw [integral_congr_off hZ1 ∅ (g := fun _ => (0 : ℝ)) fun x hx _ => by
      obtain ⟨z1, z2, z3, z4⟩ := zj_Z1all hx
      simp only [pC, commG, commL1, z1, z2, z3, z4]; ring]
    simp
  have q4IR : ∫ x in xIR0..xIR1, p4 S D α w x
      = -∫ x in xIR0..xIR1, wW x * vOf w x * (-(cAt S D α w x * K4 w x) - deriv (cAt S D α w) x * K3 w x) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hIR] at hx
    simp only [p4]
    rw [hdc x (hxI x hx)]
    ring
  have q4Z1 : ∫ x in xIR1..xOR0, p4 S D α w x = 0 := by
    rw [integral_congr_off hZ1 ∅ (g := fun _ => (0 : ℝ)) fun x hx _ => by
      obtain ⟨z1, z2, z3, z4⟩ := zj_Z1all hx
      simp only [p4, K3, K4, z1, z2, z3, z4]; ring]
    simp
  have hOr : ∫ x in xOR0..xOR1, wW x * vOf w x * orRest S D α a b w x
      = (∫ x in xOR0..xOR1, p6 S w x) - (∫ x in xOR0..xOR1, pC S w x) - (∫ x in xOR0..xOR1, p4 S D α w x)
        + ∫ x in xOR0..xOR1, wW x * vOf w x * EIMod.orMod S D α a b w x := by
    have e : ∫ x in xOR0..xOR1, wW x * vOf w x * orRest S D α a b w x
        = ∫ x in xOR0..xOR1, (p6 S w x - pC S w x - p4 S D α w x + wW x * vOf w x * EIMod.orMod S D α a b w x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hOR] at hx
      simp only [p6, pC, p4]
      rw [EIMod.orRest_split, hdc x (hxO x hx)]
      ring
    rw [e, intervalIntegral.integral_add (((ii_OR i6).sub (ii_OR iC)).sub (ii_OR i4)) iOm,
      intervalIntegral.integral_sub ((ii_OR i6).sub (ii_OR iC)) (ii_OR i4),
      intervalIntegral.integral_sub (ii_OR i6) (ii_OR iC)]
  have hK : K0OR S D α a b w = (∫ x in xOR0..xOR1, wW x * vOf w x * orRest S D α a b w x)
      - ∫ x in xOR0..xOR1, deriv (fun y => wW y * zeta y * vOf w y) x * NlowAt S D α w x := rfl
  -- the bounds
  have h1 := t1_C hW hr
  change ∫ x in xIR0..xOR1, pL S w x ≤ _ at h1
  have h2 := t2_C hW hr hσ0 hσ1
  have h3 := t3_C hW hT hA hb hr hP hBe
  change ∫ x in xIR0..xOR1, p3 S D α w x ≤ _ at h3
  have h4 := EI.t4_level0 S D B C hW hT hA hσ0 hσ1 α w P hr hP hb
  have h5 := EI.t5_split D B w (NlowAt S D α w) (deriv (NlowAt S D α w)) hr (nlow_reg hT hA hb hr).1
    (nlow_reg hT hA hb hr).2.1 (nlow_reg hT hA hb hr).2.2
  change ∫ x in xIR0..xOR1, pN S D α w x = _ at h5
  have h5I := EI.t5IR_level0 S D B C hW hT hA hσ0 hσ1 α w P hr hP hb
  have h5Z := EI.t5Z1_level0 S D B C hW hT hA hσ0 hσ1 α w P hr hP hb hBe
  have h6 := EI.t6_level0 S D B C hW hT hA hσ0 hσ1 α w P hr hP hb
  change ∫ x in xIR0..xOR0, p6 S w x ≤ _ at h6
  have hm := EIMod.mod_level0 hW hT hA hσ0 hσ1 a b β hr hP hb hM
  change (∫ x in xIR0..xOR1, pP S D α w x) + (∫ x in xIR0..xOR1, pM S D α a b β w x) ≤ _ at hm
  have hI0 := I0_eq C |α| (normsOf S w) P
  have hT23 : C.AF * (normsOf S w).W1 ^ 2 + C.BF * (normsOf S w).B ^ 2
      + (cbar C * (normsOf S w).V2 ^ 2 + (C1 C P + C.two_PSI1 * cbar C) * ((normsOf S w).V1 * (normsOf S w).V2)
        + (C.PSI1 * C1 C P + C.PSI2 * cbar C) * ((normsOf S w).V0 * (normsOf S w).V2))
      = EI.I0T23 C (normsOf S w) P := by unfold EI.I0T23; ring
  have h1' : ∫ x in xIR0..xOR1, pL S w x ≤ -(C.MU1 * (normsOf S w).V0 ^ 2) - 1 / 2 * (normsOf S w).V2 ^ 2 :=
    h1.trans_eq (by ring)
  rw [hsum, hK]
  linarith [sC, s4, s6, cIR, cZ1, q4IR, q4Z1, hOr, h1', h2, h3, h4, h5, h5I, h5Z, h6, hm, hI0, hT23]

/-- The level-0 part of `EIS.EI_hair_statement` (the first conjunct, at `eiC`). -/
def EI_hair_level0_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ), NumEI S D B → -2.25 ≤ S.sigmaTip → S.sigmaTip ≤ -2.249 →
  ∀ (α a b β : ℝ) (w : ℝ → ℝ) (P : EISup),
    EIReg D B w → SupHyp w P → EIBox S α w → BeBox eiC w →
    ModBounds eiC α a b β (normsOf S w) P →
      pair0 S D α a b β w
          ≤ -(eiC.MU1 * (normsOf S w).V0 ^ 2) - 1 / 2 * (normsOf S w).V2 ^ 2
            + I0 eiC |α| (normsOf S w) P + L0 eiC |α| (normsOf S w) + K0OR S D α a b w

/-- **The hair-clip instance, level 0**: `Num.EI` at `eiC` and the closed arithmetic `eiArith_eiC`. -/
theorem ei_hair_level0 : EI_hair_level0_statement :=
  fun S D B hN h0 h1 α a b β w P hr hP hb hBe hM =>
    ei_level0 S D B eiC hN.W hN.T eiArith_eiC h0 h1 α a b β w P hr hP hb hBe hM

/-- The level-0 conjunct of `EI_hair_statement` follows from `ei_hair_level0` and any proof of level 2:
`EI_hair_statement ↔ (level 0 ∧ level 2 at eiC)`, and level 0 is now proved. -/
theorem ei_hair_of_level2
    (h2 : ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ), NumEI S D B → -2.25 ≤ S.sigmaTip → S.sigmaTip ≤ -2.249 →
      ∀ (α a b β : ℝ) (w : ℝ → ℝ) (P : EISup),
        EIReg D B w → SupHyp w P → EIBox S α w → BeBox eiC w → ModBounds eiC α a b β (normsOf S w) P →
          pair2 S D α a b β w
            ≤ -(1 / 2 * (normsOf S w).V4 ^ 2) - eiC.MU2 * (normsOf S w).V2 ^ 2
              + I2 eiC |α| (normsOf S w) P + L2 eiC |α| (normsOf S w) + K2OR S D α a b w) :
    EI_hair_statement :=
  fun S D B hN h0 h1 α a b β w P hr hP hb hBe hM =>
    ⟨ei_hair_level0 S D B hN h0 h1 α a b β w P hr hP hb hBe hM, h2 S D B hN h0 h1 α a b β w P hr hP hb hBe hM⟩

/-- info: 'CWFlow.Hairclip.EIJoin.ei_level0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ei_level0
/-- info: 'CWFlow.Hairclip.EIJoin.ei_hair_level0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ei_hair_level0
/-- info: 'CWFlow.Hairclip.EIJoin.ei_hair_of_level2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ei_hair_of_level2

end CWFlow.Hairclip.EIJoin
