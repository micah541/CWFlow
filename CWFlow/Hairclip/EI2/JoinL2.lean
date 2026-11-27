import CWFlow.Hairclip.EI2.T5IRL2

/-!
# WP-21c join (level 2), part 1: the pointwise split of `v_τ` and the integrability of the level-2 pieces

At `x ∈ (10.25, 60) \ B` (as `EIJoin.pointwise`, without the factor `W v`):
`v_τ = L₁v − [L₁,ζ]g + ζc₀′w + (c′v‴ + cv⁗) − (c′K₃ + cK₄) + ζN_low′ + ζΦ_F′ + ζM′` (`vtau_split`).
The level-2 pieces are these times `W D₂v`; each is interval integrable on `[10.25, 60]`: `D₂v = v⁗ + (continuous)`,
and the products `v⁗·v⁗` (`reg_W_v4_sq`), `v⁗·ζ⁗`, `v⁗·N_low′`, `v⁗·Φ_F′` are bounded measurable off `B`.
-/

open Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EI2

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.Toolkit

section

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : EIC} {α : ℝ} {w : ℝ → ℝ}

/-- **The pointwise split of `v_τ`** at `x ∈ (10.25, 60) \ B`. -/
theorem vtau_split (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (hr : EIReg D B w) (a b β : ℝ)
    {x : ℝ} (hx : x ∈ Ioo xIR0 xOR1) (hB : x ∉ B) :
    vtau S D α a b β w x
      = L1Hair S x (iteratedDeriv 0 (vOf w) x) (iteratedDeriv 1 (vOf w) x) (iteratedDeriv 2 (vOf w) x)
          (iteratedDeriv 4 (vOf w) x) - commG S w x + zeta x * c0x' S x * w x
        + (EIJoin.cS' S D α w x * iteratedDeriv 3 (vOf w) x + cAt S D α w x * iteratedDeriv 4 (vOf w) x)
        - (EIJoin.cS' S D α w x * K3 w x + cAt S D α w x * K4 w x) + zeta x * deriv (NlowAt S D α w) x
        + zeta x * deriv (PhiF S D α) x + zeta x * deriv (MAt S D α a b β (uOf D α w)) x := by
  have hxI := Ioo_subset_Icc_self hx
  have hO : x ∈ Ioo (-1 : ℝ) 61 := EI.mem_Ioo_of_IR0OR1 hxI
  have h5 : ContDiffAt ℝ 5 w x := hr.w5 x hO hB
  have hw4 : HasDerivAt (iteratedDeriv 4 w) (iteratedDeriv 5 w x) x :=
    EI.hasDerivAt_iteratedDeriv_of_contDiffAt h5 (by norm_num)
  have hw0 := EI.hasDerivAt_w hr hO
  have hw1 := EI.hasDerivAt_w1 hr hO
  have hw2 := EI.hasDerivAt_wj hr hO (j := 2) (by norm_num)
  have hw3 := EI.hasDerivAt_wj hr hO (j := 3) (by norm_num)
  have hk := GraphOp.Fr.hasDerivAt_k S x
  have hm := GraphOp.Fr.hasDerivAt_m S x
  have hp := GraphOp.Fr.hasDerivAt_p S x
  have hq := GraphOp.Fr.hasDerivAt_q S x
  have hl1 := ((hk.const_mul 5).mul hm).add (hq.div_const 4)
  have hc0 := (((hm.pow 2).const_mul 3).const_sub (1 / 4)).sub (hk.mul hp)
  have hLraw := (((hw4.neg.sub ((hk.pow 2).mul hw2)).sub (hl1.mul hw1)).add (hc0.mul hw0))
  have hL := hLraw.congr_of_eventuallyEq (f₁ := LAt S w) (Eventually.of_forall fun y => rfl)
  have hcA := EI.hasDerivAt_cAt hr hO (EIJoin.coefC hT hA hb hxI).1
  have hNl := (EIJoin.nlow_reg hT hA hb hr).2.1 x hx hB
  have hN := ((hcA.mul hw4).add hNl).congr_of_eventuallyEq (f₁ := NAt S D α w)
    (Eventually.of_forall fun y => by rw [GraphOp.NAt_eq]; rfl)
  have hP := (EIJoin.phiF_reg hT hA hb hr).2.1 x hx hB
  have hM := (EIMod.hasDerivAt_MAt hr a b β hO (EIMod.al_ne hT hA hb hxI)).differentiableAt.hasDerivAt
  have hR : HasDerivAt (wRHS1 S D α a b β w) _ x := ((hL.add hP).add hN).add hM
  unfold vtau
  rw [hR.deriv, EI.v1_formula hr hO, EI.v2_formula hr hO, EIJoin.v3_formula hr hO, EIJoin.v4_formula hr hO hB]
  simp only [iteratedDeriv_zero, L1Hair, a2H, a1H, e0H, ccH, commG, commL1, K3, K4, zj, gj, EI.c0x'_eq, c0p, vOf,
    EIJoin.cS', Nat.reduceAdd, zero_add, iteratedDeriv_one, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.add_apply,
    Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Pi.neg_apply]
  ring

/-! ### Integrability -/

theorem v4_bdd_meas (hr : EIReg D B w) :
    Measurable (iteratedDeriv 4 (vOf w)) ∧ ∃ K, ∀ x ∈ Icc xIR0 xOR1, x ∉ B → |iteratedDeriv 4 (vOf w) x| ≤ K :=
  ⟨EI.measurable_iteratedDeriv_succ _ 3, EI.reg_v4_bound hr⟩

/-- `v⁗·u` is interval integrable for `u` measurable and bounded off `B`. -/
theorem ii_v4_mul (hr : EIReg D B w) {u : ℝ → ℝ} (hu : Measurable u)
    (hb : ∃ M, ∀ x ∈ Icc xIR0 xOR1, x ∉ B → |u x| ≤ M) :
    IntervalIntegrable (fun x => iteratedDeriv 4 (vOf w) x * u x) volume xIR0 xOR1 := by
  obtain ⟨hm, K, hK⟩ := v4_bdd_meas hr
  obtain ⟨M, hM⟩ := hb
  refine EI.intervalIntegrable_of_bdd_off (M := K * M) hab0 (hm.mul hu) B fun x hx hB => ?_
  rw [abs_mul]
  exact mul_le_mul (hK x hx hB) (hM x hx hB) (abs_nonneg _) ((abs_nonneg _).trans (hK x hx hB))

theorem nlow_bdd (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (hr : EIReg D B w) :
    ∃ K, ∀ x ∈ Icc xIR0 xOR1, x ∉ B → |deriv (NlowAt S D α w) x| ≤ K := by
  rw [EIJoin.NlowAt_eq_GN]
  have c1 : ContinuousOn (deriv (u0 D α)) (Icc xIR0 xOR1) := by
    simpa [iteratedDeriv_one] using EIJoin.cont_ud (D := D) (α := α) 1 (by norm_num)
  have cw0 : ContinuousOn w (Icc xIR0 xOR1) := by simpa using EIJoin.cont_wd hr 0 (by norm_num)
  have cw1 : ContinuousOn (deriv w) (Icc xIR0 xOR1) := by
    simpa [iteratedDeriv_one] using EIJoin.cont_wd hr 1 (by norm_num)
  have ck := (EIMod.continuous_k S).continuousOn (s := Icc xIR0 xOR1)
  have cm := (EIMod.continuous_m S).continuousOn (s := Icc xIR0 xOR1)
  have cp := (EIMod.continuous_p S).continuousOn (s := Icc xIR0 xOR1)
  have cq := (EIMod.continuous_q S).continuousOn (s := Icc xIR0 xOR1)
  have cu0 : ContinuousOn (u0 D α) (Icc xIR0 xOR1) := by
    simpa using EIJoin.cont_ud (D := D) (α := α) 0 (by norm_num)
  have hc : ∀ i, ContinuousOn (EIJoin.fN D S α w i) (Icc xIR0 xOR1) := by
    intro i; fin_cases i
    exacts [ck, cm, cp, cq, cu0, c1, EIJoin.cont_ud 2 (by norm_num), EIJoin.cont_ud 3 (by norm_num),
      EIJoin.cont_ud 4 le_rfl, cw0, cw1, EIJoin.cont_wd hr 2 (by norm_num), EIJoin.cont_wd hr 3 (by norm_num)]
  have hG : ∀ x ∈ Icc xIR0 xOR1, ContDiffAt ℝ 1 EIJoin.GN (fun i => EIJoin.fN D S α w i x) :=
    fun x hx => EIJoin.GN_contDiffAt _ (EIMod.al_ne hT hA hb hx) (EIMod.al0_ne hT hA hb hx)
  have hd : ∀ x ∈ Ioo xIR0 xOR1, x ∉ B → ∀ i, HasDerivAt (EIJoin.fN D S α w i) (EIJoin.fN' D S α w i x) x := by
    intro x hx hB i
    have hxO := EIJoin.mem_O61 (Ioo_subset_Icc_self hx)
    have d1 : HasDerivAt (deriv (u0 D α)) (iteratedDeriv 2 (u0 D α) x) x := EIMod.u01_hasDerivAt D α x
    fin_cases i
    exacts [GraphOp.Fr.hasDerivAt_k S x, GraphOp.Fr.hasDerivAt_m S x, GraphOp.Fr.hasDerivAt_p S x,
      GraphOp.Fr.hasDerivAt_q S x, EIMod.u0_hasDerivAt D α x, d1, EIJoin.hd_ud x 2 (by norm_num),
      EIJoin.hd_ud x 3 (by norm_num), EIJoin.u0_d4 hr (Ioo_subset_Icc_self hx) hB, EI.hasDerivAt_w hr hxO,
      EI.hasDerivAt_w1 hr hxO, EI.hasDerivAt_wj hr hxO (j := 2) (by norm_num),
      EI.hasDerivAt_wj hr hxO (j := 3) (by norm_num)]
  have hbd : ∀ i, ∃ M, ∀ x ∈ Ioo xIR0 xOR1, x ∉ B → |EIJoin.fN' D S α w i x| ≤ M := by
    intro i; fin_cases i
    · exact EIJoin.bdd_of_cont cm
    · exact EIJoin.bdd_of_cont (g := fun y => S.p y / 4) (by fun_prop)
    · exact EIJoin.bdd_of_cont (g := fun y => -(S.k y * S.q y)) (by fun_prop)
    · exact EIJoin.bdd_of_cont (g := fun y => 1 + S.k y * S.p y) (by fun_prop)
    · exact EIJoin.bdd_of_cont c1
    · exact EIJoin.bdd_of_cont (EIJoin.cont_ud 2 (by norm_num))
    · exact EIJoin.bdd_of_cont (EIJoin.cont_ud 3 (by norm_num))
    · exact EIJoin.bdd_of_cont (EIJoin.cont_ud 4 le_rfl)
    · exact EIJoin.u0_5_bdd hr
    · exact EIJoin.bdd_of_cont cw1
    · exact EIJoin.bdd_of_cont (EIJoin.cont_wd hr 2 (by norm_num))
    · exact EIJoin.bdd_of_cont (EIJoin.cont_wd hr 3 (by norm_num))
    · exact EIJoin.bdd_of_cont (EIJoin.cont_wd hr 4 le_rfl)
  obtain ⟨K, hK⟩ := EIJoin.comp_deriv_bdd (EIJoin.fN D S α w) (EIJoin.fN' D S α w) hc hG hd hbd
  -- `deriv` at the ends: they are in `B`
  refine ⟨K, fun x hx hB => ?_⟩
  have hx0 : x ≠ xIR0 := fun h => hB (h ▸ hr.zB.1)
  have hx1 : x ≠ xOR1 := fun h => hB (h ▸ hr.zB.2.2.2)
  have hxo : x ∈ Ioo xIR0 xOR1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_of_le_of_ne hx.2 hx1⟩
  rw [(hK x hxo hB).1.deriv]; exact (hK x hxo hB).2

theorem phiF_bdd' (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (hr : EIReg D B w) :
    ∃ K, ∀ x ∈ Icc xIR0 xOR1, x ∉ B → |deriv (PhiF S D α) x| ≤ K := by
  obtain ⟨K, hK⟩ := EIMod.L2.phiF_bdd hT hA hb hr
  refine ⟨K, fun x hx hB => hK x ⟨lt_of_le_of_ne hx.1 (Ne.symm fun h => hB (h ▸ hr.zB.1)),
    lt_of_le_of_ne hx.2 fun h => hB (h ▸ hr.zB.2.2.2)⟩ hB⟩

theorem zj4_bdd (hr : EIReg D B w) : ∃ M, ∀ x ∈ Icc xIR0 xOR1, x ∉ B → |zj 4 x| ≤ M := by
  obtain ⟨Z, hZ⟩ := EI.zeta_jet_bound 4
  exact ⟨Z, fun x _ hB => hZ x (EI.reg_zetaReg hr hB)⟩

/-- `W D₂v (f₀ + f₁·u)` with `f₀, f₁` continuous and `u` measurable bounded off `B`. -/
theorem ii_D2v_lin (hr : EIReg D B w) {f0 f1 u : ℝ → ℝ} (h0 : ContinuousOn f0 (Icc xIR0 xOR1))
    (h1 : ContinuousOn f1 (Icc xIR0 xOR1)) (hu : Measurable u)
    (hub : ∃ M, ∀ x ∈ Icc xIR0 xOR1, x ∉ B → |u x| ≤ M) :
    IntervalIntegrable (fun x => wW x * D2v w x * (f0 x + f1 x * u x)) volume xIR0 xOR1 := by
  have hv := EI.reg_jet4_v hr
  have c2 := hv.c2; have c3 := hv.c3
  have cW := continuous_wW.continuousOn (s := Icc xIR0 xOR1)
  have cP1 := (wJet4_wW xIR0 xOR1).p1.c; have cP2 := (wJet4_wW xIR0 xOR1).p1.c'
  obtain ⟨M, hM⟩ := hub
  have iu : IntervalIntegrable u volume xIR0 xOR1 := EI.intervalIntegrable_of_bdd_off hab0 hu B hM
  set c : ℝ → ℝ := fun x => -2 * dpsi x * iteratedDeriv 3 (vOf w) x + (dpsi x ^ 2 - psiP2 x) * iteratedDeriv 2 (vOf w) x
  have cc : ContinuousOn c (Icc xIR0 xOR1) := by fun_prop
  have j1 := EIMod.L2.ii_D2v_mul hr le_rfl hab0 le_rfl h0
  have j2 : IntervalIntegrable (fun x => (wW x * f1 x) * (iteratedDeriv 4 (vOf w) x * u x)) volume xIR0 xOR1 :=
    (ii_v4_mul hr hu ⟨M, hM⟩).continuousOn_mul (by rw [uIcc_of_le hab0]; fun_prop)
  have j3 : IntervalIntegrable (fun x => (wW x * c x * f1 x) * u x) volume xIR0 xOR1 :=
    iu.continuousOn_mul (by rw [uIcc_of_le hab0]; fun_prop)
  convert (j1.add j2).add j3 using 1
  funext x; simp only [D2v, c]; ring

end

end CWFlow.Hairclip.EI2
