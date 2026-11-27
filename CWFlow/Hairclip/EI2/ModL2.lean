import CWFlow.Hairclip.EI2.IRT246

/-!
# WP-21c: the modulation terms `T₇–T₁₂` at level 2 (`ei:136–137`; `rhs_iv.py:188–192` and `L_list`)

Each term is paired with `D₂v`; `T₈` by the identity `t8L2_identity` (`HairT138.lean`), all others by
Cauchy–Schwarz with `‖D₂v‖_W ≤ 𝒟_V` (`pairD2_W`, `pairD2_rho`) and the norm bounds of WP-21b (re-derived here in norm
form; level 0 pairs them with `v`):

* `T₇`: `‖ζΦ_F′‖_W ≤ F^{(2)}_{nW}(α)` (field `FNWd`);
* `T₉`: zero on `Z₁`; on IR `√W|T₉| ≤ √ρ|(a,b)|T_{C2}q_u|g|` (fields `TC2`, `IR_kU`, `QUF`); OR part kept;
* `T₁₀`, `T₁₁`: `‖T₁₀‖_W ≤ |(a,b)|N_{AB}|α|`, `‖T₁₁‖_W ≤ |β|np₃ + |(a,b)|N_{P12}`;
* `T₁₂ = κ_Av + κ_Bv′ + κ_Cv + κ_Dw`: the first three by the `G` sups `DQ1`, `DQ0`, `EA0`; `κ_Dw` on IR by
  `RWR·EA1^{IR}·A`, on `Z₁` by the Hardy pair `hEA1`, `HEA1`, on OR kept.

`mod_level2`: `⟨D₂v, ζΦ_F′⟩_W + ⟨D₂v, ζM′⟩_W ≤ I2modB + L₂ + ∫_{57}^{60} W D₂v·orMod`, with `I2modB` the `T₈–T₁₂`
summands of `EIS.I2` (verbatim) and `L₂ = EIS.L2`.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EIMod.L2

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.Toolkit
  CWFlow.Hairclip.EI2

/-- The `T₈`–`T₁₂` summands of `I₂` (`ei:106–107`; `rhs_iv.py:188–192`), verbatim from `EIS.I2`. -/
def I2modB (C : EIC) (al : ℝ) (N : EINorms) (P : EISup) : ℝ :=
  AB C al N P * (C.T2 * N.V2 ^ 2 + 2 * C.Q2B * (N.V1 * N.V2) + C.Q2B * N.V0 * (N.V3 + C.PSI1 * N.V2))
  + AB C al N P * C.TC2 * C.QUF * N.W1 * DV C N + ABx C al N P * al * C.NAB * DV C N
  + BTx C al N P * np3 C al * DV C N + ABx C al N P * C.NP12 * DV C N
  + AB C al N P * (max (max C.ZA_DQ0 C.ZB_DQ0) C.IR_DQ0 * N.V1 + max (max C.ZA_DQ1 C.ZB_DQ1) C.IR_DQ1 * N.V0)
      * DV C N
  + AB C al N P * EAt C N P * DV C N

section

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : EIC} {α : ℝ} {w : ℝ → ℝ} {P : EISup}

/-- `W D₂v F` is integrable on a zone for `F` continuous there. -/
theorem ii_D2v_mul (hr : EIReg D B w) {p q : ℝ} (hp : xIR0 ≤ p) (hpq : p ≤ q) (hq : q ≤ xOR1) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc p q)) : IntervalIntegrable (fun x => wW x * D2v w x * F x) volume p q := by
  have hv := EI.reg_jet4_v hr
  have s : Icc p q ⊆ Icc xIR0 xOR1 := Icc_subset_Icc hp hq
  have c2 := hv.c2.mono s; have c3 := hv.c3.mono s
  have cW := continuous_wW.continuousOn (s := Icc p q)
  have cP1 := (wJet4_wW p q).p1.c; have cP2 := (wJet4_wW p q).p1.c'
  have i4 : IntervalIntegrable (iteratedDeriv 4 (vOf w)) volume p q := ii_mono hp hpq hq hv.i4
  have j1 : IntervalIntegrable (fun x => (wW x * F x) * iteratedDeriv 4 (vOf w) x) volume p q :=
    i4.continuousOn_mul (by rw [uIcc_of_le hpq]; fun_prop)
  have j2 : IntervalIntegrable (fun x => wW x * (-2 * dpsi x * iteratedDeriv 3 (vOf w) x
      + (dpsi x ^ 2 - psiP2 x) * iteratedDeriv 2 (vOf w) x) * F x) volume p q :=
    ContinuousOn.intervalIntegrable_of_Icc hpq (by fun_prop)
  convert j1.add j2 using 1; funext x; simp only [D2v]; ring

/-! ### `T₇` -/

theorem phiF_bdd (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (hr : EIReg D B w) :
    ∃ K, ∀ x ∈ Ioo xIR0 xOR1, x ∉ B → |deriv (PhiF S D α) x| ≤ K := by
  rw [EIJoin.PhiF_eq_GP]
  have c1 : ContinuousOn (deriv (u0 D α)) (Icc xIR0 xOR1) := by
    simpa [iteratedDeriv_one] using EIJoin.cont_ud (D := D) (α := α) 1 (by norm_num)
  have ck := (EIMod.continuous_k S).continuousOn (s := Icc xIR0 xOR1)
  have cm := (EIMod.continuous_m S).continuousOn (s := Icc xIR0 xOR1)
  have cp := (EIMod.continuous_p S).continuousOn (s := Icc xIR0 xOR1)
  have cq := (EIMod.continuous_q S).continuousOn (s := Icc xIR0 xOR1)
  have cu0 : ContinuousOn (u0 D α) (Icc xIR0 xOR1) := by
    simpa using EIJoin.cont_ud (D := D) (α := α) 0 (by norm_num)
  have cs := D.psi3_contDiff.continuous.continuousOn (s := Icc xIR0 xOR1)
  have ch := D.h2_contDiff.continuous.continuousOn (s := Icc xIR0 xOR1)
  have cs' := (D.psi3_contDiff.continuous_deriv (by norm_num)).continuousOn (s := Icc xIR0 xOR1)
  have ch' := (D.h2_contDiff.continuous_deriv (by norm_num)).continuousOn (s := Icc xIR0 xOR1)
  have hc : ∀ i, ContinuousOn (EIJoin.fP D S α i) (Icc xIR0 xOR1) := by
    intro i; fin_cases i
    exacts [ck, cm, cp, cq, cu0, c1, EIJoin.cont_ud 2 (by norm_num), EIJoin.cont_ud 3 (by norm_num),
      EIJoin.cont_ud 4 le_rfl, cs, ch]
  have hG : ∀ x ∈ Icc xIR0 xOR1, ContDiffAt ℝ 1 (EIJoin.GP D.lamt α) (fun i => EIJoin.fP D S α i x) :=
    fun x hx => EIJoin.GP_contDiffAt _ _ _ (EIMod.al0_ne hT hA hb hx)
  have hd : ∀ x ∈ Ioo xIR0 xOR1, x ∉ B → ∀ i, HasDerivAt (EIJoin.fP D S α i) (EIJoin.fP' D S α i x) x := by
    intro x hx hB i
    have d1 : HasDerivAt (deriv (u0 D α)) (iteratedDeriv 2 (u0 D α) x) x := EIMod.u01_hasDerivAt D α x
    fin_cases i
    exacts [GraphOp.Fr.hasDerivAt_k S x, GraphOp.Fr.hasDerivAt_m S x, GraphOp.Fr.hasDerivAt_p S x,
      GraphOp.Fr.hasDerivAt_q S x, EIMod.u0_hasDerivAt D α x, d1, EIJoin.hd_ud x 2 (by norm_num),
      EIJoin.hd_ud x 3 (by norm_num), EIJoin.u0_d4 hr (Ioo_subset_Icc_self hx) hB,
      (D.psi3_contDiff.differentiable (by norm_num) x).hasDerivAt,
      (D.h2_contDiff.differentiable (by norm_num) x).hasDerivAt]
  have hbd : ∀ i, ∃ M, ∀ x ∈ Ioo xIR0 xOR1, x ∉ B → |EIJoin.fP' D S α i x| ≤ M := by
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
    · exact EIJoin.bdd_of_cont cs'
    · exact EIJoin.bdd_of_cont ch'
  obtain ⟨K, hK⟩ := EIJoin.comp_deriv_bdd (EIJoin.fP D S α) (EIJoin.fP' D S α) hc hG hd hbd
  exact ⟨K, fun x hx hB => by rw [(hK x hx hB).1.deriv]; exact (hK x hx hB).2⟩

theorem ii_W_zphiF_sq (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (hr : EIReg D B w) :
    IntervalIntegrable (fun x => wW x * |zeta x * deriv (PhiF S D α) x| ^ 2) volume xIR0 xOR1 := by
  obtain ⟨K, hK⟩ := phiF_bdd hT hA hb hr
  have i2 : IntervalIntegrable (fun x => deriv (PhiF S D α) x ^ 2) volume xIR0 xOR1 := by
    refine EI.intervalIntegrable_of_bdd_off (M := K ^ 2) hab0 ((measurable_deriv _).pow_const 2)
      (insert xIR0 (insert xOR1 B)) fun x hx hxB => ?_
    have ha : x ≠ xIR0 := fun h => hxB (by simp [h])
    have hb' : x ≠ xOR1 := fun h => hxB (by simp [h])
    have hB : x ∉ B := fun h => hxB (by simp [h])
    have hxo : x ∈ Ioo xIR0 xOR1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm ha), lt_of_le_of_ne hx.2 hb'⟩
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hK x hxo hB) 2
  have cz := EIMod.contDiff_zeta.continuous
  have h := i2.continuousOn_mul (g := fun x => wW x * zeta x ^ 2)
    (by rw [uIcc_of_le hab0]; have := continuous_wW; fun_prop)
  convert h using 1; funext x; rw [sq_abs]; ring

theorem t7L2 (hW : NumEIW S C) (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (hr : EIReg D B w) :
    ∫ x in xIR0..xOR1, wW x * D2v w x * (zeta x * deriv (PhiF S D α) x) ≤ DV C (normsOf S w) * FnWd C |α| := by
  have h := pairD2_W hW hA hr le_rfl hab0 le_rfl (F := fun x => zeta x * deriv (PhiF S D α) x)
    (ii_W_zphiF_sq hT hA hb hr) (fun x _ => le_refl _)
  rw [EI.wl2_abs] at h
  have hFN : wl2 wW xIR0 xOR1 (fun x => zeta x * deriv (PhiF S D α) x) ≤ FnWd C |α| := by
    have := hT.FNWd α hb.Ba
    unfold FnWd; rw [sq_abs]; exact this
  have hDV : 0 ≤ DV C (normsOf S w) := (wl2_nonneg _ _ _ _).trans (wl2_D2v_le hW hA hr)
  exact h.trans (mul_le_mul_of_nonneg_left hFN hDV)

/-! ### `T₁₀`, `T₁₁`, `T₁₂` (global parts) -/

theorem wl2_t10 (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (a b : ℝ) :
    wl2 wW xIR0 xOR1 (EIMod.t10 S D α a b) ≤ √(a ^ 2 + b ^ 2) * (C.NAB * |α|) := by
  have hab := EIMod.xIR0_le_xOR1'
  have := EIMod.contDiff_zeta.continuous
  have cA := EIMod.contOn_A1u0' hT hA hb; have cB := EIMod.contOn_B1u0' hT hA hb
  have hN := hT.NAB α (hb.Ba.trans (by norm_num))
  have e : EIMod.t10 S D α a b = fun x => a * (zeta x * deriv (EIMod.A1u0 S D α) x)
      + b * (zeta x * deriv (EIMod.B1u0 S D α) x) := by
    funext x; unfold EIMod.t10; ring
  rw [e]
  exact EIMod.wl2_ab_le hab EIMod.wW_nonneg_on EIMod.contOn_wW (by fun_prop) (by fun_prop) hN

theorem wl2_t11 (hT : NumEIT S D B C) (a b β : ℝ) :
    wl2 wW xIR0 xOR1 (EIMod.t11 S D α a b β)
      ≤ |β| * (C.NP3 + 2 * |α| * C.NH2) + √(a ^ 2 + b ^ 2) * C.NP12 := by
  have hab := EIMod.xIR0_le_xOR1'
  have := EIMod.contDiff_zeta.continuous; have := EIMod.continuous_dpsi3 D; have := EIMod.continuous_dh2 D
  have := EIMod.continuous_dp S; have := EIMod.continuous_dpsi2 S; have := continuous_wW
  set P3 : ℝ → ℝ := fun x => zeta x * deriv D.psi3 x
  set H2 : ℝ → ℝ := fun x => zeta x * deriv D.h2 x
  set G : ℝ → ℝ := fun x => P3 x + 2 * α * H2 x
  set F1 : ℝ → ℝ := fun x => -β * G x
  set F2 : ℝ → ℝ := fun x => -a * (zeta x * deriv S.p x) + -b * (zeta x * deriv (psi2 S) x)
  have cP3 : ContinuousOn P3 EIMod.II := by fun_prop
  have cH2 : ContinuousOn H2 EIMod.II := by fun_prop
  have cG : ContinuousOn G EIMod.II := by fun_prop
  have cF1 : ContinuousOn F1 EIMod.II := by fun_prop
  have cF2 : ContinuousOn F2 EIMod.II := by fun_prop
  have ii : ∀ {h : ℝ → ℝ}, ContinuousOn h EIMod.II → IntervalIntegrable h volume xIR0 xOR1 :=
    fun hh => hh.intervalIntegrable_of_Icc hab
  have e : EIMod.t11 S D α a b β = fun x => F1 x + F2 x := by
    funext x; simp only [EIMod.t11, F1, F2, G, P3, H2]; ring
  rw [e]
  have hM := wl2_add_le hab EIMod.wW_nonneg_on (ii_W_sq_of_continuousOn hab EIMod.contOn_wW cF1)
    (ii_W_sq_of_continuousOn hab EIMod.contOn_wW cF2) (ii (by fun_prop))
  have h1 : wl2 wW xIR0 xOR1 F1 ≤ |β| * (C.NP3 + 2 * |α| * C.NH2) := by
    have e1 : F1 = fun x => -β * G x := rfl
    rw [e1, wl2_const_mul, abs_neg]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hG := wl2_add_le (f := P3) (g := fun x => 2 * α * H2 x) hab EIMod.wW_nonneg_on
      (ii_W_sq_of_continuousOn hab EIMod.contOn_wW cP3) (ii_W_sq_of_continuousOn hab EIMod.contOn_wW (by fun_prop))
      (ii (by fun_prop))
    rw [wl2_const_mul] at hG
    have hP : wl2 wW xIR0 xOR1 P3 ≤ C.NP3 := hT.NP3
    have hH : wl2 wW xIR0 xOR1 H2 ≤ C.NH2 := hT.NH2
    have : |2 * α| = 2 * |α| := by rw [abs_mul, abs_two]
    rw [this] at hG
    have hH' : 2 * |α| * wl2 wW xIR0 xOR1 H2 ≤ 2 * |α| * C.NH2 :=
      mul_le_mul_of_nonneg_left hH (by positivity)
    exact hG.trans (by linarith)
  have h2 : wl2 wW xIR0 xOR1 F2 ≤ √(a ^ 2 + b ^ 2) * C.NP12 := by
    have := EIMod.wl2_ab_le (a := -a) (b := -b) hab EIMod.wW_nonneg_on EIMod.contOn_wW
      (f := fun x => zeta x * deriv S.p x) (g := fun x => zeta x * deriv (psi2 S) x) (by fun_prop)
      (by fun_prop) hT.NP12
    rwa [neg_sq, neg_sq] at this
  linarith

/-- The global part `κ_Av + κ_Bv′ + κ_Cv` of `T₁₂`. -/
def g12 (S : Shrinker) (D : SlowData) (α : ℝ) (w : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  EIMod.kA S D α w a b x * vOf w x + EIMod.kB S D α w a b x * deriv (vOf w) x + EIMod.kC S D α w a b x * vOf w x

theorem wl2_g12 (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (hr : EIReg D B w) (a b : ℝ) :
    wl2 wW xIR0 xOR1 (g12 S D α w a b)
      ≤ √(a ^ 2 + b ^ 2) * max (max C.ZA_DQ1 C.ZB_DQ1) C.IR_DQ1 * (normsOf S w).V0
        + √(a ^ 2 + b ^ 2) * max (max C.ZA_DQ0 C.ZB_DQ0) C.IR_DQ0 * (normsOf S w).V1
        + √(a ^ 2 + b ^ 2) * max (max C.ZA_EA0 C.ZB_EA0) C.IR_EA0 * (normsOf S w).V0 := by
  have hab := EIMod.xIR0_le_xOR1'
  set s := √(a ^ 2 + b ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have cv := EIMod.cOw (EIMod.v_contOn hr); have cv1 := EIMod.cOw (EIMod.v1_contOn hr)
  have cW := EIMod.contOn_wW
  have cA : ContinuousOn (EIMod.kA S D α w a b) EIMod.II := by
    have := EIMod.contOn_dQ1x hT hA hb hr; have := EIMod.contOn_dC1x hT hA hb hr; unfold EIMod.kA; fun_prop
  have cB : ContinuousOn (EIMod.kB S D α w a b) EIMod.II := by
    have := EIMod.contOn_dQf hT hA hb hr; have := EIMod.contOn_dCf hT hA hb hr; unfold EIMod.kB; fun_prop
  have cC : ContinuousOn (EIMod.kC S D α w a b) EIMod.II := by
    have := EIMod.contOn_EAf hT hA hb hr; have := EIMod.contOn_EBf hT hA hb hr; unfold EIMod.kC; fun_prop
  have hA1 : ∀ x ∈ EIMod.II, |EIMod.kA S D α w a b x| ≤ s * max (max C.ZA_DQ1 C.ZB_DQ1) C.IR_DQ1 := by
    intro x hx
    refine EIMod.abs_ab_le ?_
    rw [← EIMod.atDQ1_eq]
    refine EIMod.zoneG (X := fun x => atDQ1 S D α x (w x) (deriv w x))
      (fun x hx => hT.IR_DQ1 x hx α _ _ (EIMod.boxIR_of hb hx))
      (fun x hx => hT.ZA_DQ1 x hx α _ _ (EIMod.boxF_of hb ⟨hx.1, hx.2.trans (by norm_num [xOR1])⟩))
      (fun x hx => hT.ZB_DQ1 x hx α _ _ (EIMod.boxF_of hb ⟨(by norm_num [xIR1] : xIR1 ≤ 34.25).trans hx.1, hx.2⟩))
      x hx
  have hB1 : ∀ x ∈ EIMod.II, |EIMod.kB S D α w a b x| ≤ s * max (max C.ZA_DQ0 C.ZB_DQ0) C.IR_DQ0 := by
    intro x hx
    refine EIMod.abs_ab_le ?_
    rw [← EIMod.atDQ0_eq]
    refine EIMod.zoneG (X := fun x => atDQ0 S D α x (w x))
      (fun x hx => hT.IR_DQ0 x hx α _ _ (EIMod.boxIR_of hb hx))
      (fun x hx => hT.ZA_DQ0 x hx α _ _ (EIMod.boxF_of hb ⟨hx.1, hx.2.trans (by norm_num [xOR1])⟩))
      (fun x hx => hT.ZB_DQ0 x hx α _ _ (EIMod.boxF_of hb ⟨(by norm_num [xIR1] : xIR1 ≤ 34.25).trans hx.1, hx.2⟩))
      x hx
  have hC1 : ∀ x ∈ EIMod.II, |EIMod.kC S D α w a b x| ≤ s * max (max C.ZA_EA0 C.ZB_EA0) C.IR_EA0 := by
    intro x hx
    refine EIMod.abs_ab_le ?_
    rw [← EIMod.atEA0_eq]
    refine EIMod.zoneG (X := fun x => atEA0 S D α x (w x))
      (fun x hx => hT.IR_EA0 x hx α _ _ (EIMod.boxIR_of hb hx))
      (fun x hx => hT.ZA_EA0 x hx α _ _ (EIMod.boxF_of hb ⟨hx.1, hx.2.trans (by norm_num [xOR1])⟩))
      (fun x hx => hT.ZB_EA0 x hx α _ _ (EIMod.boxF_of hb ⟨(by norm_num [xIR1] : xIR1 ≤ 34.25).trans hx.1, hx.2⟩))
      x hx
  have k1 : 0 ≤ s * max (max C.ZA_DQ1 C.ZB_DQ1) C.IR_DQ1 := (abs_nonneg _).trans (hA1 xIR0 ⟨le_rfl, hab⟩)
  have k2 : 0 ≤ s * max (max C.ZA_DQ0 C.ZB_DQ0) C.IR_DQ0 := (abs_nonneg _).trans (hB1 xIR0 ⟨le_rfl, hab⟩)
  have k3 : 0 ≤ s * max (max C.ZA_EA0 C.ZB_EA0) C.IR_EA0 := (abs_nonneg _).trans (hC1 xIR0 ⟨le_rfl, hab⟩)
  have W0 := EIMod.wW_nonneg_on
  have iv := ii_W_sq_of_continuousOn hab cW cv
  have iv1 := ii_W_sq_of_continuousOn hab cW cv1
  have n1 : wl2 wW xIR0 xOR1 (fun x => EIMod.kA S D α w a b x * vOf w x)
      ≤ s * max (max C.ZA_DQ1 C.ZB_DQ1) C.IR_DQ1 * wl2 wW xIR0 xOR1 (vOf w) :=
    wl2_le_mul_of_abs_le hab W0 k1 (fun x hx => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hA1 x hx) (abs_nonneg _))
      (ii_W_sq_of_continuousOn hab cW (cA.mul cv)) iv
  have n2 : wl2 wW xIR0 xOR1 (fun x => EIMod.kB S D α w a b x * deriv (vOf w) x)
      ≤ s * max (max C.ZA_DQ0 C.ZB_DQ0) C.IR_DQ0 * wl2 wW xIR0 xOR1 (deriv (vOf w)) :=
    wl2_le_mul_of_abs_le hab W0 k2 (fun x hx => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hB1 x hx) (abs_nonneg _))
      (ii_W_sq_of_continuousOn hab cW (cB.mul cv1)) iv1
  have n3 : wl2 wW xIR0 xOR1 (fun x => EIMod.kC S D α w a b x * vOf w x)
      ≤ s * max (max C.ZA_EA0 C.ZB_EA0) C.IR_EA0 * wl2 wW xIR0 xOR1 (vOf w) :=
    wl2_le_mul_of_abs_le hab W0 k3 (fun x hx => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hC1 x hx) (abs_nonneg _))
      (ii_W_sq_of_continuousOn hab cW (cC.mul cv)) iv
  have m1 := EI.wl2_add_le_c (f := fun x => EIMod.kA S D α w a b x * vOf w x
      + EIMod.kB S D α w a b x * deriv (vOf w) x) (g := fun x => EIMod.kC S D α w a b x * vOf w x) hab W0 cW
    (by fun_prop) (by fun_prop)
  have m2 := EI.wl2_add_le_c (f := fun x => EIMod.kA S D α w a b x * vOf w x)
    (g := fun x => EIMod.kB S D α w a b x * deriv (vOf w) x) hab W0 cW (by fun_prop) (by fun_prop)
  have e : g12 S D α w a b = fun x => (EIMod.kA S D α w a b x * vOf w x
      + EIMod.kB S D α w a b x * deriv (vOf w) x) + EIMod.kC S D α w a b x * vOf w x := rfl
  rw [e, EIMod.V0_eq, EIMod.V1_eq]
  linarith

/-! ### `T₉` and `κ_Dw` on IR -/

theorem t9kD_pt_IR (hW : NumEIW S C) (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (a b : ℝ)
    {x : ℝ} (hx : x ∈ Icc xIR0 xIR1) :
    √(wW x) * |EIMod.t9 S D α a b w x + EIMod.kD S D α w a b x * w x|
      ≤ √(rho x) * (√(a ^ 2 + b ^ 2) * C.TC2 * C.QUF * |deriv w x|
          + C.RWR * (√(a ^ 2 + b ^ 2) * C.IR_EA1) * |w x|) := by
  set s := √(a ^ 2 + b ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  obtain ⟨-, hkU1, hQUF, -⟩ := hA
  have hku := hT.IR_kU x hx α (w x) 0 ⟨hb.Ba, (hb.Bb x hx).1, by norm_num⟩
  rw [atKU_eq] at hku
  have hal : 1 - C.IR_kU ≤ 1 - S.k x * uOf D α w x := by
    have := le_abs_self (S.k x * (u0 D α x + w x)); simp only [uOf]; linarith
  have hpos : 0 < 1 - C.IR_kU := by linarith
  have hal0 : 0 < 1 - S.k x * uOf D α w x := hpos.trans_le hal
  have hQ : (1 - S.k x * uOf D α w x)⁻¹ ≤ C.QUF := (inv_anti₀ hpos hal).trans hQUF
  set r := sqWR x
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  -- `T₉`
  have h9 : r * |EIMod.t9 S D α a b w x| ≤ s * C.TC2 * C.QUF * |deriv w x| := by
    have hdot : |a * S.q x + b * cosTh S x| ≤ s * √(S.q x ^ 2 + 1) := by
      refine (EIMod.abs_dot_le a b _ _).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hs0)
      have : cosTh S x ^ 2 ≤ 1 := by
        have := EIMod.abs_cosTh_le S x; rw [← sq_abs]; nlinarith [abs_nonneg (cosTh S x)]
      linarith
    have e : EIMod.t9 S D α a b w x
        = -(zj 1 x * deriv w x * (a * S.q x + b * cosTh S x)) * (1 - S.k x * uOf D α w x)⁻¹ := by
      unfold EIMod.t9 EIMod.T9f; field_simp
    have hTC := hW.TC2 x hx
    rw [e, abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hal0)]
    have hai : 0 ≤ (1 - S.k x * uOf D α w x)⁻¹ := (inv_pos.2 hal0).le
    calc r * (|zj 1 x| * |deriv w x| * |a * S.q x + b * cosTh S x| * (1 - S.k x * uOf D α w x)⁻¹)
        ≤ r * (|zj 1 x| * |deriv w x| * (s * √(S.q x ^ 2 + 1)) * C.QUF) := by gcongr
      _ = s * (√(S.q x ^ 2 + 1) * |zj 1 x| * r) * C.QUF * |deriv w x| := by ring
      _ ≤ s * C.TC2 * C.QUF * |deriv w x| := by
          have hQ0 : 0 ≤ C.QUF := hai.trans hQ
          gcongr
  -- `κ_D w`
  have hD : |EIMod.kD S D α w a b x| ≤ s * C.IR_EA1 := by
    unfold EIMod.kD
    rw [abs_mul]
    have h1 := EIMod.abs_dot_le a b (EIMod.EA1x S D α w x) (EIMod.EB1x S D α w x)
    have h2 := hT.IR_EA1 x hx α _ _ (EIMod.boxIR_of hb hx)
    rw [EIMod.atEA1_eq] at h2
    calc |zeta x| * |a * EIMod.EA1x S D α w x + b * EIMod.EB1x S D α w x| ≤ 1 * (s * C.IR_EA1) :=
          mul_le_mul (EIMod.abs_zeta_le x) (h1.trans (mul_le_mul_of_nonneg_left h2 hs0)) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hRW : r ≤ C.RWR := hW.RWR x hx
  have hDw : r * |EIMod.kD S D α w a b x * w x| ≤ C.RWR * (s * C.IR_EA1) * |w x| := by
    rw [abs_mul]
    calc r * (|EIMod.kD S D α w a b x| * |w x|) ≤ C.RWR * ((s * C.IR_EA1) * |w x|) :=
          mul_le_mul hRW (mul_le_mul_of_nonneg_right hD (abs_nonneg _)) (by positivity) (hr0.trans hRW)
      _ = _ := by ring
  rw [EI.sqrt_wW_eq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  calc r * |EIMod.t9 S D α a b w x + EIMod.kD S D α w a b x * w x|
      ≤ r * |EIMod.t9 S D α a b w x| + r * |EIMod.kD S D α w a b x * w x| := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hr0
    _ ≤ _ := add_le_add h9 hDw

theorem t9kD_IR (hW : NumEIW S C) (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (hr : EIReg D B w)
    (hσ0 : -2.25 ≤ S.sigmaTip) (hσ1 : S.sigmaTip ≤ -2.249) (a b : ℝ) :
    ∫ x in xIR0..xIR1, wW x * D2v w x * (EIMod.t9 S D α a b w x + EIMod.kD S D α w a b x * w x)
      ≤ DV C (normsOf S w) * (√(a ^ 2 + b ^ 2) * C.TC2 * C.QUF * (normsOf S w).W1
          + C.RWR * (√(a ^ 2 + b ^ 2) * C.IR_EA1) * (normsOf S w).A) := by
  set s := √(a ^ 2 + b ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have h1 := EIMod.xIR0_le_xIR1
  have sIR : Icc xIR0 xIR1 ⊆ Ow := (Icc_subset_Icc le_rfl (EIMod.xIR1_le_xOR0.trans EIMod.xOR0_le_xOR1)).trans
    EIMod.Icc_sub_Ow
  have cw := (EIMod.w_contOn hr).mono sIR
  have cg := (EIMod.w1_contOn hr).mono sIR
  have hx0 : xIR0 ∈ Icc xIR0 xIR1 := ⟨le_rfl, h1⟩
  have hTC : 0 ≤ C.TC2 :=
    le_trans (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (Real.sqrt_nonneg _)) (hW.TC2 xIR0 hx0)
  have hkU1 := hA.2.1; have hQUF := hA.2.2.1
  have hQ0 : 0 ≤ C.QUF := (inv_pos.2 (sub_pos.2 hkU1)).le.trans hQUF
  have hRW : 0 ≤ C.RWR := (Real.sqrt_nonneg _).trans (hW.RWR xIR0 hx0)
  have hEA : 0 ≤ C.IR_EA1 := (Real.sqrt_nonneg _).trans ((EIMod.atEA1_eq S D α w xIR0).symm.le.trans
    (hT.IR_EA1 xIR0 hx0 α _ _ (EIMod.boxIR_of hb hx0)))
  have k1 : 0 ≤ s * C.TC2 * C.QUF := by positivity
  have k2 : 0 ≤ C.RWR * (s * C.IR_EA1) := by positivity
  have hG : ContinuousOn (fun x => s * C.TC2 * C.QUF * |deriv w x| + C.RWR * (s * C.IR_EA1) * |w x|)
      (Icc xIR0 xIR1) := by fun_prop
  have h := pairD2_rho hW hA hr le_rfl h1 (by norm_num [xIR1, xOR1]) hG
    (fun x hx => t9kD_pt_IR hW hT hA hb a b hx)
  have r0 : ∀ x ∈ Icc xIR0 xIR1, 0 ≤ rho x := fun x _ => (rho_pos x).le
  have cr := EI.continuous_rhoL0.continuousOn (s := Icc xIR0 xIR1)
  have hm := EI.wl2_add_le_c (f := fun x => s * C.TC2 * C.QUF * |deriv w x|)
    (g := fun x => C.RWR * (s * C.IR_EA1) * |w x|) h1 r0 cr (by fun_prop) (by fun_prop)
  rw [EI.wl2_cabs k1, EI.wl2_cabs k2] at hm
  have hg1 : wl2 rho xIR0 xIR1 (deriv w) ≤ (normsOf S w).W1 := by
    unfold wl2; exact Real.sqrt_le_sqrt (EIMod.rhoIR_g_le hr hσ0 hσ1)
  have hw0 := EIMod.wl2_rhoIR_w_le hr hσ0 hσ1
  have hDV : 0 ≤ DV C (normsOf S w) := (wl2_nonneg _ _ _ _).trans (wl2_D2v_le hW hA hr)
  refine h.trans (mul_le_mul_of_nonneg_left (hm.trans ?_) hDV)
  have := mul_le_mul_of_nonneg_left hg1 k1
  have := mul_le_mul_of_nonneg_left hw0 k2
  linarith

end

end CWFlow.Hairclip.EIMod.L2
