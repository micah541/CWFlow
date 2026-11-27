import CWFlow.Hairclip.EI.ModT7
import CWFlow.Hairclip.EI.ModT12

/-!
# WP-21b, part 10: the modulation terms `T₇–T₁₂` at level 0, assembled, and the `L` list

`ei_lemma_v4c_v44.tex:136–140` (items (viii)–(ix)); verifier `rhs_iv.py:166–168` (the `T₈–T₁₂` summands of `I₀`)
and `L_list` (`rhs_iv.py:104–117`, level-0 entries = `EIS.L0`).

`mod_level0`: for the state of the `E_I` lemma, with the modulation interface `ModBounds`
(`|(a, b)| ≤ AB = AB_x + AB_c`, `|β| ≤ BT_x + BT_c`),

`⟨v, ζΦ_F′⟩_W + ⟨v, ζM′⟩_W ≤ I0modB + L₀ + ∫_{57}^{60} W v·orMod`,

where `I0modB` is verbatim the `T₈–T₁₂` part of `EIS.I0` (the same expression as WP-21a's `EI.I0mod`), `L₀ = EIS.L0`
(the `F_{nW}` entry is `T₇`; the `AB_c`, `BT_c` entries are the `α`-only parts of `T₁₀`, `T₁₁`), and `orMod` is the
modulation part `−ζ′(aQ_u + bC_u)g + ζ(aE_A′ + bE_B′)w` of the `K₀^OR` integrand `EIS.orRest` (`orRest_split`).

The two pairings are kept apart: `⟨v, ζM′⟩_W` is a true integral (all of `t8 … t12` are continuous), while for
`⟨v, ζΦ_F′⟩_W` the integrability of `ζΦ_F′` is not proved (`ModT7.lean`; the bound holds in either case).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EIMod

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS

/-- The `T₈–T₁₂` summands of `I₀` (`ei:103`; `rhs_iv.py:166–168`), verbatim from `EIS.I0`. -/
def I0modB (C : EIC) (al : ℝ) (N : EINorms) (P : EISup) : ℝ :=
  AB C al N P * C.T0 * N.V0 ^ 2 + AB C al N P * C.TC0 * C.QUF * N.W1 ^ 2 + ABx C al N P * al * C.NAB * N.V0
  + BTx C al N P * np3 C al * N.V0 + ABx C al N P * C.NP12 * N.V0
  + AB C al N P * (max (max C.ZA_DQ0 C.ZB_DQ0) C.IR_DQ0 * (N.V0 * N.V1)
      + max (max C.ZA_DQ1 C.ZB_DQ1) C.IR_DQ1 * N.V0 ^ 2)
  + AB C al N P * N.V0 * EAt C N P

/-- The modulation part of the `K₀^OR` integrand `EIS.orRest`: `−ζ′(aQ_u + bC_u)g + ζ(aE_A′ + bE_B′)w`. -/
def orMod (S : Shrinker) (D : SlowData) (α a b : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(zj 1 x * (a * Qu S D α w x + b * Cu S D α w x) * gj w 0 x)
    + zeta x * (a * deriv (EAx S D α w) x + b * deriv (EBx S D α w) x) * w x

theorem orRest_split (S : Shrinker) (D : SlowData) (α a b : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    orRest S D α a b w x
      = (-commG S w x - cAt S D α w x * K4 w x - deriv (cAt S D α w) x * K3 w x + zeta x * c0x' S x * w x)
        + orMod S D α a b w x := by
  unfold orRest orMod; ring

section derivEA

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {α : ℝ} {w : ℝ → ℝ}

theorem hasDerivAt_den (hr : EIReg D B w) {x : ℝ} (hx : x ∈ Ow) :
    HasDerivAt (fun y => (1 - S.k y * uOf D α w y) * (1 - S.k y * u0 D α y))
      ((-(S.m x * uOf D α w x + S.k x * U1x D α w x)) * (1 - S.k x * u0 D α x)
        + (1 - S.k x * uOf D α w x) * (-(S.m x * u0 D α x + S.k x * deriv (u0 D α) x))) x := by
  have hA' : HasDerivAt (fun y => 1 - S.k y * uOf D α w y) (-(S.m x * uOf D α w x + S.k x * U1x D α w x)) x :=
    (((Fr.hasDerivAt_k S x).mul (uOf_hasDerivAt hr hx)).const_sub 1).congr_deriv (by ring)
  have hB' : HasDerivAt (fun y => 1 - S.k y * u0 D α y) (-(S.m x * u0 D α x + S.k x * deriv (u0 D α) x)) x :=
    (((Fr.hasDerivAt_k S x).mul (u0_hasDerivAt D α x)).const_sub 1).congr_deriv (by ring)
  exact hA'.mul hB'

/-- `E_A′ = DEA` along `x` (the zone-table form is the true derivative of `x ↦ E_A(x)`). -/
theorem hasDerivAt_EAx (hr : EIReg D B w) {x : ℝ} (hx : x ∈ Ow) (hal : 1 - S.k x * uOf D α w x ≠ 0)
    (hal0 : 1 - S.k x * u0 D α x ≠ 0) : HasDerivAt (EAx S D α w) (EA1x S D α w x) x := by
  have hN := ((u01_hasDerivAt D α x).mul (Fr.hasDerivAt_q S x)).mul (Fr.hasDerivAt_k S x)
  have h := hN.div (hasDerivAt_den (S := S) (α := α) hr hx) (mul_ne_zero hal hal0)
  have e : EAx S D α w = fun y => deriv (u0 D α) y * S.q y * S.k y
      / ((1 - S.k y * uOf D α w y) * (1 - S.k y * u0 D α y)) := by
    funext y; rfl
  rw [e]
  refine h.congr_deriv ?_
  have hal' : 1 - S.k x * U0x D α w x ≠ 0 := hal
  unfold EA1x
  rw [DEA_eq hal' hal0]
  unfold DEAc
  simp only [Pi.mul_apply, U0x, U1x, uOf] at hal ⊢
  field_simp
  ring

/-- `E_B′ = DEB` along `x`. -/
theorem hasDerivAt_EBx (hr : EIReg D B w) {x : ℝ} (hx : x ∈ Ow) (hal : 1 - S.k x * uOf D α w x ≠ 0)
    (hal0 : 1 - S.k x * u0 D α x ≠ 0) : HasDerivAt (EBx S D α w) (EB1x S D α w x) x := by
  have hN := ((u01_hasDerivAt D α x).mul (Fr.hasDerivAt_k S x)).mul (hasDerivAt_cosTh S x)
  have h := hN.div (hasDerivAt_den (S := S) (α := α) hr hx) (mul_ne_zero hal hal0)
  have e : EBx S D α w = fun y => deriv (u0 D α) y * S.k y * cosTh S y
      / ((1 - S.k y * uOf D α w y) * (1 - S.k y * u0 D α y)) := by
    funext y; rfl
  rw [e]
  refine h.congr_deriv ?_
  have hal' : 1 - S.k x * U0x D α w x ≠ 0 := hal
  unfold EB1x
  rw [DEB_eq hal' hal0]
  unfold DEBc
  simp only [Pi.mul_apply, U0x, U1x, uOf] at hal ⊢
  field_simp
  ring

end derivEA

section assemble

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : EIC} {α : ℝ} {w : ℝ → ℝ} {P : EISup}

/-- On OR, the kept parts of `T₉` and `T₁₂` are the integrand `orMod`. -/
theorem or_kept_eq (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (hr : EIReg D B w) (a b : ℝ) :
    (∫ x in xOR0..xOR1, wW x * vOf w x * t9 S D α a b w x)
        + (∫ x in xOR0..xOR1, wW x * vOf w x * (kD S D α w a b x * w x))
      = ∫ x in xOR0..xOR1, wW x * vOf w x * orMod S D α a b w x := by
  have hII : Icc xOR0 xOR1 ⊆ II := Icc_subset_Icc (xIR0_le_xIR1.trans xIR1_le_xOR0) le_rfl
  have cv := cOw (v_contOn hr); have cw := cOw (w_contOn hr); have cW := contOn_wW
  have c9 := contOn_t9 hT hA hb hr a b
  have cD : ContinuousOn (kD S D α w a b) II := by
    have := contDiff_zeta.continuous
    have := contOn_EA1x hT hA hb hr; have := contOn_EB1x hT hA hb hr
    unfold kD; fun_prop
  have i9 : IntervalIntegrable (fun x => wW x * vOf w x * t9 S D α a b w x) volume xOR0 xOR1 :=
    ContinuousOn.intervalIntegrable_of_Icc xOR0_le_xOR1 ((by fun_prop : ContinuousOn
      (fun x => wW x * vOf w x * t9 S D α a b w x) II).mono hII)
  have i12 : IntervalIntegrable (fun x => wW x * vOf w x * (kD S D α w a b x * w x)) volume xOR0 xOR1 :=
    ContinuousOn.intervalIntegrable_of_Icc xOR0_le_xOR1 ((by fun_prop : ContinuousOn
      (fun x => wW x * vOf w x * (kD S D α w a b x * w x)) II).mono hII)
  rw [← intervalIntegral.integral_add i9 i12]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le xOR0_le_xOR1] at hx
  have hxI := hII hx
  have hO := Icc_sub_Ow hxI
  have hal := al_ne hT hA hb hxI
  have hal0 := al0_ne (w := w) hT hA hb hxI
  rw [orMod, (hasDerivAt_EAx hr hO hal hal0).deriv, (hasDerivAt_EBx hr hO hal hal0).deriv]
  unfold t9 T9f kD Qu Cu gj
  rw [zero_add, iteratedDeriv_one]
  ring

/-- **`T₇–T₁₂`, level 0, assembled** (`ei:136–140`): with `|(a, b)| ≤ AB`, `|β| ≤ BT_x + BT_c`,
`⟨v, ζΦ_F′⟩_W + ⟨v, ζM′⟩_W ≤ I0modB + L₀ + ∫_{57}^{60} W v·orMod`. -/
theorem mod_level0 (hW : NumEIW S C) (hT : NumEIT S D B C) (hA : EIArith C)
    (hσ0 : -2.25 ≤ S.sigmaTip) (hσ1 : S.sigmaTip ≤ -2.249) (a b β : ℝ)
    (hr : EIReg D B w) (hs : SupHyp w P) (hb : EIBox S α w)
    (hM : ModBounds C α a b β (normsOf S w) P) :
    (∫ x in xIR0..xOR1, wW x * vOf w x * (zeta x * deriv (PhiF S D α) x))
        + (∫ x in xIR0..xOR1, wW x * vOf w x * (zeta x * deriv (MAt S D α a b β (uOf D α w)) x))
      ≤ I0modB C |α| (normsOf S w) P + L0 C |α| (normsOf S w)
        + ∫ x in xOR0..xOR1, wW x * vOf w x * orMod S D α a b w x := by
  have hab := xIR0_le_xOR1'
  -- the split `ζM′ = t8 + … + t12`
  have cv := cOw (v_contOn hr); have cW := contOn_wW
  have c8 := contOn_t8 (S := S) hr a b; have c9 := contOn_t9 hT hA hb hr a b
  have c10 := contOn_t10 (w := w) hT hA hb a b; have c11 := contOn_t11 (S := S) (D := D) (α := α) a b β
  have c12 := contOn_t12 hT hA hb hr a b
  have i8 : IntervalIntegrable (fun x => wW x * vOf w x * t8 S a b w x) volume xIR0 xOR1 :=
    ContinuousOn.intervalIntegrable_of_Icc hab (by fun_prop)
  have i9 : IntervalIntegrable (fun x => wW x * vOf w x * t9 S D α a b w x) volume xIR0 xOR1 :=
    ContinuousOn.intervalIntegrable_of_Icc hab (by fun_prop)
  have i10 : IntervalIntegrable (fun x => wW x * vOf w x * t10 S D α a b x) volume xIR0 xOR1 :=
    ContinuousOn.intervalIntegrable_of_Icc hab (by fun_prop)
  have i11 : IntervalIntegrable (fun x => wW x * vOf w x * t11 S D α a b β x) volume xIR0 xOR1 :=
    ContinuousOn.intervalIntegrable_of_Icc hab (by fun_prop)
  have i12 : IntervalIntegrable (fun x => wW x * vOf w x * t12 S D α a b w x) volume xIR0 xOR1 :=
    ContinuousOn.intervalIntegrable_of_Icc hab (by fun_prop)
  have hsplit : (∫ x in xIR0..xOR1, wW x * vOf w x * (zeta x * deriv (MAt S D α a b β (uOf D α w)) x))
      = (∫ x in xIR0..xOR1, wW x * vOf w x * t8 S a b w x) + (∫ x in xIR0..xOR1, wW x * vOf w x * t9 S D α a b w x)
        + (∫ x in xIR0..xOR1, wW x * vOf w x * t10 S D α a b x)
        + (∫ x in xIR0..xOR1, wW x * vOf w x * t11 S D α a b β x)
        + (∫ x in xIR0..xOR1, wW x * vOf w x * t12 S D α a b w x) := by
    rw [← intervalIntegral.integral_add i8 i9, ← intervalIntegral.integral_add (i8.add i9) i10,
      ← intervalIntegral.integral_add ((i8.add i9).add i10) i11,
      ← intervalIntegral.integral_add (((i8.add i9).add i10).add i11) i12]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    rw [mod_split hr hT hA hb a b β hx]
    ring
  -- the six bounds
  have b7 := t7_bound hW hT hA hb hr
  have b8 := t8_bound (D := D) (B := B) hW hr a b
  have b9 := t9_bound hW hT hA hb hr hσ0 hσ1 a b
  have b10 := t10_bound hT hA hb hr a b
  have b11 := t11_bound (α := α) hT hr a b β
  have b12 := t12_bound hT hW hA hb hr hs hσ0 hσ1 a b
  have hOR := or_kept_eq hT hA hb hr a b
  rw [← V0_eq S w] at b7 b8 b10 b11 b12
  rw [← V1_eq S w] at b7 b12
  -- signs of the constants
  obtain ⟨-, hkU, hQUF, -, -, -, -, -, -, hhEA1, hHEA1⟩ := hA
  have hx0 : xIR0 ∈ Icc xIR0 xOR1 := ⟨le_rfl, hab⟩
  have hx0' : xIR0 ∈ Icc xIR0 xIR1 := ⟨le_rfl, xIR0_le_xIR1⟩
  have hT0 : 0 ≤ C.T0 := (Real.sqrt_nonneg _).trans (hW.T0 xIR0 hx0)
  have hTC0 : 0 ≤ C.TC0 := by
    refine le_trans ?_ (hW.TC0 xIR0 hx0')
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (zeta_nonneg _)) (abs_nonneg _))
      (div_nonneg (wW_pos _).le (rho_pos _).le)
  have hQ : 0 ≤ C.QUF := (inv_pos.2 (sub_pos.2 hkU)).le.trans hQUF
  have hNAB : 0 ≤ C.NAB := by
    have h := (Real.sqrt_nonneg _).trans (hT.NAB 1e-3 (by norm_num [abs_of_pos]))
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1e-3)] at h
    linarith
  have hNP3 : 0 ≤ C.NP3 := (Real.sqrt_nonneg _).trans hT.NP3
  have hNH2 : 0 ≤ C.NH2 := (Real.sqrt_nonneg _).trans hT.NH2
  have hNP12 : 0 ≤ C.NP12 := (Real.sqrt_nonneg _).trans hT.NP12
  have hbox : BoxIR 0 0 0 := by unfold BoxIR; norm_num
  have hDQ0 : 0 ≤ max (max C.ZA_DQ0 C.ZB_DQ0) C.IR_DQ0 :=
    le_max_of_le_right ((Real.sqrt_nonneg _).trans (hT.IR_DQ0 xIR0 hx0' 0 0 0 hbox))
  have hDQ1 : 0 ≤ max (max C.ZA_DQ1 C.ZB_DQ1) C.IR_DQ1 :=
    le_max_of_le_right ((Real.sqrt_nonneg _).trans (hT.IR_DQ1 xIR0 hx0' 0 0 0 hbox))
  have hEA0 : 0 ≤ max (max C.ZA_EA0 C.ZB_EA0) C.IR_EA0 :=
    le_max_of_le_right ((Real.sqrt_nonneg _).trans (hT.IR_EA0 xIR0 hx0' 0 0 0 hbox))
  have hEA1 : 0 ≤ C.IR_EA1 := (Real.sqrt_nonneg _).trans (hT.IR_EA1 xIR0 hx0' 0 0 0 hbox)
  have hRWR : 0 ≤ C.RWR := (Real.sqrt_nonneg _).trans (hW.RWR xIR0 hx0')
  have hsw : 0 ≤ P.sw16 := (abs_nonneg _).trans hs.sw16
  set N := normsOf S w
  have hV0 : 0 ≤ N.V0 := by rw [V0_eq]; exact wl2_nonneg _ _ _ _
  have hV1 : 0 ≤ N.V1 := by rw [V1_eq]; exact wl2_nonneg _ _ _ _
  have hA0 : 0 ≤ N.A := Real.sqrt_nonneg _
  set s := √(a ^ 2 + b ^ 2)
  set al := |α|
  have hal : 0 ≤ al := abs_nonneg _
  -- the bracket multiplying `AB − |(a, b)|`
  set X := C.T0 * N.V0 ^ 2 + C.TC0 * C.QUF * N.W1 ^ 2 + al * C.NAB * N.V0 + C.NP12 * N.V0
      + (max (max C.ZA_DQ0 C.ZB_DQ0) C.IR_DQ0 * (N.V0 * N.V1) + max (max C.ZA_DQ1 C.ZB_DQ1) C.IR_DQ1 * N.V0 ^ 2)
      + N.V0 * EAt C N P with hX
  have hX0 : 0 ≤ X := by
    unfold EAt at hX
    rw [hX]
    have := mul_nonneg hhEA1 hsw
    have := mul_nonneg hRWR hEA1
    positivity
  have hnp : 0 ≤ np3 C al * N.V0 := mul_nonneg (by unfold np3; positivity) hV0
  have hk1 : 0 ≤ (AB C al N P - s) * X := mul_nonneg (sub_nonneg.2 hM.1) hX0
  have hk2 : 0 ≤ (BTx C al N P + BTc C al - |β|) * (np3 C al * N.V0) := mul_nonneg (sub_nonneg.2 hM.2) hnp
  have e : (I0modB C al N P + L0 C al N + ∫ x in xOR0..xOR1, wW x * vOf w x * orMod S D α a b w x)
      - (FnW C al * (N.V1 + C.KAP * N.V0) + s * C.T0 * N.V0 ^ 2
          + (s * C.TC0 * C.QUF * N.W1 ^ 2 + ∫ x in xOR0..xOR1, wW x * vOf w x * t9 S D α a b w x)
          + N.V0 * (s * (C.NAB * al)) + N.V0 * (|β| * (C.NP3 + 2 * al * C.NH2) + s * C.NP12)
          + (s * max (max C.ZA_DQ1 C.ZB_DQ1) C.IR_DQ1 * (N.V0 * N.V0)
            + s * max (max C.ZA_DQ0 C.ZB_DQ0) C.IR_DQ0 * (N.V0 * N.V1)
            + s * max (max C.ZA_EA0 C.ZB_EA0) C.IR_EA0 * (N.V0 * N.V0)
            + N.V0 * (s * C.IR_EA1 * (C.RWR * N.A))
            + N.V0 * (s * C.hEA1 * P.sw16 + s * C.HEA1 * N.V0)
            + ∫ x in xOR0..xOR1, wW x * vOf w x * (kD S D α w a b x * w x)))
      = (AB C al N P - s) * X + (BTx C al N P + BTc C al - |β|) * (np3 C al * N.V0) := by
    rw [← hOR, hX]
    unfold I0modB L0 AB EAt np3
    ring
  rw [hsplit]
  linarith [b7, b8, b9, b10, b11, b12, e, hk1, hk2]

end assemble

/-! ### Axiom check -/

/-- info: 'CWFlow.Hairclip.EIMod.mod_level0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mod_level0

/-- info: 'CWFlow.Hairclip.EIMod.or_kept_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms or_kept_eq

/-- info: 'CWFlow.Hairclip.EIMod.t7_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t7_bound

end CWFlow.Hairclip.EIMod
