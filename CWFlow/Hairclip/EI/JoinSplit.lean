import CWFlow.Hairclip.EI.JoinT123

/-!
# WP-21 join (level 0), part 3: the pointwise split of `ζ g_τ` and the zone bookkeeping

At `x ∈ (10.25, 60)` off `B` (`g = w′`, `v = ζg`, `v_τ = ζ(Lw + Φ_F + N + M)′`, `N = c w⁗ + N_low`):

`W v v_τ = W v L₁v − W v [L₁,ζ]g + W v ζc₀′w + W v (c′v‴ + c v⁗) − W v (c′K₃ + cK₄) + W v ζN_low′ + W v ζΦ_F′
  + W v ζM′`

(`(Lw)′ = L₁g + c₀′w`; `ζL₁g = L₁v − [L₁,ζ]g`; `ζ(c g‴)′ = (c v‴)′ − c′K₃ − cK₄`, `ei:63–71`). The pieces are
`pL, pC, p6, p3, p4, pN, pP, pM` below; each is interval integrable on `[10.25, 60]`. `pC`, `p4` vanish on `Z₁`;
on IR `pC` is K6's `T₂` integrand and `p4` the negative of WP-21a's `T₄` integrand; their OR parts and that of `p6`,
with WP-21b's `orMod`, make up `∫_{OR} W v orRest` (`EIS.K0OR`).
-/

open Set MeasureTheory intervalIntegral Filter Topology

noncomputable section

namespace CWFlow.Hairclip.EIJoin

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.K6 CWFlow.Hairclip.K6.NumK6

/-! ### Helpers -/

theorem integral_congr_off {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (E : Finset ℝ)
    (h : ∀ x ∈ Ioo a b, x ∉ E → f x = g x) : ∫ x in a..b, f x = ∫ x in a..b, g x := by
  refine intervalIntegral.integral_congr_ae ?_
  have hE : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ ((insert b E : Finset ℝ) : Set ℝ) :=
    (insert b E).finite_toSet.countable.ae_notMem volume
  filter_upwards [hE] with x hx hxI
  rw [uIoc_of_le hab] at hxI
  have hxb : x ≠ b := fun h => hx (by simp [h])
  have hxE : x ∉ E := fun h => hx (by simp [h])
  exact h x ⟨hxI.1, lt_of_le_of_ne hxI.2 hxb⟩ hxE

theorem ii_lin {g h u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (hh : ContinuousOn h (Icc a b)) (hu : IntervalIntegrable u volume a b) :
    IntervalIntegrable (fun x => g x + h x * u x) volume a b :=
  (hg.intervalIntegrable_of_Icc hab).add (hu.continuousOn_mul (by rwa [uIcc_of_le hab]))

theorem hab0 : xIR0 ≤ xOR1 := by norm_num [xIR0, xOR1]

theorem split3 {F : ℝ → ℝ} (hF : IntervalIntegrable F volume xIR0 xOR1) :
    ∫ x in xIR0..xOR1, F x
      = (∫ x in xIR0..xIR1, F x) + (∫ x in xIR1..xOR0, F x) + ∫ x in xOR0..xOR1, F x := by
  have h1 : IntervalIntegrable F volume xIR0 xIR1 := hF.mono_set (by
    rw [uIcc_of_le (by norm_num [xIR0, xIR1]), uIcc_of_le hab0]; exact Icc_subset_Icc le_rfl (by norm_num [xIR1, xOR1]))
  have h2 : IntervalIntegrable F volume xIR1 xOR0 := hF.mono_set (by
    rw [uIcc_of_le (by norm_num [xIR1, xOR0]), uIcc_of_le hab0]
    exact Icc_subset_Icc (by norm_num [xIR0, xIR1]) (by norm_num [xOR0, xOR1]))
  have h3 : IntervalIntegrable F volume xOR0 xOR1 := hF.mono_set (by
    rw [uIcc_of_le (by norm_num [xOR0, xOR1]), uIcc_of_le hab0]; exact Icc_subset_Icc (by norm_num [xIR0, xOR0]) le_rfl)
  rw [intervalIntegral.integral_add_adjacent_intervals h1 h2,
    intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3]

theorem split2 {F : ℝ → ℝ} (hF : IntervalIntegrable F volume xIR0 xOR1) :
    ∫ x in xIR0..xOR1, F x = (∫ x in xIR0..xOR0, F x) + ∫ x in xOR0..xOR1, F x := by
  have h1 : IntervalIntegrable F volume xIR0 xOR0 := hF.mono_set (by
    rw [uIcc_of_le (by norm_num [xIR0, xOR0]), uIcc_of_le hab0]; exact Icc_subset_Icc le_rfl (by norm_num [xOR0, xOR1]))
  have h3 : IntervalIntegrable F volume xOR0 xOR1 := hF.mono_set (by
    rw [uIcc_of_le (by norm_num [xOR0, xOR1]), uIcc_of_le hab0]; exact Icc_subset_Icc (by norm_num [xIR0, xOR0]) le_rfl)
  rw [intervalIntegral.integral_add_adjacent_intervals h1 h3]

theorem ii_OR {F : ℝ → ℝ} (hF : IntervalIntegrable F volume xIR0 xOR1) : IntervalIntegrable F volume xOR0 xOR1 :=
  hF.mono_set (by
    rw [uIcc_of_le (by norm_num [xOR0, xOR1]), uIcc_of_le hab0]; exact Icc_subset_Icc (by norm_num [xIR0, xOR0]) le_rfl)

/-! ### Cutoff jets on IR and `Z₁` -/

theorem iD_zP1 : iteratedDeriv 1 zP = zP1 := by
  rw [iteratedDeriv_one]; funext y; exact (hasDerivAt_zP y).deriv
theorem iD_zP2 : iteratedDeriv 2 zP = zP2 := by
  rw [iteratedDeriv_succ, iD_zP1]; funext y; exact (hasDerivAt_zP1 y).deriv
theorem iD_zP3 : iteratedDeriv 3 zP = zP3 := by
  rw [iteratedDeriv_succ, iD_zP2]; funext y; exact (hasDerivAt_zP2 y).deriv
theorem iD_zP4 : iteratedDeriv 4 zP = zP4 := by
  rw [iteratedDeriv_succ, iD_zP3]; funext y; exact (hasDerivAt_zP3 y).deriv

theorem zj_IR (j : ℕ) {x : ℝ} (hx : x ∈ Ioo xIR0 xIR1) : zj j x = iteratedDeriv j zP x := by
  have hev : zeta =ᶠ[𝓝 x] zP :=
    eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy => zeta_eq_zP (Ioo_subset_Icc_self hy)
  exact hev.iteratedDeriv_eq j

theorem zj_Z1all {x : ℝ} (hx : x ∈ Ioo xIR1 xOR0) : zj 1 x = 0 ∧ zj 2 x = 0 ∧ zj 3 x = 0 ∧ zj 4 x = 0 := by
  have hI := Ioo_subset_Icc_self hx
  refine ⟨EI.zj_Z1 le_rfl (by norm_num) hI, EI.zj_Z1 (by norm_num) (by norm_num) hI,
    EI.zj_Z1 (by norm_num) le_rfl hI, ?_⟩
  have hev : zj 3 =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy => EI.zj_Z1 (by norm_num) le_rfl (Ioo_subset_Icc_self hy)
  have e : zj 4 x = deriv (zj 3) x := by
    show iteratedDeriv 4 zeta x = deriv (iteratedDeriv 3 zeta) x; rw [iteratedDeriv_succ]
  rw [e, hev.deriv_eq]; simp

theorem zj4_ii {D : SlowData} {B : Finset ℝ} {w : ℝ → ℝ} (hr : EIReg D B w) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (zj 4) volume a b := by
  obtain ⟨Z, hZ⟩ := EI.zeta_jet_bound 4
  exact EI.intervalIntegrable_of_bdd_off hab (EI.measurable_iteratedDeriv_succ zeta 3) B
    fun x _ hB => hZ x (EI.reg_zetaReg hr hB)

/-! ### Leibniz for `v‴`, `v⁗` -/

section leib

variable {D : SlowData} {B : Finset ℝ} {w : ℝ → ℝ}

theorem v3_formula (hr : EIReg D B w) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 61) :
    iteratedDeriv 3 (vOf w) x = zeta x * iteratedDeriv 4 w x + 3 * (iteratedDeriv 1 zeta x * iteratedDeriv 3 w x)
      + 3 * (iteratedDeriv 2 zeta x * iteratedDeriv 2 w x) + iteratedDeriv 3 zeta x * iteratedDeriv 1 w x := by
  have h4 : ContDiffAt ℝ (3 + 1 : ℕ) w x := EI.reg_cd4 hr hx
  rw [EI.vOf_eq, iteratedDeriv_fun_mul (EI.contDiff_zeta.contDiffAt.of_le (by norm_num))
    (EI.contDiffAt_deriv_of_succ (by exact_mod_cast h4))]
  simp [Finset.sum_range_succ, ← iteratedDeriv_succ', Nat.choose]
  ring

theorem v4_formula (hr : EIReg D B w) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 61) (hB : x ∉ B) :
    iteratedDeriv 4 (vOf w) x = zeta x * iteratedDeriv 5 w x + 4 * (iteratedDeriv 1 zeta x * iteratedDeriv 4 w x)
      + 6 * (iteratedDeriv 2 zeta x * iteratedDeriv 3 w x) + 4 * (iteratedDeriv 3 zeta x * iteratedDeriv 2 w x)
      + iteratedDeriv 4 zeta x * iteratedDeriv 1 w x := by
  have h5 : ContDiffAt ℝ (4 + 1 : ℕ) w x := hr.w5 x hx hB
  rw [EI.vOf_eq, iteratedDeriv_fun_mul (EI.contDiffAt_zeta (EI.reg_zetaReg hr hB) 4)
    (EI.contDiffAt_deriv_of_succ (by exact_mod_cast h5))]
  simp [Finset.sum_range_succ, ← iteratedDeriv_succ', Nat.choose]
  ring

end leib

/-! ### The pieces -/

section pieces

variable (S : Shrinker) (D : SlowData) (α a b β : ℝ) (w : ℝ → ℝ)

/-- `W v L₁v` (`T₁`). -/
def pL (x : ℝ) : ℝ :=
  wW x * iteratedDeriv 0 (vOf w) x * L1Hair S x (iteratedDeriv 0 (vOf w) x) (iteratedDeriv 1 (vOf w) x)
    (iteratedDeriv 2 (vOf w) x) (iteratedDeriv 4 (vOf w) x)
/-- `W v [L₁, ζ]g` (`T₂`). -/
def pC (x : ℝ) : ℝ := wW x * vOf w x * commG S w x
/-- `W v ζc₀′w` (`T₆`). -/
def p6 (x : ℝ) : ℝ := wW x * vOf w x * (zeta x * c0x' S x * w x)
/-- `W v (c′v‴ + cv⁗)` (`T₃`). -/
def p3 (x : ℝ) : ℝ :=
  wW x * iteratedDeriv 0 (vOf w) x * (cS' S D α w x * iteratedDeriv 3 (vOf w) x + cAt S D α w x * iteratedDeriv 4 (vOf w) x)
/-- `W v (c′K₃ + cK₄)` (`T₄`). -/
def p4 (x : ℝ) : ℝ := wW x * vOf w x * (cS' S D α w x * K3 w x + cAt S D α w x * K4 w x)
/-- `W v ζN_low′` (`T₅`). -/
def pN (x : ℝ) : ℝ := wW x * vOf w x * (zeta x * deriv (NlowAt S D α w) x)
/-- `W v ζΦ_F′` (`T₇`). -/
def pP (x : ℝ) : ℝ := wW x * vOf w x * (zeta x * deriv (PhiF S D α) x)
/-- `W v ζM′` (`T₈–T₁₂`). -/
def pM (x : ℝ) : ℝ := wW x * vOf w x * (zeta x * deriv (MAt S D α a b β (uOf D α w)) x)

end pieces

section state

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : EIC} {α : ℝ} {w : ℝ → ℝ}

/-- **The pointwise split** at `x ∈ (10.25, 60) \ B`. -/
theorem pointwise (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (hr : EIReg D B w) (a b β : ℝ)
    {x : ℝ} (hx : x ∈ Ioo xIR0 xOR1) (hB : x ∉ B) :
    wW x * vOf w x * vtau S D α a b β w x
      = pL S w x - pC S w x + p6 S w x + p3 S D α w x - p4 S D α w x + pN S D α w x + pP S D α w x
        + pM S D α a b β w x := by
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
  have hcA := EI.hasDerivAt_cAt hr hO (coefC hT hA hb hxI).1
  have hNl := (nlow_reg hT hA hb hr).2.1 x hx hB
  have hN := ((hcA.mul hw4).add hNl).congr_of_eventuallyEq (f₁ := NAt S D α w)
    (Eventually.of_forall fun y => by rw [GraphOp.NAt_eq]; rfl)
  have hP := (phiF_reg hT hA hb hr).2.1 x hx hB
  have hM := (EIMod.hasDerivAt_MAt hr a b β hO (EIMod.al_ne hT hA hb hxI)).differentiableAt.hasDerivAt
  have hR : HasDerivAt (wRHS1 S D α a b β w) _ x := ((hL.add hP).add hN).add hM
  unfold vtau pL pC p6 p3 p4 pN pP pM
  rw [hR.deriv, EI.v1_formula hr hO, EI.v2_formula hr hO, v3_formula hr hO, v4_formula hr hO hB]
  simp only [iteratedDeriv_zero, L1Hair, a2H, a1H, e0H, ccH, commG, commL1, K3, K4, zj, gj, EI.c0x'_eq, c0p, vOf,
    cS', Nat.reduceAdd, zero_add, iteratedDeriv_one, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.add_apply,
    Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Pi.neg_apply]
  ring

/-! ### Integrability of the pieces on `[10.25, 60]` -/

section ii

variable (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (hr : EIReg D B w)
include hT hA hb hr

theorem cont_base :
    ContinuousOn wW (Icc xIR0 xOR1) ∧ ContinuousOn (vOf w) (Icc xIR0 xOR1) ∧
    (∀ j ≤ 3, ContinuousOn (iteratedDeriv j (vOf w)) (Icc xIR0 xOR1)) ∧
    (∀ j ≤ 3, ContinuousOn (gj w j) (Icc xIR0 xOR1)) ∧ (∀ j ≤ 3, ContinuousOn (zj j) (Icc xIR0 xOR1)) := by
  have hv := EI.reg_jet4_v hr
  refine ⟨continuous_wW.continuousOn, by simpa using hv.c0, fun j hj => ?_, fun j hj => ?_,
    fun j hj => (EI.continuous_zj hj).continuousOn⟩
  · interval_cases j
    exacts [hv.c0, hv.c1, hv.c2, hv.c3]
  · exact cont_wd hr (j + 1) (by omega)

theorem ii_pL : IntervalIntegrable (pL S w) volume xIR0 xOR1 := by
  obtain ⟨cW, cv, cvj, -, -⟩ := cont_base hT hA hb hr
  have hv := EI.reg_jet4_v hr
  have a2 := (c1j_a2 S xIR0 xOR1).c; have a1 := (c1j_a1 S xIR0 xOR1).c; have e0 := continuousOn_e0 S xIR0 xOR1
  have c0 := cvj 0 (by norm_num); have c1 := cvj 1 (by norm_num); have c2 := cvj 2 (by norm_num)
  have e : pL S w = fun x => wW x * iteratedDeriv 0 (vOf w) x * (a2H S x * iteratedDeriv 2 (vOf w) x
      + a1H S x * iteratedDeriv 1 (vOf w) x + e0H S x * iteratedDeriv 0 (vOf w) x)
      + (-(wW x * iteratedDeriv 0 (vOf w) x)) * iteratedDeriv 4 (vOf w) x := by
    funext x; unfold pL L1Hair; ring
  rw [e]; exact ii_lin hab0 (by fun_prop) (by fun_prop) hv.i4

theorem ii_pC : IntervalIntegrable (pC S w) volume xIR0 xOR1 := by
  obtain ⟨cW, cv, -, cg, cz⟩ := cont_base hT hA hb hr
  have g0 := cg 0 (by norm_num); have g1 := cg 1 (by norm_num); have g2 := cg 2 (by norm_num)
  have g3 := cg 3 le_rfl
  have z1 := cz 1 (by norm_num); have z2 := cz 2 (by norm_num); have z3 := cz 3 le_rfl
  have ck := (K6.continuous_k S).continuousOn (s := Icc xIR0 xOR1)
  have cm := (K6.continuous_m S).continuousOn (s := Icc xIR0 xOR1)
  have cq := (K6.continuous_q S).continuousOn (s := Icc xIR0 xOR1)
  have e : pC S w = fun x => wW x * vOf w x * (-4 * zj 1 x * gj w 3 x - 6 * zj 2 x * gj w 2 x
      - (4 * zj 3 x + 2 * S.k x ^ 2 * zj 1 x) * gj w 1 x - (S.k x ^ 2 * zj 2 x + ccH S x * zj 1 x) * gj w 0 x)
      + (-(wW x * vOf w x * gj w 0 x)) * zj 4 x := by
    funext x; unfold pC commG commL1; ring
  rw [e]; exact ii_lin hab0 (by unfold ccH; fun_prop) (by fun_prop) (zj4_ii hr hab0)

theorem ii_p6 : IntervalIntegrable (p6 S w) volume xIR0 xOR1 := by
  obtain ⟨cW, cv, -, -, -⟩ := cont_base hT hA hb hr
  have cz := EI.contDiff_zeta.continuous.continuousOn (s := Icc xIR0 xOR1)
  have cc := (EI.continuous_c0x' S).continuousOn (s := Icc xIR0 xOR1)
  have cw : ContinuousOn w (Icc xIR0 xOR1) := by simpa using cont_wd hr 0 (by norm_num)
  exact ContinuousOn.intervalIntegrable_of_Icc hab0 (by unfold p6; fun_prop)

theorem ii_p3 : IntervalIntegrable (p3 S D α w) volume xIR0 xOR1 := by
  obtain ⟨cW, cv, cvj, -, -⟩ := cont_base hT hA hb hr
  have hv := EI.reg_jet4_v hr
  have hc := c1j_cAt hT hA hb hr
  have c0 := cvj 0 (by norm_num); have c3 := cvj 3 le_rfl
  have cc := hc.c; have cc' := hc.c'
  have e : p3 S D α w = fun x => wW x * iteratedDeriv 0 (vOf w) x * (cS' S D α w x * iteratedDeriv 3 (vOf w) x)
      + (wW x * iteratedDeriv 0 (vOf w) x * cAt S D α w x) * iteratedDeriv 4 (vOf w) x := by
    funext x; unfold p3; ring
  rw [e]; exact ii_lin hab0 (by fun_prop) (by fun_prop) hv.i4

theorem ii_p4 : IntervalIntegrable (p4 S D α w) volume xIR0 xOR1 := by
  obtain ⟨cW, cv, -, cg, cz⟩ := cont_base hT hA hb hr
  have g0 := cg 0 (by norm_num); have g1 := cg 1 (by norm_num); have g2 := cg 2 (by norm_num)
  have g3 := cg 3 le_rfl
  have z1 := cz 1 (by norm_num); have z2 := cz 2 (by norm_num); have z3 := cz 3 le_rfl
  have hc := c1j_cAt hT hA hb hr
  have cc := hc.c; have cc' := hc.c'
  have e : p4 S D α w = fun x => wW x * vOf w x * (cS' S D α w x * K3 w x
      + cAt S D α w x * (4 * zj 1 x * gj w 3 x + 6 * zj 2 x * gj w 2 x + 4 * zj 3 x * gj w 1 x))
      + (wW x * vOf w x * cAt S D α w x * gj w 0 x) * zj 4 x := by
    funext x; unfold p4 K4; ring
  rw [e]; exact ii_lin hab0 (by unfold K3; fun_prop) (by fun_prop) (zj4_ii hr hab0)

theorem ii_pN : IntervalIntegrable (pN S D α w) volume xIR0 xOR1 := by
  obtain ⟨cW, cv, -, -, -⟩ := cont_base hT hA hb hr
  have cz := EI.contDiff_zeta.continuous.continuousOn (s := Icc xIR0 xOR1)
  have h := ((nlow_reg hT hA hb hr).2.2).continuousOn_mul (g := fun x => wW x * vOf w x * zeta x)
    (by rw [uIcc_of_le hab0]; fun_prop)
  have e : pN S D α w = fun x => (wW x * vOf w x * zeta x) * deriv (NlowAt S D α w) x := by
    funext x; unfold pN; ring
  rw [e]; exact h

theorem ii_pP : IntervalIntegrable (pP S D α w) volume xIR0 xOR1 := by
  obtain ⟨cW, cv, -, -, -⟩ := cont_base hT hA hb hr
  have cz := EI.contDiff_zeta.continuous.continuousOn (s := Icc xIR0 xOR1)
  have h := ((phiF_reg hT hA hb hr).2.2).continuousOn_mul (g := fun x => wW x * vOf w x * zeta x)
    (by rw [uIcc_of_le hab0]; fun_prop)
  have e : pP S D α w = fun x => (wW x * vOf w x * zeta x) * deriv (PhiF S D α) x := by
    funext x; unfold pP; ring
  rw [e]; exact h

theorem ii_pM (a b β : ℝ) : IntervalIntegrable (pM S D α a b β w) volume xIR0 xOR1 := by
  obtain ⟨cW, cv, -, -, -⟩ := cont_base hT hA hb hr
  have c8 := EIMod.contOn_t8 (S := S) hr a b; have c9 := EIMod.contOn_t9 hT hA hb hr a b
  have c10 := EIMod.contOn_t10 (w := w) hT hA hb a b; have c11 := EIMod.contOn_t11 (S := S) (D := D) (α := α) a b β
  have c12 := EIMod.contOn_t12 hT hA hb hr a b
  have hc : ContinuousOn (fun x => wW x * vOf w x * (EIMod.t8 S a b w x + EIMod.t9 S D α a b w x
      + EIMod.t10 S D α a b x + EIMod.t11 S D α a b β x + EIMod.t12 S D α a b w x)) (Icc xIR0 xOR1) := by
    fun_prop
  refine ContinuousOn.intervalIntegrable_of_Icc hab0 (hc.congr fun x hx => ?_)
  unfold pM
  rw [EIMod.mod_split hr hT hA hb a b β hx]

/-- `W v orMod` is continuous on `[10.25, 60]` (`orMod = t₉ + k_D w`, as in `EIMod.or_kept_eq`). -/
theorem ii_orMod (a b : ℝ) :
    IntervalIntegrable (fun x => wW x * vOf w x * EIMod.orMod S D α a b w x) volume xOR0 xOR1 := by
  obtain ⟨cW, cv, -, -, -⟩ := cont_base hT hA hb hr
  have cw : ContinuousOn w (Icc xIR0 xOR1) := by simpa using cont_wd hr 0 (by norm_num)
  have c9 := EIMod.contOn_t9 hT hA hb hr a b
  have cD : ContinuousOn (EIMod.kD S D α w a b) (Icc xIR0 xOR1) := by
    have := EI.contDiff_zeta.continuous
    have := EIMod.contOn_EA1x hT hA hb hr; have := EIMod.contOn_EB1x hT hA hb hr
    unfold EIMod.kD; fun_prop
  have hc : ContinuousOn (fun x => wW x * vOf w x * (EIMod.t9 S D α a b w x + EIMod.kD S D α w a b x * w x))
      (Icc xIR0 xOR1) := by fun_prop
  have hc' : ContinuousOn (fun x => wW x * vOf w x * EIMod.orMod S D α a b w x) (Icc xIR0 xOR1) := by
    refine hc.congr fun x hx => ?_
    have hO := EIMod.Icc_sub_Ow hx
    have hal := EIMod.al_ne hT hA hb hx
    have hal0 := EIMod.al0_ne (w := w) hT hA hb hx
    simp only
    rw [EIMod.orMod, (EIMod.hasDerivAt_EAx hr hO hal hal0).deriv, (EIMod.hasDerivAt_EBx hr hO hal hal0).deriv]
    unfold EIMod.t9 EIMod.T9f EIMod.kD Qu Cu gj
    rw [zero_add, iteratedDeriv_one]
  exact ii_OR (hc'.intervalIntegrable_of_Icc hab0)

end ii

end state

/-- info: 'CWFlow.Hairclip.EIJoin.pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pointwise
/-- info: 'CWFlow.Hairclip.EIJoin.ii_orMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ii_orMod
/-- info: 'CWFlow.Hairclip.EIJoin.ii_pM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ii_pM

end CWFlow.Hairclip.EIJoin
