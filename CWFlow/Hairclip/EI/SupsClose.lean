import CWFlow.Hairclip.EI.SupsTier3
import CWFlow.Hairclip.K6.All

/-!
# WP-21d, part 7: the hypotheses of `K6.t3_state` and `K6.t2_IR_shape` from the state

`PLAN_CORE_v2.md` WP-21d: "closes the hypotheses of `t3_state`, `t2_IR_shape`". The K6 theorems are stated for
abstract jets (`C1J`, `Jet3`, `Jet4`), pointwise boxes and a sup `s_{g1}` of `|w″|`. Here they are instantiated at the
state: `w₀ = w`, `w₁ = w′`, `w₂ = w″`, `v_j = v^{(j)}` (`v = ζw′`), `g_j = w^{(j+1)}` on IR, with

* regularity from `EIReg` (`SupsReg.lean`), boundary values `v = v′ = 0` at `10.25` and `60`;
* the boxes (B-a)–(B-d) from `EIBox` (pointwise form);
* `|w″| ≤ s_{g1}(P)` on `[10.25, 60]` from `sups_tier3` (base sups `SupHyp w P`, (B-e) `BeBox`);
* `w̃^{(j)} = w^{(j)}` on IR (`χ = 1` there) and `ρ (w̃^{(j)})²` integrable on `[0, x_{χ1}]`.
-/

open Set Filter Topology MeasureTheory

noncomputable section

namespace CWFlow.Hairclip.EI

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.K6.NumK6 CWFlow.Hairclip.EIS CWFlow.Hairclip.Toolkit

section

variable {D : SlowData} {B : Finset ℝ} {w : ℝ → ℝ}

theorem mem_Ioo_of_IR0OR1 {x : ℝ} (hx : x ∈ Icc xIR0 xOR1) : x ∈ Ioo (-1 : ℝ) 61 :=
  ⟨by unfold xIR0 at hx; linarith [hx.1], by unfold xOR1 at hx; linarith [hx.2]⟩

theorem c1j_w (h : EIReg D B w) : C1J xIR0 xOR1 w (deriv w) where
  c := continuousOn_iteratedDeriv_of_forall (m := 0) (n := 4)
    (fun x hx => reg_cd4 h (mem_Ioo_of_IR0OR1 hx)) (by norm_num) |>.congr fun x _ => by simp
  c' := continuousOn_iteratedDeriv_of_forall (m := 1) (n := 4)
    (fun x hx => reg_cd4 h (mem_Ioo_of_IR0OR1 hx)) (by norm_num) |>.congr fun x _ => by simp
  d x hx := ((reg_cd4 h (mem_Ioo_of_IR0OR1 (Ioo_subset_Icc_self hx))).differentiableAt (by norm_num)).hasDerivAt

theorem c1j_w1 (h : EIReg D B w) : C1J xIR0 xOR1 (deriv w) (iteratedDeriv 2 w) where
  c := continuousOn_iteratedDeriv_of_forall (m := 1) (n := 4)
    (fun x hx => reg_cd4 h (mem_Ioo_of_IR0OR1 hx)) (by norm_num) |>.congr fun x _ => by simp
  c' := continuousOn_iteratedDeriv_of_forall (m := 2) (n := 4)
    (fun x hx => reg_cd4 h (mem_Ioo_of_IR0OR1 hx)) (by norm_num)
  d x hx := by
    have := hasDerivAt_iteratedDeriv_of_contDiffAt (m := 1)
      (reg_cd4 h (mem_Ioo_of_IR0OR1 (Ioo_subset_Icc_self hx))) (by norm_num)
    rwa [iteratedDeriv_one] at this

end

/-- **`T₃` at the state** (`K6.t3_state` with its hypotheses discharged): under `EIReg`, (B-a)–(B-d), (B-e) and the
base sups `SupHyp w P`, with `s_{g1} = sg1 C P`. -/
theorem t3_state_of (S : Shrinker) (D : SlowData) (Nw : NumK6.WeightSups) (Nc : NumK6.CTables S D) (B : Finset ℝ) (C : EIC)
    (P : EISup) {α : ℝ} {w : ℝ → ℝ} (hN : NumEIW S C) (hreg : EIReg D B w) (hbox : EIBox S α w)
    (hP : SupHyp w P) (hBe : BeBox C w) :
    ∫ x in xIR0..xOR1, wW x * iteratedDeriv 0 (vOf w) x
        * ((cA (S.k x) (S.m x) (u0j D α x 0 + w x) (u0j D α x 1 + deriv w x) (u0j D α x 2)
            + cU1 (S.k x) (u0j D α x 0 + w x) (u0j D α x 1 + deriv w x) * iteratedDeriv 2 w x)
              * iteratedDeriv 3 (vOf w) x
          + cQ (S.k x) (u0j D α x 0 + w x) (u0j D α x 1 + deriv w x) * iteratedDeriv 4 (vOf w) x)
      ≤ 0.0033654761100478945 * wl2 wW xIR0 xOR1 (iteratedDeriv 2 (vOf w)) ^ 2
        + ((6.164049716517186e-05 + 0.1651209793053568 * sg1 C P) + 2.6097426516941864 * 0.0033654761100478945)
          * (wl2 wW xIR0 xOR1 (iteratedDeriv 1 (vOf w)) * wl2 wW xIR0 xOR1 (iteratedDeriv 2 (vOf w)))
        + (1.3048713258470932 * (6.164049716517186e-05 + 0.1651209793053568 * sg1 C P)
          + 1.6954376780660845 * 0.0033654761100478945)
          * (wl2 wW xIR0 xOR1 (iteratedDeriv 0 (vOf w)) * wl2 wW xIR0 xOR1 (iteratedDeriv 2 (vOf w))) := by
  have hg := (sups_tier3 S D B C w P hN hreg hP hBe).2.2.1
  exact t3_state S D Nw Nc hbox.Ba (c1j_w hreg) (c1j_w1 hreg) hbox.Bb hbox.Bc hbox.Bd.1
    (fun x hx => (hbox.Bd.2 x hx).trans (by norm_num)) hg (reg_jet4_v hreg)
    (v_jet_zero_left hreg (by norm_num)) (v_jet_zero_left hreg (by norm_num))
    (v_jet_zero_right hreg (by norm_num)) (v_jet_zero_right hreg (by norm_num))

/-- **`T₂` on IR at the state** (`K6.t2_IR_shape` with its hypotheses discharged): `g_j = w^{(j+1)}`. -/
theorem t2_IR_shape_of (S : Shrinker) (N : NumK6.T2IR S) {D : SlowData} {B : Finset ℝ} {w : ℝ → ℝ}
    (hreg : EIReg D B w) (hσ : -2.25 ≤ S.sigmaTip) (hσ' : S.sigmaTip ≤ -2.249) :
    -∫ x in xIR0..xIR1, wW x * (zeta x * iteratedDeriv 1 w x)
        * commHair S x (iteratedDeriv 1 w x) (iteratedDeriv 2 w x) (iteratedDeriv 3 w x) (iteratedDeriv 4 w x)
      ≤ 0.06955503763448807 * shapeRhoSq S w 1 + 0.03935891543587019 * shapeRhoSq S w 2 := by
  have mI : ∀ x ∈ Icc xIR0 xIR1, x ∈ Ioo (-1 : ℝ) 61 := fun x hx =>
    ⟨by unfold xIR0 at hx; linarith [hx.1], by unfold xIR1 at hx; linarith [hx.2]⟩
  have hc : ∀ m ≤ 4, ContinuousOn (iteratedDeriv m w) (Icc xIR0 xIR1) := fun m hm =>
    continuousOn_iteratedDeriv_of_forall (n := 4) (fun x hx => reg_cd4 hreg (mI x hx)) hm
  have hd : ∀ m < 4, ∀ x ∈ Ioo xIR0 xIR1, HasDerivAt (iteratedDeriv m w) (iteratedDeriv (m + 1) w x) x :=
    fun m hm x hx => hasDerivAt_iteratedDeriv_of_contDiffAt (reg_cd4 hreg (mI x (Ioo_subset_Icc_self hx))) hm
  have hJ : Jet3 xIR0 xIR1 (iteratedDeriv 1 w) (iteratedDeriv 2 w) (iteratedDeriv 3 w) (iteratedDeriv 4 w) :=
    ⟨hc 1 (by norm_num), hc 2 (by norm_num), hc 3 (by norm_num), hc 4 le_rfl, hd 1 (by norm_num),
      hd 2 (by norm_num), hd 3 (by norm_num)⟩
  have hlt : ∀ x ∈ Icc xIR0 xIR1, x < S.xChi0 := fun x hx => by
    unfold Shrinker.xChi0; unfold xIR1 at hx; linarith [hx.2]
  have hX0 : (0 : ℝ) ≤ S.xChi1 := by linarith [xChi1_ge S hσ']
  exact t2_IR_shape S N (by linarith) hJ (fun x hx => iteratedDeriv_wTilde_of_lt S w (hlt x hx) 1)
    (fun x hx => iteratedDeriv_wTilde_of_lt S w (hlt x hx) 2)
    (ii_W_sq_of_continuousOn hX0 continuous_rho.continuousOn (wt_cont S hreg hσ (by norm_num)))
    (ii_W_sq_of_continuousOn hX0 continuous_rho.continuousOn (wt_cont S hreg hσ (by norm_num)))

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.EI.t3_state_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t3_state_of
/-- info: 'CWFlow.Hairclip.EI.t2_IR_shape_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t2_IR_shape_of

end CWFlow.Hairclip.EI
