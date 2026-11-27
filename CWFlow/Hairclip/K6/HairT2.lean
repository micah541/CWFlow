import CWFlow.Hairclip.K6.T2
import CWFlow.Hairclip.K6.NumericsK6

/-!
# K6: `T₂` on the inner ramp for the hair-clip cutoff and weight (`ei_lemma_v4c_v44.tex:130`, level 0)

`−⟨v, [L₁, ζ]g⟩_{W,IR} = ∫_IR (A_z g² + B_z g′²) ≤ a_f ∫_IR ρ g² + b_f ∫_IR ρ g′²` for `g ∈ C³(IR)`, `v = ζg`,
with `ζ, W` of WP-8 and the certified `a_f, b_f` (`NumK6.T2IR`); `≤ a_f W₁² + b_f B²` once `g, g′` are the first two
derivatives of `w̃ = χw` on IR (`t2_IR_hair_shape`).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.K6

open CWFlow.Hairclip.Step3

/-! ### Derivatives of the IR polynomial jets -/

theorem hasDerivAt_tIR (x : ℝ) : HasDerivAt tIR (1 / 6) x := by
  unfold tIR
  exact ((hasDerivAt_id' x).sub_const xIR0).div_const 6

theorem hasDerivAt_zP (x : ℝ) : HasDerivAt zP (zP1 x) x :=
  ((hasDerivAt_s7p0 (tIR x)).comp x (hasDerivAt_tIR x)).congr_deriv (by (try simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.pow_apply]); unfold zP1; ring)
theorem hasDerivAt_zP1 (x : ℝ) : HasDerivAt zP1 (zP2 x) x :=
  (((hasDerivAt_s7p1 (tIR x)).comp x (hasDerivAt_tIR x)).div_const 6).congr_deriv (by (try simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.pow_apply]); unfold zP2; ring)
theorem hasDerivAt_zP2 (x : ℝ) : HasDerivAt zP2 (zP3 x) x :=
  (((hasDerivAt_s7p2 (tIR x)).comp x (hasDerivAt_tIR x)).div_const 36).congr_deriv (by (try simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.pow_apply]); unfold zP3; ring)
theorem hasDerivAt_zP3 (x : ℝ) : HasDerivAt zP3 (zP4 x) x :=
  (((hasDerivAt_s7p3 (tIR x)).comp x (hasDerivAt_tIR x)).div_const 216).congr_deriv (by (try simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.pow_apply]); unfold zP4; ring)

theorem continuous_zP : Continuous zP := continuous_iff_continuousAt.2 fun x => (hasDerivAt_zP x).continuousAt
theorem continuous_zP1 : Continuous zP1 := continuous_iff_continuousAt.2 fun x => (hasDerivAt_zP1 x).continuousAt
theorem continuous_zP2 : Continuous zP2 := continuous_iff_continuousAt.2 fun x => (hasDerivAt_zP2 x).continuousAt
theorem continuous_zP3 : Continuous zP3 := continuous_iff_continuousAt.2 fun x => (hasDerivAt_zP3 x).continuousAt
theorem continuous_zP4 : Continuous zP4 := by unfold zP4 s7p4 tIR; fun_prop

theorem zP_ends : zP1 xIR0 = 0 ∧ zP2 xIR0 = 0 ∧ zP3 xIR0 = 0 ∧ zP1 xIR1 = 0 ∧ zP2 xIR1 = 0 ∧ zP3 xIR1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [zP1, zP2, zP3, tIR, s7p1, s7p2, s7p3, xIR0, xIR1]

theorem continuous_psiP2 : Continuous psiP2 := dpsi_jets.2.1.continuous
theorem continuous_psiP3 : Continuous psiP3 := dpsi_jets.2.2.1.continuous
theorem hasDerivAt_dpsi (x : ℝ) : HasDerivAt dpsi (psiP2 x) x := (dpsi_jets.1 x).hasDerivAt
theorem hasDerivAt_psiP2 (x : ℝ) : HasDerivAt psiP2 (psiP3 x) x := (dpsi_jets.2.1 x).hasDerivAt

/-! ### `G_j`, `K`: closed-form derivatives (checked by `ring`) -/

section Jets
variable (S : Shrinker) (a b : ℝ)

theorem c1j_G1 : C1J a b G1H G1H' := by
  have := continuous_zP; have := continuous_zP1; have := continuous_zP2; have := continuous_dpsi
  have := continuous_wW
  refine ⟨by unfold G1H; fun_prop, by unfold G1H'; fun_prop, fun x _ => ?_⟩
  · have h := ((hasDerivAt_wW x).mul (hasDerivAt_zP x)).mul (hasDerivAt_zP1 x)
    exact h.congr_deriv (by (try simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.pow_apply]); unfold G1H'; ring)

theorem c1j_G1' : C1J a b G1H' G1H'' := by
  have := continuous_zP; have := continuous_zP1; have := continuous_zP2; have := continuous_zP3
  have := continuous_dpsi; have := continuous_psiP2; have := continuous_wW
  refine ⟨by unfold G1H'; fun_prop, by unfold G1H''; fun_prop, fun x _ => ?_⟩
  have hi := (((((hasDerivAt_dpsi x).neg.mul (hasDerivAt_zP x)).mul (hasDerivAt_zP1 x)).add
    ((hasDerivAt_zP x).mul (hasDerivAt_zP2 x))).add ((hasDerivAt_zP1 x).pow 2))
  have h := (hasDerivAt_wW x).mul hi
  unfold G1H'
  exact h.congr_deriv (by (try simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.pow_apply]); unfold G1H''; push_cast; ring)

theorem c1j_G1'' : C1J a b G1H'' G1H''' := by
  have := continuous_zP; have := continuous_zP1; have := continuous_zP2; have := continuous_zP3
  have := continuous_zP4; have := continuous_dpsi; have := continuous_psiP2; have := continuous_psiP3
  have := continuous_wW
  refine ⟨by unfold G1H''; fun_prop, by unfold G1H'''; fun_prop, fun x _ => ?_⟩
  have d := hasDerivAt_dpsi x; have z0 := hasDerivAt_zP x; have z1 := hasDerivAt_zP1 x
  have z2 := hasDerivAt_zP2 x; have z3 := hasDerivAt_zP3 x; have p2 := hasDerivAt_psiP2 x
  have hi := (((((((d.pow 2).mul z0).mul z1).sub (((d.const_mul 2).mul z0).mul z2)).sub
    ((d.const_mul 2).mul (z1.pow 2))).sub ((p2.mul z0).mul z1)).add (z0.mul z3)).add ((z1.const_mul 3).mul z2)
  have h := (hasDerivAt_wW x).mul hi
  unfold G1H''
  exact h.congr_deriv (by (try simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.pow_apply]); unfold G1H'''; push_cast; ring)

theorem c1j_G2 : C1J a b G2H G2H' := by
  have := continuous_zP; have := continuous_zP1; have := continuous_zP2; have := continuous_zP3
  have := continuous_dpsi; have := continuous_wW
  refine ⟨by unfold G2H; fun_prop, by unfold G2H'; fun_prop, fun x _ => ?_⟩
  have h := ((hasDerivAt_wW x).mul (hasDerivAt_zP x)).mul (hasDerivAt_zP2 x)
  exact h.congr_deriv (by (try simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.pow_apply]); unfold G2H'; ring)

theorem c1j_G2' : C1J a b G2H' G2H'' := by
  have := continuous_zP; have := continuous_zP1; have := continuous_zP2; have := continuous_zP3
  have := continuous_zP4; have := continuous_dpsi; have := continuous_psiP2; have := continuous_wW
  refine ⟨by unfold G2H'; fun_prop, by unfold G2H''; fun_prop, fun x _ => ?_⟩
  have d := hasDerivAt_dpsi x; have z0 := hasDerivAt_zP x; have z1 := hasDerivAt_zP1 x
  have z2 := hasDerivAt_zP2 x; have z3 := hasDerivAt_zP3 x
  have hi := (((d.neg.mul z0).mul z2).add (z0.mul z3)).add (z1.mul z2)
  have h := (hasDerivAt_wW x).mul hi
  unfold G2H'
  exact h.congr_deriv (by (try simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.pow_apply]); unfold G2H''; push_cast; ring)

theorem c1j_G3 : C1J a b G3H G3H' := by
  have := continuous_zP; have := continuous_zP1; have := continuous_zP3; have := continuous_zP4
  have := continuous_dpsi; have := continuous_wW
  refine ⟨by unfold G3H; fun_prop, by unfold G3H'; fun_prop, fun x _ => ?_⟩
  have h := ((hasDerivAt_wW x).mul (hasDerivAt_zP x)).mul (hasDerivAt_zP3 x)
  exact h.congr_deriv (by (try simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.pow_apply]); unfold G3H'; ring)

theorem continuous_m : Continuous S.m :=
  continuous_iff_continuousAt.2 fun x => (GraphOp.Fr.hasDerivAt_m S x).continuousAt
theorem continuous_q : Continuous S.q :=
  continuous_iff_continuousAt.2 fun x => (GraphOp.Fr.hasDerivAt_q S x).continuousAt
theorem continuous_p : Continuous S.p :=
  continuous_iff_continuousAt.2 fun x => (GraphOp.Fr.hasDerivAt_p S x).continuousAt
theorem continuous_k : Continuous S.k := (GraphOp.Fr.contDiff_k S).continuous

theorem c1j_K : C1J a b (KH S) (KH' S) := by
  have := continuous_zP; have := continuous_zP1; have := continuous_zP2
  have := continuous_dpsi; have := continuous_wW; have := continuous_k S; have := continuous_m S
  refine ⟨by unfold KH; fun_prop, by unfold KH'; fun_prop, fun x _ => ?_⟩
  have h := (((hasDerivAt_wW x).mul ((GraphOp.Fr.hasDerivAt_k S x).pow 2)).mul (hasDerivAt_zP x)).mul (hasDerivAt_zP1 x)
  exact h.congr_deriv (by (try simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.pow_apply]); unfold KH'; push_cast; ring)

end Jets

/-! ### The identity and the bound -/

/-- **`T₂` on IR, level 0, identity** for the hair-clip `ζ`, `W`: `−⟨ζg, [L₁, ζ]g⟩_{W,IR} = ∫_IR (A_z g² + B_z g′²)`. -/
theorem t2_IR_hair (S : Shrinker) {g0 g1 g2 g3 : ℝ → ℝ} (hg : Jet3 xIR0 xIR1 g0 g1 g2 g3) :
    -∫ x in xIR0..xIR1, wW x * (zeta x * g0 x) * commHair S x (g0 x) (g1 x) (g2 x) (g3 x)
      = ∫ x in xIR0..xIR1, (AzHair S x * g0 x ^ 2 + BzHair x * g1 x ^ 2) := by
  have hab : xIR0 ≤ xIR1 := by norm_num [xIR0, xIR1]
  have hz : ∫ x in xIR0..xIR1, wW x * (zeta x * g0 x) * commHair S x (g0 x) (g1 x) (g2 x) (g3 x)
      = ∫ x in xIR0..xIR1, wW x * (zP x * g0 x) * commHair S x (g0 x) (g1 x) (g2 x) (g3 x) := by
    refine integral_congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    rw [zeta_eq_zP hx]
  rw [hz]
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := zP_ends
  have hG1' : ∀ y, zP1 y = 0 → zP2 y = 0 → G1H' y = 0 := fun y h1 h2 => by simp [G1H', h1, h2]
  have hG1'' : ∀ y, zP1 y = 0 → zP2 y = 0 → zP3 y = 0 → G1H'' y = 0 := fun y h1 h2 h3 => by
    simp [G1H'', h1, h2, h3]
  have hG2' : ∀ y, zP1 y = 0 → zP2 y = 0 → zP3 y = 0 → G2H' y = 0 := fun y h1 h2 h3 => by
    simp [G2H', h1, h2, h3]
  exact t2_identity xIR0 xIR1 wW zP zP1 zP2 zP3 zP4 S.k (ccH S) G1H G1H' G1H'' G1H''' G2H G2H' G2H'' G3H G3H'
    (KH S) (KH' S) g0 g1 g2 g3 hab (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (c1j_G1 _ _) (c1j_G1' _ _) (c1j_G1'' _ _) (c1j_G2 _ _) (c1j_G2' _ _) (c1j_G3 _ _) (c1j_K S _ _)
    continuous_wW.continuousOn continuous_zP.continuousOn continuous_zP1.continuousOn continuous_zP2.continuousOn
    continuous_zP3.continuousOn continuous_zP4.continuousOn (continuous_k S).continuousOn
    (by unfold ccH; have := continuous_k S; have := continuous_m S; have := continuous_q S; fun_prop)
    hg e1 e2 e3 e4 e5 e6 (hG1' _ e1 e2) (hG1'' _ e1 e2 e3) (hG2' _ e1 e2 e3) (hG1' _ e4 e5) (hG1'' _ e4 e5 e6)
    (hG2' _ e4 e5 e6)

/-- **`T₂` on IR, level 0, bound** (`ei:130`): `−⟨ζg, [L₁, ζ]g⟩_{W,IR} ≤ a_f ∫_IR ρ g² + b_f ∫_IR ρ g′²`. -/
theorem t2_IR_hair_le (S : Shrinker) (N : NumK6.T2IR S) {g0 g1 g2 g3 : ℝ → ℝ} (hg : Jet3 xIR0 xIR1 g0 g1 g2 g3) :
    -∫ x in xIR0..xIR1, wW x * (zeta x * g0 x) * commHair S x (g0 x) (g1 x) (g2 x) (g3 x)
      ≤ 0.06955503763448807 * (∫ x in xIR0..xIR1, rho x * g0 x ^ 2)
        + 0.03935891543587019 * ∫ x in xIR0..xIR1, rho x * g1 x ^ 2 := by
  have hab : xIR0 ≤ xIR1 := by norm_num [xIR0, xIR1]
  rw [t2_IR_hair S hg]
  have := continuous_zP; have := continuous_zP1; have := continuous_zP2; have := continuous_zP3
  have := continuous_zP4; have := continuous_dpsi; have := continuous_psiP2; have := continuous_psiP3
  have := continuous_wW; have := continuous_k S; have := continuous_m S; have := continuous_q S
  have c0 := hg.c0; have c1 := hg.c1
  have crho : Continuous rho := by
    unfold rho phi
    exact (((continuous_const.add (continuous_pow 2)).rpow_const
      (fun _ => Or.inr (by norm_num))).div_const 4).neg.rexp
  have ii : ∀ {h : ℝ → ℝ}, ContinuousOn h (Icc xIR0 xIR1) → IntervalIntegrable h volume xIR0 xIR1 :=
    fun hh => hh.intervalIntegrable_of_Icc hab
  have i1 : IntervalIntegrable (fun x => rho x * g0 x ^ 2) volume xIR0 xIR1 := ii (by fun_prop)
  have i2 : IntervalIntegrable (fun x => rho x * g1 x ^ 2) volume xIR0 xIR1 := ii (by fun_prop)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _)]
  refine intervalIntegral.integral_mono_on hab (ii ?_) ((i1.const_mul _).add (i2.const_mul _)) fun x hx => ?_
  · unfold AzHair BzHair AzForm BzForm G1H''' G2H'' G3H' KH' ccH G1H' G2H; fun_prop
  · have ha := mul_le_mul_of_nonneg_right (N.AF x hx) (sq_nonneg (g0 x))
    have hb := mul_le_mul_of_nonneg_right (N.BF x hx) (sq_nonneg (g1 x))
    linarith

/-- info: 'CWFlow.Hairclip.K6.t2_IR_hair_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t2_IR_hair_le

end CWFlow.Hairclip.K6
