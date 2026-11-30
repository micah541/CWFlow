import CWFlow.Hairclip.E02S.E2Nl1
import CWFlow.Hairclip.E02S.E2Comm
import CWFlow.Hairclip.E02S.NlDrift

/-!
# WP20R, E2_nl unit E4 (part 2): zones and assembly — **`E2_nl : E2_nl_statement`**

`⟨χN(w), D_ρw̃⟩_ρ = ∫₀^{12} + ∫_{12}^{x_χ₀} + ∫_{x_χ₀}^{x_χ₁}`; on each zone `|χN| ≤ Σⱼ Kⱼ|w^{(j)}|` (`nl_pt` with the
tip tables `ND*` on `[0, 12]`, the far tables `NF*` on `[12, x_χ₁]`, `|χ| ≤ 1`), and Cauchy–Schwarz (`zone_le`) gives
`Σⱼ Kⱼ‖w^{(j)}‖_{ρ,zone}·‖D_ρw̃‖_ρ`; on the core `w̃ = w` (`ρ`-norms `A, W₁, B, W₃, D₄`), on the strip
`‖·‖_ρ ≤ SRW‖·‖_W` (`V₀ … V₃`, `wstrip`). The sum is `(ND + N_S)‖D_ρw̃‖_ρ ≤ (ND + N_S)D_q` (`drho`).
-/

open Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.E02S.E2N

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.EI
  CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : E02C} {α : ℝ} {w : ℝ → ℝ}

/-- `Σⱼ Kⱼ |w^{(j)}|` for `j ≤ 4`. -/
def kf (K0 K1 K2 K3 K4 : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  K0 * |iteratedDeriv 0 w x| + K1 * |iteratedDeriv 1 w x| + K2 * |iteratedDeriv 2 w x| + K3 * |iteratedDeriv 3 w x|
    + K4 * |iteratedDeriv 4 w x|

theorem nlB_eq (Kc K010 K100 K200 K110 K300 KA0 KA1 s2 : ℝ) (x : ℝ) :
    nlB Kc K010 K100 K200 K110 K300 KA0 KA1 s2 (w x) (deriv w x) (iteratedDeriv 2 w x) (iteratedDeriv 3 w x)
      (iteratedDeriv 4 w x) = kf KA0 KA1 (K100 + K200 * s2 + K300 * s2 ^ 2) (K010 + K110 * s2) Kc w x := by
  simp only [nlB, kf, iteratedDeriv_zero, iteratedDeriv_one]; ring

/-- **One zone, Cauchy–Schwarz.** -/
theorem zone_le {b lo hi : ℝ} (hb : 0 ≤ b) (hlo : 0 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ b) {F G : ℝ → ℝ}
    (gF : GA b F) (gG : GA b G) (gw : ∀ j ≤ 4, GA b (iteratedDeriv j w)) {K0 K1 K2 K3 K4 : ℝ}
    (hK : 0 ≤ K0 ∧ 0 ≤ K1 ∧ 0 ≤ K2 ∧ 0 ≤ K3 ∧ 0 ≤ K4) (hpt : ∀ x ∈ Icc lo hi, |F x| ≤ kf K0 K1 K2 K3 K4 w x) :
    ∫ x in lo..hi, rho x * F x * G x
      ≤ (K0 * wl2 rho lo hi (iteratedDeriv 0 w) + K1 * wl2 rho lo hi (iteratedDeriv 1 w)
          + K2 * wl2 rho lo hi (iteratedDeriv 2 w) + K3 * wl2 rho lo hi (iteratedDeriv 3 w)
          + K4 * wl2 rho lo hi (iteratedDeriv 4 w)) * wl2 rho 0 b G := by
  obtain ⟨k0, k1, k2, k3, k4⟩ := hK
  have gr : GA b rho := GA.of_cont EI.continuous_rho.continuousOn
  have iz : ∀ f, GA b f → IntervalIntegrable f volume lo hi := fun f hf =>
    ii_mono hlo hlh hhi (hf.ii hb)
  have hρ : ∀ x ∈ Icc lo hi, 0 ≤ rho x := fun x _ => (rho_pos x).le
  have absG : ∀ {f : ℝ → ℝ}, GA b f → GA b fun x => |f x| := by
    intro f hf
    obtain ⟨hm, M, hM⟩ := hf
    exact ⟨hm.norm, M, by filter_upwards [hM] with x hx using by simpa [Real.norm_eq_abs] using hx⟩
  have sqf : ∀ f, GA b f → GA b fun x => f x ^ 2 := fun f hf => by simpa [sq] using hf.mul hf
  have nG : wl2 rho lo hi G ≤ wl2 rho 0 b G :=
    wl2_mono_interval hlo hlh hhi (fun x _ => (rho_pos x).le) ((gr.mul (sqf _ gG)).ii hb)
  -- each term
  have term : ∀ j ≤ 4, ∀ K : ℝ, 0 ≤ K →
      ∫ x in lo..hi, rho x * (K * |iteratedDeriv j w x| * |G x|) ≤ K * wl2 rho lo hi (iteratedDeriv j w) * wl2 rho 0 b G := by
    intro j hj K hK
    have cs := integral_W_abs_mul_le_of_ii (f := iteratedDeriv j w) (g := G) hlh hρ (iz _ (gr.mul (sqf _ (gw j hj))))
      (iz _ (gr.mul (sqf _ gG))) (iz _ (gr.mul (absG ((gw j hj).mul gG))))
    have e : ∫ x in lo..hi, rho x * (K * |iteratedDeriv j w x| * |G x|)
        = K * ∫ x in lo..hi, rho x * |iteratedDeriv j w x * G x| := by
      rw [← intervalIntegral.integral_const_mul]; refine integral_congr fun x _ => ?_
      simp only [abs_mul]; ring
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_left (cs.trans (mul_le_mul_of_nonneg_left nG (wl2_nonneg _ _ _ _))) hK
  have gT : ∀ j ≤ 4, ∀ K : ℝ, GA b fun x => rho x * (K * |iteratedDeriv j w x| * |G x|) := fun j hj K =>
    gr.mul (((GA.of_cont continuousOn_const).mul (absG (gw j hj))).mul (absG gG))
  have i0 := iz _ (gT 0 (by norm_num) K0); have i1 := iz _ (gT 1 (by norm_num) K1)
  have i2 := iz _ (gT 2 (by norm_num) K2); have i3 := iz _ (gT 3 (by norm_num) K3)
  have i4 := iz _ (gT 4 le_rfl K4)
  have m : ∫ x in lo..hi, rho x * F x * G x
      ≤ ∫ x in lo..hi, (rho x * (K0 * |iteratedDeriv 0 w x| * |G x|) + rho x * (K1 * |iteratedDeriv 1 w x| * |G x|)
          + rho x * (K2 * |iteratedDeriv 2 w x| * |G x|) + rho x * (K3 * |iteratedDeriv 3 w x| * |G x|)
          + rho x * (K4 * |iteratedDeriv 4 w x| * |G x|)) := by
    refine integral_mono_on hlh (iz _ ((gr.mul gF).mul gG)) ((((i0.add i1).add i2).add i3).add i4) fun x hx => ?_
    have r := (rho_pos x).le
    have := hpt x hx
    have hG := abs_nonneg (G x)
    calc rho x * F x * G x ≤ rho x * (|F x| * |G x|) := by
          rw [← abs_mul]; have := le_abs_self (F x * G x); nlinarith
      _ ≤ rho x * (kf K0 K1 K2 K3 K4 w x * |G x|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hG) r
      _ = _ := by simp only [kf]; ring
  refine m.trans ?_
  rw [integral_add (((i0.add i1).add i2).add i3) i4, integral_add ((i0.add i1).add i2) i3,
    integral_add (i0.add i1) i2, integral_add i0 i1]
  have t0 := term 0 (by norm_num) K0 k0
  have t1 := term 1 (by norm_num) K1 k1
  have t2 := term 2 (by norm_num) K2 k2
  have t3 := term 3 (by norm_num) K3 k3
  have t4 := term 4 le_rfl K4 k4
  nlinarith

/-- info: 'CWFlow.Hairclip.E02S.E2N.zone_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zone_le

end CWFlow.Hairclip.E02S.E2N
