import CWFlow.Hairclip.EI.SupsReg
import CWFlow.Hairclip.Toolkit.All

/-!
# WP-21d, part 4: the interpolation bounds (`interp_statement`)

`EIS/DerivedSups.lean`, `interp_statement` (`rhs_iv.py:241–242`; `SOB_NOTES.md` (I1), (I1_W)):
`W₁ ≤ (A(B + c₁A))^{1/2}`, `W₃ ≤ (B(D₄ + c₁B))^{1/2}` in the weight `ρ = e^{−φ}` on `[0, x_{χ1}]`, and
`V₁ ≤ (V₀(V₂ + c_{1W}V₀))^{1/2}`, `V₃ ≤ (V₂(V₄ + c_{1W}V₂))^{1/2}` in `W = e^{−ψ}` on `[10.25, 60]`.

Proof: Toolkit `interp_le` (flux `ρ f f′ + ½ρφ′f²`), with
* `ρ`, level 0: `f = w̃`; the flux vanishes at `0` (`w̃′(0) = w′(0) = 0`, `φ′(0) = 0`) and at `x_{χ1}` (`w̃ = 0`);
* `ρ`, level 2: `f = w̃″`; at `0` `w̃‴(0) = w‴(0) = 0`, at `x_{χ1}` `w̃″ = 0`; `w̃⁗` jumps at `x_{χ0}, x_{χ1}`;
* `W`: Toolkit `interp_level0`, `interp_level2` for `v ∈ Jet4` (`SupsReg.lean`), `v = v″ = 0` at both ends.
Constants: `c₁` = `NumEIW.c1` (`φ′² − φ″ ≤ 2c₁` on `[0, 34.25] ⊇ [0, x_{χ1}]`), `c_{1W}` = `NumEIW.C1W`.
-/

open Set Filter Topology MeasureTheory

noncomputable section

namespace CWFlow.Hairclip.EI

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.EIS CWFlow.Hairclip.Toolkit

/-! ### The weight `ρ = e^{−φ}` -/

theorem continuous_phi : Continuous phi :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_phi x).continuousAt

theorem continuous_rho : Continuous rho := by
  unfold rho; exact (continuous_phi.neg).rexp

theorem hasDerivAt_rho (x : ℝ) : HasDerivAt rho (-(dphi x * rho x)) x := by
  have h := ((hasDerivAt_phi x).neg).exp
  unfold rho
  exact h.congr_deriv (by simp only [Pi.neg_apply]; ring)

theorem rho_wJet2 (a b : ℝ) : WJet2 a b rho dphi dphi2 where
  pos x _ := rho_pos x
  cW := continuous_rho.continuousOn
  dW x _ := hasDerivAt_rho x
  p1 := ⟨(contDiff_dphi.continuous).continuousOn, (contDiff_dphi.continuous_deriv (by norm_num)).continuousOn,
    fun x _ => ((contDiff_dphi.differentiable (by norm_num)) x).hasDerivAt⟩

@[simp] theorem dphi_zero : dphi 0 = 0 := by simp [dphi]

/-! ### `σ_tip` range -/

theorem xChi1_le (S : Shrinker) (hσ : -2.25 ≤ S.sigmaTip) : S.xChi1 ≤ 34.25 := by
  unfold Shrinker.xChi1; linarith

theorem xChi1_ge (S : Shrinker) (hσ' : S.sigmaTip ≤ -2.249) : 34.249 ≤ S.xChi1 := by
  unfold Shrinker.xChi1; linarith

/-! ### `w̃` on `[0, x_{χ1}]` -/

section wt

variable {D : SlowData} {B : Finset ℝ} {w : ℝ → ℝ} (S : Shrinker)

theorem mem_Ioo_of_wt {x : ℝ} (hσ : -2.25 ≤ S.sigmaTip) (hx : x ∈ Icc (0 : ℝ) S.xChi1) :
    x ∈ Ioo (-1 : ℝ) 61 :=
  ⟨by linarith [hx.1], by linarith [hx.2, xChi1_le S hσ]⟩

theorem wt_cont (h : EIReg D B w) (hσ : -2.25 ≤ S.sigmaTip) {j : ℕ} (hj : j ≤ 3) :
    ContinuousOn (iteratedDeriv j (wTilde S w)) (Icc 0 S.xChi1) :=
  continuousOn_iteratedDeriv_of_forall (n := 3) (fun x hx => reg_wt_cd3 S h (mem_Ioo_of_wt S hσ hx)) hj

theorem wt_hasDeriv (h : EIReg D B w) (hσ : -2.25 ≤ S.sigmaTip) {j : ℕ} (hj : j < 3) :
    ∀ x ∈ Ioo (0 : ℝ) S.xChi1, HasDerivAt (iteratedDeriv j (wTilde S w)) (iteratedDeriv (j + 1) (wTilde S w) x) x :=
  fun x hx => hasDerivAt_iteratedDeriv_of_contDiffAt (reg_wt_cd3 S h (mem_Ioo_of_wt S hσ (Ioo_subset_Icc_self hx))) hj

theorem wt4_bdd (h : EIReg D B w) (hσ : -2.25 ≤ S.sigmaTip) :
    ∃ K : ℝ, ∀ x ∈ Icc (0 : ℝ) S.xChi1, x ∉ ({S.xChi0, S.xChi1} : Finset ℝ) →
      |iteratedDeriv 4 (wTilde S w) x| ≤ K := by
  obtain ⟨K, hK⟩ := reg_wt4_bound S h
  refine ⟨K, fun x hx hB => hK x ⟨hx.1, by linarith [hx.2, xChi1_le S hσ]⟩ ?_ ?_⟩
  · intro e; exact hB (by simp [e])
  · intro e; exact hB (by simp [e])

theorem wt4_ii (h : EIReg D B w) (hσ : -2.25 ≤ S.sigmaTip) (hσ' : S.sigmaTip ≤ -2.249) :
    IntervalIntegrable (iteratedDeriv 4 (wTilde S w)) volume 0 S.xChi1 := by
  obtain ⟨K, hK⟩ := wt4_bdd S h hσ
  exact intervalIntegrable_of_bdd_off (by linarith [xChi1_ge S hσ']) (measurable_iteratedDeriv_succ _ 3) _ hK

theorem rho_wt4_ii (h : EIReg D B w) (hσ : -2.25 ≤ S.sigmaTip) (hσ' : S.sigmaTip ≤ -2.249) :
    IntervalIntegrable (fun x => rho x * iteratedDeriv 4 (wTilde S w) x ^ 2) volume 0 S.xChi1 := by
  obtain ⟨K, hK⟩ := wt4_bdd S h hσ
  obtain ⟨Mr, hMr⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := S.xChi1)).exists_bound_of_continuousOn
    continuous_rho.continuousOn
  refine intervalIntegrable_of_bdd_off (M := Mr * K ^ 2) (by linarith [xChi1_ge S hσ'])
    (continuous_rho.measurable.mul ((measurable_iteratedDeriv_succ _ 3).pow_const 2)) {S.xChi0, S.xChi1}
    fun x hx hB => ?_
  have h1 : |rho x| ≤ Mr := by simpa [Real.norm_eq_abs] using hMr x hx
  have h2 := hK x hx hB
  rw [abs_mul, abs_pow]
  exact mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _) h2 2) (by positivity) ((abs_nonneg _).trans h1)

end wt

/-! ### The target -/

/-- **WP-21d: `interp_statement`.** -/
theorem interp_statement_proof : interp_statement := by
  intro S D B C w hN hreg hσ hσ'
  have hX0 : (0 : ℝ) ≤ S.xChi1 := by linarith [xChi1_ge S hσ']
  have hc1 : ∀ x ∈ Icc (0 : ℝ) S.xChi1, dphi x ^ 2 - dphi2 x ≤ 2 * C.c1 := fun x hx =>
    hN.c1 x ⟨hx.1, hx.2.trans (xChi1_le S hσ)⟩
  have hR := rho_wJet2 0 S.xChi1
  have hWW := (wJet4_wW xIR0 xOR1).toWJet2
  have hab : xIR0 ≤ xOR1 := by norm_num [xIR0, xOR1]
  have hv := reg_jet4_v hreg
  have z0 : (0 : ℝ) < S.xChi0 := by unfold Shrinker.xChi0; linarith
  obtain ⟨e1, e3⟩ := wt_jet_zero_left S hreg hσ'
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `W₁ ≤ (A(B + c₁A))^{1/2}`
    show wl2 rho 0 S.xChi1 (iteratedDeriv 1 (wTilde S w))
      ≤ √(wl2 rho 0 S.xChi1 (iteratedDeriv 0 (wTilde S w))
          * (wl2 rho 0 S.xChi1 (iteratedDeriv 2 (wTilde S w)) + C.c1 * wl2 rho 0 S.xChi1 (iteratedDeriv 0 (wTilde S w))))
    refine interp_le ∅ hX0 hR (wt_cont S hreg hσ (by norm_num)) (wt_cont S hreg hσ (by norm_num))
      (wt_hasDeriv S hreg hσ (j := 0) (by norm_num)) (fun x hx _ => wt_hasDeriv S hreg hσ (j := 1) (by norm_num) x hx)
      ((wt_cont S hreg hσ (j := 2) (by norm_num)).intervalIntegrable_of_Icc hX0)
      (ii_W_sq_of_continuousOn hX0 continuous_rho.continuousOn (wt_cont S hreg hσ (j := 2) (by norm_num)))
      ?_ (interpFlux_eq_zero (wt_jet_zero_right S hreg hσ hσ' (k := 0) (by norm_num))) hc1
    simp [interpFlux, e1]
  · -- `W₃ ≤ (B(D₄ + c₁B))^{1/2}`
    show wl2 rho 0 S.xChi1 (iteratedDeriv 3 (wTilde S w))
      ≤ √(wl2 rho 0 S.xChi1 (iteratedDeriv 2 (wTilde S w))
          * (wl2 rho 0 S.xChi1 (iteratedDeriv 4 (wTilde S w)) + C.c1 * wl2 rho 0 S.xChi1 (iteratedDeriv 2 (wTilde S w))))
    refine interp_le {S.xChi0, S.xChi1} hX0 hR (wt_cont S hreg hσ (by norm_num)) (wt_cont S hreg hσ (by norm_num))
      (wt_hasDeriv S hreg hσ (j := 2) (by norm_num)) (fun x hx hB => ?_) (wt4_ii S hreg hσ hσ')
      (rho_wt4_ii S hreg hσ hσ') ?_
      (interpFlux_eq_zero (wt_jet_zero_right S hreg hσ hσ' (k := 2) (by norm_num))) hc1
    · refine hasDerivAt_iteratedDeriv_of_contDiffAt
        (reg_wt_cd4 S hreg (mem_Ioo_of_wt S hσ (Ioo_subset_Icc_self hx)) ?_ ?_) (by norm_num)
      · intro e; exact hB (by simp [e])
      · intro e; exact hB (by simp [e])
    · simp [interpFlux, e3]
  · -- `V₁ ≤ (V₀(V₂ + c_{1W}V₀))^{1/2}`
    show wl2 wW xIR0 xOR1 (iteratedDeriv 1 (vOf w))
      ≤ √(wl2 wW xIR0 xOR1 (iteratedDeriv 0 (vOf w))
          * (wl2 wW xIR0 xOR1 (iteratedDeriv 2 (vOf w)) + C.C1W * wl2 wW xIR0 xOR1 (iteratedDeriv 0 (vOf w))))
    exact interp_level0 hab hWW hv (v_jet_zero_left hreg (by norm_num)) (v_jet_zero_right hreg (by norm_num)) hN.C1W
  · -- `V₃ ≤ (V₂(V₄ + c_{1W}V₂))^{1/2}`
    show wl2 wW xIR0 xOR1 (iteratedDeriv 3 (vOf w))
      ≤ √(wl2 wW xIR0 xOR1 (iteratedDeriv 2 (vOf w))
          * (wl2 wW xIR0 xOR1 (iteratedDeriv 4 (vOf w)) + C.C1W * wl2 wW xIR0 xOR1 (iteratedDeriv 2 (vOf w))))
    exact interp_level2 hab hWW hv (v_jet_zero_left hreg (by norm_num)) (v_jet_zero_right hreg (by norm_num))
      (reg_W_v4_sq hreg) hN.C1W

/-- info: 'CWFlow.Hairclip.EI.interp_statement_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp_statement_proof

end CWFlow.Hairclip.EI
