import CWFlow.Hairclip.K6.T1
import CWFlow.Hairclip.K6.T3
import CWFlow.Hairclip.K6.HairT2

/-!
# K6: `T₁` and `T₃` at level 0 for the hair-clip weight on `[10.25, 60]`, and the sum `T₁ + T₃ + T₂(IR)`

`ei_lemma_v4c_v44.tex:129` (i), `:131` (iii), `:130` (ii); the level-0 lines of `I₀` that these give,
`ei:100` (first line: `a_f W₁² + b_f B² + c̄V₂² + (C₁ + 2Ψ₁c̄)V₁V₂ + (Ψ₁C₁ + Ψ₂c̄)V₀V₂`) and `ei:95` (`−μ₁V₀² − ½V₂²`);
verifier `rhs_iv.py:158–159` and `:365`.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.K6

open CWFlow.Hairclip.Step3

theorem xIR0_le_xOR1 : xIR0 ≤ xOR1 := by norm_num [xIR0, xOR1]

section Coef
variable (S : Shrinker) (a b : ℝ)

theorem c1j_a2 : C1J a b (a2H S) (a2H' S) := by
  have := continuous_k S; have := continuous_m S
  refine ⟨by unfold a2H; fun_prop, by unfold a2H'; fun_prop, fun x _ => ?_⟩
  exact ((GraphOp.Fr.hasDerivAt_k S x).pow 2).neg.congr_deriv (by (try simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.pow_apply]); unfold a2H'; push_cast; ring)

theorem c1j_a2' : C1J a b (a2H' S) (a2H'' S) := by
  have := continuous_k S; have := continuous_m S; have := continuous_p S
  refine ⟨by unfold a2H'; fun_prop, by unfold a2H''; fun_prop, fun x _ => ?_⟩
  exact (((GraphOp.Fr.hasDerivAt_k S x).const_mul 2).mul (GraphOp.Fr.hasDerivAt_m S x)).neg.congr_deriv (by (try simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.pow_apply]); unfold a2H''; ring)

theorem c1j_a1 : C1J a b (a1H S) (a1H' S) := by
  have := continuous_k S; have := continuous_m S; have := continuous_p S; have := continuous_q S
  refine ⟨by unfold a1H ccH; fun_prop, by unfold a1H'; fun_prop, fun x _ => ?_⟩
  exact ((((GraphOp.Fr.hasDerivAt_k S x).const_mul 7).mul (GraphOp.Fr.hasDerivAt_m S x)).add ((GraphOp.Fr.hasDerivAt_q S x).div_const 4)).neg.congr_deriv
    (by (try simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.pow_apply]); unfold a1H'; ring)

theorem continuousOn_e0 : ContinuousOn (e0H S) (Icc a b) := by
  have := continuous_k S; have := continuous_m S; have := continuous_p S
  unfold e0H; fun_prop

end Coef

/-- **`T₁`, level 0, hair clip** (`ei:129`): for `v` of the U-1 class on `[10.25, 60]` with `v = v′ = 0` at both ends,
`⟨v, L₁v⟩_W ≤ −MU1·V₀² − ½V₂²`, `MU1 = 0.1555226466184065`. -/
theorem t1_hair (S : Shrinker) (N : NumK6.Garding S) {B : Finset ℝ} {v0 v1 v2 v3 v4 : ℝ → ℝ}
    (hv : Jet4 xIR0 xOR1 B v0 v1 v2 v3 v4) (h0a : v0 xIR0 = 0) (h1a : v1 xIR0 = 0) (h0b : v0 xOR1 = 0)
    (h1b : v1 xOR1 = 0) :
    ∫ x in xIR0..xOR1, wW x * v0 x * L1Hair S x (v0 x) (v1 x) (v2 x) (v4 x)
      ≤ -0.1555226466184065 * wl2 wW xIR0 xOR1 v0 ^ 2 - (1 / 2) * wl2 wW xIR0 xOR1 v2 ^ 2 :=
  t1_level0_mu xIR0_le_xOR1 (wJet4_wW _ _) (c1j_a2 S _ _) (c1j_a2' S _ _) (c1j_a1 S _ _) (continuousOn_e0 S _ _)
    hv h0a h1a h0b h1b N.MU1

/-- **`T₃`, level 0, hair clip** (`ei:131`): for `c ∈ C¹([10.25, 60])` with `|c| ≤ c̄`, `|c′| ≤ C₁` and `v` of the U-1
class with `v = v′ = 0` at both ends, `⟨v, (cv‴)′⟩_W ≤ c̄V₂² + (C₁ + 2Ψ₁c̄)V₁V₂ + (Ψ₁C₁ + Ψ₂c̄)V₀V₂` with the
certified `Ψ₁ = PSI1`, `Ψ₂ = PSI2`, `2Ψ₁ = two_PSI1 = 2.6097426516941864`. -/
theorem t3_hair (Nw : NumK6.WeightSups) {B : Finset ℝ} {c c' v0 v1 v2 v3 v4 : ℝ → ℝ} {cbar C1 : ℝ}
    (hc : C1J xIR0 xOR1 c c') (hv : Jet4 xIR0 xOR1 B v0 v1 v2 v3 v4) (h0a : v0 xIR0 = 0) (h1a : v1 xIR0 = 0)
    (h0b : v0 xOR1 = 0) (h1b : v1 xOR1 = 0) (hcb : ∀ x ∈ Icc xIR0 xOR1, |c x| ≤ cbar)
    (hc'b : ∀ x ∈ Icc xIR0 xOR1, |c' x| ≤ C1) :
    ∫ x in xIR0..xOR1, wW x * v0 x * (c' x * v3 x + c x * v4 x)
      ≤ cbar * wl2 wW xIR0 xOR1 v2 ^ 2
        + (C1 + 2.6097426516941864 * cbar) * (wl2 wW xIR0 xOR1 v1 * wl2 wW xIR0 xOR1 v2)
        + (1.3048713258470932 * C1 + 1.6954376780660845 * cbar) * (wl2 wW xIR0 xOR1 v0 * wl2 wW xIR0 xOR1 v2) := by
  have h := t3_level0 xIR0 xOR1 B wW dpsi psiP2 c c' v0 v1 v2 v3 v4 cbar C1 1.3048713258470932 1.6954376780660845
    xIR0_le_xOR1 (wJet4_wW _ _).toWJet2 hc hv h0a h1a h0b h1b hcb hc'b
    (fun x hx => ⟨dpsi_nonneg (le_trans (by norm_num [xIR0]) hx.1), Nw.PSI1 x hx⟩) Nw.PSI2
  have e : (2 : ℝ) * 1.3048713258470932 = 2.6097426516941864 := by norm_num
  rw [e] at h
  exact h

/-- **The level-0 sum `T₁ + T₃ + T₂(IR)`** (`ei:95`, `ei:100` first line): with `v = ζg` on IR,
`⟨v, L₁v⟩_W + ⟨v, (cv‴)′⟩_W + (−⟨v, [L₁, ζ]g⟩_{W,IR})
  ≤ −MU1 V₀² − ½V₂² + c̄V₂² + (C₁ + 2Ψ₁c̄)V₁V₂ + (Ψ₁C₁ + Ψ₂c̄)V₀V₂ + a_f‖g‖²_{ρ,IR} + b_f‖g′‖²_{ρ,IR}`.
(The OR part of `⟨v, T₂⟩_W` is in `K₀^OR`, `ei:79`; not part of this statement.) -/
theorem ei_level0_T123 (S : Shrinker) (Ng : NumK6.Garding S) (Nw : NumK6.WeightSups) (Nt : NumK6.T2IR S)
    {B : Finset ℝ} {c c' v0 v1 v2 v3 v4 g0 g1 g2 g3 : ℝ → ℝ} {cbar C1 : ℝ}
    (hv : Jet4 xIR0 xOR1 B v0 v1 v2 v3 v4) (h0a : v0 xIR0 = 0) (h1a : v1 xIR0 = 0) (h0b : v0 xOR1 = 0)
    (h1b : v1 xOR1 = 0) (hc : C1J xIR0 xOR1 c c') (hcb : ∀ x ∈ Icc xIR0 xOR1, |c x| ≤ cbar)
    (hc'b : ∀ x ∈ Icc xIR0 xOR1, |c' x| ≤ C1) (hg : Jet3 xIR0 xIR1 g0 g1 g2 g3)
    (hvg : ∀ x ∈ Icc xIR0 xIR1, v0 x = zeta x * g0 x) :
    (∫ x in xIR0..xOR1, wW x * v0 x * L1Hair S x (v0 x) (v1 x) (v2 x) (v4 x))
      + (∫ x in xIR0..xOR1, wW x * v0 x * (c' x * v3 x + c x * v4 x))
      + (-∫ x in xIR0..xIR1, wW x * v0 x * commHair S x (g0 x) (g1 x) (g2 x) (g3 x))
      ≤ -0.1555226466184065 * wl2 wW xIR0 xOR1 v0 ^ 2 - (1 / 2) * wl2 wW xIR0 xOR1 v2 ^ 2
        + cbar * wl2 wW xIR0 xOR1 v2 ^ 2
        + (C1 + 2.6097426516941864 * cbar) * (wl2 wW xIR0 xOR1 v1 * wl2 wW xIR0 xOR1 v2)
        + (1.3048713258470932 * C1 + 1.6954376780660845 * cbar) * (wl2 wW xIR0 xOR1 v0 * wl2 wW xIR0 xOR1 v2)
        + 0.06955503763448807 * (∫ x in xIR0..xIR1, rho x * g0 x ^ 2)
        + 0.03935891543587019 * ∫ x in xIR0..xIR1, rho x * g1 x ^ 2 := by
  have hab : xIR0 ≤ xIR1 := by norm_num [xIR0, xIR1]
  have e : ∫ x in xIR0..xIR1, wW x * v0 x * commHair S x (g0 x) (g1 x) (g2 x) (g3 x)
      = ∫ x in xIR0..xIR1, wW x * (zeta x * g0 x) * commHair S x (g0 x) (g1 x) (g2 x) (g3 x) := by
    refine integral_congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    simp only [hvg x hx]
  rw [e]
  have h1 := t1_hair S Ng hv h0a h1a h0b h1b
  have h3 := t3_hair Nw hc hv h0a h1a h0b h1b hcb hc'b
  have h2 := t2_IR_hair_le S Nt hg
  linarith

/-- info: 'CWFlow.Hairclip.K6.ei_level0_T123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ei_level0_T123

end CWFlow.Hairclip.K6
