import CWFlow.Hairclip.K6.NumericsK6C
import CWFlow.Hairclip.K6.HairT13

/-!
# K6: `c̄` and `C₁` of `T₃` from the box hypotheses (B-a)–(B-d) and the certified tables

`ei_lemma_v4c_v44.tex:44` and `:131`: `c̄ = c^G`, `|c′| ≤ c_a + c_b|g′| ≤ C₁ = c_a^G + c_b^G s_{g1}`; here `G` is the max
over IR, ZA, ZB (`rhs_iv.py:122–124`, `TG = mx(TF, T('IR'))`, `TF = mx(ZA, ZB)`): `c^G = 0.0033654761100478945`
(ZB), `c_a^G = 6.164049716517186e-05` (ZB), `c_b^G = 0.1651209793053568` (ZB).

`w₀, w₁, w₂` are `w, w′, w″` on `[10.25, 60]`; the hypotheses are (B-a) `|α| ≤ 2.5·10⁻⁴`, (B-b) the IR jet box,
(B-c) `|w′| ≤ 0.02` on `[16.25, 60]`, (B-d) `|w| ≤ 0.02` on `[16.25, 26]`, `≤ ½` on `[26, 60]` (`ei:49–52`), and
`|w″| ≤ s_{g1}` on `[10.25, 60]` (`ei:42`, `s_{g1} = max(s_Z, S_{2r})`).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.K6

open CWFlow.Hairclip.Step3 NumK6

theorem contDiff_u0 (D : SlowData) (α : ℝ) : ContDiff ℝ 4 (u0 D α) := by
  unfold u0
  exact (contDiff_const.mul D.psi3_contDiff).add (contDiff_const.mul D.h2_contDiff)

theorem hasDerivAt_u0j (D : SlowData) (α x : ℝ) (j : ℕ) (hj : j < 4) :
    HasDerivAt (fun y => u0j D α y j) (u0j D α x (j + 1)) x := by
  have h := ((contDiff_u0 D α).differentiable_iteratedDeriv j (by exact_mod_cast hj)) x
  unfold u0j
  rw [iteratedDeriv_succ]
  exact h.hasDerivAt

theorem continuous_u0j (D : SlowData) (α : ℝ) (j : ℕ) (hj : j ≤ 4) : Continuous fun y => u0j D α y j :=
  (contDiff_u0 D α).continuous_iteratedDeriv j (by exact_mod_cast hj)

/-- `cAt` of WP-16 is `cQ` along the state. -/
theorem cAt_eq (S : Shrinker) (D : SlowData) (α : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    GraphOp.cAt S D α w x = cQ (S.k x) (u0j D α x 0 + w x) (u0j D α x 1 + deriv w x) := by
  simp [GraphOp.cAt, u0j, cq_eq]

/-- The three bounds at one point of `[10.25, 60]`, by zone. -/
theorem coef_bounds (S : Shrinker) (D : SlowData) (N : CTables S D) {α x ω0 ω1 : ℝ} (hx : x ∈ Icc xIR0 xOR1)
    (hα : |α| ≤ 2.5e-4)
    (hIR : x ∈ Icc xIR0 xIR1 → |ω0| ≤ 1e-3 ∧ |ω1| ≤ 1e-3) (hc : x ∈ Icc xIR1 xOR1 → |ω1| ≤ 0.02)
    (hd1 : x ∈ Icc xIR1 26 → |ω0| ≤ 0.02) (hd2 : x ∈ Icc 26 xOR1 → |ω0| ≤ 0.5) :
    |cQ (S.k x) (u0j D α x 0 + ω0) (u0j D α x 1 + ω1)| ≤ 0.0033654761100478945 ∧
    |cA (S.k x) (S.m x) (u0j D α x 0 + ω0) (u0j D α x 1 + ω1) (u0j D α x 2)| ≤ 6.164049716517186e-05 ∧
    |cU1 (S.k x) (u0j D α x 0 + ω0) (u0j D α x 1 + ω1)| ≤ 0.1651209793053568 := by
  obtain ⟨hx0, hx1⟩ := hx
  rcases le_total x xIR1 with h1 | h1
  · have hb := hIR ⟨hx0, h1⟩
    obtain ⟨a1, a2, a3⟩ := N.IR x ⟨hx0, h1⟩ α ω0 ω1 ⟨hα, hb.1, hb.2⟩
    exact ⟨a1.trans (by norm_num), a2.trans (by norm_num), a3.trans (by norm_num)⟩
  rcases le_total x 34.25 with h2 | h2
  · have hw0 : |ω0| ≤ (fun y : ℝ => if y < 26 then (0.02 : ℝ) else 0.5) x := by
      by_cases h : x < 26
      · simp only [h, if_true]; exact hd1 ⟨h1, h.le⟩
      · simp only [h, if_false]; exact hd2 ⟨not_lt.1 h, hx1⟩
    obtain ⟨a1, a2, a3⟩ := N.ZA x ⟨h1, h2⟩ α ω0 ω1 ⟨hα, hw0, hc ⟨h1, hx1⟩⟩
    exact ⟨a1.trans (by norm_num), a2.trans (by norm_num), a3.trans (by norm_num)⟩
  · have h26 : (26 : ℝ) ≤ x := le_trans (by norm_num) h2
    exact N.ZB x ⟨h2, hx1⟩ α ω0 ω1 ⟨hα, hd2 ⟨h26, hx1⟩, hc ⟨le_trans (by norm_num [xIR1]) h2, hx1⟩⟩

/-- **`c` and `c′` along the state**: under (B-a)–(B-d) and `|w″| ≤ s_{g1}`, the coefficient
`c(x) = 1 − J⁻⁴` at `U = u₀ + w` is `C¹` on `[10.25, 60]` with
`c′ = c^a + c^b w″`, `|c| ≤ c^G`, `|c′| ≤ c_a^G + c_b^G s_{g1}` (`ei:44`, `ei:131`). -/
theorem c_state (S : Shrinker) (D : SlowData) (N : CTables S D) {α sg1 : ℝ} {w0 w1 w2 : ℝ → ℝ}
    (hα : |α| ≤ 2.5e-4) (hw : C1J xIR0 xOR1 w0 w1) (hw' : C1J xIR0 xOR1 w1 w2)
    (hIR : ∀ x ∈ Icc xIR0 xIR1, |w0 x| ≤ 1e-3 ∧ |w1 x| ≤ 1e-3) (hc : ∀ x ∈ Icc xIR1 xOR1, |w1 x| ≤ 0.02)
    (hd1 : ∀ x ∈ Icc xIR1 26, |w0 x| ≤ 0.02) (hd2 : ∀ x ∈ Icc 26 xOR1, |w0 x| ≤ 0.5)
    (hg : ∀ x ∈ Icc xIR0 xOR1, |w2 x| ≤ sg1) :
    C1J xIR0 xOR1 (fun x => cQ (S.k x) (u0j D α x 0 + w0 x) (u0j D α x 1 + w1 x))
      (fun x => cA (S.k x) (S.m x) (u0j D α x 0 + w0 x) (u0j D α x 1 + w1 x) (u0j D α x 2)
        + cU1 (S.k x) (u0j D α x 0 + w0 x) (u0j D α x 1 + w1 x) * w2 x) ∧
    (∀ x ∈ Icc xIR0 xOR1, |cQ (S.k x) (u0j D α x 0 + w0 x) (u0j D α x 1 + w1 x)| ≤ 0.0033654761100478945) ∧
    (∀ x ∈ Icc xIR0 xOR1, |cA (S.k x) (S.m x) (u0j D α x 0 + w0 x) (u0j D α x 1 + w1 x) (u0j D α x 2)
        + cU1 (S.k x) (u0j D α x 0 + w0 x) (u0j D α x 1 + w1 x) * w2 x|
        ≤ 6.164049716517186e-05 + 0.1651209793053568 * sg1) := by
  have B := fun x (hx : x ∈ Icc xIR0 xOR1) => coef_bounds S D N (ω0 := w0 x) (ω1 := w1 x) hx hα
    (fun h => hIR x h) (fun h => hc x h) (fun h => hd1 x h) (fun h => hd2 x h)
  -- `Q ≠ 0` on `[10.25, 60]`: otherwise `c = 1`
  have hQ : ∀ x ∈ Icc xIR0 xOR1, Qc (S.k x) (u0j D α x 0 + w0 x) (u0j D α x 1 + w1 x) ≠ 0 := by
    intro x hx h0
    have := (B x hx).1
    rw [cQ, h0] at this
    norm_num at this
  set U0 : ℝ → ℝ := fun x => u0j D α x 0 + w0 x with hU0
  set U1 : ℝ → ℝ := fun x => u0j D α x 1 + w1 x with hU1
  have cU0c : ContinuousOn U0 (Icc xIR0 xOR1) := (continuous_u0j D α 0 (by norm_num)).continuousOn.add hw.c
  have cU1c : ContinuousOn U1 (Icc xIR0 xOR1) := (continuous_u0j D α 1 (by norm_num)).continuousOn.add hw.c'
  have ck := (continuous_k S).continuousOn (s := Icc xIR0 xOR1)
  have cm := (continuous_m S).continuousOn (s := Icc xIR0 xOR1)
  have ca2 := (continuous_u0j D α 2 (by norm_num)).continuousOn (s := Icc xIR0 xOR1)
  have cw2 := hw'.c'
  have cQc : ContinuousOn (fun x => Qc (S.k x) (U0 x) (U1 x)) (Icc xIR0 xOR1) := by unfold Qc; fun_prop
  have hQ2 : ∀ x ∈ Icc xIR0 xOR1, Qc (S.k x) (U0 x) (U1 x) ^ 2 ≠ 0 := fun x hx => pow_ne_zero _ (hQ x hx)
  have hQ3 : ∀ x ∈ Icc xIR0 xOR1, Qc (S.k x) (U0 x) (U1 x) ^ 3 ≠ 0 := fun x hx => pow_ne_zero _ (hQ x hx)
  have ci2 : ContinuousOn (fun x => (Qc (S.k x) (U0 x) (U1 x) ^ 2)⁻¹) (Icc xIR0 xOR1) := (cQc.pow 2).inv₀ hQ2
  have ci3 : ContinuousOn (fun x => (Qc (S.k x) (U0 x) (U1 x) ^ 3)⁻¹) (Icc xIR0 xOR1) := (cQc.pow 3).inv₀ hQ3
  refine ⟨⟨?_, ?_, fun x hx => ?_⟩, fun x hx => (B x hx).1, fun x hx => ?_⟩
  · show ContinuousOn (fun x => 1 - (Qc (S.k x) (U0 x) (U1 x) ^ 2)⁻¹) _
    fun_prop
  · show ContinuousOn (fun x => 2 * (Qc (S.k x) (U0 x) (U1 x) ^ 3)⁻¹ * (-(2 * U0 x * (1 - S.k x * U0 x))) * S.m x
      + 2 * (Qc (S.k x) (U0 x) (U1 x) ^ 3)⁻¹ * (-(2 * S.k x * (1 - S.k x * U0 x))) * U1 x
      + 2 * (Qc (S.k x) (U0 x) (U1 x) ^ 3)⁻¹ * (2 * U1 x) * u0j D α x 2
      + 2 * (Qc (S.k x) (U0 x) (U1 x) ^ 3)⁻¹ * (2 * U1 x) * w2 x) _
    fun_prop
  · have hxI := Ioo_subset_Icc_self hx
    have dk := GraphOp.Fr.hasDerivAt_k S x
    have dU0 : HasDerivAt U0 (U1 x) x := (hasDerivAt_u0j D α x 0 (by norm_num)).add (hw.d x hx)
    have dU1 : HasDerivAt U1 (u0j D α x 2 + w2 x) x := (hasDerivAt_u0j D α x 1 (by norm_num)).add (hw'.d x hx)
    have dQ := ((dk.mul dU0).const_sub 1).pow 2 |>.add (dU1.pow 2)
    have dc := ((dQ.pow 2).inv (hQ2 x hxI)).const_sub 1
    have hq := hQ x hxI
    refine dc.congr_deriv ?_
    simp only [hU0, hU1, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.pow_apply] at hq ⊢
    simp only [Qc, cA, cK, cU0, cU1] at hq ⊢
    field_simp
    ring
  · obtain ⟨-, h2, h3⟩ := B x hx
    refine (abs_add_le _ _).trans (add_le_add h2 ?_)
    rw [abs_mul]
    exact mul_le_mul h3 (hg x hx) (abs_nonneg _) (by norm_num)

/-- **`T₃`, level 0, for the state's coefficient** (`ei:131`, `ei:100` first line): under (B-a)–(B-d),
`|w″| ≤ s_{g1}` and for `v` of the U-1 class (`v = v′ = 0` at both ends),
`⟨v, (c v‴)′⟩_W ≤ c̄V₂² + (C₁ + 2Ψ₁c̄)V₁V₂ + (Ψ₁C₁ + Ψ₂c̄)V₀V₂` with `c̄ = c^G`, `C₁ = c_a^G + c_b^G s_{g1}`. -/
theorem t3_state (S : Shrinker) (D : SlowData) (Nw : WeightSups) (Nc : CTables S D) {α sg1 : ℝ}
    {w0 w1 w2 : ℝ → ℝ} {B : Finset ℝ} {v0 v1 v2 v3 v4 : ℝ → ℝ}
    (hα : |α| ≤ 2.5e-4) (hw : C1J xIR0 xOR1 w0 w1) (hw' : C1J xIR0 xOR1 w1 w2)
    (hIR : ∀ x ∈ Icc xIR0 xIR1, |w0 x| ≤ 1e-3 ∧ |w1 x| ≤ 1e-3) (hc : ∀ x ∈ Icc xIR1 xOR1, |w1 x| ≤ 0.02)
    (hd1 : ∀ x ∈ Icc xIR1 26, |w0 x| ≤ 0.02) (hd2 : ∀ x ∈ Icc 26 xOR1, |w0 x| ≤ 0.5)
    (hg : ∀ x ∈ Icc xIR0 xOR1, |w2 x| ≤ sg1)
    (hv : Jet4 xIR0 xOR1 B v0 v1 v2 v3 v4) (h0a : v0 xIR0 = 0) (h1a : v1 xIR0 = 0) (h0b : v0 xOR1 = 0)
    (h1b : v1 xOR1 = 0) :
    ∫ x in xIR0..xOR1, wW x * v0 x
        * ((cA (S.k x) (S.m x) (u0j D α x 0 + w0 x) (u0j D α x 1 + w1 x) (u0j D α x 2)
            + cU1 (S.k x) (u0j D α x 0 + w0 x) (u0j D α x 1 + w1 x) * w2 x) * v3 x
          + cQ (S.k x) (u0j D α x 0 + w0 x) (u0j D α x 1 + w1 x) * v4 x)
      ≤ 0.0033654761100478945 * wl2 wW xIR0 xOR1 v2 ^ 2
        + ((6.164049716517186e-05 + 0.1651209793053568 * sg1) + 2.6097426516941864 * 0.0033654761100478945)
          * (wl2 wW xIR0 xOR1 v1 * wl2 wW xIR0 xOR1 v2)
        + (1.3048713258470932 * (6.164049716517186e-05 + 0.1651209793053568 * sg1)
          + 1.6954376780660845 * 0.0033654761100478945) * (wl2 wW xIR0 xOR1 v0 * wl2 wW xIR0 xOR1 v2) := by
  obtain ⟨hC, hcb, hc'b⟩ := c_state S D Nc hα hw hw' hIR hc hd1 hd2 hg
  exact t3_hair Nw hC hv h0a h1a h0b h1b hcb hc'b

/-- info: 'CWFlow.Hairclip.K6.t3_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t3_state

end CWFlow.Hairclip.K6
