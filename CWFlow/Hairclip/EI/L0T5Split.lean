import CWFlow.Hairclip.EI.L0Nlow

/-!
# WP-21a: (I10) with the zone rule for `T₅` (`ei:77`, `ei:133–134`)

`⟨v, ζf₁⟩_W = −∫_IR (Wζv)′f − ∫_{Z₁} (Wζv)′f − ∫_OR (Wζv)′f` on `[10.25, 60]` for `f` continuous, differentiable
off the finite set `B` with interval-integrable derivative `f₁` (`T5_split_statement`). The flux `Wζvf` vanishes at
both ends because `ζ(10.25) = ζ(60) = 0`; the identity is Toolkit's `cutoff_ibp_identity` with `W = e^{−ψ}`,
`P₁ = ψ′`, and `(Wζv)′ = W(ζv′ + (ζ′ − ψ′ζ)v)` (`deriv_Wzv`); the global integral is then split at `16.25`, `57`.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EI

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS
  CWFlow.Hairclip.Toolkit

/-- The integrand `W(ζv′ + (ζ′ − ψ′ζ)v)f = (Wζv)′f` of (I10). -/
def gI10 (w f : ℝ → ℝ) (x : ℝ) : ℝ := wW x * cutoffDer dpsi zeta (zj 1) (vOf w) (vd1 w) x * f x

theorem t5_split : T5_split_statement := by
  intro D B w f f1 hw hf df hf1
  have hab : xIR0 ≤ xOR1 := by norm_num [xIR0, xOR1]
  have sO : Icc xIR0 xOR1 ⊆ O61 := zone_sub_O61
  have hW1 : WJet1 xIR0 xOR1 wW dpsi := WJet2.toWJet1 (wJet4_wW xIR0 xOR1).toWJet2
  have hid := cutoff_ibp_identity B hab hW1 continuous_zetaL0.continuousOn
    ((continuous_zj (j := 1) (by norm_num)).continuousOn) (fun x _ => hasDerivAt_zetaL0 x)
    ((continuousOn_v hw).mono sO) ((continuousOn_vd1 hw).mono sO)
    (fun x hx => hasDerivAt_v hw (sO (Ioo_subset_Icc_self hx))) hf df hf1
    (by rw [zeta_of_le (by norm_num [xIR0])]; ring) (by rw [zeta_of_ge (by norm_num [xOR1])]; ring)
  have cG : ContinuousOn (gI10 w f) (Icc xIR0 xOR1) :=
    (continuous_wW.continuousOn.mul ((continuousOn_cutoffDer hw).mono sO)).mul hf
  have iG : ∀ {p q : ℝ}, xIR0 ≤ p → p ≤ q → q ≤ xOR1 → IntervalIntegrable (gI10 w f) volume p q :=
    fun hp hpq hq => (cG.mono (Icc_subset_Icc hp hq)).intervalIntegrable_of_Icc hpq
  have hcg : ∀ {p q : ℝ}, xIR0 ≤ p → p ≤ q → q ≤ xOR1 →
      (∫ x in p..q, deriv (fun y => wW y * zeta y * vOf w y) x * f x) = ∫ x in p..q, gI10 w f x := by
    intro p q hp hpq hq
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hpq] at hx
    simp only [gI10, deriv_Wzv hw (sO (Icc_subset_Icc hp hq hx))]
  have h1 : xIR0 ≤ xIR1 := hIRle
  have h2 : xIR1 ≤ xOR0 := hZ1le
  have h3 : xOR0 ≤ xOR1 := hORle
  have hsplit : (∫ x in xIR0..xOR1, gI10 w f x)
      = (∫ x in xIR0..xIR1, gI10 w f x) + (∫ x in xIR1..xOR0, gI10 w f x) + ∫ x in xOR0..xOR1, gI10 w f x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (iG le_rfl h1 (h2.trans h3)) (iG h1 h2 h3),
      intervalIntegral.integral_add_adjacent_intervals (iG le_rfl (h1.trans h2) h3) (iG (h1.trans h2) h3 le_rfl)]
  calc (∫ x in xIR0..xOR1, wW x * vOf w x * (zeta x * f1 x)) = -(∫ x in xIR0..xOR1, gI10 w f x) := by
        rw [hid, intervalIntegral.integral_neg]; try rfl
    _ = _ := by
        rw [hsplit, hcg le_rfl h1 (h2.trans h3), hcg h1 h2 h3, hcg (h1.trans h2) h3 le_rfl]; ring

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.EI.t5_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t5_split

end CWFlow.Hairclip.EI
