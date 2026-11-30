import CWFlow.Hairclip.E02S.Hyp

/-!
# WP-20-S2: the widened box member B1(c) on `[0, 16.25]` (review B-1, T-3; new file, `BSMembers.lean` unchanged)

`BSMembers.B1cBox.ir` states `|w|, |w′| ≤ 10⁻³` on `[10.25, 16.25]` only. The E0 cubic table and the E2 tables need
it on `[0, 16.25]` (`JetBox16`). The verifier certifies the wider box: `closure.sramp_sup` (`closure.py:34–49`) bounds
`max(sup|w|, sup|w′|)` with the `K_ρ` pointwise bound for `K₁₂ = K_ρ(12)` and `K_ρ(16.25)` over all shapes with
`Λ ≤ s_hi²`; `ρ` is decreasing, so the bound holds on `[0, 16.25]`; `box_assert` compares it with `10⁻³` at every
march step and at the tail anchor (`Bb_IR_jet`, worst ratio 0.7475). `B1cBox16` is the member with the wide box;
the bridges give back `B1cBox` and the E0/E2 boxes.
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.E02S

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.EIS

/-- **Member B1(c) with the jet box on `[0, 16.25]`** (`bootstrap_v44.tex:37` as corrected by review T-3). -/
structure B1cBox16 (S : Shrinker) (α : ℝ) (w : ℝ → ℝ) : Prop where
  base : B1cBox S α w
  ir16 : ∀ x ∈ Icc (0 : ℝ) 16.25, |w x| ≤ 1e-3 ∧ |wD1 w x| ≤ 1e-3

variable {S : Shrinker} {α : ℝ} {w : ℝ → ℝ}

theorem B1cBox16.toB1cBox (h : B1cBox16 S α w) : B1cBox S α w := h.base

theorem wD1_eq_deriv {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 34.25) : wD1 w x = deriv w x := by
  unfold wD1
  apply derivWithin_of_mem_nhds
  apply Icc_mem_nhds <;> simp only [XS] <;> linarith [hx.1, hx.2]

/-- The bridge to the E0/E2 statements. -/
theorem B1cBox16.jetBox16 (h : B1cBox16 S α w) : JetBox16 w := fun x hx => by
  have := h.ir16 x hx
  rw [wD1_eq_deriv ⟨hx.1, by linarith [hx.2]⟩] at this
  exact this

theorem B1cBox16.e0Box (h : B1cBox16 S α w) : E0Box α w := ⟨h.base.alpha, h.base.w34⟩

theorem B1cBox16.e2Box (h : B1cBox16 S α w) : E2Box α w := by
  refine ⟨h.base.alpha, fun x hx => ?_⟩
  have := h.base.tip x hx
  rw [wD1_eq_deriv ⟨hx.1, by linarith [hx.2]⟩] at this
  exact this

/-- Conversely the old member plus `JetBox16` give the new one. -/
theorem B1cBox16.of_jetBox16 (h : B1cBox S α w) (hj : JetBox16 w) : B1cBox16 S α w := by
  refine ⟨h, fun x hx => ?_⟩
  rw [wD1_eq_deriv ⟨hx.1, by linarith [hx.2]⟩]
  exact hj x hx

/-- info: 'CWFlow.Hairclip.E02S.B1cBox16.jetBox16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms B1cBox16.jetBox16

/-- info: 'CWFlow.Hairclip.E02S.B1cBox16.e2Box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms B1cBox16.e2Box

/-- info: 'CWFlow.Hairclip.E02S.B1cBox16.of_jetBox16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms B1cBox16.of_jetBox16

end CWFlow.Hairclip.E02S
