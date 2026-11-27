import CWFlow.Hairclip.EI.L0Nlow

/-!
# WP-21a: `N_low` along the state at one point from a zone table (`ei:133–134`)

`abs_NlowAt_le`: if the box `Box` of a zone table contains the state point `(w, w′)`, all points `(t, w′)` with
`|t| ≤ |w|` and `(0, t)` with `|t| ≤ |w′|` (true for the IR box and the far box, which are products of symmetric
intervals, `c2_t3d.py:144–149`), and the table fields `d010 … d300, A0, A1, kU` hold on `Box` at `x`, then
`|N_low(x)| ≤ D₀₁₀|w‴| + D₁₀₀|w″| + D₂₀₀s|w″| + D₁₁₀s|w‴| + D₃₀₀s²|w″| + A₀|w| + A₁|w′|` for any `s ≥ |w″(x)|`.
-/

open Set

noncomputable section

namespace CWFlow.Hairclip.EI

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS

theorem abs_NlowAt_le {S : Shrinker} {D : SlowData} {α : ℝ} {w : ℝ → ℝ} {x : ℝ} {Box : ℝ → ℝ → Prop}
    {D010 D100 D200 D110 D300 A0b A1b K s : ℝ}
    (hbox : Box (w x) (deriv w x)) (hbox0 : ∀ t, |t| ≤ |w x| → Box t (deriv w x))
    (hbox1 : ∀ t, |t| ≤ |deriv w x| → Box 0 t)
    (f010 : ∀ ω0 ω1, Box ω0 ω1 → |atB S D d010C α x ω0 ω1| ≤ D010)
    (f100 : ∀ ω0 ω1, Box ω0 ω1 → |atB S D d100C α x ω0 ω1| ≤ D100)
    (f200 : ∀ ω0 ω1, Box ω0 ω1 → |atB S D d200C α x ω0 ω1| ≤ D200)
    (f110 : ∀ ω0 ω1, Box ω0 ω1 → |atB S D d110C α x ω0 ω1| ≤ D110)
    (f300 : ∀ ω0 ω1, Box ω0 ω1 → |atB S D d300C α x ω0 ω1| ≤ D300)
    (fA0 : ∀ ω0 ω1, Box ω0 ω1 → |atB S D A0C α x ω0 ω1| ≤ A0b)
    (fA1 : ∀ ω0 ω1, Box ω0 ω1 → |atB S D A1C α x ω0 ω1| ≤ A1b)
    (fkU : ∀ ω0 ω1, Box ω0 ω1 → atKU S D α x ω0 ≤ K) (hK : K < 1)
    (hs : |iteratedDeriv 2 w x| ≤ s) :
    |NlowAt S D α w x|
      ≤ D010 * |iteratedDeriv 3 w x| + D100 * |iteratedDeriv 2 w x| + D200 * s * |iteratedDeriv 2 w x|
        + D110 * s * |iteratedDeriv 3 w x| + D300 * s ^ 2 * |iteratedDeriv 2 w x|
        + (A0b * |w x| + A1b * |deriv w x|) := by
  rw [NlowAt_eq_u0d]
  refine abs_Nlow_le (f010 _ _ hbox) (f100 _ _ hbox) (f200 _ _ hbox) (f110 _ _ hbox) (f300 _ _ hbox) hs
    (fun t ht => one_sub_ne_of_atKU (fkU t (deriv w x) (hbox0 t ht)) hK)
    (fun t ht => fA0 t _ (hbox0 t ht)) (fun t ht => ?_)
  have h := fA1 0 t (hbox1 t ht)
  unfold atB at h
  rw [add_zero] at h
  exact h

/-- info: 'CWFlow.Hairclip.EI.abs_NlowAt_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abs_NlowAt_le

end CWFlow.Hairclip.EI
