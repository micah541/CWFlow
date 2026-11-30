import CWFlow.Hairclip.ModM.NlPairStmt
import CWFlow.Hairclip.E02S.NumE0T

/-!
# Unit M6 (review RM2 R-2): the fixed-function hypothesis `F3Reg` and the `|k|·|u₀|` bound

* **`F3Reg D Bf`** (structural, not numeric): `f₃` even near the tip, `C³` on `(−1, 61)`, `C⁴` off a finite set
  `Bf` with `f₃⁗` bounded on `[0, 60]` off `Bf` (pattern of `EIReg.s5/s5b`). It holds by the definition
  `f₃ = χF − aη₁ − bη₃` (`step3nl_v4c/agent_mod/lyap_copy.py:203`: `a, b` cancel `F′(0)`, `F‴(0)` exactly, the bumps
  `η₁, η₃` are `C³` at their end, `F` solves a linear ODE), taken as the even extension to the line. Status: the
  same as `SlowData.psi3_even` (a property of the construction, not a certificate field and not certifiable by a
  script). Owed (text): one sentence defining `f₃` on the line as the even extension.
* **`ku_bound`**: from `NumE0T.drift` (certified, `|α| ≤ 2.5·10⁻⁴`) at `±α/2`:
  `|k|(|u₀(α)| + 1/40) ≤ 6(1 − AG_MIN)` for `|α| ≤ 5·10⁻⁴` on `[0, x_χ₁]`; at `e02C`, `6(1 − AG_MIN) < 1`
  (`= 0.18709…`), so `al = 1 − k(u₀ + z₀) ≥ 1 − 6(1 − AG_MIN) > 0` for `|z₀| < 1/40` (`al_pos_of`).
-/

open Set

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

/-- **R-2: the regularity of `f₃`** (structural hypothesis; see the module doc). -/
structure F3Reg (D : SlowData) (Bf : Finset ℝ) : Prop where
  /-- (a) even near the tip -/
  even : ∀ x ∈ Ioo (-1 : ℝ) 1, D.f3 (-x) = D.f3 x
  /-- (b) `C³` on `(−1, 61)` -/
  c3 : ContDiffOn ℝ 3 D.f3 (Ioo (-1) 61)
  /-- (c) `C⁴` off the finite set `Bf` -/
  c4 : ∀ x ∈ Ioo (-1 : ℝ) 61, x ∉ Bf → ContDiffAt ℝ 4 D.f3 x
  /-- (c) `f₃⁗` bounded on `[0, 60]` off `Bf` -/
  c4b : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 60, x ∉ Bf → |iteratedDeriv 4 D.f3 x| ≤ M

/-- `|u₀(α)| ≤ 3(|u₀(α/2)| + |u₀(−α/2)|)` (`αψ = u₀(α/2) − u₀(−α/2)`, `α²h = 2(u₀(α/2) + u₀(−α/2))`). -/
theorem abs_u0_le (D : SlowData) (α x : ℝ) :
    |u0 D α x| ≤ 3 * (|u0 D (α / 2) x| + |u0 D (-(α / 2)) x|) := by
  have e : u0 D α x = (u0 D (α / 2) x - u0 D (-(α / 2)) x) + 2 * (u0 D (α / 2) x + u0 D (-(α / 2)) x) := by
    unfold u0; ring
  rw [e]
  have h1 := abs_sub (u0 D (α / 2) x) (u0 D (-(α / 2)) x)
  have h2 := abs_add_le (u0 D (α / 2) x) (u0 D (-(α / 2)) x)
  have h3 := abs_add_le (u0 D (α / 2) x - u0 D (-(α / 2)) x) (2 * (u0 D (α / 2) x + u0 D (-(α / 2)) x))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h3
  have h4 := abs_nonneg (u0 D (α / 2) x)
  have h5 := abs_nonneg (u0 D (-(α / 2)) x)
  linarith

/-- **R-2, the `|k|·|u₀|` bound** from `NumE0T.drift` at `±α/2`. -/
theorem ku_bound {S : Shrinker} {D : SlowData} {C : E02C} (hT : NumE0T S D C) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) S.xChi1) {α : ℝ} (hα : |α| ≤ 5e-4) :
    |S.k x| * (|u0 D α x| + 1 / 40) ≤ 6 * (1 - C.AG_MIN) := by
  have hp : |α / 2| ≤ 2.5e-4 := by rw [abs_div, abs_two]; linarith
  have hm : |-(α / 2)| ≤ 2.5e-4 := by rw [abs_neg]; exact hp
  have dp := (hT.drift x hx (α / 2) hp).1
  have dm := (hT.drift x hx (-(α / 2)) hm).1
  have e1 : ∀ β : ℝ, u0d D β x 0 = u0 D β x := fun β => by simp [u0d]
  rw [e1] at dp dm
  have hk := abs_nonneg (S.k x)
  have hu := abs_u0_le D α x
  have t1 : |S.k x| * |u0 D α x| ≤ 3 * (|S.k x| * |u0 D (α / 2) x| + |S.k x| * |u0 D (-(α / 2)) x|) := by
    have := mul_le_mul_of_nonneg_left hu hk; linarith
  nlinarith [abs_nonneg (u0 D (α / 2) x), abs_nonneg (u0 D (-(α / 2)) x)]

/-- At `e02C`: `6(1 − AG_MIN) < 1`. -/
theorem six_ag_lt : 6 * (1 - e02C.AG_MIN) < 1 := by norm_num [e02C]

/-- **`al > 0` on the jet box with room** (`|z₀| < 1/40`): `1 − k(u₀ + z₀) ≥ 1 − 6(1 − AG_MIN)`. -/
theorem al_pos_of {S : Shrinker} {D : SlowData} {C : E02C} (hT : NumE0T S D C) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) S.xChi1) {α z0 : ℝ} (hα : |α| ≤ 5e-4) (hz : |z0| < 1 / 40) :
    1 - 6 * (1 - C.AG_MIN) ≤ alG (S.k x) (u0 D α x + z0) := by
  have hb := ku_bound hT hx hα
  have h1 : S.k x * (u0 D α x + z0) ≤ |S.k x| * (|u0 D α x| + 1 / 40) := by
    calc S.k x * (u0 D α x + z0) ≤ |S.k x * (u0 D α x + z0)| := le_abs_self _
      _ = |S.k x| * |u0 D α x + z0| := abs_mul _ _
      _ ≤ |S.k x| * (|u0 D α x| + 1 / 40) :=
          mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
  unfold alG; linarith

/-- info: 'CWFlow.Hairclip.ModM.ku_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ku_bound

/-- info: 'CWFlow.Hairclip.ModM.al_pos_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms al_pos_of

/-- info: 'CWFlow.Hairclip.ModM.six_ag_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms six_ag_lt

end CWFlow.Hairclip.ModM
