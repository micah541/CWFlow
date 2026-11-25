import CWFlow.Hairclip.DefsEnergy

/-!
# WP-8: non-vacuity of the definitions

The fields of `Shrinker` are consistent: the straight line `x ↦ −i x` through the origin (curvature `0`, `p = 0`,
`q = x`) satisfies all of them, with `σ_tip = 0` and limit tangent `−i`. So no field of the structure is contradictory
by itself. The line is of course not `S₁`: it is excluded by the numerical hypotheses (`k(0) ≥ 1.5398`,
`σ_tip ∈ [−2.2490776515195, −2.2490776505754]`), which are fields of `Numerics` (WP-13), not of `Shrinker`.
Likewise `SlowData` is inhabited (by zero functions).

Record: `writeup/lean_wp/WP8/DEFS_DESIGN.md`, section "Non-vacuity".
-/

open Set Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip

open CWFlow.Curve

namespace Step3

/-- The line `x ↦ −i x`. -/
private def lineΓ (y : ℝ) : ℂ := -Complex.I * (y : ℂ)

private theorem line_hasDerivAt (x : ℝ) : HasDerivAt lineΓ (-Complex.I) x := by
  have h : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have h2 := h.const_mul (-Complex.I)
  rw [mul_one] at h2
  exact h2

private theorem line_deriv : deriv lineΓ = fun _ => -Complex.I :=
  funext fun x => (line_hasDerivAt x).deriv

private theorem line_deriv2 : deriv (deriv lineΓ) = fun _ => 0 := by
  rw [line_deriv]
  funext x
  simp

private theorem line_curv : curv lineΓ = fun _ => 0 := by
  funext x
  unfold curv
  rw [line_deriv2]
  simp

/-- The straight line `x ↦ −i x` satisfies every field of `Shrinker`. -/
def lineShrinker : Shrinker where
  Γ := lineΓ
  smooth := by
    show ContDiff ℝ ∞ (fun y : ℝ => -Complex.I * (y : ℂ))
    exact contDiff_const.mul Complex.ofRealCLM.contDiff
  unit := fun x => by rw [line_deriv]; simp
  sym := fun x => by simp [lineΓ]
  tip_tangent := by rw [line_deriv]
  profile := fun x => by
    rw [line_curv, line_deriv]
    simp [lineΓ, Complex.inner]
  sigmaTip := 0
  q_asymp := by
    have h : (fun x : ℝ => inner ℝ (lineΓ x) (deriv lineΓ x) - x) = fun _ => 0 := by
      funext x
      rw [line_deriv]
      simp [lineΓ, Complex.inner]
    rw [h]
    exact tendsto_const_nhds
  rayDir := -Complex.I
  rayDir_tendsto := by
    rw [line_deriv]
    exact tendsto_const_nhds

/-- For the line: `k = 0`. -/
theorem lineShrinker_k (x : ℝ) : lineShrinker.k x = 0 := by
  show curv lineΓ x = 0
  rw [line_curv]

/-- `SlowData` is inhabited. -/
def zeroSlowData : SlowData where
  psi3 := fun _ => 0
  h2 := fun _ => 0
  lamt := 0
  f3 := fun _ => 0
  psi3_contDiff := contDiff_const
  h2_contDiff := contDiff_const
  psi3_even := fun _ => rfl
  h2_even := fun _ => rfl

/-- The line is a tip chart of itself (`u = 0`, `θ = id`), so (GS) holds for it: the predicates are satisfiable. -/
theorem lineShrinker_GS : GS lineShrinker lineShrinker.Γ 0 := by
  refine ⟨fun _ => 0, id, ⟨contDiffOn_const, contDiffOn_id, injOn_id _, ?_, ?_⟩, rfl, ?_, ?_⟩
  · intro x hx
    rw [derivWithin_id x _ (uniqueDiffOn_Icc (by norm_num [XS]) x hx)]
    exact one_ne_zero
  · intro x _
    simp
  · intro x _
    simp
  · intro x hx
    simp

end Step3

end CWFlow.Hairclip
