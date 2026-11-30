import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Unit M6 (toolkit): smoothness of parametric derivatives (for `QRHyp.s0j/s1j/s2j` and the profile framework)

Records: `writeup/lean_wp/UNITM_M6/`. Pure Mathlib.

* `iterDeriv_param`: if `F : ℝ × ℝ → ℝ` is `C^∞` at every point of an open `U`, then for every `j` the map
  `(s, t) ↦ (∂_t)ʲF(s, t)` (`iteratedDeriv j` of the slice) is `C^∞` at every point of `U`;
* `iterDeriv_param_slice`: hence `s ↦ (∂_t)ʲF(s, t₀)` is `C^∞` at `s₀` when `(s₀, t₀) ∈ U`, and
  `contDiffOn_slice`: `t ↦ F(s₀, t)` is `C^∞` on `{t | (s₀, t) ∈ U}`;
* `hasDerivAt_comp_param`, `contDiffAt_deriv_param`: for `Φ : E → ℝ → ℝ` (`E` a normed space of profile values)
  `C^∞` at `(c₀, z₀)` and a curve `c` with `c(x) = c₀`, `c′(x) = v`: `y ↦ Φ(c(y), z)` has derivative
  `DΦ(c₀, z)·v`, and `z ↦ DΦ(c₀, z)·v` is `C^∞` at `z₀`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.ModM

theorem top_add_one_le : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := le_of_eq ENat.coe_top_add_one

/-- **Parametric iterated derivatives are smooth.** -/
theorem iterDeriv_param {F : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hF : ∀ p ∈ U, ContDiffAt ℝ ∞ F p) (j : ℕ) :
    ∀ p ∈ U, ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => iteratedDeriv j (fun t => F (q.1, t)) q.2) p := by
  induction j with
  | zero => intro p hp; simpa using hF p hp
  | succ j ih =>
    intro p hp
    have hu : ContDiffAt ℝ ∞ (Function.uncurry fun (q : ℝ × ℝ) (t : ℝ) =>
        iteratedDeriv j (fun t => F (q.1, t)) t) (p, p.2) := by
      have hc : ContDiffAt ℝ ∞ (fun r : (ℝ × ℝ) × ℝ => ((r.1.1, r.2) : ℝ × ℝ)) (p, p.2) := by fun_prop
      have h2 := (ih p hp).comp (p, p.2) (by simpa using hc)
      exact h2
    have hd := ContDiffAt.fderiv hu (contDiffAt_snd (p := p)) top_add_one_le
    have ha := hd.clm_apply (contDiffAt_const (c := (1 : ℝ)))
    refine ha.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
    show iteratedDeriv (j + 1) (fun t => F (q.1, t)) q.2 = fderiv ℝ (fun t => iteratedDeriv j (fun t => F (q.1, t)) t) q.2 1
    rw [iteratedDeriv_succ]
    rfl

/-- The slice in the parameter: `s ↦ (∂_t)ʲF(s, t₀)` is `C^∞` at `s₀`. -/
theorem iterDeriv_param_slice {F : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hF : ∀ p ∈ U, ContDiffAt ℝ ∞ F p) (j : ℕ)
    {s0 t0 : ℝ} (h : (s0, t0) ∈ U) :
    ContDiffAt ℝ ∞ (fun s => iteratedDeriv j (fun t => F (s, t)) t0) s0 := by
  have h1 := iterDeriv_param hF j (s0, t0) h
  have hc : ContDiffAt ℝ ∞ (fun s : ℝ => ((s, t0) : ℝ × ℝ)) s0 := by fun_prop
  exact h1.comp s0 hc

/-- The slice in the variable: `t ↦ F(s₀, t)` is `C^∞` on `{t | (s₀, t) ∈ U}`. -/
theorem contDiffOn_slice {F : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hF : ∀ p ∈ U, ContDiffAt ℝ ∞ F p) (s0 : ℝ) :
    ContDiffOn ℝ ∞ (fun t => F (s0, t)) {t | (s0, t) ∈ U} := by
  intro t ht
  have hc : ContDiffAt ℝ ∞ (fun t : ℝ => ((s0, t) : ℝ × ℝ)) t := by fun_prop
  exact ((hF _ ht).comp t hc).contDiffWithinAt

section prof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `y ↦ Φ(c(y), z)` has derivative `DΦ(c(x), z)·c′(x)`. -/
theorem hasDerivAt_comp_param {Φ : E → ℝ → ℝ} {c : ℝ → E} {v : E} {x z : ℝ}
    (hΦ : DifferentiableAt ℝ (fun e => Φ e z) (c x)) (hc : HasDerivAt c v x) :
    HasDerivAt (fun y => Φ (c y) z) (fderiv ℝ (fun e => Φ e z) (c x) v) x :=
  HasFDerivAt.comp_hasDerivAt x hΦ.hasFDerivAt hc

/-- `z ↦ DΦ(c₀, z)·v` is `C^∞` at `z₀` when `Φ` is jointly `C^∞` at `(c₀, z₀)`. -/
theorem contDiffAt_deriv_param {Φ : E → ℝ → ℝ} {c0 v : E} {z0 : ℝ}
    (hΦ : ContDiffAt ℝ ∞ (fun p : E × ℝ => Φ p.1 p.2) (c0, z0)) :
    ContDiffAt ℝ ∞ (fun z => fderiv ℝ (fun e => Φ e z) c0 v) z0 := by
  have hu : ContDiffAt ℝ ∞ (Function.uncurry fun (z : ℝ) (e : E) => Φ e z) (z0, c0) := by
    have hc : ContDiffAt ℝ ∞ (fun r : ℝ × E => ((r.2, r.1) : E × ℝ)) (z0, c0) := by fun_prop
    exact hΦ.comp (z0, c0) hc
  have hd := ContDiffAt.fderiv hu (contDiffAt_const (c := c0)) top_add_one_le
  exact hd.clm_apply contDiffAt_const

end prof

/-- info: 'CWFlow.Hairclip.ModM.iterDeriv_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms iterDeriv_param

/-- info: 'CWFlow.Hairclip.ModM.contDiffAt_deriv_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contDiffAt_deriv_param

end CWFlow.Hairclip.ModM
