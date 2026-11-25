import CWFlow.Hairclip.K5JoinStatement

/-!
# K5 join, glue: partial derivatives of a function that is `C^∞` on an open set of `ℝ × ℝ`; continuity of `W`, `ζ`

Glue lemmas for `K5Join.lean` (records `writeup/lean_wp/K5/`). No mathematics of the hair-clip texts here:

* partial derivatives `∂_τ`, `∂ₓ` of `U : ℝ × ℝ → ℝ` at a point of an open set on which `U` is `C^∞`, written through
  `fderiv`; the mixed partials of first partials; symmetry of the second derivative (Mathlib
  `ContDiffAt.isSymmSndFDerivAt`, as in `CWFlow/Curve/Arclength.lean:116`); continuity of the partials;
* continuity of the weight `W = wW` and the cutoff `ζ` of `DefsCutoff.lean` (WP-8), needed by WP-17's identity.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip

namespace K5

theorem one_add_one_le_infty : ((1 : WithTop ℕ∞) + 1) ≤ ∞ := by
  rw [one_add_one_eq_two]; exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)

theorem one_le_infty : (1 : WithTop ℕ∞) ≤ ∞ := by
  exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)

variable {U : ℝ × ℝ → ℝ} {R : Set (ℝ × ℝ)}

theorem hasDerivAt_fst_slice {f : ℝ × ℝ → ℝ} {f' : ℝ × ℝ →L[ℝ] ℝ} {τ x : ℝ}
    (h : HasFDerivAt f f' (τ, x)) : HasDerivAt (fun s => f (s, x)) (f' (1, 0)) τ := by
  have hp : HasDerivAt (fun s : ℝ => ((s, x) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) τ :=
    (hasDerivAt_id τ).prodMk (hasDerivAt_const τ x)
  exact h.comp_hasDerivAt τ hp

theorem hasDerivAt_snd_slice {f : ℝ × ℝ → ℝ} {f' : ℝ × ℝ →L[ℝ] ℝ} {τ x : ℝ}
    (h : HasFDerivAt f f' (τ, x)) : HasDerivAt (fun y => f (τ, y)) (f' (0, 1)) x := by
  have hp : HasDerivAt (fun y : ℝ => ((τ, y) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) x :=
    (hasDerivAt_const x τ).prodMk (hasDerivAt_id x)
  exact h.comp_hasDerivAt x hp

section Smooth

variable (hU : ContDiffOn ℝ ∞ U R) (hR : IsOpen R)
include hU hR

theorem contDiffAt_of_open {q : ℝ × ℝ} (hq : q ∈ R) : ContDiffAt ℝ ∞ U q :=
  hU.contDiffAt (hR.mem_nhds hq)

theorem hasFDerivAt_of_open {q : ℝ × ℝ} (hq : q ∈ R) : HasFDerivAt U (fderiv ℝ U q) q :=
  ((contDiffAt_of_open hU hR hq).differentiableAt (by simp)).hasFDerivAt

theorem hasFDerivAt_fderiv_of_open {q : ℝ × ℝ} (hq : q ∈ R) :
    HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) q) q := by
  have h1 : ContDiffOn ℝ 1 (fun y => fderiv ℝ U y) R := hU.fderiv_of_isOpen hR one_add_one_le_infty
  exact ((h1.contDiffAt (hR.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt

/-- `∂_τ U(τ, x) = DU(τ, x)(1, 0)`. -/
theorem hasDerivAt_t {τ x : ℝ} (hq : (τ, x) ∈ R) :
    HasDerivAt (fun s => U (s, x)) (fderiv ℝ U (τ, x) (1, 0)) τ :=
  hasDerivAt_fst_slice (hasFDerivAt_of_open hU hR hq)

/-- `∂ₓ U(τ, x) = DU(τ, x)(0, 1)`. -/
theorem hasDerivAt_x {τ x : ℝ} (hq : (τ, x) ∈ R) :
    HasDerivAt (fun y => U (τ, y)) (fderiv ℝ U (τ, x) (0, 1)) x :=
  hasDerivAt_snd_slice (hasFDerivAt_of_open hU hR hq)

theorem hasFDerivAt_fderiv_apply {q : ℝ × ℝ} (hq : q ∈ R) (v : ℝ × ℝ) :
    HasFDerivAt (fun p => fderiv ℝ U p v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ U) q)) q :=
  (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp q (hasFDerivAt_fderiv_of_open hU hR hq)

/-- `∂_τ (DU(·)v)(τ, x) = D²U(τ, x)(1, 0) v`. -/
theorem hasDerivAt_t_fderiv {τ x : ℝ} (hq : (τ, x) ∈ R) (v : ℝ × ℝ) :
    HasDerivAt (fun s => fderiv ℝ U (s, x) v) (fderiv ℝ (fderiv ℝ U) (τ, x) (1, 0) v) τ := by
  simpa using hasDerivAt_fst_slice (hasFDerivAt_fderiv_apply hU hR hq v)

/-- `∂ₓ (DU(·)v)(τ, x) = D²U(τ, x)(0, 1) v`. -/
theorem hasDerivAt_x_fderiv {τ x : ℝ} (hq : (τ, x) ∈ R) (v : ℝ × ℝ) :
    HasDerivAt (fun y => fderiv ℝ U (τ, y) v) (fderiv ℝ (fderiv ℝ U) (τ, x) (0, 1) v) x := by
  simpa using hasDerivAt_snd_slice (hasFDerivAt_fderiv_apply hU hR hq v)

/-- Symmetry of the second derivative (Schwarz). -/
theorem fderiv2_symm {q : ℝ × ℝ} (hq : q ∈ R) (v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ U) q v w = fderiv ℝ (fderiv ℝ U) q w v :=
  (contDiffAt_of_open hU hR hq).isSymmSndFDerivAt (n := ∞)
    (by simp; exact WithTop.coe_le_coe.2 le_top) v w

theorem continuousOn_fderiv_apply (v : ℝ × ℝ) : ContinuousOn (fun q => fderiv ℝ U q v) R :=
  (hU.continuousOn_fderiv_of_isOpen hR one_le_infty).clm_apply continuousOn_const

theorem continuousOn_fderiv2_apply (v w : ℝ × ℝ) :
    ContinuousOn (fun q => fderiv ℝ (fderiv ℝ U) q v w) R := by
  have h1 : ContDiffOn ℝ 1 (fun y => fderiv ℝ U y) R := hU.fderiv_of_isOpen hR one_add_one_le_infty
  exact ((h1.continuousOn_fderiv_of_isOpen hR le_rfl).clm_apply continuousOn_const).clm_apply
    continuousOn_const

end Smooth

/-! ### Continuity of the weight and the cutoff (WP-8 `DefsCutoff.lean`) -/

theorem continuous_zeta : Continuous Step3.zeta := by
  unfold Step3.zeta
  exact (Step3.continuous_smooth7.comp (by fun_prop)).mul (Step3.continuous_smooth7.comp (by fun_prop))

theorem continuous_dphi : Continuous Step3.dphi := by
  unfold Step3.dphi
  refine (continuous_id.div_const 3).mul ?_
  exact (continuous_const.add (continuous_pow 2)).rpow_const fun x => Or.inl (show (1 : ℝ) + x ^ 2 ≠ 0 by positivity)

theorem continuous_blendW : Continuous Step3.blendW := by
  unfold Step3.blendW
  exact Step3.continuous_smooth7.comp (by fun_prop)

theorem continuous_dpsi : Continuous Step3.dpsi := by
  unfold Step3.dpsi
  have h4 : Continuous fun t : ℝ => 4 * t / (1 + t ^ 2) :=
    (continuous_const.mul continuous_id).div (continuous_const.add (continuous_pow 2))
      fun t => by positivity
  exact ((continuous_const.sub continuous_blendW).mul h4).add (continuous_blendW.mul continuous_dphi)

theorem continuous_psi : Continuous Step3.psi := by
  unfold Step3.psi
  exact intervalIntegral.continuous_primitive (fun a b => continuous_dpsi.intervalIntegrable a b) 0

theorem continuous_wW : Continuous Step3.wW := by
  unfold Step3.wW
  exact Real.continuous_exp.comp continuous_psi.neg

end K5

end CWFlow.Hairclip
