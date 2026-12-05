import CWFlow.Tier3.TimeGraphFlowH
import CWFlow.Tier3.GraphBridgeHPot
import CWFlow.Extension.IntM
import CWFlow.Extension.ImmReparam

/-!
# The potential of a time slice under the graph reparametrization (tier 3, P14j)

Variable-`h` version of `potX_comp` + `potX_graphX` as used in `Extension/ChartGraphEvol.lean`. Tier 2 supplies
`potH_comp` (invariance of `potH` under reparametrization of the domain) and `potH_graphH_eq_potSymH`.

* `potH_slice_graphH`: if `X (ξ z) = y₀ + graphH φ z` for `z` in a ball and `ξ` has a left inverse `horC ∘ X`
  there, then `potH d X (ξ x) = potH d (y₀ + graphH φ) x`.
* `potH_slice_potSymH`: for `y₀ = 0` and `φ` globally smooth this is `potSymH d (jp N φ x)`.
-/

open Set Metric
open CWFlow.Extension
open scoped ContDiff Topology RealInnerProductSpace

namespace CWFlow.AK

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

theorem prh_det_ne_zero {τ τ' : 𝔼 → 𝔼} {w : 𝔼} (hτ : DifferentiableAt ℝ τ w)
    (hτ' : DifferentiableAt ℝ τ' (τ w)) (h : τ' ∘ τ =ᶠ[𝓝 w] id) : (fderiv ℝ τ w).det ≠ 0 := by
  have h1 : fderiv ℝ (τ' ∘ τ) w = (fderiv ℝ τ' (τ w)).comp (fderiv ℝ τ w) := fderiv_comp w hτ' hτ
  have h2 : fderiv ℝ (τ' ∘ τ) w = ContinuousLinearMap.id ℝ _ := by
    rw [h.fderiv_eq]; exact fderiv_id
  have h3 : (fderiv ℝ τ' (τ w)).det * (fderiv ℝ τ w).det = 1 := by
    simp only [ContinuousLinearMap.det, ← LinearMap.det_comp]
    have := congrArg (fun f : 𝔼 →L[ℝ] 𝔼 => LinearMap.det (f : 𝔼 →ₗ[ℝ] 𝔼)) (h1.symm.trans h2)
    simpa using this
  exact right_ne_zero_of_mul_eq_one h3

theorem potH_slice_graphH {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} (hd : IsDarboux d O) {X : 𝔼 → 𝕎}
    {R r : ℝ} (hX : IsLagH d X (ball (0 : 𝔼) R)) (hXO : ∀ y ∈ ball (0 : 𝔼) R, X y ∈ O)
    {ξ : 𝔼 → 𝔼} (hξ : ContDiffOn ℝ ∞ ξ (ball (0 : 𝔼) r))
    (hmaps : ∀ z ∈ ball (0 : 𝔼) r, ξ z ∈ ball (0 : 𝔼) R) {y₀ : 𝕎}
    (hleft : ∀ z ∈ ball (0 : 𝔼) r, horC U0 y₀ (X (ξ z)) = z) {φ : 𝔼 → ℝ}
    (hgr : ∀ z ∈ ball (0 : 𝔼) r, X (ξ z) = y₀ + graphH φ z) {x : 𝔼} (hx : x ∈ ball (0 : 𝔼) r) :
    potH d X (ξ x) = potH d (fun z => y₀ + graphH φ z) x := by
  have hdet : ∀ z ∈ ball (0 : 𝔼) r, (fderiv ℝ ξ z).det ≠ 0 := by
    intro z hz
    have hτd : DifferentiableAt ℝ ξ z := ir_dτ isOpen_ball hξ hz
    have hXd : DifferentiableAt ℝ X (ξ z) :=
      ir_dX hX.isOpen hX.smooth (hmaps z hz)
    have hτ' : DifferentiableAt ℝ (fun y => horC U0 y₀ (X y)) (ξ z) :=
      DifferentiableAt.comp (g := horC U0 y₀) (f := X) (ξ z)
        (hasFDerivAt_horC (U := U0) (y₀ := y₀) (X (ξ z))).differentiableAt hXd
    refine prh_det_ne_zero hτd hτ' ?_
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hleft w hw
  rw [← potH_comp hd.toIsAK hX hXO isOpen_ball hξ hmaps hdet hx]
  refine potH_congr ?_
  filter_upwards [isOpen_ball.mem_nhds hx] with z hz using hgr z hz

theorem potH_slice_potSymH {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} (hd : IsDarboux d O) {X : 𝔼 → 𝕎}
    {R r : ℝ} (hX : IsLagH d X (ball (0 : 𝔼) R)) (hXO : ∀ y ∈ ball (0 : 𝔼) R, X y ∈ O)
    {ξ : 𝔼 → 𝔼} (hξ : ContDiffOn ℝ ∞ ξ (ball (0 : 𝔼) r))
    (hmaps : ∀ z ∈ ball (0 : 𝔼) r, ξ z ∈ ball (0 : 𝔼) R)
    (hleft : ∀ z ∈ ball (0 : 𝔼) r, horC U0 (0 : 𝕎) (X (ξ z)) = z) {ψ : 𝔼 → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hgr : ∀ z ∈ ball (0 : 𝔼) r, X (ξ z) = graphH ψ z) {N : ℕ} (hN : 4 ≤ N)
    {x : 𝔼} (hx : x ∈ ball (0 : 𝔼) r) :
    potH d X (ξ x) = potSymH d (jp N ψ x) := by
  have hmem : graphH ψ x ∈ O := by rw [← hgr x hx]; exact hXO _ (hmaps x hx)
  have h := potH_slice_graphH hd hX hXO hξ hmaps hleft (φ := ψ)
    (fun z hz => by rw [hgr z hz, zero_add]) hx
  simp only [zero_add] at h
  rw [h, potH_graphH_eq_potSymH hd hψ hN hmem]

/-- info: 'CWFlow.AK.potH_slice_graphH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms potH_slice_graphH

/-- info: 'CWFlow.AK.potH_slice_potSymH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms potH_slice_potSymH

end CWFlow.AK
