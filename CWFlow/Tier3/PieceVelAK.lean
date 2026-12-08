import CWFlow.Tier3.PieceFlowAK
import CWFlow.Tier3.ChartDerivAKAux
import CWFlow.Tier3.GaugeTermH
import CWFlow.Tier3.EvolPointwiseH

/-!
# The horizontal velocity of a graph piece (tier 3, P14l-c1)

`pcA_vel_graphH`: if `X ∘ ξ = y₀ + graphH φ` on an open set `B` (`X` a Lagrangian immersion into the Darboux domain,
`ξ` a local diffeomorphism), then the horizontal component of `velH d X` at `ξ x` is
`vSymH d (jp 5 (φ(· − h)) (x + h))`, `h = hpartS y₀` (reparametrization invariance `velH_comp`, `velH_shift_graphH`,
`horC_velH_graphH`).  `pcA_det_ne_of_left` gives the determinant condition from a one-sided inverse.
-/

open Set Function Metric Filter
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

/-- If `ξ ∘ g = id` near `y`, then `D ξ (g y)` has nonzero determinant. -/
theorem pcA_det_ne_of_left {ξ g : 𝔼 → 𝔼} {y : 𝔼} (hg : DifferentiableAt ℝ g y)
    (hξ : DifferentiableAt ℝ ξ (g y)) (hev : ∀ᶠ y' in nhds y, ξ (g y') = y') :
    (fderiv ℝ ξ (g y)).det ≠ 0 := by
  have h1 : fderiv ℝ (ξ ∘ g) y = ContinuousLinearMap.id ℝ 𝔼 := by
    have : (ξ ∘ g) =ᶠ[nhds y] id := hev
    rw [this.fderiv_eq]
    exact fderiv_id
  rw [fderiv_comp y hξ hg] at h1
  have hmul : ∀ f g : 𝔼 →L[ℝ] 𝔼, (g.comp f).det = g.det * f.det := by
    intro f g
    exact LinearMap.det_comp _ _
  have h2 := congrArg ContinuousLinearMap.det h1
  rw [hmul] at h2
  have h3 : (ContinuousLinearMap.id ℝ 𝔼).det = 1 := by
    simp [ContinuousLinearMap.det]
  rw [h3] at h2
  intro h0
  rw [h0, zero_mul] at h2
  exact zero_ne_one h2

/-- **The horizontal velocity of a graph piece.** -/
theorem pcA_vel_graphH {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} (hd : IsDarboux d O)
    {X : 𝔼 → 𝕎} {Ω : Set 𝔼} (hX : IsLagH d X Ω) (hXO : ∀ y ∈ Ω, X y ∈ O)
    {ξ : 𝔼 → 𝔼} {B : Set 𝔼} (hB : IsOpen B) (hξ : ContDiffOn ℝ ∞ ξ B) (hmaps : ∀ x ∈ B, ξ x ∈ Ω)
    (hdet : ∀ x ∈ B, (fderiv ℝ ξ x).det ≠ 0)
    {y₀ : 𝕎} (hor : ∀ a, y₀ (Sum.inr a) = 0) {φ : 𝔼 → ℝ} (hφ : ContDiffOn ℝ ∞ φ B)
    (hgr : ∀ x ∈ B, X (ξ x) = y₀ + graphH φ x) {x : 𝔼} (hx : x ∈ B) (c : Fin n) :
    velH d X (ξ x) (Sum.inl c) =
      vSymH d (jp 5 (fun w => φ (w - hpartS y₀)) (x + hpartS y₀)) c := by
  have h1 : velH d X (ξ x) = velH d (X ∘ ξ) x :=
    (velH_comp hd.toIsAK hX hXO hB hξ hmaps hdet hx).symm
  obtain ⟨ψ, hψ, hev⟩ := cb_exists_global_eventually hB hφ hx
  have hXξ : (X ∘ ξ) =ᶠ[nhds x] (fun u => y₀ + graphH ψ u) := by
    filter_upwards [hB.mem_nhds hx, hev.eventually_nhds] with u hu hu'
    rw [Function.comp_apply, hgr u hu, graphH_congr hu']
  have h2 : velH d (X ∘ ξ) x = velH d (fun u => y₀ + graphH ψ u) x := velH_congr hXξ
  have hxO : y₀ + graphH ψ x ∈ O := by
    rw [← graphH_congr hev, ← hgr x hx]
    exact hXO _ (hmaps x hx)
  have h3 := velH_shift_graphH hd hψ hor hxO
  have hψ' : ContDiff ℝ ∞ (fun w => ψ (w - hpartS y₀)) := hψ.comp (contDiff_id.sub contDiff_const)
  have hT : Tendsto (fun w : 𝔼 => w - hpartS y₀) (nhds (x + hpartS y₀)) (nhds x) := by
    have h0 : Tendsto (fun w : 𝔼 => w - hpartS y₀) (nhds (x + hpartS y₀))
        (nhds (x + hpartS y₀ - hpartS y₀)) := (continuous_id.sub continuous_const).tendsto _
    rwa [add_sub_cancel_right] at h0
  have h5 : jp 5 (fun w => ψ (w - hpartS y₀)) (x + hpartS y₀) =
      jp 5 (fun w => φ (w - hpartS y₀)) (x + hpartS y₀) :=
    (cb_jp_congr 5 (hev.comp_tendsto hT)).symm
  -- admissibility
  set q0 : QH n := lowH (jp 5 (fun w => ψ (w - hpartS y₀)) (x + hpartS y₀)) with hq0
  have hKU : ({q0} : Set (QH n)) ⊆ UH n O := by
    intro q hq
    rw [Set.mem_singleton_iff] at hq
    subst hq
    show wPt q0 ∈ O
    rw [hq0, wPt_lowH_jp (N := 5) (by omega), ← graphH_shift hor ψ x]
    exact hxO
  obtain ⟨A, hAd, hsub⟩ := exists_admH_of_compact (N := 5) hd.isOpen isCompact_singleton hKU
    ‖(jp 5 (fun w => ψ (w - hpartS y₀)) (x + hpartS y₀)).2 0‖
  have hxA : jp 5 (fun w => ψ (w - hpartS y₀)) (x + hpartS y₀) ∈ A :=
    hsub ⟨Set.mem_singleton _, le_rfl⟩
  have h4 := horC_velH_graphH hd hAd hψ' (le_refl 5) hxA c
  rw [h1, h2, h3, h4, h5]

end CWFlow.AK

/-- info: 'CWFlow.AK.pcA_vel_graphH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.pcA_vel_graphH

/-- info: 'CWFlow.AK.pcA_det_ne_of_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.pcA_det_ne_of_left
