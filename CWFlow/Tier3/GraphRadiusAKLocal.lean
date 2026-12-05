import CWFlow.Tier3.DarbouxNet
import CWFlow.Tier3.IntAKDens
import CWFlow.Tier3.GraphRadiusAKInv
import CWFlow.Tier3.GraphRadiusAKSlope
import CWFlow.Tier3.GraphRadiusHCmp
import CWFlow.Tier3.ImmTensorsAKScale

/-!
# The chart region of a Darboux net chart (P14g2, part 3)

For a chart `Υ` of the net (smooth, injective, with invertible derivative on `B = ball 0 10`, mapping into the
target of the chart of `N` at `pk`) and a Lagrangian immersion `F : M → N`:

* `Wset F pk Υ`: the points of `M` mapped by `F` into the chart region `chart⁻¹ Υ(B)`; open.
* `Gmap F pk Υ q = Υ⁻¹ (chart pk (F q))`: the lift of `F` to the Darboux chart.
* `isLagH_comp_inv`: transfer of `IsLagH` under the pull-back/scaling `scaledPull`.
-/

open Set Function Metric
open scoped ContDiff Matrix Topology Manifold RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

open CWFlow.Extension

section Local

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

/-! ### `IsLagH` under `scaledPull` -/

theorem isLagH_comp_inv {d : AKData ι} {r : ℝ} {Υ : 𝕎 → 𝕍} {B : Set 𝕎} (hB : IsOpen B)
    (hsm : ContDiffOn ℝ ∞ Υ B) (hbij : ∀ w ∈ B, Function.Bijective (fderiv ℝ Υ w)) (hinj : InjOn Υ B)
    {X : 𝔼 → 𝕍} {Ω : Set 𝔼} (hX : IsLagH d X Ω) (hXΥ : ∀ x ∈ Ω, X x ∈ Υ '' B) :
    IsLagH (scaledPull d r Υ) (invFunOn Υ B ∘ X) Ω := by
  obtain ⟨hopen, hg⟩ := exists_smooth_inverse hB hsm hbij hinj
  have hXd : ∀ x ∈ Ω, DifferentiableAt ℝ X x := fun x hx =>
    (hX.smooth.contDiffAt (hX.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hgd : ∀ x ∈ Ω, DifferentiableAt ℝ (invFunOn Υ B) (X x) := fun x hx =>
    (hg.contDiffAt (hopen.mem_nhds (hXΥ x hx))).differentiableAt (by simp)
  have hDZ : ∀ x ∈ Ω, fderiv ℝ (invFunOn Υ B ∘ X) x =
      (fderiv ℝ (invFunOn Υ B) (X x)).comp (fderiv ℝ X x) := fun x hx =>
    fderiv_comp x (hgd x hx) (hXd x hx)
  have hleft : ∀ x ∈ Ω, ∀ v : 𝕍, fderiv ℝ Υ (invFunOn Υ B (X x)) (fderiv ℝ (invFunOn Υ B) (X x) v) = v := by
    intro x hx v
    have := congrArg (fun f : 𝕍 →L[ℝ] 𝕍 => f v) (fderiv_comp_inverse hB hsm hbij hinj (hXΥ x hx))
    simpa using this
  refine ⟨hX.isOpen, hg.comp hX.smooth hXΥ, ?_, ?_⟩
  · intro x hx
    rw [hDZ x hx]
    have hinjg : Injective (fderiv ℝ (invFunOn Υ B) (X x)) := fun a b h => by
      have := congrArg (fderiv ℝ Υ (invFunOn Υ B (X x))) h
      rwa [hleft x hx, hleft x hx] at this
    exact hinjg.comp (hX.inj x hx)
  · intro x hx a b
    have hΥZ : Υ ((invFunOn Υ B ∘ X) x) = X x := (invFunOn_pos (hXΥ x hx)).2
    have e1 : ∀ u : 𝔼, fderiv ℝ Υ ((invFunOn Υ B ∘ X) x) (fderiv ℝ (invFunOn Υ B ∘ X) x u) =
        fderiv ℝ X x u := by
      intro u
      rw [hDZ x hx]
      exact hleft x hx _
    change bilW ((scaledPull d r Υ).om ((invFunOn Υ B ∘ X) x))
      (fderiv ℝ (invFunOn Υ B ∘ X) x (ebn a)) (fderiv ℝ (invFunOn Υ B ∘ X) x (ebn b)) = 0
    have hom : (scaledPull d r Υ).om ((invFunOn Υ B ∘ X) x) =
        (jacW Υ ((invFunOn Υ B ∘ X) x))ᵀ * (scaleAK ((r ^ 2)⁻¹) d).om (Υ ((invFunOn Υ B ∘ X) x)) *
          jacW Υ ((invFunOn Υ B ∘ X) x) := rfl
    rw [hom, bilW_conj _ _ _ _ _ _ (jacW_mulVec (T := Υ) _ _) (jacW_mulVec (T := Υ) _ _),
      e1, e1, hΥZ]
    have := hX.lag x hx a b
    change bilW ((r ^ 2)⁻¹ • d.om (X x)) _ _ = 0
    rw [bilW_smul_mat]
    have h0 : bilW (d.om (X x)) (fderiv ℝ X x (ebn a)) (fderiv ℝ X x (ebn b)) = 0 := this
    rw [h0, mul_zero]

end Local

end CWFlow.AK
