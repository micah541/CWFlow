import CWFlow.Tier3.DarbouxFamily

/-!
# The parametric Moser theorem for `λ_can` on `𝒬`, over the parameter space `𝒫`

Wrapper around `isOpen_moserDomParam` and `contDiffOn_moserEndParam` (`Moser/Param.lean`) for `lam = λ_can` and
the concrete parameter space `𝒫 = 𝕍 × (𝒬 →L[ℝ] 𝕍)`.  The generic lemmas are expensive to unify with the concrete
instances, so they are applied once, here.
-/

open Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace CWFlow.AK

section Param

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "𝒬" => (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
local notation "𝒫" => (EuclideanSpace ℝ ι × ((EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) →L[ℝ]
  EuclideanSpace ℝ ι))

instance finiteDimensional_clm_param :
    FiniteDimensional ℝ ((EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) →L[ℝ]
      EuclideanSpace ℝ ι) :=
  Module.Finite.equiv (LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) (F' := EuclideanSpace ℝ ι))

theorem isOpen_fibreP {U : Set (𝒫 × 𝒬)} (hU : IsOpen U) (π : 𝒫) : IsOpen (Prod.mk π ⁻¹' U) :=
  hU.preimage (continuous_const.prodMk continuous_id)

set_option maxHeartbeats 4000000 in
/-- **Parametric Moser for `λ_can`**: if `β` is jointly smooth on the open set `U`, the set of `(π, z)` with `z` the
start of a Moser curve of the fibre `π` is open and the time-one map is jointly smooth on it. -/
theorem moserParam {β : 𝒫 → 𝒬 → 𝒬 →L[ℝ] ℝ} {U : Set (𝒫 × 𝒬)} (hU : IsOpen U)
    (hβ : ContDiffOn ℝ ∞ (fun z : 𝒫 × 𝒬 => β z.1 z.2) U) :
    IsOpen {z : 𝒫 × 𝒬 | z.2 ∈ moserDom (lamCan : 𝒬 → 𝒬 →L[ℝ] ℝ) (β z.1) (Prod.mk z.1 ⁻¹' U)} ∧
      ContDiffOn ℝ ∞ (fun z : 𝒫 × 𝒬 => moserEnd (lamCan : 𝒬 → 𝒬 →L[ℝ] ℝ) (β z.1) (Prod.mk z.1 ⁻¹' U) z.2)
        {z : 𝒫 × 𝒬 | z.2 ∈ moserDom (lamCan : 𝒬 → 𝒬 →L[ℝ] ℝ) (β z.1) (Prod.mk z.1 ⁻¹' U)} := by
  have hlam : ContDiffOn ℝ ∞ (fun z : 𝒫 × 𝒬 => (fun _ : 𝒫 => (lamCan : 𝒬 → 𝒬 →L[ℝ] ℝ)) z.1 z.2) U :=
    ((contDiff_lamCan (E := EuclideanSpace ℝ (Fin n))).comp contDiff_snd).contDiffOn
  exact ⟨isOpen_moserDomParam (lam := fun _ : 𝒫 => (lamCan : 𝒬 → 𝒬 →L[ℝ] ℝ)) hU hlam hβ,
    contDiffOn_moserEndParam (lam := fun _ : 𝒫 => (lamCan : 𝒬 → 𝒬 →L[ℝ] ℝ)) hU hlam hβ⟩

end Param

end CWFlow.AK
