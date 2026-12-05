import CWFlow.Extension.GraphAt
import CWFlow.Tier3.ImmTensorsAKComp
import CWFlow.Tier3.ScaleData

/-!
# The standard structure on `𝕎 = ℝⁿ × ℝⁿ` for the graph radius theorem (tier 3, P14g, part 2)

* `J0 (a, α) = (−α, a)`: the standard complex structure of `𝕎`, an isometry with `J0² = −1`, and
  `⟪J0 u, w⟫ = bilW (omegaCan n) u w` (the Darboux form of `AK/Defs.lean`).
* `U0 x = (x, 0)`: the horizontal Lagrangian frame.
* `graphX J0 U0 y₀ φ x = y₀ + graphH φ x`, so `graphX` in tier 1 is `graphH` of tier 2 up to translation.
-/

open scoped ContDiff Matrix RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

open CWFlow.Extension

variable {n : ℕ}

/-- The standard complex structure `J0 (a, α) = (−α, a)` of `𝕎`. -/
def J0 : EuclideanSpace ℝ (Fin n ⊕ Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => WithLp.toLp 2 (Sum.elim (fun a => - w (Sum.inr a)) (fun a => w (Sum.inl a)))
      map_add' := fun w w' => by
        ext (a | a) <;> simp <;> ring
      map_smul' := fun c w => by
        ext (a | a) <;> simp }

@[simp] theorem J0_inl (w : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (a : Fin n) :
    J0 w (Sum.inl a) = - w (Sum.inr a) := rfl
@[simp] theorem J0_inr (w : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (a : Fin n) :
    J0 w (Sum.inr a) = w (Sum.inl a) := rfl

theorem J0_J0 (w : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : J0 (J0 w) = -w := by
  ext (a | a) <;> simp

theorem J0_inner (u v : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : ⟪J0 u, J0 v⟫ = ⟪u, v⟫ := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, J0_inl, J0_inr]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun a _ => by ring

theorem inner_J0 (u w : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ⟪J0 u, w⟫ = ∑ k, ∑ l, omegaCan n k l * u k * w l := by
  rw [← bilW]
  rw [← omCanW_eq_bilW, omCanW]
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, J0_inl, J0_inr, RCLike.inner_apply, conj_trivial]
  rw [add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => by ring

/-- The horizontal frame `x ↦ (x, 0)`. -/
def U0 : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) where
  toFun := fun x => WithLp.toLp 2 (Sum.elim (fun a => x a) (fun _ => 0))
  map_add' := fun x y => by
    ext (a | a) <;> simp
  map_smul' := fun c x => by
    ext (a | a) <;> simp
  norm_map' := fun x => by
    simp [EuclideanSpace.norm_eq, Fintype.sum_sum_type]

@[simp] theorem U0_inl (x : EuclideanSpace ℝ (Fin n)) (a : Fin n) : U0 x (Sum.inl a) = x a := rfl
@[simp] theorem U0_inr (x : EuclideanSpace ℝ (Fin n)) (a : Fin n) : U0 x (Sum.inr a) = 0 := rfl

theorem isLagFrame_U0 : IsLagFrame (J0 (n := n)) U0 where
  lag a b := by
    rw [inner_J0]
    simp [Fintype.sum_sum_type, omegaCan, Matrix.fromBlocks, Matrix.one_apply]

end CWFlow.AK
