import CWFlow.OpBridge.Defs

/-!
# The trace `trC` in any basis

`trC C B = Σᵢ B(bᵢ, C εᵢ)` is defined with the basis `bas E = Module.finBasis ℝ E`. For `B` linear in each
argument it can be computed in any basis `b'` with its coordinate functionals (`trC_eq_sum_basis`); in particular,
for `E = EuclideanSpace ℝ (Fin n)`, in the standard basis.
-/

open scoped ContDiff

noncomputable section

namespace CWFlow.OpBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The trace in any basis.** -/
theorem trC_eq_sum_basis {ι : Type*} [Fintype ι] (C : (E →L[ℝ] ℝ) →L[ℝ] E) (b' : Module.Basis ι ℝ E)
    (B : E → E → ℝ) (hB1 : ∀ c, IsLinearMap ℝ fun a => B a c) (hB2 : ∀ a, IsLinearMap ℝ fun c => B a c) :
    trC C B = ∑ j, B (b' j) (C (LinearMap.toContinuousLinearMap (b'.coord j))) := by
  let L1 : E → E →ₗ[ℝ] ℝ := fun c => IsLinearMap.mk' _ (hB1 c)
  let L2 : E → E →ₗ[ℝ] ℝ := fun a => IsLinearMap.mk' _ (hB2 a)
  -- the coordinate functional of `b'` in the dual basis of `bas E`
  have hcoord : ∀ j, (∑ i, b'.coord j (bas E i) • dualBas (E := E) i) =
      LinearMap.toContinuousLinearMap (b'.coord j) := by
    intro j
    ext v
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap']
    conv_rhs => rw [← sum_dualBas_smul v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  unfold trC
  have hexp : ∀ i, B (bas E i) (C (dualBas i)) =
      ∑ j, b'.coord j (bas E i) * B (b' j) (C (dualBas i)) := by
    intro i
    have h := congrArg (fun a => L1 (C (dualBas i)) a) (b'.sum_repr (bas E i))
    simp only [map_sum, map_smul, smul_eq_mul, L1, IsLinearMap.mk'_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => by rw [Module.Basis.coord_apply]
  simp only [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hcoord j, map_sum]
  have h2 := map_sum (L2 (b' j)) (fun i => C (b'.coord j (bas E i) • dualBas i)) Finset.univ
  simp only [L2, IsLinearMap.mk'_apply, map_smul, smul_eq_mul] at h2
  simp only [map_smul]
  exact h2.symm

end CWFlow.OpBridge
