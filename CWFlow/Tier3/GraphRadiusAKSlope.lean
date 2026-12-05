import CWFlow.Tier3.GraphRadiusHJ0
import CWFlow.Extension.Slope

/-!
# Slopes in `𝕎 = ℝⁿ × ℝⁿ` for the graph radius theorem (P14g2, part 2)

* `horCL_U0`, `verCL_J0`, `horC_U0`, `verC_J0`: the horizontal and vertical coordinates for `(J0, U0)` are the
  two blocks of `𝕎`;
* `slopeLE_J0`: the net property's slope condition (`‖(T0 u).2‖ < δ ‖(T0 u).1‖`) gives `slopeLE J0 U0 δ`;
* `norm_slopeZ_le`: `slopeLE c` and injectivity of `horCL ∘ L` give `‖slopeZ‖ ≤ n c`.
-/

open scoped ContDiff Matrix RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

open CWFlow.Extension

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

theorem horCL_U0 (w : 𝕎) (a : Fin n) : horCL U0 w a = w (Sum.inl a) := by
  simp [horCL_apply, PiLp.inner_apply, Fintype.sum_sum_type, eb, EuclideanSpace.single_apply]

theorem verCL_J0 (w : 𝕎) (a : Fin n) : verCL J0 U0 w a = w (Sum.inr a) := by
  simp [verCL_apply, PiLp.inner_apply, Fintype.sum_sum_type, eb, EuclideanSpace.single_apply]

theorem horC_U0 (y₀ v : 𝕎) (a : Fin n) : horC U0 y₀ v a = v (Sum.inl a) - y₀ (Sum.inl a) := by
  rw [horC_eq, horCL_U0]; rfl

theorem verC_J0 (y₀ v : 𝕎) (a : Fin n) : verC J0 U0 y₀ v a = v (Sum.inr a) - y₀ (Sum.inr a) := by
  rw [verC_eq, verCL_J0]; rfl

theorem norm_covec (c : 𝔼) : ‖∑ a, c a • (EuclideanSpace.proj a : 𝔼 →L[ℝ] ℝ)‖ = ‖c‖ := by
  have : (∑ a, c a • (EuclideanSpace.proj a : 𝔼 →L[ℝ] ℝ)) = innerSL ℝ c := by
    ext x
    simp [PiLp.inner_apply, mul_comm]
  rw [this, innerSL_apply_norm]

theorem T0_fst_eq (u : 𝕎) : (T0 u).1 = horCL U0 u := by
  ext a
  rw [T0_fst, horCL_U0]

theorem norm_T0_snd (u : 𝕎) : ‖(T0 u).2‖ = ‖verCL J0 U0 u‖ := by
  have h1 : (T0 u).2 = - ∑ a, u (Sum.inr a) • (EuclideanSpace.proj a : 𝔼 →L[ℝ] ℝ) := by
    simp [T0_apply, fromW, Finset.sum_neg_distrib]
  have h2 : verCL J0 U0 u = (WithLp.toLp 2 (fun a => u (Sum.inr a)) : 𝔼) := by
    ext a; rw [verCL_J0]
  rw [h1, norm_neg, h2]
  exact norm_covec (WithLp.toLp 2 fun a => u (Sum.inr a))

/-- The slope condition of the net property gives `slopeLE J0 U0 δ`. -/
theorem slopeLE_J0 {L : 𝔼 →L[ℝ] 𝕎} {δ : ℝ}
    (h : ∀ a, L a ≠ 0 → ‖(T0 (L a)).2‖ < δ * ‖(T0 (L a)).1‖) : slopeLE J0 U0 δ L := by
  intro a
  by_cases ha : L a = 0
  · simp [ha]
  · have := (h a ha).le
    rwa [norm_T0_snd, T0_fst_eq] at this

section general

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {J : V →L[ℝ] V}
  {U : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] V}

theorem norm_slopeZ_le {L : EuclideanSpace ℝ (Fin n) →L[ℝ] V} (hL : Function.Injective (horCL U ∘L L))
    {c : ℝ} (hc : 0 ≤ c) (hs : slopeLE J U c L) : ‖slopeZ J U L‖ ≤ n * c := by
  obtain ⟨E, hEx, h2, hinv⟩ := sl_inverse hL
  have hrow : ∀ i : Fin n, ‖verCL J U (L (E.symm (eb i)))‖ ≤ c := by
    intro i
    have h1 := hs (E.symm (eb i))
    have h2 : horCL U (L (E.symm (eb i))) = eb i := by
      rw [← hEx, E.apply_symm_apply]
    rw [h2] at h1
    have h3 : ‖eb (n := n) i‖ = 1 := by simp [eb]
    rw [h3, mul_one] at h1
    exact h1
  have hsq : ‖slopeZ J U L‖ ^ 2 ≤ n * c ^ 2 := by
    rw [sl_normsq2]
    calc ∑ a : Fin n, ∑ b : Fin n, slopeZ J U L ![a, b] ^ 2
        = ∑ a : Fin n, ‖verCL J U (L (E.symm (eb a)))‖ ^ 2 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp [sl_slope_apply, hinv]
      _ ≤ ∑ a : Fin n, c ^ 2 := Finset.sum_le_sum fun a _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hrow a) 2
      _ = n * c ^ 2 := by simp
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  calc ‖slopeZ J U L‖ ^ 2 ≤ n * c ^ 2 := hsq
    _ ≤ (n : ℝ) ^ 2 * c ^ 2 := by gcongr
    _ = ((n : ℝ) * c) ^ 2 := by ring

end general

/-- info: 'CWFlow.AK.norm_slopeZ_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms norm_slopeZ_le

end CWFlow.AK
