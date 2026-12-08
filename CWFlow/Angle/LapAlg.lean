import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Index algebra for the Laplacian: divergence form versus Hessian form
-/

namespace CWFlow.Angle

/-- `∂_a f_a + Γ^a_{a a'} f_{a'}` with `f_{a'} = g^{a'b} φ_b` and `∂_a g^{ab}` replaced by
`−(g^{ae} Γ^b_{ae} + g^{be} Γ^a_{ae})`, equals `g^{ab}(H_{ab} − Γ^e_{ab} φ_e)`. -/
theorem lap_alg {n : ℕ} (gi : Fin n → Fin n → ℝ) (hs : ∀ a b, gi a b = gi b a)
    (Γ : Fin n → Fin n → Fin n → ℝ) (φ : Fin n → ℝ) (H : Fin n → Fin n → ℝ) :
    ∑ a', (∑ b, gi a' b * φ b) * (∑ a, Γ a a' a) +
      ∑ a, ∑ b, ((-∑ e, (gi a e * Γ a e b + gi b e * Γ a e a)) * φ b + gi a b * H a b) =
    ∑ a, ∑ b, gi a b * (H a b - ∑ e, Γ a b e * φ e) := by
  have h1 : ∑ a', (∑ b, gi a' b * φ b) * (∑ a, Γ a a' a) =
      ∑ a, ∑ b, ∑ e, gi b e * Γ a e a * φ b := by
    calc ∑ a', (∑ b, gi a' b * φ b) * (∑ a, Γ a a' a)
        = ∑ e, ∑ b, ∑ a, gi b e * Γ a e a * φ b := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
          rw [hs e b]; ring
      _ = ∑ e, ∑ a, ∑ b, gi b e * Γ a e a * φ b :=
          Finset.sum_congr rfl fun e _ => Finset.sum_comm
      _ = ∑ a, ∑ e, ∑ b, gi b e * Γ a e a * φ b := Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ e, gi b e * Γ a e a * φ b :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have h2 : ∑ a, ∑ b, ∑ e, gi a e * Γ a e b * φ b =
      ∑ a, ∑ b, gi a b * ∑ e, Γ a b e * φ e := by
    calc ∑ a, ∑ b, ∑ e, gi a e * Γ a e b * φ b
        = ∑ a, ∑ e, ∑ b, gi a e * Γ a e b * φ b :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a, ∑ b, gi a b * ∑ e, Γ a b e * φ e := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          ring
  have h3 : ∀ a b, (-∑ e, (gi a e * Γ a e b + gi b e * Γ a e a)) * φ b =
      -(∑ e, gi a e * Γ a e b * φ b) - ∑ e, gi b e * Γ a e a * φ b := by
    intro a b
    simp only [neg_mul, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
    ring
  simp only [h3]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, mul_sub]
  rw [h1, h2]
  ring

end CWFlow.Angle
