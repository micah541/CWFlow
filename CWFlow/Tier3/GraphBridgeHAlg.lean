import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Finite-sum algebra for the potential bridge (P14c2, algebra)

Pure identities between finite sums used in `GraphBridgeHPot.lean`: compatibility of the induced
Christoffel symbols with the induced metric (`pb_alg_F1`).
-/

namespace CWFlow.AK

variable {ι : Type*} [Fintype ι]

theorem pb_sum4_rot (F : ι → ι → ι → ι → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, F i j k l = ∑ k, ∑ l, ∑ j, ∑ i, F i j k l := by
  calc ∑ i, ∑ j, ∑ k, ∑ l, F i j k l
      = ∑ i, ∑ k, ∑ j, ∑ l, F i j k l := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, ∑ l, F i j k l := Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ l, ∑ j, F i j k l :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ i, ∑ j, F i j k l := Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ j, ∑ i, F i j k l :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm

theorem pb_T1 (h : ι → ι → ℝ) (c : ι → ι → ι → ℝ) (xd u v : ι → ℝ) :
    ∑ i, ∑ j, h i j * (∑ k, ∑ l, c k l i * xd k * u l) * v j =
      ∑ k, ∑ l, ∑ j, (∑ i, c k l i * h i j) * xd k * u l * v j := by
  have e1 : ∀ i j, h i j * (∑ k, ∑ l, c k l i * xd k * u l) * v j =
      ∑ k, ∑ l, h i j * (c k l i * xd k * u l) * v j := by
    intro i j
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  have e2 : ∀ k l j, (∑ i, c k l i * h i j) * xd k * u l * v j =
      ∑ i, h i j * (c k l i * xd k * u l) * v j := by
    intro k l j
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [e1, e2]
  exact pb_sum4_rot (fun i j k l => h i j * (c k l i * xd k * u l) * v j)

theorem pb_alg_F1 (h : ι → ι → ℝ) (hs : ∀ i j, h i j = h j i) (P : ι → ι → ι → ℝ)
    (hP : ∀ a b c, P a b c = P a c b) (c : ι → ι → ι → ℝ)
    (hc : ∀ k l j, ∑ i, c k l i * h i j = (P k l j + P l k j - P j k l) / 2)
    (xd xp xq ddp ddq : ι → ℝ) :
    ∑ i, ∑ j, h i j * (ddp i + ∑ k, ∑ l, c k l i * xd k * xp l) * xq j +
      ∑ i, ∑ j, h i j * (ddq i + ∑ k, ∑ l, c k l i * xd k * xq l) * xp j =
    ∑ i, ∑ j, ((∑ k, P k i j * xd k) * xp i * xq j + h i j * ddp i * xq j +
      h i j * xp i * ddq j) := by
  have s1 : ∀ (dd u v : ι → ℝ), ∑ i, ∑ j, h i j * (dd i + ∑ k, ∑ l, c k l i * xd k * u l) * v j =
      ∑ i, ∑ j, h i j * dd i * v j +
        ∑ k, ∑ l, ∑ j, ((P k l j + P l k j - P j k l) / 2) * xd k * u l * v j := by
    intro dd u v
    have : ∀ i j, h i j * (dd i + ∑ k, ∑ l, c k l i * xd k * u l) * v j =
        h i j * dd i * v j + h i j * (∑ k, ∑ l, c k l i * xd k * u l) * v j := fun i j => by ring
    simp only [this, Finset.sum_add_distrib]
    rw [pb_T1]
    simp only [hc]
  rw [s1 ddp xp xq, s1 ddq xq xp]
  -- the `P` terms
  have hQ : ∑ k, ∑ l, ∑ j, ((P k l j + P l k j - P j k l) / 2) * xd k * xq l * xp j =
      ∑ k, ∑ l, ∑ j, ((P k j l + P j k l - P l k j) / 2) * xd k * xp l * xq j := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hP3 : ∑ k, ∑ l, ∑ j, ((P k l j + P l k j - P j k l) / 2) * xd k * xp l * xq j +
      ∑ k, ∑ l, ∑ j, ((P k j l + P j k l - P l k j) / 2) * xd k * xp l * xq j =
      ∑ k, ∑ l, ∑ j, P k l j * xd k * xp l * xq j := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun j _ => ?_
    rw [hP k j l]
    ring
  have hR : ∑ i, ∑ j, (∑ k, P k i j * xd k) * xp i * xq j =
      ∑ k, ∑ l, ∑ j, P k l j * xd k * xp l * xq j := by
    have e : ∀ i j, (∑ k, P k i j * xd k) * xp i * xq j = ∑ k, P k i j * xd k * xp i * xq j := by
      intro i j
      rw [Finset.sum_mul, Finset.sum_mul]
    simp only [e]
    calc ∑ i, ∑ j, ∑ k, P k i j * xd k * xp i * xq j
        = ∑ i, ∑ k, ∑ j, P k i j * xd k * xp i * xq j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, P k i j * xd k * xp i * xq j := Finset.sum_comm
  have hdd : ∑ i, ∑ j, h i j * ddq i * xp j = ∑ i, ∑ j, h i j * xp i * ddq j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs j i]
    ring
  have hsplit : ∑ i, ∑ j, ((∑ k, P k i j * xd k) * xp i * xq j + h i j * ddp i * xq j +
      h i j * xp i * ddq j) = ∑ i, ∑ j, (∑ k, P k i j * xd k) * xp i * xq j +
      ∑ i, ∑ j, h i j * ddp i * xq j + ∑ i, ∑ j, h i j * xp i * ddq j := by
    simp only [Finset.sum_add_distrib]
  rw [hsplit, hR, ← hdd, ← hP3, hQ]
  ring

theorem pb_sum3_rev (F : ι → ι → ι → ℝ) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ b, ∑ a, F a b c := by
  calc ∑ a, ∑ b, ∑ c, F a b c = ∑ a, ∑ c, ∑ b, F a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, F a b c := Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ a, F a b c := Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- The divergence of the flux `vol · g^{ab} μ_b`, in terms of `∂ vol = vol Γ^p_{ap}`,
`∂_a g^{ab} = −g^{af} Γ^b_{af} − g^{bf} Γ^a_{af}`. -/
theorem pb_alg_div (gi : ι → ι → ℝ) (hgs : ∀ a b, gi a b = gi b a) (Γ : ι → ι → ι → ℝ)
    (hΓ : ∀ a b c, Γ a b c = Γ b a c) (vol0 : ℝ) (hv : vol0 ≠ 0) (mu : ι → ℝ) (dmu : ι → ι → ℝ) :
    vol0⁻¹ * ∑ a, (vol0 * ∑ b, (gi a b * dmu a b +
        mu b * (-∑ f, (gi a f * Γ a f b + gi b f * Γ a f a))) +
      (∑ b, gi a b * mu b) * (vol0 * ∑ p, Γ a p p)) =
    ∑ a, ∑ c, gi a c * (dmu a c - ∑ e, Γ a c e * mu e) := by
  have hinner : ∀ a, vol0 * ∑ b, (gi a b * dmu a b +
        mu b * (-∑ f, (gi a f * Γ a f b + gi b f * Γ a f a))) +
      (∑ b, gi a b * mu b) * (vol0 * ∑ p, Γ a p p) =
      vol0 * ((∑ b, gi a b * dmu a b) - (∑ b, ∑ f, mu b * (gi a f * Γ a f b)) -
        (∑ b, ∑ f, mu b * (gi b f * Γ a f a)) + (∑ p, Γ a p p) * (∑ b, gi a b * mu b)) := by
    intro a
    have e1 : ∑ b, (gi a b * dmu a b + mu b * (-∑ f, (gi a f * Γ a f b + gi b f * Γ a f a))) =
        (∑ b, gi a b * dmu a b) - (∑ b, ∑ f, mu b * (gi a f * Γ a f b)) -
          ∑ b, ∑ f, mu b * (gi b f * Γ a f a) := by
      rw [Finset.sum_add_distrib]
      have : ∀ b, mu b * (-∑ f, (gi a f * Γ a f b + gi b f * Γ a f a)) =
          -(∑ f, mu b * (gi a f * Γ a f b)) - ∑ f, mu b * (gi b f * Γ a f a) := by
        intro b
        simp only [Finset.mul_sum, mul_neg, mul_add, Finset.sum_add_distrib, Finset.sum_neg_distrib]
        ring
      simp only [this, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      ring
    rw [e1]
    ring
  have hT3 : ∑ a, ∑ b, ∑ f, mu b * (gi b f * Γ a f a) =
      ∑ a, (∑ p, Γ a p p) * (∑ b, gi a b * mu b) := by
    rw [pb_sum3_rev]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hΓ p a p, hgs b a]
    ring
  have hT2 : ∑ a, ∑ b, ∑ f, mu b * (gi a f * Γ a f b) =
      ∑ a, ∑ c, ∑ e, gi a c * (Γ a c e * mu e) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
    ring
  have hR : ∑ a, ∑ c, gi a c * (dmu a c - ∑ e, Γ a c e * mu e) =
      (∑ a, ∑ b, gi a b * dmu a b) - ∑ a, ∑ c, ∑ e, gi a c * (Γ a c e * mu e) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_sub, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun a _ => hinner a), ← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hT3, hT2, hR]
  field_simp
  ring

end CWFlow.AK
