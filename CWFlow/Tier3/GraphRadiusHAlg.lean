import CWFlow.Extension.GNorm
import CWFlow.AK.Defs
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Algebra for the comparison of flat and almost Kähler second fundamental forms (P14g, part 3)

* `abs_inv_entry_le`: `|(1 + E)⁻¹ᵢⱼ| ≤ 2` when `|Eᵢⱼ| ≤ ε` and `card · ε ≤ 1/4`.
* `abs_chr_le`: Christoffel symbols of data with `|h − 1| ≤ ε`, `‖D h‖ ≤ ε` are `≤ 3 · card · ε`.
* `qf_inv_ge`: for a positive definite `g` with `g ≤ Λ`, `g⁻¹ ≥ Λ⁻¹`.
* `gNormSq_one`: `|T|²` for the identity metric is `‖T‖²`.
-/

open scoped ContDiff Matrix

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

open CWFlow.Extension

theorem abs_inv_entry_le {m : Type*} [Fintype m] [DecidableEq m] (H : Matrix m m ℝ)
    (hH : IsUnit H.det) {ε : ℝ} (hε : 0 ≤ ε)
    (hE : ∀ i j, |H i j - (1 : Matrix m m ℝ) i j| ≤ ε) (hsm : (Fintype.card m : ℝ) * ε ≤ 1 / 4)
    (k l : m) : |H⁻¹ k l| ≤ 2 := by
  classical
  set u : m → ℝ := fun j => H⁻¹ j l with hu
  have hrow : ∀ k, ∑ j, H k j * u j = (1 : Matrix m m ℝ) k l := by
    intro k
    have := congrFun (congrFun (Matrix.mul_nonsing_inv H hH) k) l
    simpa [Matrix.mul_apply] using this
  obtain ⟨k0, -, hk0⟩ := Finset.exists_max_image Finset.univ (fun j => |u j|)
    ⟨l, Finset.mem_univ l⟩
  have hmax : ∀ j, |u j| ≤ |u k0| := fun j => hk0 j (Finset.mem_univ j)
  have h1 : u k0 = (1 : Matrix m m ℝ) k0 l - ∑ j, (H k0 j - (1 : Matrix m m ℝ) k0 j) * u j := by
    have := hrow k0
    have e : ∑ j, H k0 j * u j = ∑ j, (H k0 j - (1 : Matrix m m ℝ) k0 j) * u j + u k0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      ring
    linarith
  have h2 : |∑ j, (H k0 j - (1 : Matrix m m ℝ) k0 j) * u j| ≤
      (Fintype.card m : ℝ) * ε * |u k0| := by
    calc _ ≤ ∑ j, |(H k0 j - (1 : Matrix m m ℝ) k0 j) * u j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : m, ε * |u k0| := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_mul (hE k0 j) (hmax j) (abs_nonneg _) hε
      _ = _ := by simp [mul_assoc]
  have h3 : |(1 : Matrix m m ℝ) k0 l| ≤ 1 := by
    by_cases h : k0 = l <;> simp [Matrix.one_apply, h]
  have h4 : |u k0| ≤ 1 + 1 / 4 * |u k0| := by
    calc |u k0| ≤ |(1 : Matrix m m ℝ) k0 l| +
          |∑ j, (H k0 j - (1 : Matrix m m ℝ) k0 j) * u j| := by
          rw [h1]; exact abs_sub _ _
      _ ≤ 1 + (Fintype.card m : ℝ) * ε * |u k0| := add_le_add h3 h2
      _ ≤ 1 + 1 / 4 * |u k0| := by nlinarith [abs_nonneg (u k0)]
  have h5 : |u k0| ≤ 4 / 3 := by linarith
  exact (hmax k).trans (h5.trans (by norm_num))

theorem abs_pd_le {ι : Type*} [Fintype ι] [DecidableEq ι] {f : EuclideanSpace ℝ ι → ℝ}
    {y : EuclideanSpace ℝ ι} {ε : ℝ} (h : ‖fderiv ℝ f y‖ ≤ ε) (i : ι) : |pd f y i| ≤ ε := by
  unfold pd
  have := (fderiv ℝ f y).le_opNorm (ebW i)
  rw [Real.norm_eq_abs] at this
  simp only [ebW, EuclideanSpace.norm_single, norm_one, mul_one] at this
  exact this.trans h

theorem abs_chr_le {ι : Type*} [Fintype ι] [DecidableEq ι] (d : AKData ι)
    {y : EuclideanSpace ℝ ι} (hH : IsUnit (d.h y).det) {ε : ℝ} (hε : 0 ≤ ε)
    (hh : ∀ i j, |d.h y i j - (1 : Matrix ι ι ℝ) i j| ≤ ε)
    (hdh : ∀ i j, ‖fderiv ℝ (fun y' => d.h y' i j) y‖ ≤ ε)
    (hsm : (Fintype.card ι : ℝ) * ε ≤ 1 / 4) (i j k : ι) :
    |chr d y i j k| ≤ 3 * (Fintype.card ι : ℝ) * ε := by
  unfold chr
  calc |∑ l, (d.h y)⁻¹ k l * ((pd (fun y' => d.h y' j l) y i + pd (fun y' => d.h y' i l) y j -
        pd (fun y' => d.h y' i j) y l) / 2)|
      ≤ ∑ l, |(d.h y)⁻¹ k l * ((pd (fun y' => d.h y' j l) y i + pd (fun y' => d.h y' i l) y j -
        pd (fun y' => d.h y' i j) y l) / 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : ι, 2 * (3 * ε / 2) := Finset.sum_le_sum fun l _ => by
        rw [abs_mul]
        have h1 := abs_inv_entry_le (d.h y) hH hε hh hsm k l
        have h2 := abs_pd_le (hdh j l) i
        have h3 := abs_pd_le (hdh i l) j
        have h4 := abs_pd_le (hdh i j) l
        have h5 : |(pd (fun y' => d.h y' j l) y i + pd (fun y' => d.h y' i l) y j -
            pd (fun y' => d.h y' i j) y l) / 2| ≤ 3 * ε / 2 := by
          rw [abs_div, abs_two]
          have := abs_add_three (pd (fun y' => d.h y' j l) y i) (pd (fun y' => d.h y' i l) y j)
            (-pd (fun y' => d.h y' i j) y l)
          rw [abs_neg] at this
          rw [← sub_eq_add_neg] at this
          linarith
        exact mul_le_mul h1 h5 (abs_nonneg _) (by norm_num)
    _ = 3 * (Fintype.card ι : ℝ) * ε := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

theorem qf_inv_ge {n : ℕ} {g : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef) {Λ : ℝ} (hΛ : 0 < Λ)
    (h : ∀ v : Fin n → ℝ, ∑ a, ∑ b, g a b * v a * v b ≤ Λ * ∑ a, v a ^ 2) (v : Fin n → ℝ) :
    Λ⁻¹ * ∑ a, v a ^ 2 ≤ ∑ a, ∑ b, g⁻¹ a b * v a * v b := by
  have hqf : ∀ x y : Fin n → ℝ, ∑ a, ∑ b, g a b * x a * y b = x ⬝ᵥ g *ᵥ y := by
    intro x y
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hqf' : ∀ x : Fin n → ℝ, ∑ a, ∑ b, g⁻¹ a b * x a * x b = x ⬝ᵥ g⁻¹ *ᵥ x := by
    intro x
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hvv : ∑ a, v a ^ 2 = v ⬝ᵥ v := by simp [dotProduct, sq]
  set w : Fin n → ℝ := g⁻¹ *ᵥ v with hw
  have hunit : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det _).1 hg.isUnit
  have hgw : g *ᵥ w = v := by
    rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hsymm : ∀ x y : Fin n → ℝ, x ⬝ᵥ g *ᵥ y = y ⬝ᵥ g *ᵥ x := by
    intro x y
    have hH : gᵀ = g := by
      have := hg.isHermitian.eq
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH, dotProduct_comm]
  have hnn : ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ g *ᵥ x := by
    intro x
    have := hg.posSemidef.dotProduct_mulVec_nonneg x
    simpa using this
  have hcs : (v ⬝ᵥ g *ᵥ w) ^ 2 ≤ (v ⬝ᵥ g *ᵥ v) * (w ⬝ᵥ g *ᵥ w) := by
    have key : ∀ t : ℝ, 0 ≤ (w ⬝ᵥ g *ᵥ w) * (t * t) + 2 * (v ⬝ᵥ g *ᵥ w) * t + (v ⬝ᵥ g *ᵥ v) := by
      intro t
      have := hnn (v + t • w)
      have e : (v + t • w) ⬝ᵥ g *ᵥ (v + t • w) =
          (v ⬝ᵥ g *ᵥ v) + 2 * t * (v ⬝ᵥ g *ᵥ w) + t ^ 2 * (w ⬝ᵥ g *ᵥ w) := by
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
          dotProduct_smul, smul_dotProduct, smul_eq_mul]
        rw [hsymm w v]; ring
      rw [e] at this
      linarith
    have := discrim_le_zero key
    unfold discrim at this
    nlinarith
  have h1 : v ⬝ᵥ g *ᵥ w = v ⬝ᵥ v := by rw [hgw]
  rw [h1] at hcs
  have hS : w ⬝ᵥ g *ᵥ w = v ⬝ᵥ g⁻¹ *ᵥ v := by rw [hgw, dotProduct_comm]
  have hP : 0 ≤ v ⬝ᵥ v := by rw [← hvv]; exact Finset.sum_nonneg fun a _ => sq_nonneg _
  have hv1 : v ⬝ᵥ g *ᵥ v ≤ Λ * (v ⬝ᵥ v) := by
    have := h v
    rw [hqf, hvv] at this
    exact this
  rw [hqf', ← hS, hvv]
  have hSn : 0 ≤ w ⬝ᵥ g *ᵥ w := hnn w
  rcases hP.eq_or_lt with h0 | hpos
  · rw [← h0]; simpa using hSn
  · rw [inv_mul_le_iff₀ hΛ]
    have h2 : (v ⬝ᵥ v) ^ 2 ≤ Λ * (v ⬝ᵥ v) * (w ⬝ᵥ g *ᵥ w) :=
      hcs.trans (mul_le_mul_of_nonneg_right hv1 hSn)
    by_contra hcon
    push Not at hcon
    nlinarith [mul_lt_mul_of_pos_left hcon hpos]

theorem gNormSq_one {n m : ℕ} (T : Z n m) :
    gNormSq (WithLp.toLp 2 (fun I : Fin 2 → Fin n => (1 : Matrix (Fin n) (Fin n) ℝ) (I 0) (I 1)) :
      Z n 2) T = ‖T‖ ^ 2 := by
  have hs : ∀ a b : Fin n, (WithLp.toLp 2 (fun I : Fin 2 → Fin n =>
      (1 : Matrix (Fin n) (Fin n) ℝ) (I 0) (I 1)) : Z n 2) ![a, b] =
      (WithLp.toLp 2 (fun I : Fin 2 → Fin n =>
      (1 : Matrix (Fin n) (Fin n) ℝ) (I 0) (I 1)) : Z n 2) ![b, a] := by
    intro a b
    simp [Matrix.one_apply, eq_comm]
  have hq : ∀ v : Fin n → ℝ, ∑ a, ∑ b, (WithLp.toLp 2 (fun I : Fin 2 → Fin n =>
      (1 : Matrix (Fin n) (Fin n) ℝ) (I 0) (I 1)) : Z n 2) ![a, b] * v a * v b = ∑ a, v a ^ 2 := by
    intro v
    simp [Matrix.one_apply, sq]
  have h1 := gNormSq_le hs (fun v => by rw [hq]; exact Finset.sum_nonneg fun a _ => sq_nonneg _)
    (fun v => (hq v).le) T
  have h2 := le_gNormSq (lam := 1) zero_le_one hs
    (fun v => by rw [hq]; exact Finset.sum_nonneg fun a _ => sq_nonneg _)
    (fun v => by rw [hq, one_mul]) T
  rw [one_pow, one_mul] at h2
  exact le_antisymm h1 h2

end CWFlow.AK
