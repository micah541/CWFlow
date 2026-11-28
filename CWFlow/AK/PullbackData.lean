import CWFlow.AK.InvarianceTarget
import CWFlow.AK.InvarianceMatrix
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-!
# Pulling almost Kähler data back by a local diffeomorphism (tier 2, blueprint §§2–3)

For almost Kähler data `d` on `O ⊆ W = EuclideanSpace ℝ ι` and a smooth map
`T : EuclideanSpace ℝ ι' → W` whose Jacobian matrix is invertible, the pulled-back data
`pullData d T` (`h' = DTᵀ h(T) DT`, `ω' = DTᵀ ω(T) DT`, `J' = DT⁻¹ J(T) DT`) are almost Kähler on `O'`
and `d` pulls back to them (`IsPullback`). This is how Darboux data on the cotangent coordinates
`𝕎 = EuclideanSpace ℝ (Fin n ⊕ Fin n)` are obtained from a Weinstein map `Ψ` with `Ψ*ω = ω_can`.

* `omForm d y` : the symplectic matrix `d.om y` as a 2-form (`W [⋀^Fin 2]→L[ℝ] ℝ`), defined for every `y` by
  alternating, `omForm d y (u, v) = ½ (uᵀ ω v − vᵀ ω u)` (`omForm_apply'`), so that
  `omForm d y (u, v) = uᵀ ω v` where `ω` is antisymmetric, in particular on `O` under `IsAK d O`
  (`omForm_apply`); smooth on `O` (`contDiffOn_omForm`).
* `extDeriv_omForm` : `IsAK d O → d(omForm d) = 0` on `O` (from `IsAK.closed`); conversely
  `closed_of_extDeriv_omForm` recovers the cyclic-sum condition from `d(omForm d) = 0`.
* `linv A = (Aᵀ A)⁻¹ Aᵀ` : the inverse of a non-square-indexed matrix `A : Matrix ι ι' ℝ`; it equals any
  two-sided inverse (`linv_eq`), and `linv A = A⁻¹` when `ι' = ι` (`linv_eq_inv`). This avoids choosing an
  equivalence `ι' ≃ ι` and is visibly smooth in `A` where `A` is invertible.
* `pullData d T`, `isAK_pullData` (main theorem), `isDarboux_pullData`.
* Bridge to tier 1: `omForm_pullData` (`omForm (pullData d T) y = (omForm d (T y)) ∘ DT(y)`, which is tier 1's
  `pullback2 (omForm d) T y` by definition) and `om_eq_omegaCan_iff`.

**Sign convention.** `omegaCan n = fromBlocks 0 1 (-1) 0` (`CWFlow/AK/Defs.lean`), i.e. in coordinates
`omCanW u v = Σ_a (u (inl a) * v (inr a) − u (inr a) * v (inl a))`, which for `u = (a, α)`, `v = (b, β)` is the
blueprint's `ω_can((a, α), (b, β)) = β(a) − α(b)`. Tier 1's `omegaCanVal a b = a.2 b.1 − b.2 a.1` is MINUS this
(blueprint Remark `rem:dict`); everything in this file uses the blueprint convention `omCanW`.
-/

open scoped ContDiff Matrix Topology
open ContinuousAlternatingMap Filter

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
variable {ι' : Type*} [Fintype ι'] [DecidableEq ι']

/-! ### Bilinear forms and the basic alternating forms -/

theorem ebW_apply (i j : ι) : ebW i j = if j = i then 1 else 0 := by
  simp [ebW, Pi.single_apply]

/-- The bilinear form of a matrix, `uᵀ M v`. -/
noncomputable def bilW (M : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) : ℝ :=
  ∑ k, ∑ l, M k l * u k * v l

theorem bilW_eq_dot (M : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    bilW M u v = (WithLp.ofLp u) ⬝ᵥ (M *ᵥ WithLp.ofLp v) := by
  simp only [bilW, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem sum_ebW_mul (p : ι) (f : ι → ℝ) : ∑ m, ebW p m * f m = f p := by
  have : ∀ m, ebW p m * f m = if m = p then f p else 0 := by
    intro m; by_cases hm : m = p <;> simp [hm, ebW_apply]
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem sum_sum_ebW (F : ι → ι → ℝ) (q r : ι) :
    ∑ k, ∑ l, F k l * (ebW q k * ebW r l) = F q r := by
  have : ∀ k l, F k l * (ebW q k * ebW r l) = if l = r then (if k = q then F q r else 0) else 0 := by
    intro k l; by_cases hk : k = q <;> by_cases hl : l = r <;> simp [hk, hl, ebW_apply]
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem bilW_basis (M : Matrix ι ι ℝ) (k l : ι) : bilW M (ebW k) (ebW l) = M k l := by
  unfold bilW
  have := sum_sum_ebW (fun a b => M a b) k l
  simp only at this
  rw [← this]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem bilW_swap_of_antisymm {M : Matrix ι ι ℝ} (hM : Mᵀ = -M) (u v : EuclideanSpace ℝ ι) :
    bilW M v u = -bilW M u v := by
  have hMe : ∀ k l, M l k = -M k l := fun k l => by
    simpa using congrFun (congrFun hM k) l
  unfold bilW
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hMe]; ring

/-- `bilW (Aᵀ M A) u v = bilW M (A u) (A v)`. -/
theorem bilW_conj (M : Matrix ι ι ℝ) (A : Matrix ι ι' ℝ) (u v : EuclideanSpace ℝ ι')
    (u' v' : EuclideanSpace ℝ ι) (hu : WithLp.ofLp u' = A *ᵥ WithLp.ofLp u)
    (hv : WithLp.ofLp v' = A *ᵥ WithLp.ofLp v) :
    bilW (Aᵀ * M * A) u v = bilW M u' v' := by
  rw [bilW_eq_dot, bilW_eq_dot, hu, hv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- The coefficient `½ (u_k v_l − v_k u_l)` of the alternating form `½ (e^k ∧ e^l)`. -/
noncomputable def cw (u v : EuclideanSpace ℝ ι) (k l : ι) : ℝ := (u k * v l - v k * u l) / 2

/-- `u ↦ u_k · e^l`, a linear map into 1-forms. -/
noncomputable def altPre (k l : ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι [⋀^Fin 1]→L[ℝ] ℝ :=
  (EuclideanSpace.proj k).smulRight
    (ofSubsingleton ℝ (EuclideanSpace ℝ ι) ℝ (0 : Fin 1) (EuclideanSpace.proj l))

/-- The constant 2-form `½ e^k ∧ e^l`, `(u, v) ↦ ½ (u_k v_l − v_k u_l)`. -/
noncomputable def altKL (k l : ι) : EuclideanSpace ℝ ι [⋀^Fin 2]→L[ℝ] ℝ :=
  (1 / 2 : ℝ) • alternatizeUncurryFin (altPre k l)

theorem altKL_apply (k l : ι) (w : Fin 2 → EuclideanSpace ℝ ι) :
    altKL k l w = cw (w 0) (w 1) k l := by
  simp only [altKL, ContinuousAlternatingMap.smul_apply, alternatizeUncurryFin_apply,
    Fin.sum_univ_two, smul_eq_mul]
  simp [altPre, cw, Fin.removeNth_apply]
  ring

/-! ### The symplectic form as a 2-form field -/

/-- The symplectic matrix field as a field of 2-forms, by alternating:
`omForm d y (u, v) = ½ (uᵀ ω(y) v − vᵀ ω(y) u)`. -/
noncomputable def omForm (d : AKData ι) (y : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι [⋀^Fin 2]→L[ℝ] ℝ :=
  ∑ k, ∑ l, d.om y k l • altKL k l

theorem omForm_apply' (d : AKData ι) (y : EuclideanSpace ℝ ι) (w : Fin 2 → EuclideanSpace ℝ ι) :
    omForm d y w = ∑ k, ∑ l, d.om y k l * cw (w 0) (w 1) k l := by
  simp only [omForm, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    altKL_apply, smul_eq_mul]

theorem omForm_eq_bilW (d : AKData ι) (y : EuclideanSpace ℝ ι) (w : Fin 2 → EuclideanSpace ℝ ι) :
    omForm d y w = (bilW (d.om y) (w 0) (w 1) - bilW (d.om y) (w 1) (w 0)) / 2 := by
  rw [omForm_apply']
  simp only [bilW, cw, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem omForm_apply_of_antisymm {d : AKData ι} {y : EuclideanSpace ℝ ι} (h : (d.om y)ᵀ = -d.om y)
    (u v : EuclideanSpace ℝ ι) : omForm d y ![u, v] = bilW (d.om y) u v := by
  rw [omForm_eq_bilW]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [bilW_swap_of_antisymm h]
  ring

/-- Under `IsAK`, the symplectic matrix is antisymmetric: `(Jᵀh)ᵀ = hJ = −Jᵀh`. -/
theorem IsAK.om_antisymm {d : AKData ι} {O : Set (EuclideanSpace ℝ ι)} (hd : IsAK d O)
    {y : EuclideanSpace ℝ ι} (hy : y ∈ O) : (d.om y)ᵀ = -d.om y := by
  rw [hd.om_eq y hy, Matrix.transpose_mul, Matrix.transpose_transpose, hd.h_symm y hy]
  calc d.h y * d.J y = (d.J y)ᵀ * d.h y * d.J y * d.J y := by rw [hd.h_J y hy]
    _ = (d.J y)ᵀ * d.h y * (d.J y * d.J y) := by rw [Matrix.mul_assoc]
    _ = -((d.J y)ᵀ * d.h y) := by rw [hd.J_sq y hy]; simp

/-- `omForm d y (u, v) = Σ_{k,l} ω_{kl}(y) u_k v_l` on `O`. -/
theorem omForm_apply {d : AKData ι} {O : Set (EuclideanSpace ℝ ι)} (hd : IsAK d O)
    {y : EuclideanSpace ℝ ι} (hy : y ∈ O) (u v : EuclideanSpace ℝ ι) :
    omForm d y ![u, v] = ∑ k, ∑ l, d.om y k l * u k * v l :=
  omForm_apply_of_antisymm (hd.om_antisymm hy) u v

theorem contDiffOn_omForm_of {d : AKData ι} {U : Set (EuclideanSpace ℝ ι)}
    (hsm : ∀ k l, ContDiffOn ℝ ∞ (fun y => d.om y k l) U) : ContDiffOn ℝ ∞ (omForm d) U := by
  show ContDiffOn ℝ ∞ (fun y => ∑ k, ∑ l, d.om y k l • altKL k l) U
  exact ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ => (hsm k l).smul contDiffOn_const

theorem contDiffOn_omForm {d : AKData ι} {O : Set (EuclideanSpace ℝ ι)} (hd : IsAK d O) :
    ContDiffOn ℝ ∞ (omForm d) O :=
  contDiffOn_omForm_of hd.smooth_om

/-! ### The exterior derivative of `omForm` -/

section ext

variable {d : AKData ι} {U : Set (EuclideanSpace ℝ ι)} {y : EuclideanSpace ℝ ι}

theorem fderiv_omForm_apply (hU : IsOpen U) (hsm : ∀ k l, ContDiffOn ℝ ∞ (fun y => d.om y k l) U)
    (hy : y ∈ U) (w : Fin 2 → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun y' => omForm d y' w) y z =
      ∑ k, ∑ l, (∑ m, z m * pd (fun y' => d.om y' k l) y m) * cw (w 0) (w 1) k l := by
  have hD : ∀ k l, DifferentiableAt ℝ (fun y' => d.om y' k l) y := fun k l =>
    iv_diff hU (hsm k l) hy
  have hf : (fun y' => omForm d y' w) = fun y' => ∑ k, ∑ l, d.om y' k l * cw (w 0) (w 1) k l :=
    funext fun y' => omForm_apply' d y' w
  have hs : HasFDerivAt (fun y' => ∑ k, ∑ l, d.om y' k l * cw (w 0) (w 1) k l)
      (∑ k, ∑ l, cw (w 0) (w 1) k l • fderiv ℝ (fun y' => d.om y' k l) y) y :=
    HasFDerivAt.fun_sum fun k _ => HasFDerivAt.fun_sum fun l _ =>
      (hD k l).hasFDerivAt.mul_const _
  rw [hf, hs.fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [iv_lin_expand (fderiv ℝ (fun y' => d.om y' k l) y) z]
  simp only [smul_eq_mul, pd]
  ring

theorem differentiableAt_omForm (hU : IsOpen U)
    (hsm : ∀ k l, ContDiffOn ℝ ∞ (fun y => d.om y k l) U) (hy : y ∈ U) :
    DifferentiableAt ℝ (omForm d) y :=
  iv_diff hU (contDiffOn_omForm_of hsm) hy

/-- `dω(v₀, v₁, v₂)` in coordinates. -/
theorem extDeriv_omForm_apply3 (hU : IsOpen U)
    (hsm : ∀ k l, ContDiffOn ℝ ∞ (fun y => d.om y k l) U) (hy : y ∈ U)
    (v : Fin 3 → EuclideanSpace ℝ ι) :
    extDeriv (omForm d) y v =
      ∑ k, ∑ l, (∑ m, v 0 m * pd (fun y' => d.om y' k l) y m) * cw (v 1) (v 2) k l -
      ∑ k, ∑ l, (∑ m, v 1 m * pd (fun y' => d.om y' k l) y m) * cw (v 0) (v 2) k l +
      ∑ k, ∑ l, (∑ m, v 2 m * pd (fun y' => d.om y' k l) y m) * cw (v 0) (v 1) k l := by
  rw [extDeriv_apply (differentiableAt_omForm hU hsm hy), Fin.sum_univ_three]
  simp only [fderiv_omForm_apply hU hsm hy]
  have e00 : Fin.removeNth (0 : Fin 3) v 0 = v 1 := rfl
  have e01 : Fin.removeNth (0 : Fin 3) v 1 = v 2 := rfl
  have e10 : Fin.removeNth (1 : Fin 3) v 0 = v 0 := rfl
  have e11 : Fin.removeNth (1 : Fin 3) v 1 = v 2 := rfl
  have e20 : Fin.removeNth (2 : Fin 3) v 0 = v 0 := rfl
  have e21 : Fin.removeNth (2 : Fin 3) v 1 = v 1 := rfl
  simp only [e00, e01, e10, e11, e20, e21]
  simp [sub_eq_add_neg]

/-- The totally antisymmetric coefficient `det [a; b; c]` at columns `(m, k, l)`, times 2. -/
noncomputable def xc (a b c : EuclideanSpace ℝ ι) (m k l : ι) : ℝ :=
  a m * (b k * c l - c k * b l) - b m * (a k * c l - c k * a l) + c m * (a k * b l - b k * a l)

theorem cyc_sum_zero (P : ι → ι → ι → ℝ) (hP : ∀ m k l, P m k l + P k l m + P l m k = 0)
    (a b c : EuclideanSpace ℝ ι) : ∑ k, ∑ l, ∑ m, P m k l * xc a b c m k l = 0 := by
  have h1 : ∑ k, ∑ l, ∑ m, P k l m * xc a b c k l m = ∑ k, ∑ l, ∑ m, P m k l * xc a b c m k l :=
    iv_s231 (fun k l m => P k l m * xc a b c k l m)
  have h2 : ∑ k, ∑ l, ∑ m, P l m k * xc a b c l m k = ∑ k, ∑ l, ∑ m, P m k l * xc a b c m k l :=
    iv_s312 (fun k l m => P l m k * xc a b c l m k)
  set S := ∑ k, ∑ l, ∑ m, P m k l * xc a b c m k l with hS
  have h3 : S + S + S = 0 := by
    calc S + S + S = S + ∑ k, ∑ l, ∑ m, P k l m * xc a b c k l m +
          ∑ k, ∑ l, ∑ m, P l m k * xc a b c l m k := by rw [h1, h2]
      _ = ∑ k, ∑ l, ∑ m, (P m k l + P k l m + P l m k) * xc a b c m k l := by
          rw [hS]
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
            Finset.sum_congr rfl fun m _ => ?_
          simp only [xc]; ring
      _ = 0 := by simp [hP]
  linarith

/-- `extDeriv` of `omForm d` in terms of the partial derivatives of `ω`. -/
theorem extDeriv_omForm_apply_xc (hU : IsOpen U)
    (hsm : ∀ k l, ContDiffOn ℝ ∞ (fun y => d.om y k l) U) (hy : y ∈ U)
    (v : Fin 3 → EuclideanSpace ℝ ι) :
    extDeriv (omForm d) y v =
      (∑ k, ∑ l, ∑ m, pd (fun y' => d.om y' k l) y m * xc (v 0) (v 1) (v 2) m k l) / 2 := by
  rw [extDeriv_omForm_apply3 hU hsm hy]
  simp only [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun m _ => ?_
  simp only [xc, cw]; ring

/-- **Closedness.** The 2-form of almost Kähler data is closed. -/
theorem extDeriv_omForm {O : Set (EuclideanSpace ℝ ι)} (hd : IsAK d O) :
    ∀ y ∈ O, extDeriv (omForm d) y = 0 := by
  intro y hy
  ext v
  rw [extDeriv_omForm_apply_xc hd.isOpen hd.smooth_om hy,
    cyc_sum_zero (fun m k l => pd (fun y' => d.om y' k l) y m) (fun m k l => hd.closed y hy m k l),
    zero_div]
  rfl

theorem pd_om_antisymm (hU : IsOpen U) (hanti : ∀ y ∈ U, (d.om y)ᵀ = -d.om y) (hy : y ∈ U)
    (m k l : ι) : pd (fun y' => d.om y' k l) y m = -pd (fun y' => d.om y' l k) y m := by
  have hev : (fun y' => d.om y' k l) =ᶠ[𝓝 y] fun y' => -d.om y' l k := by
    filter_upwards [hU.mem_nhds hy] with y' hy'
    have := congrFun (congrFun (hanti y' hy') l) k
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
    linarith
  unfold pd
  rw [hev.fderiv_eq, fderiv_fun_neg]
  rfl

/-- Conversely, a closed `omForm d` with `ω` antisymmetric gives the cyclic-sum condition of `IsAK`. -/
theorem closed_of_extDeriv_omForm (hU : IsOpen U)
    (hsm : ∀ k l, ContDiffOn ℝ ∞ (fun y => d.om y k l) U) (hanti : ∀ y ∈ U, (d.om y)ᵀ = -d.om y)
    (hy : y ∈ U) (h0 : extDeriv (omForm d) y = 0) (i j k : ι) :
    pd (fun y' => d.om y' j k) y i + pd (fun y' => d.om y' k i) y j +
      pd (fun y' => d.om y' i j) y k = 0 := by
  have h := extDeriv_omForm_apply3 hU hsm hy ![ebW i, ebW j, ebW k]
  rw [h0] at h
  simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, sum_ebW_mul, cw, mul_sub, sub_div, Finset.sum_sub_distrib] at h
  have e : ∀ (F : ι → ι → ℝ) (q r : ι), ∑ a, ∑ b, F a b * (ebW q a * ebW r b / 2) = F q r / 2 := by
    intro F q r
    rw [← sum_sum_ebW F q r, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun b _ => by ring
  have e' : ∀ (F : ι → ι → ℝ) (q r : ι), ∑ a, ∑ b, F a b * (ebW r a * ebW q b / 2) = F r q / 2 :=
    fun F q r => e F r q
  rw [e, e, e, e, e, e] at h
  have a1 := pd_om_antisymm hU hanti hy i k j
  have a2 := pd_om_antisymm hU hanti hy j i k
  have a3 := pd_om_antisymm hU hanti hy k j i
  linarith

end ext

/-! ### The inverse of a Jacobian matrix with different index types -/

/-- `linv A = (Aᵀ A)⁻¹ Aᵀ`; equal to the two-sided inverse of `A` when it exists (`linv_eq`). -/
noncomputable def linv (A : Matrix ι ι' ℝ) : Matrix ι' ι ℝ := (Aᵀ * A)⁻¹ * Aᵀ

theorem linv_aux {A : Matrix ι ι' ℝ} {B : Matrix ι' ι ℝ} (hBA : B * A = 1) (hAB : A * B = 1) :
    (Aᵀ * A) * (B * Bᵀ) = 1 :=
  calc Aᵀ * A * (B * Bᵀ) = Aᵀ * (A * B) * Bᵀ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hAB, Matrix.mul_one, ← Matrix.transpose_mul, hBA, Matrix.transpose_one]

theorem linv_eq {A : Matrix ι ι' ℝ} {B : Matrix ι' ι ℝ} (hBA : B * A = 1) (hAB : A * B = 1) :
    linv A = B := by
  rw [linv, Matrix.inv_eq_right_inv (linv_aux hBA hAB)]
  calc B * Bᵀ * Aᵀ = B * (A * B)ᵀ := by rw [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = B := by rw [hAB, Matrix.transpose_one, Matrix.mul_one]

theorem linv_eq_inv {A : Matrix ι ι ℝ} (hA : IsUnit A.det) : linv A = A⁻¹ :=
  linv_eq (Matrix.nonsing_inv_mul A hA) (Matrix.mul_nonsing_inv A hA)

/-! ### Pulled-back data -/

/-- The pullback of almost Kähler data by `T`: `h' = DTᵀ h(T) DT`, `J' = DT⁻¹ J(T) DT`, `ω' = DTᵀ ω(T) DT`,
with `DT⁻¹ = linv (DT)` (see `linv_eq`). -/
noncomputable def pullData (d : AKData ι) (T : EuclideanSpace ℝ ι' → EuclideanSpace ℝ ι) :
    AKData ι' where
  h y := (jacW T y)ᵀ * d.h (T y) * jacW T y
  J y := linv (jacW T y) * d.J (T y) * jacW T y
  om y := (jacW T y)ᵀ * d.om (T y) * jacW T y

section pull

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cd_mul {κ₁ κ₂ κ₃ : Type*} [Fintype κ₂] {P : E → Matrix κ₁ κ₂ ℝ} {Q : E → Matrix κ₂ κ₃ ℝ}
    {s : Set E} (hP : ∀ i j, ContDiffOn ℝ ∞ (fun y => P y i j) s)
    (hQ : ∀ i j, ContDiffOn ℝ ∞ (fun y => Q y i j) s) (i : κ₁) (j : κ₃) :
    ContDiffOn ℝ ∞ (fun y => (P y * Q y) i j) s := by
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum fun k _ => (hP i k).mul (hQ k j)

theorem cd_transpose {κ₁ κ₂ : Type*} {P : E → Matrix κ₁ κ₂ ℝ} {s : Set E}
    (hP : ∀ i j, ContDiffOn ℝ ∞ (fun y => P y i j) s) (i : κ₂) (j : κ₁) :
    ContDiffOn ℝ ∞ (fun y => (P y)ᵀ i j) s :=
  hP j i

end pull

section pullData

variable {d : AKData ι} {O : Set (EuclideanSpace ℝ ι)} {O' : Set (EuclideanSpace ℝ ι')}
  {T : EuclideanSpace ℝ ι' → EuclideanSpace ℝ ι}

theorem cd_jacW (hO' : IsOpen O') (hT : ContDiffOn ℝ ∞ T O') (r : ι) (p : ι') :
    ContDiffOn ℝ ∞ (fun y => jacW T y r p) O' := by
  have h1 := (hT.fderiv_of_isOpen hO' (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := (ebW p : EuclideanSpace ℝ ι')))
  exact (EuclideanSpace.proj (𝕜 := ℝ) r).contDiff.comp_contDiffOn h1

theorem jacW_mulVec (y : EuclideanSpace ℝ ι') (u : EuclideanSpace ℝ ι') :
    WithLp.ofLp (fderiv ℝ T y u) = jacW T y *ᵥ WithLp.ofLp u := by
  ext r
  rw [Matrix.mulVec, dotProduct]
  exact iv_jac_apply T y u r

/-- **Bridge to tier 1.** `omForm` of the pulled-back data is the pullback of `omForm d` (for every `y`). -/
theorem omForm_pullData (d : AKData ι) (T : EuclideanSpace ℝ ι' → EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ ι') :
    omForm (pullData d T) y = (omForm d (T y)).compContinuousLinearMap (fderiv ℝ T y) := by
  ext w
  rw [omForm_eq_bilW, compContinuousLinearMap_apply, omForm_eq_bilW]
  simp only [Function.comp_apply]
  show (bilW ((jacW T y)ᵀ * d.om (T y) * jacW T y) (w 0) (w 1) -
      bilW ((jacW T y)ᵀ * d.om (T y) * jacW T y) (w 1) (w 0)) / 2 = _
  rw [bilW_conj _ _ _ _ _ _ (jacW_mulVec y (w 0)) (jacW_mulVec y (w 1)),
    bilW_conj _ _ _ _ _ _ (jacW_mulVec y (w 1)) (jacW_mulVec y (w 0))]

/-- The same as an equality of form fields. The right side is, by definition, tier 1's
`pullback2 (omForm d) T` (`CWFlow/Weinstein/Interface.lean`, `pullback2 Ω Φ q = (Ω (Φ q)).compContinuousLinearMap
(fderiv ℝ Φ q)`), so a file importing both gets `omForm (pullData d T) = pullback2 (omForm d) T` by
`omForm_pullData_eq_pullback`; `Interface` is not imported here to keep the imports light. -/
theorem omForm_pullData_eq_pullback (d : AKData ι) (T : EuclideanSpace ℝ ι' → EuclideanSpace ℝ ι) :
    omForm (pullData d T) = fun y => (omForm d (T y)).compContinuousLinearMap (fderiv ℝ T y) :=
  funext fun y => omForm_pullData d T y

theorem pullData_om_antisymm (hd : IsAK d O) {y : EuclideanSpace ℝ ι'} (hy : T y ∈ O) :
    ((pullData d T).om y)ᵀ = -(pullData d T).om y := by
  show ((jacW T y)ᵀ * d.om (T y) * jacW T y)ᵀ = -((jacW T y)ᵀ * d.om (T y) * jacW T y)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hd.om_antisymm hy]
  simp [Matrix.mul_assoc]

/-- **Main theorem.** The pullback of almost Kähler data by a smooth map with invertible Jacobian is almost
Kähler, and `d` pulls back to it. -/
theorem isAK_pullData (hd : IsAK d O) (hO' : IsOpen O') (hT : ContDiffOn ℝ ∞ T O')
    (hTO : ∀ y ∈ O', T y ∈ O)
    (hinv : ∀ y ∈ O', ∃ B : Matrix ι' ι ℝ, B * jacW T y = 1 ∧ jacW T y * B = 1) :
    IsAK (pullData d T) O' ∧ IsPullback (pullData d T) d T O' := by
  have hA := cd_jacW hO' hT
  have hcomp : ∀ (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ),
      (∀ i j, ContDiffOn ℝ ∞ (fun y => M y i j) O) →
      ∀ i j, ContDiffOn ℝ ∞ (fun y => M (T y) i j) O' :=
    fun M hM i j => (hM i j).comp hT (fun y hy => hTO y hy)
  have hconj : ∀ (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ),
      (∀ i j, ContDiffOn ℝ ∞ (fun y => M y i j) O) →
      ∀ i j, ContDiffOn ℝ ∞ (fun y => ((jacW T y)ᵀ * M (T y) * jacW T y) i j) O' :=
    fun M hM => cd_mul (cd_mul (cd_transpose hA) (hcomp M hM)) hA
  -- the inverse
  have hL : ∀ i j, ContDiffOn ℝ ∞ (fun y => linv (jacW T y) i j) O' := by
    have hAA : ∀ i j, ContDiffOn ℝ ∞ (fun y => ((jacW T y)ᵀ * jacW T y) i j) O' :=
      cd_mul (cd_transpose hA) hA
    have hI : ∀ i j, ContDiffOn ℝ ∞ (fun y => ((jacW T y)ᵀ * jacW T y)⁻¹ i j) O' := by
      intro i j y hy
      obtain ⟨B, hBA, hAB⟩ := hinv y hy
      exact (iv_cd_inv (f := fun y => (jacW T y)ᵀ * jacW T y)
        (fun k l => (hAA k l).contDiffAt (hO'.mem_nhds hy))
        (Matrix.isUnit_det_of_right_inverse (linv_aux hBA hAB)) i j).contDiffWithinAt
    exact cd_mul hI (cd_transpose hA)
  have hpb : IsPullback (pullData d T) d T O' := by
    intro y hy
    obtain ⟨B, hBA, hAB⟩ := hinv y hy
    refine ⟨rfl, ?_, rfl⟩
    show d.J (T y) * jacW T y = jacW T y * (linv (jacW T y) * d.J (T y) * jacW T y)
    rw [linv_eq hBA hAB, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAB, Matrix.one_mul]
  refine ⟨?_, hpb⟩
  have hanti : ∀ y ∈ O', ((pullData d T).om y)ᵀ = -(pullData d T).om y := fun y hy =>
    pullData_om_antisymm hd (hTO y hy)
  have hsm_om : ∀ i j, ContDiffOn ℝ ∞ (fun y => (pullData d T).om y i j) O' :=
    hconj d.om hd.smooth_om
  refine
    { isOpen := hO'
      smooth_h := hconj d.h hd.smooth_h
      smooth_J := cd_mul (cd_mul hL (hcomp d.J hd.smooth_J)) hA
      smooth_om := hsm_om
      h_symm := ?_
      h_pos := ?_
      J_sq := ?_
      h_J := ?_
      om_eq := ?_
      closed := ?_ }
  · intro y hy
    show ((jacW T y)ᵀ * d.h (T y) * jacW T y)ᵀ = (jacW T y)ᵀ * d.h (T y) * jacW T y
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hd.h_symm _ (hTO y hy), Matrix.mul_assoc]
  · intro y hy
    obtain ⟨B, hBA, _⟩ := hinv y hy
    have hinj : Function.Injective (jacW T y).mulVec := by
      intro x x' hxx
      have := congrArg (fun z => B *ᵥ z) hxx
      simpa only [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec] using this
    have := (hd.h_pos _ (hTO y hy)).conjTranspose_mul_mul_same hinj
    show ((jacW T y)ᵀ * d.h (T y) * jacW T y).PosDef
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
  · intro y hy
    obtain ⟨B, hBA, hAB⟩ := hinv y hy
    show linv (jacW T y) * d.J (T y) * jacW T y * (linv (jacW T y) * d.J (T y) * jacW T y) = -1
    rw [linv_eq hBA hAB]
    calc B * d.J (T y) * jacW T y * (B * d.J (T y) * jacW T y)
        = B * d.J (T y) * (jacW T y * B) * d.J (T y) * jacW T y := by simp only [Matrix.mul_assoc]
      _ = B * (d.J (T y) * d.J (T y)) * jacW T y := by
          rw [hAB, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = -1 := by rw [hd.J_sq _ (hTO y hy)]; simp [hBA]
  · intro y hy
    obtain ⟨B, hBA, hAB⟩ := hinv y hy
    show (linv (jacW T y) * d.J (T y) * jacW T y)ᵀ * ((jacW T y)ᵀ * d.h (T y) * jacW T y) *
      (linv (jacW T y) * d.J (T y) * jacW T y) = (jacW T y)ᵀ * d.h (T y) * jacW T y
    rw [linv_eq hBA hAB, Matrix.transpose_mul, Matrix.transpose_mul]
    calc (jacW T y)ᵀ * ((d.J (T y))ᵀ * Bᵀ) * ((jacW T y)ᵀ * d.h (T y) * jacW T y) *
          (B * d.J (T y) * jacW T y)
        = (jacW T y)ᵀ * (d.J (T y))ᵀ * (jacW T y * B)ᵀ * d.h (T y) * (jacW T y * B) *
            d.J (T y) * jacW T y := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (jacW T y)ᵀ * ((d.J (T y))ᵀ * d.h (T y) * d.J (T y)) * jacW T y := by
          rw [hAB]; simp [Matrix.mul_assoc]
      _ = _ := by rw [hd.h_J _ (hTO y hy)]
  · intro y hy
    obtain ⟨B, hBA, hAB⟩ := hinv y hy
    show (jacW T y)ᵀ * d.om (T y) * jacW T y =
      (linv (jacW T y) * d.J (T y) * jacW T y)ᵀ * ((jacW T y)ᵀ * d.h (T y) * jacW T y)
    rw [linv_eq hBA hAB, Matrix.transpose_mul, Matrix.transpose_mul, hd.om_eq _ (hTO y hy)]
    calc (jacW T y)ᵀ * ((d.J (T y))ᵀ * d.h (T y)) * jacW T y
        = (jacW T y)ᵀ * (d.J (T y))ᵀ * (jacW T y * B)ᵀ * d.h (T y) * jacW T y := by
          rw [hAB]; simp [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  · intro y hy
    refine closed_of_extDeriv_omForm hO' hsm_om hanti hy ?_
    have hfun : omForm (pullData d T) =
        fun y' => (omForm d (T y')).compContinuousLinearMap (fderiv ℝ T y') :=
      funext fun y' => omForm_pullData d T y'
    rw [hfun, extDeriv_pullback (r := ∞) (differentiableAt_omForm hd.isOpen hd.smooth_om (hTO y hy))
      (hT.contDiffAt (hO'.mem_nhds hy))
      (by rw [minSmoothness_of_isRCLikeNormedField, ← one_add_one_eq_two]; exact iv_one_add_one_le),
      extDeriv_omForm hd _ (hTO y hy)]
    ext v
    simp

/-- **Darboux corollary.** If moreover `T*ω = ω_can` (`ω' = omegaCan n` on `O'`), the pulled-back data on
`EuclideanSpace ℝ (Fin n ⊕ Fin n)` are Darboux. -/
theorem isDarboux_pullData {d : AKData ι} {O : Set (EuclideanSpace ℝ ι)}
    {O' : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} {T : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ ι}
    (hd : IsAK d O) (hO' : IsOpen O') (hT : ContDiffOn ℝ ∞ T O') (hTO : ∀ y ∈ O', T y ∈ O)
    (hinv : ∀ y ∈ O', ∃ B : Matrix (Fin n ⊕ Fin n) ι ℝ, B * jacW T y = 1 ∧ jacW T y * B = 1)
    (hcan : ∀ y ∈ O', (pullData d T).om y = omegaCan n) :
    IsDarboux (pullData d T) O' :=
  { (isAK_pullData hd hO' hT hTO hinv).1 with om_can := hcan }

end pullData

/-! ### The canonical form in coordinates -/

/-- The blueprint's `ω_can((a, α), (b, β)) = β(a) − α(b)` on `EuclideanSpace ℝ (Fin n ⊕ Fin n)`
(`a = u ∘ inl`, `α = u ∘ inr`). This is MINUS tier 1's `omegaCanVal`. -/
noncomputable def omCanW (u v : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : ℝ :=
  ∑ a, (u (Sum.inl a) * v (Sum.inr a) - u (Sum.inr a) * v (Sum.inl a))

theorem omCanW_eq_bilW (u v : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    omCanW u v = bilW (omegaCan n) u v := by
  simp only [omCanW, bilW, omegaCan, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, Matrix.one_apply, Matrix.neg_apply, zero_mul, Finset.sum_const_zero, zero_add,
    add_zero, ite_mul, one_mul, neg_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.sum_neg_distrib, mul_ite, mul_zero, mul_one, ite_neg, neg_zero]
  rw [← sub_eq_add_neg, Finset.sum_sub_distrib]

/-- For antisymmetric `ω(y)` (e.g. `y ∈ O` under `IsAK d O`): `ω(y) = omegaCan n` iff `omForm d y` is the
blueprint's canonical form `omCanW`. -/
theorem om_eq_omegaCan_iff_of_antisymm {d : AKData (Fin n ⊕ Fin n)} {y : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (h : (d.om y)ᵀ = -d.om y) :
    d.om y = omegaCan n ↔ ∀ u v, omForm d y ![u, v] = omCanW u v := by
  constructor
  · intro hom u v
    rw [omForm_apply_of_antisymm h, omCanW_eq_bilW, hom]
  · intro H
    ext k l
    have := H (ebW k) (ebW l)
    rwa [omForm_apply_of_antisymm h, omCanW_eq_bilW, bilW_basis, bilW_basis] at this

/-- `T*ω = ω_can` in matrices iff in 2-forms (blueprint convention `omCanW`). -/
theorem om_eq_omegaCan_iff {d : AKData ι} {O : Set (EuclideanSpace ℝ ι)}
    {T : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ ι} (hd : IsAK d O)
    {y : EuclideanSpace ℝ (Fin n ⊕ Fin n)} (hy : T y ∈ O) :
    (pullData d T).om y = omegaCan n ↔ ∀ u v, omForm (pullData d T) y ![u, v] = omCanW u v :=
  om_eq_omegaCan_iff_of_antisymm (pullData_om_antisymm hd hy)

/-- Darboux corollary with the hypothesis `T*ω = ω_can` stated for 2-forms: `(omForm d (T y)) ∘ DT = ω_can`
(the left side is tier 1's `pullback2 (omForm d) T y` by definition). -/
theorem isDarboux_pullData_of_form {d : AKData ι} {O : Set (EuclideanSpace ℝ ι)}
    {O' : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} {T : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ ι}
    (hd : IsAK d O) (hO' : IsOpen O') (hT : ContDiffOn ℝ ∞ T O') (hTO : ∀ y ∈ O', T y ∈ O)
    (hinv : ∀ y ∈ O', ∃ B : Matrix (Fin n ⊕ Fin n) ι ℝ, B * jacW T y = 1 ∧ jacW T y * B = 1)
    (hcan : ∀ y ∈ O', ∀ u v,
      (omForm d (T y)).compContinuousLinearMap (fderiv ℝ T y) ![u, v] = omCanW u v) :
    IsDarboux (pullData d T) O' :=
  isDarboux_pullData hd hO' hT hTO hinv fun y hy =>
    (om_eq_omegaCan_iff hd (hTO y hy)).2 fun u v => by
      rw [omForm_pullData]; exact hcan y hy u v

end CWFlow.AK

/-- info: 'CWFlow.AK.isAK_pullData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.isAK_pullData

/-- info: 'CWFlow.AK.extDeriv_omForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.extDeriv_omForm
