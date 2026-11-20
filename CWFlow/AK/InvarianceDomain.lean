import CWFlow.AK.Invariance
import CWFlow.AK.InvarianceTarget

/-!
# Invariance of the geometry of an immersion under reparametrization (blueprint Lemma `lem:inv`(i))

For `X : ℝⁿ → W` and a smooth map `τ` with invertible Jacobian `A = jacW τ z`, the coordinate tensors of
`X ∘ τ` at `z` are the pullbacks by `A` of those of `X` at `τ z`:

* `dXi_comp`, `ddXi_comp` (chain rule, `D²(X ∘ τ) = D²X(Dτ, Dτ) + DX D²τ`),
* `gH_comp` (`g' = Aᵀ g A`), `BH_comp` (`B' = B(A·, A·) + DX D²τ`, the second term is tangent),
* `CH_comp` (`C' = C(A·, A·, A·)`; the tangent term is killed by the Lagrangian condition),
* `muH_comp` (`μ' = Aᵀ μ`).

The invariance of the potential `potH` and the velocity `velH` is in `CWFlow/AK/InvarianceDiv.lean`.
-/

open scoped ContDiff Matrix Topology

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-! ### Linear algebra -/

/-- The determinant of the Jacobian matrix is the determinant of the derivative. -/
theorem iv_det_jac (τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) : (jacW τ z).det = (fderiv ℝ τ z).det := by
  have h := LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (fderiv ℝ τ z : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
  have h2 : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fderiv ℝ τ z : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = jacW τ z := by
    ext i j
    simp [LinearMap.toMatrix_apply, jacW]
  rw [← h2, h]

/-- `A g'⁻¹ Aᵀ = g⁻¹` entrywise, for `g' = Aᵀ g A`. -/
theorem iv_key {A g g' : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A.det) (hg' : g' = Aᵀ * g * A)
    (a' b' : Fin n) : ∑ a, ∑ b, A a' a * g'⁻¹ a b * A b' b = g⁻¹ a' b' := by
  have hAt : IsUnit (Aᵀ).det := by rwa [Matrix.det_transpose]
  have h1 : g'⁻¹ = A⁻¹ * (g⁻¹ * (Aᵀ)⁻¹) := by
    rw [hg', Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  have h2 : A * g'⁻¹ * Aᵀ = g⁻¹ := by
    rw [h1]
    calc A * (A⁻¹ * (g⁻¹ * (Aᵀ)⁻¹)) * Aᵀ = (A * A⁻¹) * g⁻¹ * ((Aᵀ)⁻¹ * Aᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = g⁻¹ := by
          rw [Matrix.mul_nonsing_inv A hA, Matrix.nonsing_inv_mul _ hAt]
          simp
  rw [← h2]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The bilinear form `om(u, w) = uᵀ om w`. -/
noncomputable def iv_Om (om : Matrix ι ι ℝ) (u w : ι → ℝ) : ℝ := ∑ k, ∑ l, om k l * u k * w l

section Om
variable {κ : Type*} [Fintype κ] (om : Matrix ι ι ℝ)

theorem iv_Om_sum_l (F : κ → ι → ℝ) (w : ι → ℝ) :
    iv_Om om (fun k => ∑ c, F c k) w = ∑ c, iv_Om om (F c) w := by
  unfold iv_Om
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [iv_s312]

theorem iv_Om_sum_r (u : ι → ℝ) (F : κ → ι → ℝ) :
    iv_Om om u (fun l => ∑ c, F c l) = ∑ c, iv_Om om u (F c) := by
  unfold iv_Om
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [iv_s312]

theorem iv_Om_smul_l (α : ℝ) (u w : ι → ℝ) :
    iv_Om om (fun k => α * u k) w = α * iv_Om om u w := by
  unfold iv_Om
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem iv_Om_smul_r (α : ℝ) (u w : ι → ℝ) :
    iv_Om om u (fun l => α * w l) = α * iv_Om om u w := by
  unfold iv_Om
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem iv_Om_add_r (u f g : ι → ℝ) :
    iv_Om om u (fun l => f l + g l) = iv_Om om u f + iv_Om om u g := by
  unfold iv_Om
  simp only [mul_add, Finset.sum_add_distrib]

end Om

/-! ### The tensors of `X ∘ τ` -/

section domain

variable {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι}
  {τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {Ω N : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)}

theorem dXi_comp (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ ∞ X Ω) (hN : IsOpen N)
    (hτ : ContDiffOn ℝ ∞ τ N) (hmaps : ∀ z ∈ N, τ z ∈ Ω) (hz : z ∈ N) (a : Fin n) (i : ι) :
    dXi (X ∘ τ) z a i = ∑ b, jacW τ z b a * dXi X (τ z) b i := by
  unfold dXi
  rw [iv_fcomp hΩ hX hN hτ hmaps hz, iv_lin_expand (fderiv ℝ X (τ z)) (fderiv ℝ τ z (ebn a))]
  simp [jacW]

theorem ddXi_comp (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ ∞ X Ω) (hN : IsOpen N)
    (hτ : ContDiffOn ℝ ∞ τ N) (hmaps : ∀ z ∈ N, τ z ∈ Ω) (hz : z ∈ N) (a b : Fin n) (i : ι) :
    ddXi (X ∘ τ) z a b i = ∑ c, ∑ d, jacW τ z c a * jacW τ z d b * ddXi X (τ z) c d i +
      ∑ c, d2W τ z a b c * dXi X (τ z) c i := by
  rw [show ddXi (X ∘ τ) z a b i = fderiv ℝ (fderiv ℝ (X ∘ τ)) z (ebn a) (ebn b) i from rfl,
    iv_fd2_comp hΩ hX hN hτ hmaps hz]
  simp only [PiLp.add_apply]
  have h1 : fderiv ℝ (fderiv ℝ X) (τ z) (fderiv ℝ τ z (ebn a)) (fderiv ℝ τ z (ebn b)) i =
      ∑ c, ∑ d, jacW τ z c a * jacW τ z d b * ddXi X (τ z) c d i := by
    rw [iv_d2_apply]; rfl
  have h2 : fderiv ℝ X (τ z) (fderiv ℝ (fderiv ℝ τ) z (ebn a) (ebn b)) i =
      ∑ c, d2W τ z a b c * dXi X (τ z) c i := by
    rw [iv_lin_expand (fderiv ℝ X (τ z)) (fderiv ℝ (fderiv ℝ τ) z (ebn a) (ebn b))]
    simp [d2W, dXi]
  rw [h1, h2]

theorem iv_AgA (A g : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :
    (Aᵀ * g * A) a b = ∑ c, ∑ d, A c a * A d b * g c d := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ring

theorem iv_bilin {κ : Type*} [Fintype κ] (Q : ι → ι → ℝ) (U V : κ → ι → ℝ) (α β : κ → ℝ) :
    ∑ i, ∑ j, Q i j * (∑ c, α c * U c i) * (∑ d, β d * V d j) =
      ∑ c, ∑ d, α c * β d * ∑ i, ∑ j, Q i j * U c i * V d j := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [iv_swap22, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The induced metric of `X ∘ τ` is the pullback by `τ` of that of `X`. -/
theorem gH_comp (d : AKData ι) (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ ∞ X Ω) (hN : IsOpen N)
    (hτ : ContDiffOn ℝ ∞ τ N) (hmaps : ∀ z ∈ N, τ z ∈ Ω) (hz : z ∈ N) :
    gH d (X ∘ τ) z = (jacW τ z)ᵀ * gH d X (τ z) * jacW τ z := by
  ext a b
  rw [iv_AgA]
  simp only [gH, Function.comp_apply, dXi_comp hΩ hX hN hτ hmaps hz]
  rw [iv_bilin (fun i j => d.h (X (τ z)) i j) (fun c i => dXi X (τ z) c i)
    (fun c i => dXi X (τ z) c i) (fun c => jacW τ z c a) (fun c => jacW τ z c b)]

/-- `B` of `X ∘ τ`: the pullback of `B` of `X` plus a term tangent to `X`. -/
theorem BH_comp (d : AKData ι) (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ ∞ X Ω) (hN : IsOpen N)
    (hτ : ContDiffOn ℝ ∞ τ N) (hmaps : ∀ z ∈ N, τ z ∈ Ω) (hz : z ∈ N) (a b : Fin n) (k : ι) :
    BH d (X ∘ τ) z a b k = ∑ c, ∑ e, jacW τ z c a * jacW τ z e b * BH d X (τ z) c e k +
      ∑ c, d2W τ z a b c * dXi X (τ z) c k := by
  unfold BH
  simp only [Function.comp_apply, dXi_comp hΩ hX hN hτ hmaps hz]
  rw [ddXi_comp hΩ hX hN hτ hmaps hz,
    iv_bilin (fun i j => chr d (X (τ z)) i j k) (fun c i => dXi X (τ z) c i)
    (fun c i => dXi X (τ z) c i) (fun c => jacW τ z c a) (fun c => jacW τ z c b)]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

theorem iv_rot5 {α : Type*} [Fintype α] (f : α → α → α → α → α → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ e, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d e := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ a, ∑ b, ∑ c, ∑ e, ∑ d, f a b c d e :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ e, ∑ c, ∑ d, f a b c d e :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ e, ∑ b, ∑ c, ∑ d, f a b c d e := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ e, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d e := Finset.sum_comm

/-- `C` of `X ∘ τ` is the pullback by `τ` of `C` of `X` (the term of `B` tangent to `X` drops out because
`X` is Lagrangian). -/
theorem CH_comp (d : AKData ι) (hX : IsLagH d X Ω) (hN : IsOpen N)
    (hτ : ContDiffOn ℝ ∞ τ N) (hmaps : ∀ z ∈ N, τ z ∈ Ω) (hz : z ∈ N) (a b c : Fin n) :
    CH d (X ∘ τ) z a b c =
      ∑ a', ∑ b', ∑ c', jacW τ z a' a * jacW τ z b' b * jacW τ z c' c * CH d X (τ z) a' b' c' := by
  have hΩ := hX.isOpen
  have hXs := hX.smooth
  have e1 : CH d (X ∘ τ) z a b c = iv_Om (d.om (X (τ z))) (fun k => dXi (X ∘ τ) z c k)
      (fun l => BH d (X ∘ τ) z a b l) := rfl
  have e2 : (fun k => dXi (X ∘ τ) z c k) =
      fun k => ∑ c', jacW τ z c' c * dXi X (τ z) c' k :=
    funext fun k => dXi_comp hΩ hXs hN hτ hmaps hz c k
  have e3 : (fun l => BH d (X ∘ τ) z a b l) = fun l =>
      (∑ a', ∑ b', jacW τ z a' a * jacW τ z b' b * BH d X (τ z) a' b' l) +
        ∑ c', d2W τ z a b c' * dXi X (τ z) c' l :=
    funext fun l => BH_comp d hΩ hXs hN hτ hmaps hz a b l
  have hlag : ∀ c' c'', iv_Om (d.om (X (τ z))) (dXi X (τ z) c') (dXi X (τ z) c'') = 0 :=
    fun c' c'' => hX.lag (τ z) (hmaps z hz) c' c''
  have e4 : ∀ a' b' c', CH d X (τ z) a' b' c' =
      iv_Om (d.om (X (τ z))) (dXi X (τ z) c') (BH d X (τ z) a' b') := fun _ _ _ => rfl
  rw [e1, e2, e3]
  simp only [iv_Om_add_r, iv_Om_sum_l, iv_Om_sum_r, iv_Om_smul_l, iv_Om_smul_r, hlag, mul_zero,
    Finset.sum_const_zero, add_zero, e4]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
    Finset.sum_congr rfl fun c' _ => ?_
  ring

/-- `μ` of `X ∘ τ` is the pullback by `τ` of `μ` of `X`. -/
theorem muH_comp (d : AKData ι) (hX : IsLagH d X Ω) (hN : IsOpen N)
    (hτ : ContDiffOn ℝ ∞ τ N) (hmaps : ∀ z ∈ N, τ z ∈ Ω)
    (hdet : ∀ z ∈ N, (fderiv ℝ τ z).det ≠ 0) (hz : z ∈ N) (c : Fin n) :
    muH d (X ∘ τ) z c = ∑ c', jacW τ z c' c * muH d X (τ z) c' := by
  have hA : IsUnit (jacW τ z).det := by
    rw [iv_det_jac]; exact isUnit_iff_ne_zero.2 (hdet z hz)
  have hk := iv_key hA (gH_comp d hX.isOpen hX.smooth hN hτ hmaps hz)
  unfold muH
  simp only [CH_comp d hX hN hτ hmaps hz, ← hk, Finset.mul_sum, Finset.sum_mul, mul_neg,
    Finset.sum_neg_distrib, neg_inj]
  rw [iv_rot5]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [iv_swap22]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ring

/-- info: 'CWFlow.AK.gH_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gH_comp

/-- info: 'CWFlow.AK.BH_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BH_comp

/-- info: 'CWFlow.AK.CH_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CH_comp

/-- info: 'CWFlow.AK.muH_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms muH_comp

end domain

end CWFlow.AK
