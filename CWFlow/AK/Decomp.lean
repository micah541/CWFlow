import CWFlow.AK.Graph
import CWFlow.AK.GraphOp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Tangent/normal decomposition along a Lagrangian immersion (blueprint Prop. `prop:scalar`(d), Claim `claim33`)

For a Lagrangian immersion `X : ℝⁿ → W` into almost Kähler data with `dim W = 2n`, every `u ∈ W` splits as
`u = DX(a) + J DX(b)` with

* `a = tanCoef d X x u = g⁻¹ DXᵀ h u` (the tangential coefficient, `a_c = g^{cb} h(∂_b X, u)`),
* `b = normCoef d X x u = g⁻¹ ω(DX ·, u)` (the normal coefficient, `b_c = g^{cb} ω(∂_b X, u)`).

Sign check (conventions of `CWFlow/AK/Defs.lean`: `ω(u, w) = uᵀ om w`, `om = Jᵀ h`, `Jᵀ h J = h`):
`h(DX c, J DX b) = ω(DX b, DX c) = 0` (as `omᵀ = h J`) and `ω(DX c, DX a) = 0` by the Lagrangian condition, and
`ω(DX c, J DX b) = h(J DX c, J DX b) = g(c, b)`; so both coefficients come with a `+` sign.

* `decomp`: the decomposition (needs `Fintype.card ι = 2 * n`).
* `normCoef_velH`, `tanCoef_velH`: the coefficients of the velocity `velH = J DX(g⁻¹ d pot)`.
* `decomp_of_normCoef_eq`: `u` with the normal coefficient of `velH` is `velH` plus a tangent vector.
* `normCoef_graphH_vertL`: for a graph in Darboux data, `normCoef (vertL η) = g⁻¹ η`.
* `vertL_eq_velH_add`: for a graph, `(0, d pot) = velH + DX(tanCoef (0, d pot))`.
* `hasDerivAt_graphH_time`: `∂ₜ X_{φ(t)}(x) = (0, D(∂ₜφ)(x))` for jointly `C²` `φ`.
* `graph_velocity`: if `∂ₜφ = pot[X_{φ(t)}]` near `x`, then `∂ₜ X_{φ(t)}(x) = velH + DX(tanCoef …)`.

Helpers are prefixed `dc_`.
-/

open scoped ContDiff Matrix Topology
open Filter

set_option linter.unusedSectionVars false

namespace CWFlow.AK

section general

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- The tangential coefficient `g⁻¹ DXᵀ h u`: `(tanCoef u)_a = g^{ab} h(∂_b X, u)`. -/
noncomputable def tanCoef (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ (Fin n) :=
  ∑ a, ∑ b, ((gH d X x)⁻¹ a b * ∑ i, ∑ j, d.h (X x) i j * dXi X x b i * u j) • ebn a

/-- The normal coefficient `g⁻¹ ω(DX ·, u)`: `(normCoef u)_a = g^{ab} ω(∂_b X, u)`. -/
noncomputable def normCoef (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ (Fin n) :=
  ∑ a, ∑ b, ((gH d X x)⁻¹ a b * ∑ k, ∑ l, d.om (X x) k l * dXi X x b k * u l) • ebn a

/-- `DX(v) = Σ_a v_a ∂_a X` (equal to `fderiv ℝ X x v`, see `DXv_eq`). -/
noncomputable def DXv (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ ι :=
  ∑ a, v a • fderiv ℝ X x (ebn a)

/-- The matrix `J y` acting on `w`. -/
noncomputable def Jv (d : AKData ι) (y w : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (d.J y *ᵥ WithLp.ofLp w)

/-- The Jacobian matrix `(∂_a X^i)`. -/
noncomputable def dMat (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix ι (Fin n) ℝ :=
  Matrix.of fun i a => dXi X x a i

theorem dc_sum_ebn (f : Fin n → ℝ) : (∑ a, f a • ebn a : EuclideanSpace ℝ (Fin n)) = WithLp.toLp 2 f := by
  ext c
  simp [Pi.single_apply]

theorem dc_sum_ebn2 (f : Fin n → Fin n → ℝ) :
    (∑ a, ∑ b, f a b • ebn a : EuclideanSpace ℝ (Fin n)) = WithLp.toLp 2 fun a => ∑ b, f a b := by
  simp_rw [← Finset.sum_smul]
  exact dc_sum_ebn _

theorem dc_fderiv_eq (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι) (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ X x v = WithLp.toLp 2 (dMat X x *ᵥ WithLp.ofLp v) := by
  have hv : v = ∑ a, v a • ebn a := by rw [dc_sum_ebn]
  conv_lhs => rw [hv]
  ext i
  simp [map_sum, Matrix.mulVec, dotProduct, dMat, dXi, mul_comm]

theorem DXv_eq (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι) (x v : EuclideanSpace ℝ (Fin n)) :
    DXv X x v = fderiv ℝ X x v := by
  have hv : v = ∑ a, v a • ebn a := by rw [dc_sum_ebn]
  conv_rhs => rw [hv]
  simp [DXv, map_sum]

theorem dc_inj {d : AKData ι} {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hX : IsLagH d X U) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    Function.Injective (dMat X x).mulVec := by
  intro p q hpq
  have := hX.inj x hx (a₁ := WithLp.toLp 2 p) (a₂ := WithLp.toLp 2 q)
    (by rw [dc_fderiv_eq, dc_fderiv_eq, hpq])
  simpa using congrArg WithLp.ofLp this

theorem dc_lag {d : AKData ι} {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hX : IsLagH d X U) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    (dMat X x)ᵀ * d.om (X x) * dMat X x = 0 := by
  ext a b
  have := hX.lag x hx a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dMat, Matrix.of_apply, Finset.sum_mul,
    Matrix.zero_apply]
  rw [Finset.sum_comm, ← this]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem dc_gH (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ (Fin n)) :
    gH d X x = (dMat X x)ᵀ * d.h (X x) * dMat X x := by
  ext a b
  simp only [gH, Matrix.mul_apply, Matrix.transpose_apply, dMat, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem tanCoef_eq (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ ι) :
    tanCoef d X x u =
      WithLp.toLp 2 ((gH d X x)⁻¹ *ᵥ (((dMat X x)ᵀ * d.h (X x)) *ᵥ WithLp.ofLp u)) := by
  rw [tanCoef, dc_sum_ebn2]
  congr 1
  funext c
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, dMat, Matrix.of_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem normCoef_eq (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ ι) :
    normCoef d X x u =
      WithLp.toLp 2 ((gH d X x)⁻¹ *ᵥ (((dMat X x)ᵀ * d.om (X x)) *ᵥ WithLp.ofLp u)) := by
  rw [normCoef, dc_sum_ebn2]
  congr 1
  funext c
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, dMat, Matrix.of_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem velH_eq (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin n)) :
    velH d X x = WithLp.toLp 2 (d.J (X x) *ᵥ (dMat X x *ᵥ
      ((gH d X x)⁻¹ *ᵥ fun b => fderiv ℝ (potH d X) x (ebn b)))) := by
  unfold velH
  congr 1
  funext i
  simp only [Matrix.mulVec, dotProduct, dMat, Matrix.of_apply, Finset.mul_sum, mul_assoc]

/-! ### Linear algebra -/

/-- The four identities behind the decomposition: with `G = Eᵀ H E`,
`Eᵀ H J E = 0`, `Eᵀ Ω E = 0`, `Eᵀ Ω J E = G`, `G⁻¹ G = 1`. -/
theorem dc_vec (E : Matrix ι (Fin n) ℝ) (H J Om : Matrix ι ι ℝ)
    (hinj : Function.Injective E.mulVec) (hlag : Eᵀ * Om * E = 0)
    (hHJ : Jᵀ * H * J = H) (hOm : Om = Jᵀ * H) (hH : Hᵀ = H) (hpos : H.PosDef) :
    (∀ c, (Eᵀ * H) *ᵥ (J *ᵥ (E *ᵥ c)) = 0) ∧ (∀ c, (Eᵀ * Om) *ᵥ (E *ᵥ c) = 0) ∧
    (∀ c, (Eᵀ * Om) *ᵥ (J *ᵥ (E *ᵥ c)) = (Eᵀ * H * E) *ᵥ c) ∧
    (∀ c, (Eᵀ * H * E)⁻¹ *ᵥ ((Eᵀ * H * E) *ᵥ c) = c) := by
  have hGpos : (Eᵀ * H * E).PosDef := by
    have := hpos.conjTranspose_mul_mul_same hinj
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hGinv : (Eᵀ * H * E)⁻¹ * (Eᵀ * H * E) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hGpos.isUnit)
  have h1 : Eᵀ * H * J * E = 0 := by
    calc Eᵀ * H * J * E = (Eᵀ * Om * E)ᵀ := by
          rw [hOm]; simp [Matrix.transpose_mul, hH, Matrix.mul_assoc]
      _ = 0 := by rw [hlag, Matrix.transpose_zero]
  have h2 : Eᵀ * Om * J * E = Eᵀ * H * E := by
    rw [hOm]
    calc Eᵀ * (Jᵀ * H) * J * E = Eᵀ * (Jᵀ * H * J) * E := by simp only [Matrix.mul_assoc]
      _ = Eᵀ * H * E := by rw [hHJ]
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_⟩
  · rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h1, Matrix.zero_mulVec]
  · rw [Matrix.mulVec_mulVec, hlag, Matrix.zero_mulVec]
  · rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h2]
  · rw [Matrix.mulVec_mulVec, hGinv, Matrix.one_mulVec]

/-- Linear algebra: `u = E(G⁻¹ Eᵀ H u) + J E(G⁻¹ Eᵀ Ω u)` when `dim = 2n`. -/
theorem dc_matrix_decomp (E : Matrix ι (Fin n) ℝ) (H J Om : Matrix ι ι ℝ)
    (hinj : Function.Injective E.mulVec) (hlag : Eᵀ * Om * E = 0)
    (hHJ : Jᵀ * H * J = H) (hOm : Om = Jᵀ * H) (hH : Hᵀ = H) (hpos : H.PosDef)
    (hcard : Fintype.card ι = 2 * n) (u : ι → ℝ) :
    u = E *ᵥ ((Eᵀ * H * E)⁻¹ *ᵥ ((Eᵀ * H) *ᵥ u)) +
      J *ᵥ (E *ᵥ ((Eᵀ * H * E)⁻¹ *ᵥ ((Eᵀ * Om) *ᵥ u))) := by
  obtain ⟨v1, v2, v3, v4⟩ := dc_vec E H J Om hinj hlag hHJ hOm hH hpos
  let Ψ : ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] (ι → ℝ) :=
    (Matrix.mulVecLin E).coprod ((Matrix.mulVecLin J).comp (Matrix.mulVecLin E))
  have hΨ : ∀ p, Ψ p = E *ᵥ p.1 + J *ᵥ (E *ᵥ p.2) := fun p => rfl
  have hA : ∀ p, (Eᵀ * H) *ᵥ Ψ p = (Eᵀ * H * E) *ᵥ p.1 := by
    intro p
    rw [hΨ, Matrix.mulVec_add, v1, add_zero, Matrix.mulVec_mulVec]
  have hB : ∀ p, (Eᵀ * Om) *ᵥ Ψ p = (Eᵀ * H * E) *ᵥ p.2 := by
    intro p
    rw [hΨ, Matrix.mulVec_add, v2, v3, zero_add]
  have hinjΨ : Function.Injective Ψ := by
    refine (injective_iff_map_eq_zero Ψ).2 fun p hp => ?_
    have h1 := hA p
    have h2 := hB p
    rw [hp, Matrix.mulVec_zero] at h1 h2
    have e1 := v4 p.1
    have e2 := v4 p.2
    rw [← h1, Matrix.mulVec_zero] at e1
    rw [← h2, Matrix.mulVec_zero] at e2
    exact Prod.ext e1.symm e2.symm
  have hdim : Module.finrank ℝ ((Fin n → ℝ) × (Fin n → ℝ)) = Module.finrank ℝ (ι → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, hcard]
    ring
  obtain ⟨p, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinjΨ u
  rw [hA, hB, v4, v4]
  exact hΨ p

/-! ### The decomposition -/

section decomp

variable {d : AKData ι} {O : Set (EuclideanSpace ℝ ι)} {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι}
  {U : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}

theorem dc_vec_at (hd : IsAK d O) (hX : IsLagH d X U) (hXO : ∀ x ∈ U, X x ∈ O) (hx : x ∈ U) :
    (∀ c, ((dMat X x)ᵀ * d.h (X x)) *ᵥ (d.J (X x) *ᵥ (dMat X x *ᵥ c)) = 0) ∧
    (∀ c, ((dMat X x)ᵀ * d.om (X x)) *ᵥ (dMat X x *ᵥ c) = 0) ∧
    (∀ c, ((dMat X x)ᵀ * d.om (X x)) *ᵥ (d.J (X x) *ᵥ (dMat X x *ᵥ c)) =
      ((dMat X x)ᵀ * d.h (X x) * dMat X x) *ᵥ c) ∧
    (∀ c, ((dMat X x)ᵀ * d.h (X x) * dMat X x)⁻¹ *ᵥ (((dMat X x)ᵀ * d.h (X x) * dMat X x) *ᵥ c) = c) :=
  have hyO := hXO x hx
  dc_vec _ _ _ _ (dc_inj hX hx) (dc_lag hX hx) (hd.h_J _ hyO) (hd.om_eq _ hyO) (hd.h_symm _ hyO)
    (hd.h_pos _ hyO)

/-- **Decomposition** (blueprint Claim `claim33`): `u = DX(g⁻¹ DXᵀ h u) + J DX(g⁻¹ ω(DX ·, u))`. -/
theorem decomp (hd : IsAK d O) (hX : IsLagH d X U) (hXO : ∀ x ∈ U, X x ∈ O) (hx : x ∈ U)
    (hcard : Fintype.card ι = 2 * n) (u : EuclideanSpace ℝ ι) :
    u = fderiv ℝ X x (tanCoef d X x u) + Jv d (X x) (fderiv ℝ X x (normCoef d X x u)) := by
  have hyO := hXO x hx
  have key := dc_matrix_decomp (dMat X x) (d.h (X x)) (d.J (X x)) (d.om (X x)) (dc_inj hX hx)
    (dc_lag hX hx) (hd.h_J _ hyO) (hd.om_eq _ hyO) (hd.h_symm _ hyO) (hd.h_pos _ hyO) hcard
    (WithLp.ofLp u)
  rw [dc_fderiv_eq, dc_fderiv_eq, tanCoef_eq, normCoef_eq, dc_gH]
  simp only [Jv]
  rw [← WithLp.toLp_add, ← key, WithLp.toLp_ofLp]

/-- The velocity is normal: `tanCoef (velH) = 0`. -/
theorem tanCoef_velH (hd : IsAK d O) (hX : IsLagH d X U) (hXO : ∀ x ∈ U, X x ∈ O) (hx : x ∈ U) :
    tanCoef d X x (velH d X x) = 0 := by
  obtain ⟨v1, -, -, -⟩ := dc_vec_at hd hX hXO hx
  rw [tanCoef_eq, velH_eq, dc_gH, WithLp.ofLp_toLp, v1, Matrix.mulVec_zero, WithLp.toLp_zero]

/-- The normal coefficient of the velocity is `g⁻¹ d pot`. -/
theorem normCoef_velH (hd : IsAK d O) (hX : IsLagH d X U) (hXO : ∀ x ∈ U, X x ∈ O) (hx : x ∈ U) :
    normCoef d X x (velH d X x) =
      ∑ a, ∑ b, ((gH d X x)⁻¹ a b * fderiv ℝ (potH d X) x (ebn b)) • ebn a := by
  obtain ⟨-, -, v3, v4⟩ := dc_vec_at hd hX hXO hx
  rw [normCoef_eq, velH_eq, dc_sum_ebn2, dc_gH, WithLp.ofLp_toLp, v3, v4]
  rfl

/-- A vector with the normal coefficient of `velH` is `velH` plus a tangent vector. -/
theorem decomp_of_normCoef_eq (hd : IsAK d O) (hX : IsLagH d X U) (hXO : ∀ x ∈ U, X x ∈ O) (hx : x ∈ U)
    (hcard : Fintype.card ι = 2 * n) {u : EuclideanSpace ℝ ι}
    (hu : normCoef d X x u = normCoef d X x (velH d X x)) :
    u = velH d X x + fderiv ℝ X x (tanCoef d X x u) := by
  have h1 := decomp hd hX hXO hx hcard u
  have h2 := decomp hd hX hXO hx hcard (velH d X x)
  rw [tanCoef_velH hd hX hXO hx, map_zero, zero_add] at h2
  rw [hu, ← h2] at h1
  exact h1.trans (add_comm _ _)

end decomp

end general

/-! ### Graphs in Darboux data -/

section graph

variable {n : ℕ} {d : AKData (Fin n ⊕ Fin n)} {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}

/-- For a graph, `normCoef (0, η) = g⁻¹ η`: `ω_can(∂_c X_φ, (0, η)) = η(e_c)`. -/
theorem normCoef_graphH_vertL (hd : IsDarboux d O) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ x) (hxO : graphH φ x ∈ O)
    (η : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    normCoef d (graphH φ) x (vertL η) =
      ∑ a, ∑ b, ((gH d (graphH φ) x)⁻¹ a b * η (ebn b)) • ebn a := by
  unfold normCoef
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 2
  rw [hd.om_can _ hxO]
  simp only [omegaCan, Fintype.sum_sum_type]
  simp [Matrix.fromBlocks, dXi_graphH_inl hφ, vertL_apply, Matrix.one_apply]

/-- For a graph in Darboux data, the vertical vector `(0, d pot)` is `velH` plus a tangent vector. -/
theorem vertL_eq_velH_add (hd : IsDarboux d O) {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiffOn ℝ ∞ ψ U) (hO : ∀ y ∈ U, graphH ψ y ∈ O)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) {η : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hη : η = fderiv ℝ (potH d (graphH ψ)) x) :
    vertL η = velH d (graphH ψ) x + fderiv ℝ (graphH ψ) x (tanCoef d (graphH ψ) x (vertL η)) := by
  have hX := isLagH_graphH hd hU hψ hO
  have h2 : ContDiffAt ℝ 2 ψ x :=
    (hψ.contDiffAt (hU.mem_nhds hx)).of_le (WithTop.coe_le_coe.2 le_top)
  refine decomp_of_normCoef_eq hd.toIsAK hX hO hx (by simp [two_mul]) ?_
  rw [normCoef_graphH_vertL hd h2 (hO x hx), normCoef_velH hd.toIsAK hX hO hx, hη]

/-- The time derivative of the graph: `∂ₜ ∂_v φ(t, x) = ∂_v ∂ₜ φ(t, x)` for jointly `C²` `φ`. -/
theorem dc_time_deriv {φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (t, x)) (v : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s => fderiv ℝ (φ s) x v) (fderiv ℝ (fun y => deriv (fun s => φ s y) t) x v) t := by
  set Φ := Function.uncurry φ with hΦdef
  have hev : ∀ᶠ p in 𝓝 (t, x), DifferentiableAt ℝ Φ p :=
    (hφ.eventually (by simp)).mono fun p hp => hp.differentiableAt (by norm_num)
  have hfd : DifferentiableAt ℝ (fderiv ℝ Φ) (t, x) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsym := hφ.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hsp : ∀ s y, DifferentiableAt ℝ Φ (s, y) → fderiv ℝ (φ s) y v = fderiv ℝ Φ (s, y) (0, v) := by
    intro s y h
    have : HasFDerivAt (φ s) ((fderiv ℝ Φ (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ _)) y :=
      h.hasFDerivAt.comp y (hasFDerivAt_prodMk_right s y)
    rw [this.fderiv]
    rfl
  have htm : ∀ s y, DifferentiableAt ℝ Φ (s, y) →
      deriv (fun s' => φ s' y) s = fderiv ℝ Φ (s, y) (1, 0) := by
    intro s y h
    have h' : HasDerivAt (Φ ∘ fun s' => (id s', y)) (fderiv ℝ Φ (s, y) (1, 0)) s :=
      h.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))
    have : HasDerivAt (fun s' => φ s' y) (fderiv ℝ Φ (s, y) (1, 0)) s := h'
    exact this.deriv
  have hL : (fun s => fderiv ℝ (φ s) x v) =ᶠ[𝓝 t] fun s => fderiv ℝ Φ (s, x) (0, v) := by
    have ht : Tendsto (fun s : ℝ => (s, x)) (𝓝 t) (𝓝 (t, x)) :=
      (continuous_id.prodMk continuous_const).tendsto t
    filter_upwards [ht.eventually hev] with s hs using hsp s x hs
  have hR : (fun y => deriv (fun s => φ s y) t) =ᶠ[𝓝 x] fun y => fderiv ℝ Φ (t, y) (1, 0) := by
    have hx : Tendsto (fun y : EuclideanSpace ℝ (Fin n) => (t, y)) (𝓝 x) (𝓝 (t, x)) :=
      (continuous_const.prodMk continuous_id).tendsto x
    filter_upwards [hx.eventually hev] with y hy using htm t y hy
  rw [hR.fderiv_eq]
  have hD0 : HasFDerivAt
      (⇑(ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))) ∘ fderiv ℝ Φ ∘ Prod.mk t)
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))).comp
        ((fderiv ℝ (fderiv ℝ Φ) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ _))) x :=
    (ContinuousLinearMap.apply ℝ ℝ _).hasFDerivAt.comp x
      (hfd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x))
  have hD : HasFDerivAt (fun y => fderiv ℝ Φ (t, y) (1, 0))
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))).comp
        ((fderiv ℝ (fderiv ℝ Φ) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ _))) x := hD0
  rw [hD.fderiv]
  have hT : HasDerivAt (fun s => fderiv ℝ Φ (s, x) (0, v))
      (fderiv ℝ (fderiv ℝ Φ) (t, x) (1, 0) (0, v)) t :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), v)).hasFDerivAt.comp_hasDerivAt t
      (hfd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)))
  refine (hT.congr_of_eventuallyEq hL).congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.inr_apply]
  exact hsym _ _

/-- `∂ₜ X_{φ(t)}(x) = (0, D(∂ₜφ)(x))` for jointly `C²` `φ`. -/
theorem hasDerivAt_graphH_time {φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (t, x)) :
    HasDerivAt (fun s => graphH (φ s) x) (vertL (fderiv ℝ (fun y => deriv (fun s => φ s y) t) x)) t := by
  have hF : HasDerivAt
      (fun s => (Sum.elim (fun a => x a) (fun a => fderiv ℝ (φ s) x (ebn a)) : Fin n ⊕ Fin n → ℝ))
      (Sum.elim (fun _ => (0 : ℝ)) (fun a => fderiv ℝ (fun y => deriv (fun s => φ s y) t) x (ebn a))) t := by
    rw [hasDerivAt_pi]
    rintro (i | i)
    · simpa using hasDerivAt_const t (x i)
    · simpa using dc_time_deriv hφ (ebn i)
  have h1 := (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt t hF
  have h2 : HasDerivAt (fun s => graphH (φ s) x) _ t := h1
  refine h2.congr_deriv ?_
  ext (i | i) <;> simp [vertL_apply]

/-- **Graph velocity** (blueprint Prop. `prop:scalar`(d)): if `φ` is jointly `C²` near `(t, x)`, `φ t` is smooth on
an open `U ∋ x` with graph in `O`, and `∂ₜφ = pot[X_{φ(t)}]` near `x`, then
`∂ₜ X_{φ(t)}(x) = velH + DX(tanCoef (0, D(∂ₜφ)(x)))`. -/
theorem graph_velocity (hd : IsDarboux d O) {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} (hφt : ContDiffOn ℝ ∞ (φ t) U)
    (hO : ∀ y ∈ U, graphH (φ t) y ∈ O) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (t, x))
    (hpot : (fun y => deriv (fun s => φ s y) t) =ᶠ[𝓝 x] potH d (graphH (φ t))) :
    HasDerivAt (fun s => graphH (φ s) x)
      (velH d (graphH (φ t)) x + fderiv ℝ (graphH (φ t)) x
        (tanCoef d (graphH (φ t)) x (vertL (fderiv ℝ (fun y => deriv (fun s => φ s y) t) x)))) t := by
  rw [← vertL_eq_velH_add hd hU hφt hO hx hpot.fderiv_eq]
  exact hasDerivAt_graphH_time hφ

end graph

/-- info: 'CWFlow.AK.decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms decomp

/-- info: 'CWFlow.AK.decomp_of_normCoef_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms decomp_of_normCoef_eq

/-- info: 'CWFlow.AK.normCoef_graphH_vertL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms normCoef_graphH_vertL

/-- info: 'CWFlow.AK.graph_velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms graph_velocity

end CWFlow.AK
