import CWFlow.AK.Manifold
import CWFlow.AK.InvarianceMatrix

/-!
# The fibre vector `J DX(g⁻¹ ξ)` of an immersion (tier 2, blueprint Prop. `prop:weinstein` (i))

`fibW d X y ξ = J(X y) · DX(y)(g⁻¹ ξ)` for an immersion `X : 𝔼 → 𝕍` and data `d` (`g = gH d X y`): linear in `ξ`,
smooth (`contDiffOn_fibW`), natural under changes of chart of the target (`fibW_target`) and of the source
(`fibW_comp`), and `ω` evaluated on `DX`, `fibW` (`om_dX_fibW`, `om_fibW_fibW`). Split from `AK/FirstGuess.lean`.
-/

open Set Filter Function
open scoped ContDiff Matrix Topology Manifold

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι

/-! ### A derivative from its partial derivatives -/

/-- If `f` is differentiable at `(u, v)`, its derivative there is the sum of its partial derivatives. -/
theorem hasFDerivAt_of_partials {E₁ E₂ G : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E₁ × E₂ → G} {u : E₁} {v : E₂} (hf : DifferentiableAt ℝ f (u, v))
    {L₁ : E₁ →L[ℝ] G} {L₂ : E₂ →L[ℝ] G}
    (h₁ : HasFDerivAt (fun u' => f (u', v)) L₁ u) (h₂ : HasFDerivAt (fun v' => f (u, v')) L₂ v) :
    HasFDerivAt f (L₁.comp (ContinuousLinearMap.fst ℝ E₁ E₂) +
      L₂.comp (ContinuousLinearMap.snd ℝ E₁ E₂)) (u, v) := by
  have e₁ : HasFDerivAt (fun u' => f (u', v))
      ((fderiv ℝ f (u, v)).comp ((ContinuousLinearMap.id ℝ E₁).prod 0)) u :=
    hf.hasFDerivAt.comp u ((hasFDerivAt_id u).prodMk (hasFDerivAt_const v u))
  have e₂ : HasFDerivAt (fun v' => f (u, v'))
      ((fderiv ℝ f (u, v)).comp ((0 : E₂ →L[ℝ] E₁).prod (ContinuousLinearMap.id ℝ E₂))) v :=
    hf.hasFDerivAt.comp v ((hasFDerivAt_const u v).prodMk (hasFDerivAt_id v))
  rw [h₁.unique e₁, h₂.unique e₂]
  refine hf.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_apply]
  rw [← map_add]
  congr 1
  ext <;> simp

/-! ### Matrix helpers -/

theorem dot_mulVec_left {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] (P : Matrix κ₁ κ₂ ℝ) (s : κ₂ → ℝ)
    (t : κ₁ → ℝ) : (P *ᵥ s) ⬝ᵥ t = s ⬝ᵥ (Pᵀ *ᵥ t) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  exact dotProduct_comm _ _

/-- `∑ₖ ∑ₗ Q k l uₖ wₗ = u · Q w`. -/
theorem bil_eq_dot (Q : Matrix ι ι ℝ) (u w : ι → ℝ) : ∑ k, ∑ l, Q k l * u k * w l = u ⬝ᵥ (Q *ᵥ w) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-! ### The fibre vector `J DX(g⁻¹ ξ)` of an immersion -/

/-- The matrix of `DX(y)`: entry `(k, a)` is `∂ₐX^k`. -/
def dxM (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ (Fin n)) :
    Matrix ι (Fin n) ℝ :=
  Matrix.of fun k a => dXi X y a k

/-- The components `ξ(e_b)` of a covector. -/
def xiV (ξ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) : Fin n → ℝ := fun b => ξ (ebn b)

theorem xiV_add (ξ ξ' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) : xiV (ξ + ξ') = xiV ξ + xiV ξ' := by
  funext b; simp [xiV]

theorem xiV_smul (c : ℝ) (ξ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) : xiV (c • ξ) = c • xiV ξ := by
  funext b; simp [xiV]

/-- The fibre vector `ξ ↦ J(X y) · DX(y)(g⁻¹ ξ)`, `g = gH d X y`, with `g⁻¹ξ = ∑ₐ ∑_b g^{ab} ξ(e_b) eₐ`. -/
def fibW (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ (Fin n)) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ => WithLp.toLp 2 (d.J (X y) *ᵥ (dxM X y *ᵥ ((gH d X y)⁻¹ *ᵥ xiV ξ)))
      map_add' := fun ξ ξ' => by
        simp only [xiV_add, Matrix.mulVec_add, WithLp.toLp_add]
      map_smul' := fun c ξ => by
        simp only [xiV_smul, Matrix.mulVec_smul, WithLp.toLp_smul, RingHom.id_apply] }

section fib

variable {d : AKData ι} {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι}
  {Ω : Set (EuclideanSpace ℝ (Fin n))} {O : Set (EuclideanSpace ℝ ι)}

theorem fibW_ofLp (d : AKData ι) (X : 𝔼 → 𝕍) (y : 𝔼) (ξ : 𝔼 →L[ℝ] ℝ) :
    WithLp.ofLp (fibW d X y ξ) = d.J (X y) *ᵥ (dxM X y *ᵥ ((gH d X y)⁻¹ *ᵥ xiV ξ)) := rfl

theorem fibW_apply (d : AKData ι) (X : 𝔼 → 𝕍) (y : 𝔼) (ξ : 𝔼 →L[ℝ] ℝ) (i : ι) :
    fibW d X y ξ i = (d.J (X y) *ᵥ (dxM X y *ᵥ ((gH d X y)⁻¹ *ᵥ xiV ξ))) i := rfl

/-- The fibre vector depends only on the germ of `X`. -/
theorem fibW_congr {X X' : 𝔼 → 𝕍} {y : 𝔼} (h : X =ᶠ[𝓝 y] X') : fibW d X y = fibW d X' y := by
  have h1 : dxM X y = dxM X' y := by unfold dxM; rw [dXi_congr h]
  refine ContinuousLinearMap.ext fun ξ => ?_
  ext i
  rw [fibW_apply, fibW_apply, h1, gH_congr h, h.eq_of_nhds]

theorem contDiffOn_dXi (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ ∞ X Ω) (a : Fin n) (k : ι) :
    ContDiffOn ℝ ∞ (fun y => dXi X y a k) Ω := by
  have h1 := (hX.fderiv_of_isOpen hΩ (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := (ebn a : EuclideanSpace ℝ (Fin n))))
  exact (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn h1

theorem contDiffOn_gH_entry (hd : IsAK d O) (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ ∞ X Ω)
    (hXO : ∀ x ∈ Ω, X x ∈ O) (a b : Fin n) : ContDiffOn ℝ ∞ (fun y => gH d X y a b) Ω := by
  simp only [gH]
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    (((hd.smooth_h i j).comp hX (fun x hx => hXO x hx)).mul (contDiffOn_dXi hΩ hX a i)).mul
      (contDiffOn_dXi hΩ hX b j)

theorem isUnit_det_gH (hd : IsAK d O) (hL : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) {y : 𝔼}
    (hy : y ∈ Ω) : IsUnit (gH d X y).det :=
  (Matrix.isUnit_iff_isUnit_det _).1 (iv_gH_posdef hd hL hXO hy).isUnit

theorem contDiffOn_gH_inv (hd : IsAK d O) (hL : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O)
    (a b : Fin n) : ContDiffOn ℝ ∞ (fun y => (gH d X y)⁻¹ a b) Ω := fun y hy =>
  (iv_cd_inv (f := fun y => gH d X y)
    (fun k l => (contDiffOn_gH_entry hd hL.isOpen hL.smooth hXO k l).contDiffAt (hL.isOpen.mem_nhds hy))
    (isUnit_det_gH hd hL hXO hy) a b).contDiffWithinAt

/-- The fibre vector is smooth in `(y, ξ)`. -/
theorem contDiffOn_fibW (hd : IsAK d O) (hL : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) :
    ContDiffOn ℝ ∞ (fun z : 𝔼 × (𝔼 →L[ℝ] ℝ) => fibW d X z.1 z.2) (Ω ×ˢ univ) := by
  have hfst : ∀ {g : 𝔼 → ℝ}, ContDiffOn ℝ ∞ g Ω →
      ContDiffOn ℝ ∞ (fun z : 𝔼 × (𝔼 →L[ℝ] ℝ) => g z.1) (Ω ×ˢ univ) :=
    fun hg => hg.comp contDiff_fst.contDiffOn (fun z hz => hz.1)
  have hJ : ∀ k l, ContDiffOn ℝ ∞ (fun y => d.J (X y) k l) Ω := fun k l =>
    (hd.smooth_J k l).comp hL.smooth (fun x hx => hXO x hx)
  have hxi : ∀ b, ContDiffOn ℝ ∞ (fun z : 𝔼 × (𝔼 →L[ℝ] ℝ) => xiV z.2 b) (Ω ×ˢ univ) := fun b =>
    (contDiff_snd.clm_apply contDiff_const).contDiffOn
  refine (contDiffOn_piLp 2).2 fun i => ?_
  simp only [fibW_apply, Matrix.mulVec, dotProduct, dxM, Matrix.of_apply]
  exact ContDiffOn.sum fun k _ => (hfst (hJ i k)).mul (ContDiffOn.sum fun a _ =>
    (hfst (contDiffOn_dXi hL.isOpen hL.smooth a k)).mul (ContDiffOn.sum fun b _ =>
      (hfst (contDiffOn_gH_inv hd hL hXO a b)).mul (hxi b)))

/-- Change of target: if `d` is the pullback of `d'` by `T`, the fibre vector of `T ∘ X` is `DT` of that of `X`. -/
theorem fibW_target {ι' : Type*} [Fintype ι'] [DecidableEq ι'] {d' : AKData ι'}
    {T : 𝕍 → EuclideanSpace ℝ ι'} (hO : IsOpen O) (hT : ContDiffOn ℝ ∞ T O)
    (hpb : IsPullback d d' T O) (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ ∞ X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O)
    {x : 𝔼} (hx : x ∈ Ω) (ξ : 𝔼 →L[ℝ] ℝ) :
    fibW d' (T ∘ X) x ξ = fderiv ℝ T (X x) (fibW d X x ξ) := by
  have hdx : dxM (T ∘ X) x = jacW T (X x) * dxM X x := by
    ext j a
    simp only [dxM, Matrix.of_apply, Matrix.mul_apply, dXi_target hO hT hΩ hX hXO hx]
  have hg := gH_target hO hT hpb hΩ hX hXO hx
  have hJ : d'.J (T (X x)) * jacW T (X x) = jacW T (X x) * d.J (X x) := (hpb _ (hXO x hx)).2.1
  ext j
  rw [iv_jac_apply]
  show (d'.J (T (X x)) *ᵥ (dxM (T ∘ X) x *ᵥ ((gH d' (T ∘ X) x)⁻¹ *ᵥ xiV ξ))) j =
    ∑ i, jacW T (X x) j i * (d.J (X x) *ᵥ (dxM X x *ᵥ ((gH d X x)⁻¹ *ᵥ xiV ξ))) i
  rw [hdx, hg, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (M := d'.J _), hJ, ← Matrix.mulVec_mulVec]
  rfl

/-- Change of domain: under `τ` with invertible Jacobian `A`, and covectors with `ξ = Aᵀ ξ'`, the fibre vector of
`X ∘ τ` at `z` for `ξ` is that of `X` at `τ z` for `ξ'`. -/
theorem fibW_comp {Ω' : Set 𝔼} {τ : 𝔼 → 𝔼} (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ ∞ X Ω)
    (hN : IsOpen Ω') (hτ : ContDiffOn ℝ ∞ τ Ω') (hmaps : ∀ z ∈ Ω', τ z ∈ Ω) {z : 𝔼} (hz : z ∈ Ω')
    (hA : IsUnit (jacW τ z).det) (ξ ξ' : 𝔼 →L[ℝ] ℝ) (hξ : xiV ξ = (jacW τ z)ᵀ *ᵥ xiV ξ') :
    fibW d (X ∘ τ) z ξ = fibW d X (τ z) ξ' := by
  have hdx : dxM (X ∘ τ) z = dxM X (τ z) * jacW τ z := by
    ext i a
    simp only [dxM, Matrix.of_apply, Matrix.mul_apply, dXi_comp hΩ hX hN hτ hmaps hz]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  have hg := gH_comp d hΩ hX hN hτ hmaps hz
  have hAt : IsUnit (jacW τ z)ᵀ.det := by rwa [Matrix.det_transpose]
  apply WithLp.ofLp_injective 2
  rw [fibW_ofLp, fibW_ofLp, hdx, hg, hξ, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  simp only [Function.comp_apply, Matrix.mulVec_mulVec]
  congr 2
  calc _ = dxM X (τ z) * (jacW τ z * (jacW τ z)⁻¹) * (gH d X (τ z))⁻¹ *
        (((jacW τ z)ᵀ)⁻¹ * (jacW τ z)ᵀ) := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [Matrix.mul_nonsing_inv _ hA, Matrix.nonsing_inv_mul _ hAt, Matrix.mul_one, Matrix.mul_one]

theorem gH_eq_mat (d : AKData ι) (X : 𝔼 → 𝕍) (y : 𝔼) :
    gH d X y = (dxM X y)ᵀ * d.h (X y) * dxM X y := by
  ext a b
  simp only [gH, dxM, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem lag_mat (hL : IsLagH d X Ω) {y : 𝔼} (hy : y ∈ Ω) :
    (dxM X y)ᵀ * d.om (X y) * dxM X y = 0 := by
  ext a b
  rw [Matrix.zero_apply, ← hL.lag y hy a b]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dxM, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- `ω(∂ₐX, J DX(g⁻¹η)) = η(eₐ)`. -/
theorem om_dX_fibW (hd : IsAK d O) (hL : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) {y : 𝔼} (hy : y ∈ Ω)
    (a : Fin n) (η : 𝔼 →L[ℝ] ℝ) :
    ∑ k, ∑ l, d.om (X y) k l * dXi X y a k * fibW d X y η l = η (ebn a) := by
  have hU := isUnit_det_gH hd hL hXO hy
  have hO : d.om (X y) * d.J (X y) = d.h (X y) := by
    rw [hd.om_eq _ (hXO y hy), hd.h_J _ (hXO y hy)]
  have hM : (dxM X y)ᵀ * (d.om (X y) * (d.J (X y) * (dxM X y * (gH d X y)⁻¹))) = 1 := by
    rw [← Matrix.mul_assoc (d.om _), hO, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← gH_eq_mat,
      Matrix.mul_nonsing_inv _ hU]
  rw [bil_eq_dot]
  change ((dxM X y)ᵀ *ᵥ (d.om (X y) *ᵥ WithLp.ofLp (fibW d X y η))) a = η (ebn a)
  rw [fibW_ofLp]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hM, Matrix.one_mulVec]
  rfl

/-- The fibre directions are isotropic: `ω(J DX(g⁻¹η), J DX(g⁻¹η')) = 0`. -/
theorem om_fibW_fibW (hd : IsAK d O) (hL : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) {y : 𝔼}
    (hy : y ∈ Ω) (η η' : 𝔼 →L[ℝ] ℝ) :
    ∑ k, ∑ l, d.om (X y) k l * fibW d X y η k * fibW d X y η' l = 0 := by
  have hO : d.om (X y) * d.J (X y) = d.h (X y) := by
    rw [hd.om_eq _ (hXO y hy), hd.h_J _ (hXO y hy)]
  have hJ : (d.J (X y))ᵀ * (d.om (X y) * d.J (X y)) = d.om (X y) := by
    rw [hO, hd.om_eq _ (hXO y hy)]
  have hM : ((gH d X y)⁻¹)ᵀ * ((dxM X y)ᵀ * ((d.J (X y))ᵀ * (d.om (X y) * (d.J (X y) *
      (dxM X y * (gH d X y)⁻¹))))) = 0 := by
    calc _ = ((gH d X y)⁻¹)ᵀ * (((dxM X y)ᵀ * ((d.J (X y))ᵀ * (d.om (X y) * d.J (X y))) * dxM X y) *
          (gH d X y)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hJ, lag_mat hL hy, Matrix.zero_mul, Matrix.mul_zero]
  rw [bil_eq_dot]
  change WithLp.ofLp (fibW d X y η) ⬝ᵥ (d.om (X y) *ᵥ WithLp.ofLp (fibW d X y η')) = 0
  rw [fibW_ofLp, fibW_ofLp, dot_mulVec_left, dot_mulVec_left, dot_mulVec_left]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hM, Matrix.zero_mulVec, dotProduct_zero]

end fib

end CWFlow.AK
