import CWFlow.AK.Spray
import CWFlow.AK.Invariance
import CWFlow.AK.InvarianceMatrix

/-!
# Chart-independent coefficients of a spray (tier 2)

The coefficients `S.coefIn p y` of a spray are not unique (the fields `Xp p i y` span but need not be independent),
and `Spray.IsSpray` does not say how `coefIn` changes with the chart. We use instead the least-squares coefficients
`coefLS S p y v = Xᵀ (X Xᵀ)⁻¹ v`, where `X` is the matrix of the fields read in the chart `p`. They are built from
`Xp` alone, satisfy `∑ i, coefLS S p y v i • Xp p i y = v` (`coefLS_sum`), are smooth in the chart
(`contDiffOn_coefLS`) and are chart independent (`coefLS_transition`). Split from `AK/FirstGuess.lean`.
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

/-! ### Chart-independent coefficients of a spray -/

section Coef

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
variable {S : Spray (EuclideanSpace ℝ ι) N}

/-- The matrix of the spray fields read in the chart `p` at `y`: column `k` is `Xp p k y`. -/
def xpMat (S : Spray (EuclideanSpace ℝ ι) N) (p y : N) : Matrix ι S.K ℝ :=
  Matrix.of fun i k => S.Xp p k y i

/-- The Gram matrix `X Xᵀ` of the fields in the chart `p`. -/
def gramMat (S : Spray (EuclideanSpace ℝ ι) N) (p y : N) : Matrix ι ι ℝ :=
  xpMat S p y * (xpMat S p y)ᵀ

/-- The least-squares coefficients `Xᵀ (X Xᵀ)⁻¹ v` of a vector `v` given in the chart `p` at `y`. -/
def coefLS (S : Spray (EuclideanSpace ℝ ι) N) (p y : N) : EuclideanSpace ℝ ι →L[ℝ] (S.K → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (xpMat S p y)ᵀ *ᵥ ((gramMat S p y)⁻¹ *ᵥ WithLp.ofLp v)
      map_add' := fun v w => by simp only [WithLp.ofLp_add, Matrix.mulVec_add]
      map_smul' := fun c v => by simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, RingHom.id_apply] }

theorem coefLS_apply (S : Spray (EuclideanSpace ℝ ι) N) (p y : N) (v : 𝕍) :
    coefLS S p y v = (xpMat S p y)ᵀ *ᵥ ((gramMat S p y)⁻¹ *ᵥ WithLp.ofLp v) := rfl

theorem gramMat_det_ne_zero (hS : S.IsSpray) {p y : N} (hy : y ∈ (chart 𝕍 p).source) :
    (gramMat S p y).det ≠ 0 := by
  intro h0
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hw0
  have h1 : (xpMat S p y)ᵀ *ᵥ w = 0 := by
    have h2 : ((xpMat S p y)ᵀ *ᵥ w) ⬝ᵥ ((xpMat S p y)ᵀ *ᵥ w) = 0 := by
      have : w ⬝ᵥ (gramMat S p y *ᵥ w) = ((xpMat S p y)ᵀ *ᵥ w) ⬝ᵥ ((xpMat S p y)ᵀ *ᵥ w) := by
        rw [gramMat, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [← this, hw, dotProduct_zero]
    exact dotProduct_self_eq_zero.1 h2
  have hsum := hS.coef_sum p y (WithLp.toLp 2 w) hy
  have hwi : ∀ i, w i = ∑ k, S.coefIn p y (WithLp.toLp 2 w) k * S.Xp p k y i := fun i => by
    have := congrArg (fun v : 𝕍 => v i) hsum
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at this
    exact this.symm
  have h3 : ∀ k, ∑ i, S.Xp p k y i * w i = 0 := fun k => by
    have := congrFun h1 k
    simpa [Matrix.mulVec, dotProduct, xpMat] using this
  rw [← dotProduct_self_eq_zero]
  calc w ⬝ᵥ w = ∑ i, w i * ∑ k, S.coefIn p y (WithLp.toLp 2 w) k * S.Xp p k y i := by
        simp only [dotProduct]
        exact Finset.sum_congr rfl fun i _ => by rw [← hwi i]
    _ = ∑ k, S.coefIn p y (WithLp.toLp 2 w) k * ∑ i, S.Xp p k y i * w i := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by simp [h3]

/-- The least-squares coefficients reproduce the vector. -/
theorem coefLS_sum (hS : S.IsSpray) {p y : N} (hy : y ∈ (chart 𝕍 p).source) (v : 𝕍) :
    ∑ k, coefLS S p y v k • S.Xp p k y = v := by
  have key : xpMat S p y *ᵥ coefLS S p y v = WithLp.ofLp v := by
    rw [coefLS_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    change (gramMat S p y * (gramMat S p y)⁻¹) *ᵥ _ = _
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (gramMat_det_ne_zero hS hy)), Matrix.one_mulVec]
  ext i
  have := congrFun key i
  simp only [Matrix.mulVec, dotProduct, xpMat, Matrix.of_apply] at this
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  rw [← this]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- **Chart independence** of the least-squares coefficients. -/
theorem coefLS_transition [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N] (hS : S.IsSpray) {p q y : N}
    (hp : y ∈ (chart 𝕍 p).source) (hq : y ∈ (chart 𝕍 q).source) (v : 𝕍) :
    coefLS S q y (fderiv ℝ (transition 𝕍 p q) (chart 𝕍 p y) v) = coefLS S p y v := by
  have hX : xpMat S q y = jacW (transition 𝕍 p q) (chart 𝕍 p y) * xpMat S p y := by
    ext i k
    simp only [xpMat, Matrix.of_apply, Matrix.mul_apply]
    rw [hS.Xp_transition p q k y hp hq, iv_jac_apply]
  have hv : WithLp.ofLp (fderiv ℝ (transition 𝕍 p q) (chart 𝕍 p y) v) =
      jacW (transition 𝕍 p q) (chart 𝕍 p y) *ᵥ WithLp.ofLp v := by
    ext i
    rw [Matrix.mulVec, dotProduct]
    exact iv_jac_apply _ _ v i
  have hG : gramMat S q y = jacW (transition 𝕍 p q) (chart 𝕍 p y) * gramMat S p y *
      (jacW (transition 𝕍 p q) (chart 𝕍 p y))ᵀ := by
    rw [gramMat, gramMat, hX, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hA : IsUnit (jacW (transition 𝕍 p q) (chart 𝕍 p y)).det := by
    refine isUnit_iff_ne_zero.2 fun h => gramMat_det_ne_zero hS hq ?_
    rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h]
    ring
  have hAt : IsUnit (jacW (transition 𝕍 p q) (chart 𝕍 p y))ᵀ.det := by rwa [Matrix.det_transpose]
  rw [coefLS_apply, coefLS_apply, hX, hG, hv, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.transpose_mul]
  simp only [Matrix.mulVec_mulVec]
  congr 1
  calc _ = (xpMat S p y)ᵀ * ((jacW (transition 𝕍 p q) (chart 𝕍 p y))ᵀ *
        ((jacW (transition 𝕍 p q) (chart 𝕍 p y))ᵀ)⁻¹) * (gramMat S p y)⁻¹ *
        ((jacW (transition 𝕍 p q) (chart 𝕍 p y))⁻¹ * jacW (transition 𝕍 p q) (chart 𝕍 p y)) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [Matrix.mul_nonsing_inv _ hAt, Matrix.nonsing_inv_mul _ hA, Matrix.mul_one, Matrix.mul_one]

/-- The least-squares coefficients are smooth in the chart. -/
theorem contDiffOn_coefLS (hS : S.IsSpray) (p : N) :
    ContDiffOn ℝ ∞ (fun z : 𝕍 × 𝕍 => coefLS S p ((chart 𝕍 p).symm z.1) z.2)
      ((chart 𝕍 p).target ×ˢ univ) := by
  have hU : IsOpen ((chart 𝕍 p).target ×ˢ (univ : Set 𝕍)) :=
    (isOpen_extChartAt_target p).prod isOpen_univ
  have hX : ∀ i k, ContDiffOn ℝ ∞ (fun z : 𝕍 × 𝕍 => xpMat S p ((chart 𝕍 p).symm z.1) i k)
      ((chart 𝕍 p).target ×ˢ univ) := fun i k =>
    ((EuclideanSpace.proj i : 𝕍 →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (hS.contDiffOn_Xp p k)).comp contDiff_fst.contDiffOn (fun z hz => hz.1)
  have hG : ∀ i j, ContDiffOn ℝ ∞ (fun z : 𝕍 × 𝕍 => gramMat S p ((chart 𝕍 p).symm z.1) i j)
      ((chart 𝕍 p).target ×ˢ univ) := fun i j => by
    simp only [gramMat, Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiffOn.sum fun k _ => (hX i k).mul (hX j k)
  have hGi : ∀ i j, ContDiffOn ℝ ∞ (fun z : 𝕍 × 𝕍 => (gramMat S p ((chart 𝕍 p).symm z.1))⁻¹ i j)
      ((chart 𝕍 p).target ×ˢ univ) := fun i j z hz =>
    (iv_cd_inv (f := fun z : 𝕍 × 𝕍 => gramMat S p ((chart 𝕍 p).symm z.1))
      (fun k l => (hG k l).contDiffAt (hU.mem_nhds hz))
      (isUnit_iff_ne_zero.2 (gramMat_det_ne_zero hS ((chart 𝕍 p).map_target hz.1))) i j).contDiffWithinAt
  have hv : ∀ j, ContDiffOn ℝ ∞ (fun z : 𝕍 × 𝕍 => WithLp.ofLp z.2 j) ((chart 𝕍 p).target ×ˢ univ) :=
    fun j => ((EuclideanSpace.proj j : 𝕍 →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffOn
  rw [contDiffOn_pi]
  intro k
  simp only [coefLS_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact ContDiffOn.sum fun i _ => (hX i k).mul (ContDiffOn.sum fun j _ => (hGi i j).mul (hv j))

end Coef

end CWFlow.AK
