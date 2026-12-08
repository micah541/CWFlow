import CWFlow.AK.NormalFlowAKSmooth

/-!
# The Hamiltonian vector field `J∇_h F` (tier 4(a), P15b): pointwise algebra

* `hamV d F z = J ∇_h F`; `hamV_omega`: `ω(hamV, v) = −dF(v)` (so `ι_{X_F} ω = −dF`, sign checked from
  `om = Jᵀ h`, `J² = −1`).
* `hamV_target_pt`: transformation under a change of target (pullback data): `DT (hamV d F) = hamV d' F'`.
* `hamV_eq_velH_add`: if `d(F ∘ X) = d(potH X)` then `hamV d F (X x) = velH d X x + DX(tanCoef (hamV …))`.
-/

open Set Filter
open scoped ContDiff Matrix Topology Manifold

noncomputable section

set_option linter.unusedSectionVars false

namespace CWFlow.Ham

open CWFlow.AK

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `J ∇_h F`, the Hamiltonian vector field of `F` (`ι_X ω = −dF`). -/
noncomputable def hamV (d : AKData ι) (F : EuclideanSpace ℝ ι → ℝ) (z : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (d.J z *ᵥ ((d.h z)⁻¹ *ᵥ fun i => fderiv ℝ F z (ebW i)))

theorem hm_isUnit_det {d : AKData ι} {O : Set (EuclideanSpace ℝ ι)} (hd : IsAK d O)
    {z : EuclideanSpace ℝ ι} (hz : z ∈ O) : IsUnit (d.h z).det :=
  isUnit_iff_ne_zero.2 (hd.h_pos z hz).det_pos.ne'

theorem hm_mul_inv {d : AKData ι} {O : Set (EuclideanSpace ℝ ι)} (hd : IsAK d O)
    {z : EuclideanSpace ℝ ι} (hz : z ∈ O) : d.h z * (d.h z)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (hm_isUnit_det hd hz)

/-- `ω(hamV, v) = −dF(v)`. -/
theorem hamV_omega {d : AKData ι} {O : Set (EuclideanSpace ℝ ι)} (hd : IsAK d O)
    {z : EuclideanSpace ℝ ι} (hz : z ∈ O) (F : EuclideanSpace ℝ ι → ℝ) (v : EuclideanSpace ℝ ι) :
    ∑ k, ∑ l, d.om z k l * hamV d F z k * v l = - fderiv ℝ F z v := by
  set g : ι → ℝ := fun i => fderiv ℝ F z (ebW i) with hg
  set w : ι → ℝ := (d.h z)⁻¹ *ᵥ g with hw
  have hJ2 := hd.J_sq z hz
  have hom := hd.om_eq z hz
  have hsym := hd.h_symm z hz
  have hhw : d.h z *ᵥ w = g := by
    rw [hw, Matrix.mulVec_mulVec, hm_mul_inv hd hz, Matrix.one_mulVec]
  have hlhs : ∑ k, ∑ l, d.om z k l * hamV d F z k * v l =
      (d.J z *ᵥ w) ⬝ᵥ (d.om z *ᵥ fun l => v l) := by
    have hk : ∀ k, hamV d F z k = (d.J z *ᵥ w) k := fun k => rfl
    simp only [hk]
    generalize d.J z *ᵥ w = u
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hlhs, hom, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    Matrix.mulVec_mulVec, hJ2, Matrix.neg_mulVec, Matrix.one_mulVec]
  rw [neg_dotProduct, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, hhw]
  rw [iv_lin_expand (fderiv ℝ F z) v, dotProduct]
  simp [hg, mul_comm]

/-- **Change of target**: `DT (hamV d F) = hamV d' F'` at a point, for pullback data and `F = F' ∘ T`
to first order. -/
theorem hamV_target_pt {d d' : AKData ι} {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {F F' : EuclideanSpace ℝ ι → ℝ} {y : EuclideanSpace ℝ ι}
    (hh : d.h y = (jacW T y)ᵀ * d'.h (T y) * jacW T y)
    (hJ : d'.J (T y) * jacW T y = jacW T y * d.J y)
    (hu : IsUnit (d'.h (T y)).det)
    (hB : ∃ B : Matrix ι ι ℝ, B * jacW T y = 1 ∧ jacW T y * B = 1)
    (hF : fderiv ℝ F y = (fderiv ℝ F' (T y)).comp (fderiv ℝ T y)) :
    fderiv ℝ T y (hamV d F y) = hamV d' F' (T y) := by
  obtain ⟨B, hBD, hDB⟩ := hB
  set D := jacW T y with hD
  set b : ι → ℝ := fun r => fderiv ℝ F' (T y) (ebW r) with hb
  have ha : (fun i => fderiv ℝ F y (ebW i)) = Dᵀ *ᵥ b := by
    ext i
    rw [hF, ContinuousLinearMap.comp_apply, iv_lin_expand (fderiv ℝ F' (T y))]
    simp [Matrix.mulVec, dotProduct, hb, hD, jacW]
  have hinv : (d.h y)⁻¹ = B * (d'.h (T y))⁻¹ * Bᵀ := by
    apply Matrix.inv_eq_right_inv
    rw [hh]
    have e1 : Dᵀ * d'.h (T y) * D * (B * (d'.h (T y))⁻¹ * Bᵀ) =
        Dᵀ * d'.h (T y) * (D * B) * (d'.h (T y))⁻¹ * Bᵀ := by simp only [Matrix.mul_assoc]
    rw [e1, hDB, Matrix.mul_one, Matrix.mul_assoc _ (d'.h (T y)), Matrix.mul_nonsing_inv _ hu,
      Matrix.mul_one, ← Matrix.transpose_mul, hBD, Matrix.transpose_one]
  have hDhD : D * (d.h y)⁻¹ * Dᵀ = (d'.h (T y))⁻¹ := by
    rw [hinv]
    have e1 : D * (B * (d'.h (T y))⁻¹ * Bᵀ) * Dᵀ = (D * B) * (d'.h (T y))⁻¹ * (Bᵀ * Dᵀ) := by
      simp only [Matrix.mul_assoc]
    rw [e1, hDB, ← Matrix.transpose_mul, hDB, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hDJ : D * d.J y * (d.h y)⁻¹ * Dᵀ = d'.J (T y) * (d'.h (T y))⁻¹ := by
    rw [← hJ, ← hDhD]
    simp only [Matrix.mul_assoc]
  have hlin : ∀ u : EuclideanSpace ℝ ι, fderiv ℝ T y u = WithLp.toLp 2 (D *ᵥ WithLp.ofLp u) := by
    intro u
    ext j
    rw [iv_jac_apply]
    simp [Matrix.mulVec, dotProduct]
    rfl
  rw [hlin]
  have hDJ' : D * (d.J y * ((d.h y)⁻¹ * Dᵀ)) = d'.J (T y) * (d'.h (T y))⁻¹ := by
    rw [← hDJ]
    simp only [Matrix.mul_assoc]
  simp only [hamV, WithLp.ofLp_toLp, ha, Matrix.mulVec_mulVec]
  rw [hDJ']

section lag

variable {d : AKData ι} {O : Set (EuclideanSpace ℝ ι)} {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι}
  {U : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}

/-- **The Hamiltonian field along a Lagrangian immersion**: if `d(F ∘ X) = d(pot[X])` at `x`, then
`J∇F = velH + DX(tangential part)`. -/
theorem hamV_eq_velH_add (hd : IsAK d O) (hX : IsLagH d X U) (hXO : ∀ x ∈ U, X x ∈ O) (hx : x ∈ U)
    (hcard : Fintype.card ι = n + n) {F : EuclideanSpace ℝ ι → ℝ} (hF : DifferentiableAt ℝ F (X x))
    (hFp : fderiv ℝ (F ∘ X) x = fderiv ℝ (potH d X) x) :
    hamV d F (X x) = velH d X x + fderiv ℝ X x (tanCoef d X x (hamV d F (X x))) := by
  have hyO := hXO x hx
  refine decomp_of_normCoef_eq hd hX hXO hx (by omega) ?_
  have hXd : DifferentiableAt ℝ X x :=
    ((hX.smooth.contDiffAt (hX.isOpen.mem_nhds hx)).differentiableAt (by simp))
  set g : ι → ℝ := fun i => fderiv ℝ F (X x) (ebW i) with hg
  set w : ι → ℝ := (d.h (X x))⁻¹ *ᵥ g with hw
  have hhw : d.h (X x) *ᵥ w = g := by
    rw [hw, Matrix.mulVec_mulVec, hm_mul_inv hd hyO, Matrix.one_mulVec]
  have key : ((dMat X x)ᵀ * d.om (X x)) *ᵥ (d.J (X x) *ᵥ w) =
      fun b => fderiv ℝ (potH d X) x (ebn b) := by
    have hoJ : d.om (X x) * d.J (X x) = d.h (X x) := by
      rw [hd.om_eq _ hyO]
      exact hd.h_J _ hyO
    have e : ((dMat X x)ᵀ * d.om (X x)) *ᵥ (d.J (X x) *ᵥ w) = (dMat X x)ᵀ *ᵥ (d.h (X x) *ᵥ w) := by
      rw [← hoJ]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [e, hhw]
    ext b
    rw [← hFp, fderiv_comp x hF hXd, ContinuousLinearMap.comp_apply,
      iv_lin_expand (fderiv ℝ F (X x)) (fderiv ℝ X x (ebn b))]
    simp [Matrix.mulVec, dotProduct, dMat, dXi, hg]
  rw [normCoef_eq, normCoef_velH hd hX hXO hx, dc_sum_ebn2]
  simp only [hamV, WithLp.ofLp_toLp]
  congr 1
  rw [key]
  ext a
  simp [Matrix.mulVec, dotProduct]

/-- info: 'CWFlow.Ham.hamV_eq_velH_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hamV_eq_velH_add

end lag

end CWFlow.Ham
