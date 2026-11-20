import CWFlow.AK.Invariance
import CWFlow.AK.InvarianceMatrix
import CWFlow.AK.InvarianceTarget
import CWFlow.AK.InvarianceDomain
import Mathlib.Analysis.Matrix.PosDef

/-!
# Invariance of the potential and the velocity under reparametrization of the domain (blueprint `lem:inv`(i))

Main results: `potH_comp` (`potH d (X ∘ τ) z = potH d X (τ z)`) and `velH_comp`
(`velH d (X ∘ τ) z = velH d X (τ z)`), for a Lagrangian immersion `X` on `Ω` and a smooth `τ` with invertible
Jacobian on an open set `N` mapping into `Ω`.

Proof of `potH_comp`: the flux `fluxH = vol · g⁻¹ μ` of `X ∘ τ` is `|det A| · A⁻¹ · (fluxH of X) ∘ τ`
(`iv_flux_comp`, from `gH_comp`, `muH_comp`); the divergence of `det A · A⁻¹ · F ∘ τ` is
`det A · div F ∘ τ` (`iv_div_comp`, the Piola identity, using Jacobi's formula and the derivative of the inverse
from `InvarianceMatrix.lean`); differentiability of the flux (needed for the chain rule) is `iv_flux_diff`.
`velH_comp` follows with `potH_comp`, the differentiability (indeed smoothness) of `potH` (`iv_potH_diff`)
and `A g'⁻¹ Aᵀ = g⁻¹`.

`iv_div_comp`: for a smooth map `τ` with invertible Jacobian `A = jacW τ z` and a vector field `F` that is
differentiable at `τ z`,
`∑ₐ ∂ₐ (det A · (A⁻¹)ₐc · F^c ∘ τ) (z) = det A · ∑_c ∂_c F^c (τ z)`.
This is the classical computation: the divergence of the adjugate `det A · A⁻¹` of the Jacobian of a map vanishes
(`iv_piola_alg`, a consequence of the symmetry of second derivatives), and `A · A⁻¹ = 1`.
-/

open scoped ContDiff Matrix Topology

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

variable {n : ℕ}

theorem iv_piola_alg (Ainv : Matrix (Fin n) (Fin n) ℝ) (S : Fin n → Fin n → Fin n → ℝ)
    (hS : ∀ a i j, S a i j = S i a j) (c : Fin n) :
    ∑ a, Ainv a c * ∑ i, ∑ j, Ainv i j * S a i j =
      ∑ a, ∑ k, ∑ l, Ainv a k * S a l k * Ainv l c := by
  simp only [Finset.mul_sum]
  rw [iv_s312 (fun a k l => Ainv a k * S a l k * Ainv l c)]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  rw [hS i a' j]
  ring

section piola
variable {τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {N : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)}

theorem iv_jac_hasFDerivAt (hN : IsOpen N) (hτ : ContDiffOn ℝ ∞ τ N) (hz : z ∈ N) (k l : Fin n) :
    HasFDerivAt (fun w => jacW τ w k l) (fderiv ℝ (fun w => jacW τ w k l) z) z :=
  (iv_pd_jac hN hτ hz l l k).1.hasFDerivAt

theorem iv_det_jac_fderiv (hN : IsOpen N) (hτ : ContDiffOn ℝ ∞ τ N) (hz : z ∈ N)
    (hU : IsUnit (jacW τ z).det) (a : Fin n) :
    fderiv ℝ (fun w => (jacW τ w).det) z (ebn a) =
      (jacW τ z).det * ∑ i, ∑ j, (jacW τ z)⁻¹ i j * d2W τ z a i j := by
  rw [iv_det_fderiv (f := fun w => jacW τ w) (iv_jac_hasFDerivAt hN hτ hz) hU]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [(iv_pd_jac hN hτ hz a i j).2]

theorem iv_inv_jac_fderiv (hN : IsOpen N) (hτ : ContDiffOn ℝ ∞ τ N) (hz : z ∈ N)
    (hU : IsUnit (jacW τ z).det) (a c b : Fin n) :
    fderiv ℝ (fun w => (jacW τ w)⁻¹ c b) z (ebn a) =
      -∑ k, ∑ l, (jacW τ z)⁻¹ c k * d2W τ z a l k * (jacW τ z)⁻¹ l b := by
  rw [iv_inv_fderiv (f := fun w => jacW τ w) (iv_jac_hasFDerivAt hN hτ hz) hU]
  congr 1
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [(iv_pd_jac hN hτ hz a l k).2]

theorem iv_div_comp (hN : IsOpen N) (hτ : ContDiffOn ℝ ∞ τ N) (hz : z ∈ N)
    (hU : IsUnit (jacW τ z).det) (F : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hF : ∀ c, DifferentiableAt ℝ (F c) (τ z)) :
    ∑ a, fderiv ℝ (fun w => ∑ c, ((jacW τ w).det * (jacW τ w)⁻¹ a c) * F c (τ w)) z (ebn a) =
      (jacW τ z).det * ∑ c, fderiv ℝ (F c) (τ z) (ebn c) := by
  have hf := iv_jac_hasFDerivAt hN hτ hz
  have hDd : DifferentiableAt ℝ (fun w => (jacW τ w).det) z :=
    (iv_hasFDerivAt_det (f := fun w => jacW τ w) hf).differentiableAt
  have hAi : ∀ a c, DifferentiableAt ℝ (fun w => (jacW τ w)⁻¹ a c) z := fun a c =>
    iv_inv_diff (f := fun w => jacW τ w) hf hU a c
  have hFτ : ∀ c, DifferentiableAt ℝ (fun w => F c (τ w)) z := fun c =>
    (hF c).comp z (iv_diff hN hτ hz)
  have hchain : ∀ c a, fderiv ℝ (fun w => F c (τ w)) z (ebn a) =
      ∑ e, jacW τ z e a * fderiv ℝ (F c) (τ z) (ebn e) := by
    intro c a
    have h1 : fderiv ℝ (fun w => F c (τ w)) z =
        (fderiv ℝ (F c) (τ z)).comp (fderiv ℝ τ z) := fderiv_comp z (hF c) (iv_diff hN hτ hz)
    rw [h1]
    show fderiv ℝ (F c) (τ z) (fderiv ℝ τ z (ebn a)) = _
    rw [iv_lin_expand (fderiv ℝ (F c) (τ z)) (fderiv ℝ τ z (ebn a))]
    simp [jacW, mul_comm]
  have hsum : ∀ a, fderiv ℝ (fun w => ∑ c, ((jacW τ w).det * (jacW τ w)⁻¹ a c) * F c (τ w)) z (ebn a) =
      ∑ c, (((jacW τ z).det * (jacW τ z)⁻¹ a c) * ∑ e, jacW τ z e a * fderiv ℝ (F c) (τ z) (ebn e) +
        F c (τ z) * ((jacW τ z).det * (-∑ k, ∑ l, (jacW τ z)⁻¹ a k * d2W τ z a l k * (jacW τ z)⁻¹ l c) +
          (jacW τ z)⁻¹ a c * ((jacW τ z).det * ∑ i, ∑ j, (jacW τ z)⁻¹ i j * d2W τ z a i j))) := by
    intro a
    rw [fderiv_fun_sum (fun c _ => (hDd.fun_mul (hAi a c)).fun_mul (hFτ c))]
    simp only [ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [fderiv_fun_mul (hDd.fun_mul (hAi a c)) (hFτ c), fderiv_fun_mul hDd (hAi a c)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [hchain c a, iv_det_jac_fderiv hN hτ hz hU a, iv_inv_jac_fderiv hN hτ hz hU a a c]
  have hAA : ∀ e c, ∑ a, jacW τ z e a * (jacW τ z)⁻¹ a c = if e = c then 1 else 0 := by
    intro e c
    have := congrFun (congrFun (Matrix.mul_nonsing_inv _ hU) e) c
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have h1 : ∑ a, ∑ c, ((jacW τ z).det * (jacW τ z)⁻¹ a c) *
        ∑ e, jacW τ z e a * fderiv ℝ (F c) (τ z) (ebn e) =
      (jacW τ z).det * ∑ c, fderiv ℝ (F c) (τ z) (ebn c) := by
    calc ∑ a, ∑ c, ((jacW τ z).det * (jacW τ z)⁻¹ a c) *
          ∑ e, jacW τ z e a * fderiv ℝ (F c) (τ z) (ebn e)
        = ∑ c, ∑ e, (jacW τ z).det * fderiv ℝ (F c) (τ z) (ebn e) *
            ∑ a, jacW τ z e a * (jacW τ z)⁻¹ a c := by
          simp only [Finset.mul_sum]
          rw [iv_s231]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ =>
            Finset.sum_congr rfl fun a _ => ?_
          ring
      _ = _ := by
          simp only [hAA, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
            Finset.mul_sum]
  have h2 : ∑ a, ∑ c, F c (τ z) * ((jacW τ z).det *
        (-∑ k, ∑ l, (jacW τ z)⁻¹ a k * d2W τ z a l k * (jacW τ z)⁻¹ l c) +
        (jacW τ z)⁻¹ a c * ((jacW τ z).det * ∑ i, ∑ j, (jacW τ z)⁻¹ i j * d2W τ z a i j)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hP := iv_piola_alg (jacW τ z)⁻¹ (fun a i j => d2W τ z a i j)
      (fun a i j => iv_d2_symm hN hτ hz a i j) c
    calc ∑ a, F c (τ z) * ((jacW τ z).det *
          (-∑ k, ∑ l, (jacW τ z)⁻¹ a k * d2W τ z a l k * (jacW τ z)⁻¹ l c) +
          (jacW τ z)⁻¹ a c * ((jacW τ z).det * ∑ i, ∑ j, (jacW τ z)⁻¹ i j * d2W τ z a i j))
        = F c (τ z) * (jacW τ z).det * (∑ a, (jacW τ z)⁻¹ a c * ∑ i, ∑ j,
            (jacW τ z)⁻¹ i j * d2W τ z a i j -
          ∑ a, ∑ k, ∑ l, (jacW τ z)⁻¹ a k * d2W τ z a l k * (jacW τ z)⁻¹ l c) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          ring
      _ = 0 := by rw [hP]; ring
  simp only [hsum, Finset.sum_add_distrib]
  rw [h1, h2, add_zero]

end piola

/-! ### The flux `vol · g⁻¹ μ` is differentiable -/

/-- The flux `vol · g^{ab} μ_b` whose divergence defines `potH`. -/
noncomputable def fluxH {ι : Type*} [Fintype ι] [DecidableEq ι] (d : AKData ι)
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι) (a : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  volH d X x * ∑ b, (gH d X x)⁻¹ a b * muH d X x b

theorem iv_diff3 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {s : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {y : E}
    (hy : y ∈ s) : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) y := by
  have h1 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y) s := hf.fderiv_of_isOpen hs (m := ∞) (by simp)
  have h2 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (fderiv ℝ f) y) s :=
    h1.fderiv_of_isOpen hs (m := ∞) (by simp)
  exact (h2.contDiffAt (hs.mem_nhds hy)).differentiableAt (by simp)

section flux
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {d : AKData ι} {O : Set (EuclideanSpace ℝ ι)}
  {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {x : EuclideanSpace ℝ (Fin n)}

theorem iv_hX_diff (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω)
    (i j : ι) : DifferentiableAt ℝ (fun x' => d.h (X x') i j) x :=
  (iv_diff hd.isOpen (hd.smooth_h i j) (hXO x hx)).comp x (iv_diff hX.isOpen hX.smooth hx)

theorem iv_dXi_diff (hX : IsLagH d X Ω) (hx : x ∈ Ω) (a : Fin n) (i : ι) :
    DifferentiableAt ℝ (fun x' => dXi X x' a i) x :=
  (iv_pd_jac hX.isOpen hX.smooth hx a a i).1

theorem iv_ddXi_diff (hX : IsLagH d X Ω) (hx : x ∈ Ω) (a b : Fin n) (i : ι) :
    DifferentiableAt ℝ (fun x' => ddXi X x' a b i) x := by
  have h := iv_diff3 hX.isOpen hX.smooth hx
  have h1 : DifferentiableAt ℝ (fun x' => fderiv ℝ (fderiv ℝ X) x' (ebn a)) x :=
    h.clm_apply (differentiableAt_const _)
  have h2 : DifferentiableAt ℝ (fun x' => fderiv ℝ (fderiv ℝ X) x' (ebn a) (ebn b)) x :=
    h1.clm_apply (differentiableAt_const _)
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x h2

theorem iv_gH_diff (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω)
    (a b : Fin n) : DifferentiableAt ℝ (fun x' => gH d X x' a b) x := by
  unfold gH
  exact DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
    ((iv_hX_diff hd hX hXO hx i j).fun_mul (iv_dXi_diff hX hx a i)).fun_mul (iv_dXi_diff hX hx b j)

theorem iv_gH_posdef (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω) :
    (gH d X x).PosDef := by
  set B : Matrix ι (Fin n) ℝ := Matrix.of fun i a => dXi X x a i with hB
  have hg : gH d X x = Bᴴ * d.h (X x) * B := by
    ext a b
    simp only [gH, Matrix.mul_apply, Matrix.conjTranspose_apply, hB, Matrix.of_apply, star_trivial,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hinj : Function.Injective B.mulVec := by
    have key : ∀ v : Fin n → ℝ, fderiv ℝ X x (WithLp.toLp 2 v) = WithLp.toLp 2 (B.mulVec v) := by
      intro v
      ext i
      rw [iv_jac_apply X x (WithLp.toLp 2 v) i]
      simp [Matrix.mulVec, dotProduct, hB, jacW, dXi]
    intro v w hvw
    have := hX.inj x hx (a₁ := WithLp.toLp 2 v) (a₂ := WithLp.toLp 2 w) (by rw [key, key, hvw])
    simpa using congrArg (fun u => u.ofLp) this
  rw [hg]
  exact (hd.h_pos _ (hXO x hx)).conjTranspose_mul_mul_same hinj

theorem iv_gH_unit (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω) :
    IsUnit (gH d X x).det :=
  (Matrix.isUnit_iff_isUnit_det _).1 (iv_gH_posdef hd hX hXO hx).isUnit

theorem iv_ginv_diff (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω)
    (a b : Fin n) : DifferentiableAt ℝ (fun x' => (gH d X x')⁻¹ a b) x :=
  iv_inv_diff (f := fun x' => gH d X x') (fun k l => (iv_gH_diff hd hX hXO hx k l).hasFDerivAt)
    (iv_gH_unit hd hX hXO hx) a b

theorem iv_vol_diff (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω) :
    DifferentiableAt ℝ (fun x' => volH d X x') x := by
  have hdet : DifferentiableAt ℝ (fun x' => (gH d X x').det) x :=
    (iv_hasFDerivAt_det (f := fun x' => gH d X x')
      (fun k l => (iv_gH_diff hd hX hXO hx k l).hasFDerivAt)).differentiableAt
  exact hdet.sqrt (iv_gH_posdef hd hX hXO hx).det_pos.ne'

theorem iv_hinv_diff (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω)
    (k l : ι) : DifferentiableAt ℝ (fun x' => (d.h (X x'))⁻¹ k l) x :=
  iv_inv_diff (f := fun x' => d.h (X x'))
    (fun p q => (iv_hX_diff hd hX hXO hx p q).hasFDerivAt)
    ((Matrix.isUnit_iff_isUnit_det _).1 (hd.h_pos _ (hXO x hx)).isUnit) k l

theorem iv_pdh_diff (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω)
    (j l i : ι) : DifferentiableAt ℝ (fun x' => pd (fun y => d.h y j l) (X x') i) x :=
  (ContinuousLinearMap.apply ℝ ℝ (ebW i)).differentiableAt.comp x
    ((iv_diff2 hd.isOpen (hd.smooth_h j l) (hXO x hx)).comp x (iv_diff hX.isOpen hX.smooth hx))

theorem iv_chr_diff (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω)
    (i j k : ι) : DifferentiableAt ℝ (fun x' => chr d (X x') i j k) x := by
  unfold chr
  refine DifferentiableAt.fun_sum fun l _ => (iv_hinv_diff hd hX hXO hx k l).fun_mul ?_
  have hq : DifferentiableAt ℝ (fun x' => pd (fun y => d.h y j l) (X x') i +
      pd (fun y => d.h y i l) (X x') j - pd (fun y => d.h y i j) (X x') l) x :=
    ((iv_pdh_diff hd hX hXO hx j l i).fun_add (iv_pdh_diff hd hX hXO hx i l j)).fun_sub
      (iv_pdh_diff hd hX hXO hx i j l)
  exact (hq.fun_mul (differentiableAt_const (2 : ℝ)⁻¹)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x' => by simp [div_eq_mul_inv])

theorem iv_BH_diff (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω)
    (a b : Fin n) (k : ι) : DifferentiableAt ℝ (fun x' => BH d X x' a b k) x := by
  unfold BH
  exact (iv_ddXi_diff hX hx a b k).fun_add (DifferentiableAt.fun_sum fun i _ =>
    DifferentiableAt.fun_sum fun j _ =>
      ((iv_chr_diff hd hX hXO hx i j k).fun_mul (iv_dXi_diff hX hx a i)).fun_mul
        (iv_dXi_diff hX hx b j))

theorem iv_CH_diff (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω)
    (a b c : Fin n) : DifferentiableAt ℝ (fun x' => CH d X x' a b c) x := by
  unfold CH
  refine DifferentiableAt.fun_sum fun k _ => DifferentiableAt.fun_sum fun l _ => ?_
  have hom : DifferentiableAt ℝ (fun x' => d.om (X x') k l) x :=
    (iv_diff hd.isOpen (hd.smooth_om k l) (hXO x hx)).comp x (iv_diff hX.isOpen hX.smooth hx)
  exact (hom.fun_mul (iv_dXi_diff hX hx c k)).fun_mul (iv_BH_diff hd hX hXO hx a b l)

theorem iv_mu_diff (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω)
    (c : Fin n) : DifferentiableAt ℝ (fun x' => muH d X x' c) x := by
  unfold muH
  exact (DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
    (iv_ginv_diff hd hX hXO hx a b).fun_mul (iv_CH_diff hd hX hXO hx a b c)).fun_neg

theorem iv_flux_diff (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω)
    (a : Fin n) : DifferentiableAt ℝ (fluxH d X a) x := by
  unfold fluxH
  exact (iv_vol_diff hd hX hXO hx).fun_mul (DifferentiableAt.fun_sum fun b _ =>
    (iv_ginv_diff hd hX hXO hx a b).fun_mul (iv_mu_diff hd hX hXO hx b))

end flux

/-! ### Smoothness of the flux and of the potential -/

section smooth
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {d : AKData ι} {O : Set (EuclideanSpace ℝ ι)}
  {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {x : EuclideanSpace ℝ (Fin n)}

theorem iv_cd_X (hX : IsLagH d X Ω) (hx : x ∈ Ω) : ContDiffAt ℝ ∞ X x :=
  hX.smooth.contDiffAt (hX.isOpen.mem_nhds hx)

theorem iv_cd_h (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω)
    (i j : ι) : ContDiffAt ℝ ∞ (fun x' => d.h (X x') i j) x :=
  ((hd.smooth_h i j).contDiffAt (hd.isOpen.mem_nhds (hXO x hx))).comp x (iv_cd_X hX hx)

theorem iv_cd_dXi (hX : IsLagH d X Ω) (hx : x ∈ Ω) (a : Fin n) (i : ι) :
    ContDiffAt ℝ ∞ (fun x' => dXi X x' a i) x := by
  have h1 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ X y) Ω :=
    hX.smooth.fderiv_of_isOpen hX.isOpen (m := ∞) (by simp)
  have h2 : ContDiffAt ℝ ∞ (fun y => fderiv ℝ X y) x := h1.contDiffAt (hX.isOpen.mem_nhds hx)
  have h3 : ContDiffAt ℝ ∞ (fun y => fderiv ℝ X y (ebn a)) x := h2.clm_apply contDiffAt_const
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x h3

theorem iv_cd_ddXi (hX : IsLagH d X Ω) (hx : x ∈ Ω) (a b : Fin n) (i : ι) :
    ContDiffAt ℝ ∞ (fun x' => ddXi X x' a b i) x := by
  have h1 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ X y) Ω :=
    hX.smooth.fderiv_of_isOpen hX.isOpen (m := ∞) (by simp)
  have h1' : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (fderiv ℝ X) y) Ω :=
    h1.fderiv_of_isOpen hX.isOpen (m := ∞) (by simp)
  have h2 : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (fderiv ℝ X) y) x :=
    h1'.contDiffAt (hX.isOpen.mem_nhds hx)
  have h3 : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (fderiv ℝ X) y (ebn a)) x :=
    h2.clm_apply contDiffAt_const
  have h4 : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (fderiv ℝ X) y (ebn a) (ebn b)) x :=
    h3.clm_apply contDiffAt_const
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x h4

theorem iv_cd_gH (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω)
    (a b : Fin n) : ContDiffAt ℝ ∞ (fun x' => gH d X x' a b) x := by
  unfold gH
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((iv_cd_h hd hX hXO hx i j).mul (iv_cd_dXi hX hx a i)).mul (iv_cd_dXi hX hx b j)

theorem iv_cd_ginv (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω)
    (a b : Fin n) : ContDiffAt ℝ ∞ (fun x' => (gH d X x')⁻¹ a b) x :=
  iv_cd_inv (f := fun x' => gH d X x') (fun k l => iv_cd_gH hd hX hXO hx k l)
    (iv_gH_unit hd hX hXO hx) a b

theorem iv_cd_vol (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω) :
    ContDiffAt ℝ ∞ (fun x' => volH d X x') x :=
  (iv_cd_det (f := fun x' => gH d X x') (fun k l => iv_cd_gH hd hX hXO hx k l)).sqrt
    (iv_gH_posdef hd hX hXO hx).det_pos.ne'

theorem iv_cd_hinv (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω)
    (k l : ι) : ContDiffAt ℝ ∞ (fun x' => (d.h (X x'))⁻¹ k l) x :=
  iv_cd_inv (f := fun x' => d.h (X x')) (fun p q => iv_cd_h hd hX hXO hx p q)
    ((Matrix.isUnit_iff_isUnit_det _).1 (hd.h_pos _ (hXO x hx)).isUnit) k l

theorem iv_cd_pdh (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω)
    (j l i : ι) : ContDiffAt ℝ ∞ (fun x' => pd (fun y => d.h y j l) (X x') i) x := by
  have h1 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (fun y => d.h y j l) y) O :=
    (hd.smooth_h j l).fderiv_of_isOpen hd.isOpen (m := ∞) (by simp)
  have h2 : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (fun y => d.h y j l) y) (X x) :=
    h1.contDiffAt (hd.isOpen.mem_nhds (hXO x hx))
  have h3 : ContDiffAt ℝ ∞ (fun x' => fderiv ℝ (fun y => d.h y j l) (X x')) x :=
    h2.comp x (iv_cd_X hX hx)
  exact h3.clm_apply contDiffAt_const

theorem iv_cd_chr (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω)
    (i j k : ι) : ContDiffAt ℝ ∞ (fun x' => chr d (X x') i j k) x := by
  unfold chr
  refine ContDiffAt.sum fun l _ => (iv_cd_hinv hd hX hXO hx k l).mul ?_
  have hq : ContDiffAt ℝ ∞ (fun x' => pd (fun y => d.h y j l) (X x') i +
      pd (fun y => d.h y i l) (X x') j - pd (fun y => d.h y i j) (X x') l) x :=
    ((iv_cd_pdh hd hX hXO hx j l i).add (iv_cd_pdh hd hX hXO hx i l j)).sub
      (iv_cd_pdh hd hX hXO hx i j l)
  exact hq.div_const (2 : ℝ)

theorem iv_cd_BH (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω)
    (a b : Fin n) (k : ι) : ContDiffAt ℝ ∞ (fun x' => BH d X x' a b k) x := by
  unfold BH
  exact (iv_cd_ddXi hX hx a b k).add (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((iv_cd_chr hd hX hXO hx i j k).mul (iv_cd_dXi hX hx a i)).mul (iv_cd_dXi hX hx b j))

theorem iv_cd_CH (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω)
    (a b c : Fin n) : ContDiffAt ℝ ∞ (fun x' => CH d X x' a b c) x := by
  unfold CH
  refine ContDiffAt.sum fun k _ => ContDiffAt.sum fun l _ => ?_
  have hom : ContDiffAt ℝ ∞ (fun x' => d.om (X x') k l) x :=
    ((hd.smooth_om k l).contDiffAt (hd.isOpen.mem_nhds (hXO x hx))).comp x (iv_cd_X hX hx)
  exact (hom.mul (iv_cd_dXi hX hx c k)).mul (iv_cd_BH hd hX hXO hx a b l)

theorem iv_cd_mu (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω)
    (c : Fin n) : ContDiffAt ℝ ∞ (fun x' => muH d X x' c) x := by
  unfold muH
  exact (ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
    (iv_cd_ginv hd hX hXO hx a b).mul (iv_cd_CH hd hX hXO hx a b c)).neg

theorem iv_cd_flux (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω)
    (a : Fin n) : ContDiffAt ℝ ∞ (fluxH d X a) x := by
  unfold fluxH
  exact (iv_cd_vol hd hX hXO hx).mul (ContDiffAt.sum fun b _ =>
    (iv_cd_ginv hd hX hXO hx a b).mul (iv_cd_mu hd hX hXO hx b))

/-- The potential `potH d X` is differentiable (indeed smooth) on `Ω`. -/
theorem iv_potH_diff (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O)
    (hx : x ∈ Ω) : DifferentiableAt ℝ (potH d X) x := by
  have hD : ∀ a, ContDiffAt ℝ ∞ (fun x' => fderiv ℝ (fluxH d X a) x' (ebn a)) x := fun a =>
    ((iv_cd_flux hd hX hXO hx a).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hv : ContDiffAt ℝ ∞ (fun x' => (volH d X x')⁻¹) x :=
    (iv_cd_vol hd hX hXO hx).inv (by
      unfold volH
      exact (Real.sqrt_pos.2 (iv_gH_posdef hd hX hXO hx).det_pos).ne')
  have : ContDiffAt ℝ ∞ (potH d X) x :=
    hv.mul (ContDiffAt.sum fun a _ => hD a)
  exact this.differentiableAt (by simp)

end smooth

/-! ### The potential under reparametrization -/

theorem iv_vec {A g g' : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A.det) (hg' : g' = Aᵀ * g * A)
    (m : Fin n → ℝ) (a : Fin n) :
    ∑ b, g'⁻¹ a b * ∑ c, A c b * m c = ∑ x, A⁻¹ a x * ∑ c, g⁻¹ x c * m c := by
  have hAt : IsUnit (Aᵀ).det := by rwa [Matrix.det_transpose]
  have h1 : g'⁻¹ = A⁻¹ * (g⁻¹ * (Aᵀ)⁻¹) := by
    rw [hg', Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  have key : g'⁻¹ *ᵥ (Aᵀ *ᵥ m) = A⁻¹ *ᵥ (g⁻¹ *ᵥ m) := by
    calc g'⁻¹ *ᵥ (Aᵀ *ᵥ m) = (A⁻¹ * (g⁻¹ * (Aᵀ)⁻¹)) *ᵥ (Aᵀ *ᵥ m) := by rw [h1]
      _ = A⁻¹ *ᵥ (g⁻¹ *ᵥ ((Aᵀ)⁻¹ *ᵥ (Aᵀ *ᵥ m))) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = A⁻¹ *ᵥ (g⁻¹ *ᵥ m) := by
          rw [Matrix.mulVec_mulVec m ((Aᵀ)⁻¹) Aᵀ, Matrix.nonsing_inv_mul _ hAt, Matrix.one_mulVec]
  have := congrFun key a
  simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using this

section potential
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {d : AKData ι} {O : Set (EuclideanSpace ℝ ι)}
  {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {N : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)}

theorem iv_div_comp_sigma (hN : IsOpen N) (hτ : ContDiffOn ℝ ∞ τ N) (hz : z ∈ N)
    (hU : IsUnit (jacW τ z).det) (F : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hF : ∀ c, DifferentiableAt ℝ (F c) (τ z)) (σ : ℝ) :
    ∑ a, fderiv ℝ (fun w => σ * ∑ c, ((jacW τ w).det * (jacW τ w)⁻¹ a c) * F c (τ w)) z (ebn a) =
      σ * ((jacW τ z).det * ∑ c, fderiv ℝ (F c) (τ z) (ebn c)) := by
  have hf := iv_jac_hasFDerivAt hN hτ hz
  have hDd : DifferentiableAt ℝ (fun w => (jacW τ w).det) z :=
    (iv_hasFDerivAt_det (f := fun w => jacW τ w) hf).differentiableAt
  have hAi : ∀ a c, DifferentiableAt ℝ (fun w => (jacW τ w)⁻¹ a c) z := fun a c =>
    iv_inv_diff (f := fun w => jacW τ w) hf hU a c
  have hFτ : ∀ c, DifferentiableAt ℝ (fun w => F c (τ w)) z := fun c =>
    (hF c).comp z (iv_diff hN hτ hz)
  have hdiff : ∀ a, DifferentiableAt ℝ
      (fun w => ∑ c, ((jacW τ w).det * (jacW τ w)⁻¹ a c) * F c (τ w)) z := fun a =>
    DifferentiableAt.fun_sum fun c _ => (hDd.fun_mul (hAi a c)).fun_mul (hFτ c)
  have h1 : ∀ a, fderiv ℝ (fun w => σ * ∑ c, ((jacW τ w).det * (jacW τ w)⁻¹ a c) * F c (τ w)) z
      (ebn a) = σ * fderiv ℝ (fun w => ∑ c, ((jacW τ w).det * (jacW τ w)⁻¹ a c) * F c (τ w)) z
        (ebn a) := fun a => by
    rw [fderiv_const_mul (hdiff a) σ]; rfl
  simp only [h1]
  rw [← Finset.mul_sum, iv_div_comp hN hτ hz hU F hF]

/-- The flux of `X ∘ τ` in terms of the flux of `X`. -/
theorem iv_flux_comp (hd : IsAK d O) (hX : IsLagH d X Ω) (hN : IsOpen N)
    (hτ : ContDiffOn ℝ ∞ τ N) (hmaps : ∀ z ∈ N, τ z ∈ Ω)
    (hdet : ∀ z ∈ N, (fderiv ℝ τ z).det ≠ 0) (hz : z ∈ N) (a : Fin n) :
    fluxH d (X ∘ τ) a z =
      |(jacW τ z).det| * ∑ c, (jacW τ z)⁻¹ a c * fluxH d X c (τ z) := by
  have hA : IsUnit (jacW τ z).det := by
    rw [iv_det_jac]; exact isUnit_iff_ne_zero.2 (hdet z hz)
  have hg := gH_comp d hX.isOpen hX.smooth hN hτ hmaps hz
  have hvol : volH d (X ∘ τ) z = |(jacW τ z).det| * volH d X (τ z) := by
    unfold volH
    rw [hg, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      show (jacW τ z).det * (gH d X (τ z)).det * (jacW τ z).det =
        (jacW τ z).det ^ 2 * (gH d X (τ z)).det by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  unfold fluxH
  rw [hvol]
  simp only [muH_comp d hX hN hτ hmaps hdet hz]
  simp only [iv_vec hA hg]
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

theorem iv_sign (hDd : ContinuousAt (fun w => (jacW τ w).det) z) (h0 : (jacW τ z).det ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ w in nhds z, |(jacW τ w).det| = σ * (jacW τ w).det := by
  rcases lt_or_gt_of_ne h0 with h | h
  · refine ⟨-1, Or.inr rfl, ?_⟩
    filter_upwards [hDd.eventually (gt_mem_nhds h)] with w hw
    rw [abs_of_neg hw]; ring
  · refine ⟨1, Or.inl rfl, ?_⟩
    filter_upwards [hDd.eventually (lt_mem_nhds h)] with w hw
    rw [abs_of_pos hw]; ring

/-- The potential is invariant under reparametrization of the domain. -/
theorem potH_comp (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O)
    (hN : IsOpen N) (hτ : ContDiffOn ℝ ∞ τ N) (hmaps : ∀ z ∈ N, τ z ∈ Ω)
    (hdet : ∀ z ∈ N, (fderiv ℝ τ z).det ≠ 0) (hz : z ∈ N) :
    potH d (X ∘ τ) z = potH d X (τ z) := by
  have hU : IsUnit (jacW τ z).det := by
    rw [iv_det_jac]; exact isUnit_iff_ne_zero.2 (hdet z hz)
  have hD0 : (jacW τ z).det ≠ 0 := hU.ne_zero
  have hDc : ContinuousAt (fun w => (jacW τ w).det) z :=
    (iv_hasFDerivAt_det (f := fun w => jacW τ w) (iv_jac_hasFDerivAt hN hτ hz)).differentiableAt.continuousAt
  obtain ⟨σ, hσ, hsign⟩ := iv_sign hDc hD0
  have hF : ∀ c, DifferentiableAt ℝ (fluxH d X c) (τ z) := fun c =>
    iv_flux_diff hd hX hXO (hmaps z hz) c
  have heq : ∀ a, fluxH d (X ∘ τ) a =ᶠ[nhds z]
      fun w => σ * ∑ c, ((jacW τ w).det * (jacW τ w)⁻¹ a c) * fluxH d X c (τ w) := by
    intro a
    filter_upwards [hN.mem_nhds hz, hsign] with w hw hs
    rw [iv_flux_comp hd hX hN hτ hmaps hdet hw a, hs, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  have hsum : ∑ a, fderiv ℝ (fluxH d (X ∘ τ) a) z (ebn a) =
      σ * ((jacW τ z).det * ∑ c, fderiv ℝ (fluxH d X c) (τ z) (ebn c)) := by
    rw [← iv_div_comp_sigma hN hτ hz hU (fluxH d X) hF σ]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [(heq a).fderiv_eq]
  have hvol : volH d (X ∘ τ) z = |(jacW τ z).det| * volH d X (τ z) := by
    have hg := gH_comp d hX.isOpen hX.smooth hN hτ hmaps hz
    unfold volH
    rw [hg, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      show (jacW τ z).det * (gH d X (τ z)).det * (jacW τ z).det =
        (jacW τ z).det ^ 2 * (gH d X (τ z)).det by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have hvpos : 0 < volH d X (τ z) := by
    unfold volH
    exact Real.sqrt_pos.2 (iv_gH_posdef hd hX hXO (hmaps z hz)).det_pos
  have habs : |(jacW τ z).det| = σ * (jacW τ z).det := hsign.self_of_nhds
  have hpot : potH d X (τ z) =
      (volH d X (τ z))⁻¹ * ∑ c, fderiv ℝ (fluxH d X c) (τ z) (ebn c) := rfl
  have hpotY : potH d (X ∘ τ) z =
      (volH d (X ∘ τ) z)⁻¹ * ∑ a, fderiv ℝ (fluxH d (X ∘ τ) a) z (ebn a) := rfl
  rw [hpotY, hpot, hsum, hvol, habs]
  have hne : σ * (jacW τ z).det ≠ 0 := by rw [← habs]; exact abs_ne_zero.2 hD0
  have hσne : σ ≠ 0 := left_ne_zero_of_mul hne
  have hvne : volH d X (τ z) ≠ 0 := hvpos.ne'
  field_simp

theorem iv_vel_alg {A g' g : Matrix (Fin n) (Fin n) ℝ}
    (hk : ∀ c b', ∑ a, ∑ b, A c a * g'⁻¹ a b * A b' b = g⁻¹ c b') (u P : Fin n → ℝ) :
    ∑ a, ∑ b, (∑ c, A c a * u c) * g'⁻¹ a b * (∑ b', A b' b * P b') =
      ∑ c, ∑ b', u c * g⁻¹ c b' * P b' := by
  simp only [← hk, Finset.mul_sum, Finset.sum_mul]
  rw [iv_swap22, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b' _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The velocity is invariant under reparametrization of the domain. -/
theorem velH_comp (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O)
    (hN : IsOpen N) (hτ : ContDiffOn ℝ ∞ τ N) (hmaps : ∀ z ∈ N, τ z ∈ Ω)
    (hdet : ∀ z ∈ N, (fderiv ℝ τ z).det ≠ 0) (hz : z ∈ N) :
    velH d (X ∘ τ) z = velH d X (τ z) := by
  have hpd : DifferentiableAt ℝ (potH d X) (τ z) := iv_potH_diff hd hX hXO (hmaps z hz)
  have hA : IsUnit (jacW τ z).det := by
    rw [iv_det_jac]; exact isUnit_iff_ne_zero.2 (hdet z hz)
  have hg := gH_comp d hX.isOpen hX.smooth hN hτ hmaps hz
  have hk := iv_key hA hg
  have hpotev : potH d (X ∘ τ) =ᶠ[nhds z] potH d X ∘ τ := by
    filter_upwards [hN.mem_nhds hz] with w hw
    exact potH_comp hd hX hXO hN hτ hmaps hdet hw
  have hfd : ∀ b, fderiv ℝ (potH d (X ∘ τ)) z (ebn b) =
      ∑ b', jacW τ z b' b * fderiv ℝ (potH d X) (τ z) (ebn b') := by
    intro b
    rw [hpotev.fderiv_eq, fderiv_comp z hpd (iv_diff hN hτ hz)]
    show fderiv ℝ (potH d X) (τ z) (fderiv ℝ τ z (ebn b)) = _
    rw [iv_lin_expand (fderiv ℝ (potH d X)  (τ z)) (fderiv ℝ τ z (ebn b))]
    simp [jacW, mul_comm]
  ext i
  unfold velH
  simp only [PiLp.toLp_apply, Function.comp_apply, hfd, dXi_comp hX.isOpen hX.smooth hN hτ hmaps hz]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iv_vel_alg hk (fun c => dXi X (τ z) c k) (fun b => fderiv ℝ (potH d X) (τ z) (ebn b))]

/-- info: 'CWFlow.AK.iv_div_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms iv_div_comp

/-- info: 'CWFlow.AK.iv_flux_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms iv_flux_diff

/-- info: 'CWFlow.AK.iv_potH_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms iv_potH_diff

/-- info: 'CWFlow.AK.potH_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms potH_comp

/-- info: 'CWFlow.AK.velH_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms velH_comp

end potential

end CWFlow.AK
