import CWFlow.AK.Defs
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Invariance of the geometry of an immersion: shared calculus

Shared lemmas for `CWFlow/AK/InvarianceDomain.lean` (reparametrization of the domain, blueprint Lemma
`lem:inv`(i)) and `CWFlow/AK/InvarianceTarget.lean` (change of target, `lem:inv`(ii)):
the matrix `jacW T y` of the derivative of `T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι'`, the
second-derivative array `d2W`, expansion of linear maps in the coordinate basis, the second derivative
of a composition, and the derivative of a component function.
-/

open scoped ContDiff Matrix Topology

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
variable {ι' : Type*} [Fintype ι'] [DecidableEq ι']

/-- The Jacobian matrix of `T` at `y`: `jacW T y j i = ∂_i T^j(y)`. -/
noncomputable def jacW (T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι') (y : EuclideanSpace ℝ ι) :
    Matrix ι' ι ℝ :=
  fun j i => fderiv ℝ T y (ebW i) j

/-- The second derivative array `∂_p ∂_q T^j (y) = D²T(e_p, e_q)^j`. -/
noncomputable def d2W (T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι') (y : EuclideanSpace ℝ ι)
    (p q : ι) (j : ι') : ℝ :=
  fderiv ℝ (fderiv ℝ T) y (ebW p) (ebW q) j

theorem iv_expand (w : EuclideanSpace ℝ ι) : w = ∑ j, w j • ebW j := by
  ext i
  simp [ebW, Pi.single_apply]

theorem iv_lin_expand {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : EuclideanSpace ℝ ι →L[ℝ] F) (v : EuclideanSpace ℝ ι) :
    L v = ∑ i, v i • L (ebW i) := by
  conv_lhs => rw [iv_expand v]
  simp [map_sum, map_smul]

/-- `DT v` in components. -/
theorem iv_jac_apply (T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι') (y : EuclideanSpace ℝ ι)
    (v : EuclideanSpace ℝ ι) (j : ι') : fderiv ℝ T y v j = ∑ i, jacW T y j i * v i := by
  rw [iv_lin_expand (fderiv ℝ T y) v]
  simp [jacW, mul_comm]

/-- `D²T(u, v)` in components. -/
theorem iv_d2_apply (T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι') (y : EuclideanSpace ℝ ι)
    (u v : EuclideanSpace ℝ ι) (j : ι') :
    fderiv ℝ (fderiv ℝ T) y u v j = ∑ p, ∑ q, u p * v q * d2W T y p q j := by
  have h1 : fderiv ℝ (fderiv ℝ T) y u v = ∑ p, u p • fderiv ℝ (fderiv ℝ T) y (ebW p) v := by
    have := iv_lin_expand (fderiv ℝ (fderiv ℝ T) y) u
    rw [this]; simp [ContinuousLinearMap.sum_apply]
  rw [h1]
  simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [iv_lin_expand (fderiv ℝ (fderiv ℝ T) y (ebW p)) v]
  simp [d2W, Finset.mul_sum, mul_assoc]

theorem iv_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EuclideanSpace ℝ ι} {y : E} (hf : DifferentiableAt ℝ f y) (v : E) (r : ι) :
    fderiv ℝ (fun y' => f y' r) y v = fderiv ℝ f y v r := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) r).hasFDerivAt.comp y hf.hasFDerivAt
  have h2 : fderiv ℝ (fun y' => f y' r) y = (EuclideanSpace.proj (𝕜 := ℝ) r).comp (fderiv ℝ f y) :=
    h.fderiv
  rw [h2]; rfl

theorem iv_one_add_one_le : (1 : WithTop ℕ∞) + 1 ≤ ∞ := by
  rw [one_add_one_eq_two]; exact WithTop.coe_le_coe.2 le_top

theorem iv_diff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {s : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {y : E}
    (hy : y ∈ s) : DifferentiableAt ℝ f y :=
  (hf.contDiffAt (hs.mem_nhds hy)).differentiableAt (by simp)

theorem iv_diff2 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {s : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {y : E}
    (hy : y ∈ s) : DifferentiableAt ℝ (fderiv ℝ f) y :=
  ((hf.contDiffAt (hs.mem_nhds hy)).fderiv_right (m := 1) iv_one_add_one_le).differentiableAt
    (by simp)

theorem iv_fcomp_ev {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : F → G} {g : E → F}
    {s : Set F} {t : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (ht : IsOpen t)
    (hg : ContDiffOn ℝ ∞ g t) (hmaps : ∀ z ∈ t, g z ∈ s) {z : E} (hz : z ∈ t) :
    fderiv ℝ (f ∘ g) =ᶠ[𝓝 z] fun w => (fderiv ℝ f (g w)).comp (fderiv ℝ g w) := by
  filter_upwards [ht.mem_nhds hz] with w hw
  exact fderiv_comp w (iv_diff hs hf (hmaps w hw)) (iv_diff ht hg hw)

theorem iv_fcomp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : F → G} {g : E → F}
    {s : Set F} {t : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (ht : IsOpen t)
    (hg : ContDiffOn ℝ ∞ g t) (hmaps : ∀ z ∈ t, g z ∈ s) {z : E} (hz : z ∈ t) (v : E) :
    fderiv ℝ (f ∘ g) z v = fderiv ℝ f (g z) (fderiv ℝ g z v) := by
  rw [(iv_fcomp_ev hs hf ht hg hmaps hz).self_of_nhds]
  rfl

/-- `D²(f ∘ g)(a, c) = D²f(Dg a, Dg c) + Df(D²g(a, c))`. -/
theorem iv_fd2_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : F → G} {g : E → F}
    {s : Set F} {t : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (ht : IsOpen t)
    (hg : ContDiffOn ℝ ∞ g t) (hmaps : ∀ z ∈ t, g z ∈ s) {z : E} (hz : z ∈ t) (a c : E) :
    fderiv ℝ (fderiv ℝ (f ∘ g)) z a c =
      fderiv ℝ (fderiv ℝ f) (g z) (fderiv ℝ g z a) (fderiv ℝ g z c) +
        fderiv ℝ f (g z) (fderiv ℝ (fderiv ℝ g) z a c) := by
  have hτd := iv_diff ht hg hz
  have hDX := iv_diff2 hs hf (hmaps z hz)
  have hDτ := iv_diff2 ht hg hz
  have hA := hDX.hasFDerivAt.comp z hτd.hasFDerivAt
  have h : HasFDerivAt (fun w => (fderiv ℝ f (g w)).comp (fderiv ℝ g w)) _ z :=
    hA.clm_comp hDτ.hasFDerivAt
  rw [(iv_fcomp_ev hs hf ht hg hmaps hz).fderiv_eq, h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
  abel

/-- The entries of the Jacobian matrix are differentiable, with derivative `d2W`. -/
theorem iv_pd_jac {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι'} {O : Set (EuclideanSpace ℝ ι)}
    (hO : IsOpen O) (hT : ContDiffOn ℝ ∞ T O) {y : EuclideanSpace ℝ ι} (hy : y ∈ O) (i p : ι)
    (r : ι') :
    DifferentiableAt ℝ (fun y' => jacW T y' r p) y ∧
      fderiv ℝ (fun y' => jacW T y' r p) y (ebW i) = d2W T y i p r := by
  have hD := iv_diff2 hO hT hy
  have h1 : DifferentiableAt ℝ (fun y' => fderiv ℝ T y' (ebW p)) y :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι') (ebW p)).differentiableAt.comp y hD
  refine ⟨(EuclideanSpace.proj (𝕜 := ℝ) r).differentiableAt.comp y h1, ?_⟩
  show fderiv ℝ (fun y' => fderiv ℝ T y' (ebW p) r) y (ebW i) = _
  rw [iv_fderiv_apply h1]
  have h2 := (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι') (ebW p)).hasFDerivAt.comp y
    hD.hasFDerivAt
  have h3 : fderiv ℝ (fun y' => fderiv ℝ T y' (ebW p)) y =
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι') (ebW p)).comp (fderiv ℝ (fderiv ℝ T) y) :=
    h2.fderiv
  rw [h3]; rfl

/-- Symmetry of the second derivative. -/
theorem iv_d2_symm {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι'} {O : Set (EuclideanSpace ℝ ι)}
    (hO : IsOpen O) (hT : ContDiffOn ℝ ∞ T O) {y : EuclideanSpace ℝ ι} (hy : y ∈ O) (p q : ι)
    (j : ι') : d2W T y p q j = d2W T y q p j := by
  have h := (hT.contDiffAt (hO.mem_nhds hy)).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField, ← one_add_one_eq_two]; exact iv_one_add_one_le)
  unfold d2W
  rw [h (ebW p) (ebW q)]

end CWFlow.AK
