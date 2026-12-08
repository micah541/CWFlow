import CWFlow.Extension.VolEvol
import CWFlow.Extension.ImmPot
import CWFlow.Angle.LapAlg

/-!
# The Laplace–Beltrami operator in coordinates and `div(J∇f) = Δ f`-type identity

`lapX X φ x = g^{ab}(∂_a∂_b φ − Γ^e_{ab} ∂_e φ)`. For a Lagrangian immersion with velocity
`velX = J∇f`, `f = potX`:
`Σ g^{ab} ⟪J ∂_b X, ∂_a (velX)⟫ = lapX X f` (`sum_inner_fderiv_velX_eq_lapX`).
-/

open scoped ContDiff Matrix Topology RealInnerProductSpace

open CWFlow CWFlow.Extension

namespace CWFlow.Angle

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {J : V →L[ℝ] V}
  {X : EuclideanSpace ℝ (Fin n) → V} {x : EuclideanSpace ℝ (Fin n)}
  {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- The Laplace–Beltrami operator of the induced metric of `X`, in coordinates (Hessian form). -/
noncomputable def lapX (X : EuclideanSpace ℝ (Fin n) → V) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ a, ∑ b, (gX X x)⁻¹ a b * (fderiv ℝ (fderiv ℝ φ) x (eb a) (eb b) -
    ∑ e, gamX X x ![a, b, e] * fderiv ℝ φ x (eb e))

theorem hasFDerivAt_fderiv_apply {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiffAt ℝ ∞ φ x)
    (b : Fin n) :
    HasFDerivAt (fun y => fderiv ℝ φ y (eb b))
      ((ContinuousLinearMap.apply ℝ ℝ (eb b)).comp (fderiv ℝ (fderiv ℝ φ) x)) x :=
  (ContinuousLinearMap.apply ℝ ℝ (eb b)).hasFDerivAt.comp x (ip_diff_fderiv hφ).hasFDerivAt

theorem fderiv_fderiv_apply {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiffAt ℝ ∞ φ x)
    (a b : Fin n) :
    fderiv ℝ (fun y => fderiv ℝ φ y (eb b)) x (eb a) = fderiv ℝ (fderiv ℝ φ) x (eb a) (eb b) := by
  rw [(hasFDerivAt_fderiv_apply hφ b).fderiv]
  rfl

/-- `∂_a (velX)` in coordinates, with `f_{a'} = g^{a'b} ∂_b potX`. -/
theorem fderiv_velX_apply (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ ∞ X Ω)
    (hinj : ∀ x ∈ Ω, Function.Injective (fderiv ℝ X x)) (hx : x ∈ Ω) (a : Fin n) :
    fderiv ℝ (velX J X) x (eb a) =
      ∑ a', ((∑ b, (gX X x)⁻¹ a' b * fderiv ℝ (potX J X) x (eb b)) • J (ddX X x a a') +
        fderiv ℝ (fun y => ∑ b, (gX X y)⁻¹ a' b * fderiv ℝ (potX J X) y (eb b)) x (eb a) •
          J (dX X x a')) := by
  have hXa := ip_contDiffAt hΩ hX hx
  have hp : ContDiffOn ℝ ∞ (potX J X) Ω := vv_contDiffOn_potX hΩ hX hinj
  have hpa : ContDiffAt ℝ ∞ (potX J X) x := hp.contDiffAt (hΩ.mem_nhds hx)
  have hdp : ∀ b, DifferentiableAt ℝ (fun y => fderiv ℝ (potX J X) y (eb b)) x := fun b =>
    (hasFDerivAt_fderiv_apply hpa b).differentiableAt
  set f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun a' y => ∑ b, (gX X y)⁻¹ a' b * fderiv ℝ (potX J X) y (eb b) with hfdef
  have hf : ∀ a', DifferentiableAt ℝ (f a') x := fun a' =>
    DifferentiableAt.fun_sum fun b _ => (ip_diffAt_ginv hΩ hX hinj hx a' b).mul (hdp b)
  have hvel : velX J X = fun y => ∑ a', f a' y • J (dX X y a') := by
    funext y
    unfold velX
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_smul]
  have hH : HasFDerivAt (velX J X)
      (∑ a', (f a' x • J.comp ((ContinuousLinearMap.apply ℝ V (eb a')).comp
          (fderiv ℝ (fderiv ℝ X) x)) +
        (fderiv ℝ (f a') x).smulRight (J (dX X x a')))) x := by
    rw [hvel]
    exact HasFDerivAt.fun_sum fun a' _ =>
      (hf a').hasFDerivAt.smul (J.hasFDerivAt.comp x (ip_hasFDerivAt_dX hXa a'))
  rw [hH.fderiv]
  simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply]
  rfl

/-- `Σ g^{ab} ⟪J ∂_b X, ∂_a (J ∇ potX)⟫ = Δ potX`. -/
theorem sum_inner_fderiv_velX_eq_lapX (hJi : ∀ u v : V, ⟪J u, J v⟫ = ⟪u, v⟫)
    (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ ∞ X Ω)
    (hinj : ∀ x ∈ Ω, Function.Injective (fderiv ℝ X x)) (hx : x ∈ Ω) :
    ∑ a, ∑ b, (gX X x)⁻¹ a b * ⟪J (dX X x b), fderiv ℝ (velX J X) x (eb a)⟫ =
      lapX X (potX J X) x := by
  have hXa := ip_contDiffAt hΩ hX hx
  have hp : ContDiffOn ℝ ∞ (potX J X) Ω := vv_contDiffOn_potX hΩ hX hinj
  have hpa : ContDiffAt ℝ ∞ (potX J X) x := hp.contDiffAt (hΩ.mem_nhds hx)
  have hdp : ∀ b, DifferentiableAt ℝ (fun y => fderiv ℝ (potX J X) y (eb b)) x := fun b =>
    (hasFDerivAt_fderiv_apply hpa b).differentiableAt
  set φ : Fin n → ℝ := fun b => fderiv ℝ (potX J X) x (eb b) with hφ
  set H : Fin n → Fin n → ℝ := fun a b => fderiv ℝ (fderiv ℝ (potX J X)) x (eb a) (eb b) with hH
  -- derivative of `f_{a'}`
  have hdf : ∀ a a', fderiv ℝ (fun y => ∑ b, (gX X y)⁻¹ a' b * fderiv ℝ (potX J X) y (eb b)) x
      (eb a) = ∑ b, (-(∑ e, ((gX X x)⁻¹ a' e * gamX X x ![a, e, b] +
        (gX X x)⁻¹ b e * gamX X x ![a, e, a'])) * φ b + (gX X x)⁻¹ a' b * H a b) := by
    intro a a'
    have hd : HasFDerivAt (fun y => ∑ b, (gX X y)⁻¹ a' b * fderiv ℝ (potX J X) y (eb b))
        (∑ b, ((gX X x)⁻¹ a' b • fderiv ℝ (fun y => fderiv ℝ (potX J X) y (eb b)) x +
          fderiv ℝ (potX J X) x (eb b) • fderiv ℝ (fun y => (gX X y)⁻¹ a' b) x)) x :=
      HasFDerivAt.fun_sum fun b _ =>
        ((ip_diffAt_ginv hΩ hX hinj hx a' b).hasFDerivAt).fun_mul (hdp b).hasFDerivAt
    rw [hd.fderiv]
    simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [fderiv_fderiv_apply hpa a b, fderiv_gX_inv hΩ hX hinj hx a' b a]
    simp only [hφ, hH]
    ring
  have hterm : ∀ a b, (gX X x)⁻¹ a b * ⟪J (dX X x b), fderiv ℝ (velX J X) x (eb a)⟫ =
      (gX X x)⁻¹ a b * (∑ a', (∑ b', (gX X x)⁻¹ a' b' * φ b') * ⟪dX X x b, ddX X x a a'⟫ +
        ∑ a', fderiv ℝ (fun y => ∑ b', (gX X y)⁻¹ a' b' * fderiv ℝ (potX J X) y (eb b')) x
          (eb a) * gX X x b a') := by
    intro a b
    rw [fderiv_velX_apply hΩ hX hinj hx a, inner_sum]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [inner_add_right, inner_smul_right, inner_smul_right, hJi, hJi]
    rfl
  have hgi : ∀ a b, (gX X x)⁻¹ a b = (gX X x)⁻¹ b a := fun a b => ip_ginv_symm a b
  set F : Fin n → ℝ := fun a' => ∑ b', (gX X x)⁻¹ a' b' * φ b' with hF
  set d : Fin n → Fin n → ℝ := fun a a' =>
    fderiv ℝ (fun y => ∑ b', (gX X y)⁻¹ a' b' * fderiv ℝ (potX J X) y (eb b')) x (eb a) with hd
  simp only [hterm]
  simp only [mul_add, Finset.sum_add_distrib]
  have hP : ∑ a, ∑ b, (gX X x)⁻¹ a b * ∑ a', F a' * ⟪dX X x b, ddX X x a a'⟫ =
      ∑ a', F a' * ∑ a, gamX X x ![a, a', a] := by
    calc ∑ a, ∑ b, (gX X x)⁻¹ a b * ∑ a', F a' * ⟪dX X x b, ddX X x a a'⟫
        = ∑ a, ∑ a', ∑ b, (gX X x)⁻¹ a b * (F a' * ⟪dX X x b, ddX X x a a'⟫) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ a', ∑ a, ∑ b, (gX X x)⁻¹ a b * (F a' * ⟪dX X x b, ddX X x a a'⟫) := Finset.sum_comm
      _ = ∑ a', F a' * ∑ a, gamX X x ![a, a', a] := by
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [ip_gamX_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [real_inner_comm]
          ring
  have hQ : ∑ a, ∑ b, (gX X x)⁻¹ a b * ∑ a', d a a' * gX X x b a' = ∑ a, d a a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    calc ∑ b, (gX X x)⁻¹ a b * ∑ a', d a a' * gX X x b a'
        = ∑ a', d a a' * ∑ b, (gX X x)⁻¹ a b * gX X x b a' := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b _ => ?_
          ring
      _ = d a a := by
          simp only [ip_gi_g (hinj x hx), mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
            Finset.mem_univ, if_true]
  rw [hP, hQ]
  have hdd : ∀ a, d a a = ∑ b, (-(∑ e, ((gX X x)⁻¹ a e * gamX X x ![a, e, b] +
        (gX X x)⁻¹ b e * gamX X x ![a, e, a])) * φ b + (gX X x)⁻¹ a b * H a b) :=
    fun a => hdf a a
  simp only [hdd]
  exact lap_alg (fun a b => (gX X x)⁻¹ a b) hgi (fun a e b => gamX X x ![a, e, b]) φ H

/-- info: 'CWFlow.Angle.sum_inner_fderiv_velX_eq_lapX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sum_inner_fderiv_velX_eq_lapX

end CWFlow.Angle
