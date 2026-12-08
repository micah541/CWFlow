import CWFlow.Angle.Lagr
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Tier 4(b): local existence of the Lagrangian angle

For a smooth Lagrangian immersion `X : Ω → ℂⁿ` and `x₀ ∈ Ω` there are an open `U ∋ x₀` and a smooth
`θ : ℝⁿ → ℝ` with `det_ℂ(∂X) = e^{iθ} √det g` on `U` (`exists_local_angle`). The proof: `|det_ℂ(∂X)| = √det g`
(`norm_detD`), so `u = det_ℂ(∂X)/√det g` is a smooth map to the unit circle; near `x₀` the quotient
`u / u(x₀)` stays in the slit plane, where `log` is smooth, and `θ = Im log (u/u(x₀)) + arg u(x₀)`.
-/

open scoped ContDiff Matrix Topology RealInnerProductSpace ComplexConjugate

open CWFlow CWFlow.Extension

namespace CWFlow.Angle

variable {n : ℕ} {X : EuclideanSpace ℝ (Fin n) → Vn n} {x : EuclideanSpace ℝ (Fin n)}
  {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- `|det_ℂ(∂X)| = √det g` for a Lagrangian immersion. -/
theorem norm_detD (hlag : ∀ u w, ⟪Jn n (fderiv ℝ X x u), fderiv ℝ X x w⟫ = 0) :
    ‖detD X x‖ = volX X x := by
  have h := congrArg Matrix.det (Dmat_conjTranspose_mul hlag)
  rw [Matrix.det_mul, Matrix.det_conjTranspose, ← RingHom.map_det] at h
  have h2 : (Complex.normSq (detD X x) : ℂ) = ((gX X x).det : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self]
    simpa [detD] using h
  have h3 : Complex.normSq (detD X x) = (gX X x).det := by exact_mod_cast h2
  rw [Complex.norm_def, h3]
  rfl

theorem contDiffOn_detD (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ ∞ X Ω) :
    ContDiffOn ℝ ∞ (detD X) Ω := by
  have hent : ∀ i a : Fin n, ContDiffOn ℝ ∞ (fun x => dX X x a i) Ω := fun i a =>
    ((EuclideanSpace.proj i : Vn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp_contDiffOn
      (contDiffOn_dX hΩ hX a)
  exact (contDiff_det_complex (n := n)).comp_contDiffOn (f := fun x i a => dX X x a i)
    (contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun a => hent i a)

theorem exists_local_angle (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ ∞ X Ω)
    (hinj : ∀ x ∈ Ω, Function.Injective (fderiv ℝ X x))
    (hlag : ∀ x ∈ Ω, ∀ u w, ⟪Jn n (fderiv ℝ X x u), fderiv ℝ X x w⟫ = 0) (hx₀ : x ∈ Ω) :
    ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧
      ∃ θ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ θ U ∧ IsAngle X θ U := by
  have hvpos : ∀ y ∈ Ω, 0 < volX X y := fun y hy => volX_pos (hinj y hy)
  have hvc : ContDiffOn ℝ ∞ (fun y => (volX X y : ℂ)) Ω :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_volX hΩ hX hinj)
  have hu : ContDiffOn ℝ ∞ (fun y => detD X y / (volX X y : ℂ)) Ω := by
    have h0 : ∀ y ∈ Ω, (volX X y : ℂ) ≠ 0 := fun y hy => by exact_mod_cast (hvpos y hy).ne'
    have := (contDiffOn_detD hΩ hX).mul (hvc.inv h0)
    simpa [div_eq_mul_inv] using this
  have hnorm : ∀ y ∈ Ω, ‖detD X y / (volX X y : ℂ)‖ = 1 := fun y hy => by
    rw [norm_div, norm_detD (hlag y hy), Complex.norm_real, Real.norm_of_nonneg (hvpos y hy).le,
      div_self (hvpos y hy).ne']
  set u₀ : ℂ := detD X x / (volX X x : ℂ) with hu₀
  set w : EuclideanSpace ℝ (Fin n) → ℂ := fun y => detD X y / (volX X y : ℂ) * conj u₀ with hw
  have hwc : ContDiffOn ℝ ∞ w Ω := hu.mul contDiffOn_const
  have hw0 : w x = 1 := by
    simp only [hw]
    rw [← hu₀, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm x hx₀]
    simp
  set U : Set (EuclideanSpace ℝ (Fin n)) := Ω ∩ {y | w y ∈ Complex.slitPlane} with hU
  have hUo : IsOpen U :=
    hwc.continuousOn.isOpen_inter_preimage hΩ Complex.isOpen_slitPlane
  have hxU : x ∈ U := ⟨hx₀, by show w x ∈ Complex.slitPlane; rw [hw0]; exact Complex.one_mem_slitPlane⟩
  have hlogc : ContDiffOn ℝ ∞ (fun y => Complex.log (w y)) U := by
    intro y hy
    have hy' : w y ∈ Complex.slitPlane := hy.2
    have h0 : ContDiffAt ℂ ∞ Complex.log (w y) := (analyticAt_clog hy').contDiffAt
    have h1 : ContDiffAt ℝ ∞ Complex.log (w y) := h0.restrict_scalars ℝ
    exact (h1.comp_contDiffWithinAt y ((hwc.mono Set.inter_subset_left) y hy))
  refine ⟨U, hUo, hxU, Set.inter_subset_left, fun y => (Complex.log (w y)).im + Complex.arg u₀,
    ?_, ?_⟩
  · exact (Complex.imCLM.contDiff.comp_contDiffOn hlogc).add contDiffOn_const
  · intro y hy
    have hyΩ : y ∈ Ω := hy.1
    have hwy : ‖w y‖ = 1 := by
      simp only [hw, norm_mul, hnorm y hyΩ, Complex.norm_conj, hu₀, hnorm x hx₀, mul_one]
    have hw0' : w y ≠ 0 := fun h => by simp [h] at hwy
    have hlogim : (Complex.log (w y)).im = Complex.arg (w y) := Complex.log_im _
    have e1 : Complex.exp (((Complex.log (w y)).im : ℂ) * Complex.I) = w y := by
      rw [hlogim]
      have := Complex.norm_mul_exp_arg_mul_I (w y)
      rw [hwy] at this
      simpa using this
    have e2 : Complex.exp ((Complex.arg u₀ : ℂ) * Complex.I) = u₀ := by
      have := Complex.norm_mul_exp_arg_mul_I u₀
      rw [hu₀, hnorm x hx₀] at this
      simpa [hu₀] using this
    have hvne : (volX X y : ℂ) ≠ 0 := by exact_mod_cast (hvpos y hyΩ).ne'
    show detD X y = Complex.exp ((((Complex.log (w y)).im + Complex.arg u₀ : ℝ) : ℂ) *
      Complex.I) * (volX X y : ℂ)
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, e1, e2]
    simp only [hw]
    have hc : conj u₀ * u₀ = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu₀, hnorm x hx₀]; simp
    calc detD X y = detD X y / (volX X y : ℂ) * (conj u₀ * u₀) * (volX X y : ℂ) := by
          rw [hc]; field_simp
      _ = _ := by ring

/-- info: 'CWFlow.Angle.exists_local_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_local_angle

end CWFlow.Angle
