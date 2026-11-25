import CWFlow.Hairclip.Gauge.Defs

/-!
# Curve diffusion in cylinder units (WP-6)

`IsCDF` is invariant under rigid motions and the parabolic scaling `(t, z) ↦ ((t − ta)/L⁴, z/L)`:
`IsCDF I γ → IsCDF {τ | ta + L⁴τ ∈ I} (stdCurve γ C ta)` (`isCDF_stdCurve`). This is the "scaling of (G)" step of
Prop. O3 (`author_items.tex` l.143; `lemmaO_v32.tex` §1(c)), done on the curve before passing to the graph.
-/

open Set Filter Topology Real CWFlow.Curve
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace CWFlow.Hairclip.Gauge

section Affine

variable {c : ℝ → ℂ} (z0 m : ℂ)

theorem deriv_affine (hc : Differentiable ℝ c) (θ : ℝ) :
    deriv (fun θ => (c θ - z0) * m) θ = deriv c θ * m :=
  (((hc θ).hasDerivAt.sub_const z0).mul_const m).deriv

theorem dS_affine (hc : Differentiable ℝ c) (f : ℝ → ℝ) (θ : ℝ) :
    dS (fun θ => (c θ - z0) * m) f θ = dS c f θ / ‖m‖ := by
  unfold dS
  rw [deriv_affine z0 m hc, norm_mul, div_div]

theorem curv_affine (hc : ContDiff ℝ ∞ c) (hreg : ∀ θ, deriv c θ ≠ 0) {m : ℂ} (hm : m ≠ 0) (θ : ℝ) :
    curv (fun θ => (c θ - z0) * m) θ = curv c θ / ‖m‖ := by
  have hd : Differentiable ℝ c := hc.differentiable (by simp)
  have hd1 : Differentiable ℝ (deriv c) := (contDiff_infty_iff_deriv.mp hc).2.differentiable (by simp)
  have e1 : deriv (fun θ => (c θ - z0) * m) = fun θ => deriv c θ * m := funext (deriv_affine z0 m hd)
  have e2 : deriv (fun θ => deriv c θ * m) θ = deriv (deriv c) θ * m := ((hd1 θ).hasDerivAt.mul_const m).deriv
  unfold curv
  rw [e1, e2]
  have hn : ‖m‖ ≠ 0 := norm_ne_zero_iff.2 hm
  have hv : ‖deriv c θ‖ ≠ 0 := norm_ne_zero_iff.2 (hreg θ)
  have key : ⟪deriv (deriv c) θ * m, Complex.I * (deriv c θ * m)⟫ =
      ‖m‖ ^ 2 * ⟪deriv (deriv c) θ, Complex.I * deriv c θ⟫ := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [key, norm_mul, mul_pow]
  field_simp

/-- `κ_ss` of the moved curve: `∂_s∂_sκ ↦ ∂_s∂_sκ / ‖m‖³`. -/
theorem kss_affine (hc : ContDiff ℝ ∞ c) (hreg : ∀ θ, deriv c θ ≠ 0) {m : ℂ} (hm : m ≠ 0) (θ : ℝ) :
    dS (fun θ => (c θ - z0) * m) (dS (fun θ => (c θ - z0) * m) (curv (fun θ => (c θ - z0) * m))) θ =
      dS c (dS c (curv c)) θ / ‖m‖ ^ 3 := by
  have hd : Differentiable ℝ c := hc.differentiable (by simp)
  have e1 : curv (fun θ => (c θ - z0) * m) = fun θ => curv c θ / ‖m‖ := funext (curv_affine z0 hc hreg hm)
  have e2 : dS (fun θ => (c θ - z0) * m) (fun θ => curv c θ / ‖m‖) = fun θ => dS c (curv c) θ / ‖m‖ ^ 2 := by
    funext θ
    rw [dS_affine z0 m hd]
    unfold dS
    rw [deriv_div_const]
    ring
  have e3 : dS (fun θ => (c θ - z0) * m) (fun θ => dS c (curv c) θ / ‖m‖ ^ 2) θ =
      dS c (dS c (curv c)) θ / ‖m‖ ^ 3 := by
    rw [dS_affine z0 m hd]
    unfold dS
    rw [deriv_div_const]
    ring
  rw [e1, e2, e3]

end Affine

variable {I : Set ℝ} {γ : ℝ × ℝ → ℂ} (C : Cyl) (ta : ℝ)

/-- The multiplier `ē / L`. -/
theorem norm_mult : ‖(starRingEnd ℂ) C.e / (C.L : ℂ)‖ = C.L⁻¹ := by
  rw [norm_div, Complex.norm_conj, C.norm_e, Complex.norm_real, Real.norm_of_nonneg C.L_pos.le, one_div]

theorem mult_ne_zero : (starRingEnd ℂ) C.e / (C.L : ℂ) ≠ 0 := by
  intro h
  have := norm_mult C
  rw [h, norm_zero] at this
  exact (inv_pos.2 C.L_pos).ne this

theorem stdCurve_slice (τ : ℝ) :
    (fun θ => stdCurve γ C ta (τ, θ)) =
      fun θ => ((fun x => γ (ta + C.L ^ 4 * τ, x)) θ - C.z0) * ((starRingEnd ℂ) C.e / (C.L : ℂ)) := by
  funext θ
  simp only [stdCurve, mul_div_assoc]

/-- **Cylinder units.** A curve diffusion flow in cylinder units is a curve diffusion flow. -/
theorem isCDF_stdCurve (h : IsCDF I γ) : IsCDF {τ | ta + C.L ^ 4 * τ ∈ I} (stdCurve γ C ta) := by
  have hL4 : 0 < C.L ^ 4 := pow_pos C.L_pos 4
  set m : ℂ := (starRingEnd ℂ) C.e / (C.L : ℂ) with hm
  have hm0 : m ≠ 0 := mult_ne_zero C
  have hcont : Continuous fun τ : ℝ => ta + C.L ^ 4 * τ := by fun_prop
  refine ⟨h.isOpen.preimage hcont, ?_, ?_, ?_, ?_⟩
  · -- smoothness
    have hA : ContDiff ℝ ∞ fun q : ℝ × ℝ => (ta + C.L ^ 4 * q.1, q.2) := by fun_prop
    have hmaps : MapsTo (fun q : ℝ × ℝ => (ta + C.L ^ 4 * q.1, q.2))
        ({τ | ta + C.L ^ 4 * τ ∈ I} ×ˢ univ) (I ×ˢ univ) := fun q hq => ⟨hq.1, trivial⟩
    have := h.smooth.comp hA.contDiffOn hmaps
    have h2 := (this.sub (contDiffOn_const (c := C.z0))).mul (contDiffOn_const (c := m))
    refine h2.congr fun q _ => ?_
    simp only [stdCurve, Function.comp, hm, mul_div_assoc]
  · intro t θ
    simp only [stdCurve, h.periodic]
  · intro τ hτ θ
    rw [stdCurve_slice]
    rw [deriv_affine C.z0 m ((h.slice_contDiff hτ).differentiable (by simp))]
    exact mul_ne_zero (h.reg _ hτ θ) hm0
  · intro τ hτ θ
    set t := ta + C.L ^ 4 * τ
    set c := fun x => γ (t, x) with hcdef
    have hc : ContDiff ℝ ∞ c := h.slice_contDiff hτ
    have hreg : ∀ θ, deriv c θ ≠ 0 := h.reg t hτ
    have hcd : Differentiable ℝ c := hc.differentiable (by simp)
    -- the time derivative
    have hv := h.vel t hτ θ
    have hlin : HasDerivAt (fun s : ℝ => ta + C.L ^ 4 * s) (C.L ^ 4) τ := by
      simpa using ((hasDerivAt_id τ).const_mul (C.L ^ 4)).const_add ta
    have hcomp := ((hv.scomp τ hlin).sub_const C.z0).mul_const m
    rw [stdCurve_slice, kss_affine C.z0 hc hreg hm0, deriv_affine C.z0 m hcd, norm_mul, norm_mult]
    have hfun : (fun s => stdCurve γ C ta (s, θ)) =
        fun s => (((fun s => γ (s, θ)) ∘ (fun s : ℝ => ta + C.L ^ 4 * s)) s - C.z0) * m := by
      funext s
      simp only [stdCurve, Function.comp, hm, mul_div_assoc]
    rw [hfun]
    refine hcomp.congr_deriv ?_
    simp only [← hcdef]
    have hL : (C.L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 C.L_pos.ne'
    have hn : (‖deriv c θ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hreg θ))
    rw [Complex.real_smul]
    push_cast
    field_simp

end CWFlow.Hairclip.Gauge
