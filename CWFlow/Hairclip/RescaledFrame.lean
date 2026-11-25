import CWFlow.Hairclip.RescaledFrameStatement

/-!
# WP-14, proof: the rescaled frame equation

Proof of `rescaledFrame_statement` (`RescaledFrameStatement.lean`). Steps:

1. scaling of a fixed curve: for `c′ = (c − x)/ℓ`, `ℓ > 0`, `x ∈ ℝ`: `c′_θ = c_θ/ℓ`, `κ[c′] = ℓ κ[c]`,
   `∂_s[c′] = ℓ ∂_s[c]`, so `κ_ss[c′] = ℓ³ κ_ss[c]`, and `ν[c′] = ν[c]` (no smoothness needed: all identities hold for
   `deriv` unconditionally);
2. chain and quotient rule in `τ`: `Γ_τ = λ³ γ_t + b + (¼ − a)Γ`, with `γ_t = −κ_ss[γ] N` (`IsCDF.vel`);
3. the normal component, using `|ν| = 1` (regularity `IsCDF.reg`).
-/

namespace CWFlow.Hairclip

open CWFlow.Curve
open scoped RealInnerProductSpace

section Scaling

variable (c : ℝ → ℂ) (x ℓ : ℝ)

theorem deriv_rescale : deriv (fun θ => (c θ - (x : ℂ)) / (ℓ : ℂ)) = fun θ => deriv c θ / (ℓ : ℂ) := by
  funext θ
  rw [deriv_div_const, deriv_sub_const]

variable {ℓ} (hℓ : 0 < ℓ)
include hℓ

theorem norm_deriv_rescale (θ : ℝ) :
    ‖deriv (fun θ => (c θ - (x : ℂ)) / (ℓ : ℂ)) θ‖ = ‖deriv c θ‖ / ℓ := by
  rw [deriv_rescale, norm_div, Complex.norm_real, Real.norm_of_nonneg hℓ.le]

theorem curv_rescale : curv (fun θ => (c θ - (x : ℂ)) / (ℓ : ℂ)) = fun θ => ℓ * curv c θ := by
  funext θ
  have h2 : deriv (deriv (fun θ => (c θ - (x : ℂ)) / (ℓ : ℂ))) θ = deriv (deriv c) θ / (ℓ : ℂ) := by
    rw [deriv_rescale, deriv_div_const]
  simp only [curv]
  rw [h2, norm_deriv_rescale c x hℓ, deriv_rescale]
  have hl : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
  have e1 : deriv (deriv c) θ / (ℓ : ℂ) = (ℓ⁻¹ : ℝ) • deriv (deriv c) θ := by
    rw [Complex.real_smul]; push_cast; ring
  have e2 : Complex.I * (deriv c θ / (ℓ : ℂ)) = (ℓ⁻¹ : ℝ) • (Complex.I * deriv c θ) := by
    rw [Complex.real_smul]; push_cast; ring
  rw [e1, e2, real_inner_smul_left, real_inner_smul_right]
  by_cases hB : ‖deriv c θ‖ = 0
  · simp [hB]
  · field_simp

theorem dS_rescale (f : ℝ → ℝ) : dS (fun θ => (c θ - (x : ℂ)) / (ℓ : ℂ)) f = fun θ => ℓ * dS c f θ := by
  funext θ
  simp only [dS]
  rw [norm_deriv_rescale c x hℓ]
  by_cases hB : ‖deriv c θ‖ = 0
  · simp [hB]
  · field_simp

omit hℓ in
theorem dS_const_mul (f : ℝ → ℝ) (k : ℝ) : dS c (fun θ => k * f θ) = fun θ => k * dS c f θ := by
  funext θ
  simp only [dS]
  rw [deriv_const_mul_field']
  ring

theorem kss_rescale (θ : ℝ) : kss (fun θ => (c θ - (x : ℂ)) / (ℓ : ℂ)) θ = ℓ ^ 3 * kss c θ := by
  have A : dS (fun θ => (c θ - (x : ℂ)) / (ℓ : ℂ)) (curv (fun θ => (c θ - (x : ℂ)) / (ℓ : ℂ))) =
      fun θ => (ℓ * ℓ) * dS c (curv c) θ := by
    rw [curv_rescale c x hℓ, dS_rescale c x hℓ, dS_const_mul c (curv c) ℓ]
    funext θ; ring
  simp only [kss]
  rw [A, dS_rescale c x hℓ, dS_const_mul c (dS c (curv c)) (ℓ * ℓ)]
  ring

theorem unitNormal_rescale (θ : ℝ) :
    unitNormal (fun θ => (c θ - (x : ℂ)) / (ℓ : ℂ)) θ = unitNormal c θ := by
  simp only [unitNormal]
  rw [norm_deriv_rescale c x hℓ, deriv_rescale]
  have hl : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
  by_cases hB : ‖deriv c θ‖ = 0
  · have : deriv c θ = 0 := norm_eq_zero.1 hB
    simp [this]
  · have hB' : ((‖deriv c θ‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hB
    push_cast
    field_simp

end Scaling

/-- **WP-14** (`U1_regularity_v44.tex:136–140`; `step3_proof_v32.tex:39–44`): the rescaled frame equation. -/
theorem rescaledFrame : rescaledFrame_statement := by
  intro I γ h t lam xi a b τ ht hlam hdt hdlam hdxi θ Γ ν
  set c : ℝ → ℂ := fun x => γ (t τ, x) with hc
  have hΓ : Γ = fun x => (c x - (xi τ : ℂ)) / (lam τ : ℂ) := rfl
  have hk : kss Γ θ = lam τ ^ 3 * kss c θ := by rw [hΓ]; exact kss_rescale c (xi τ) hlam θ
  have hν : ν = unitNormal c θ := by
    show unitNormal Γ θ = _
    rw [hΓ]; exact unitNormal_rescale c (xi τ) hlam θ
  -- time derivative
  have hv := h.vel (t τ) ht θ
  have h1 : HasDerivAt (fun σ => γ (t σ, θ))
      ((lam τ ^ 4) • (-((kss c θ : ℝ) : ℂ) * unitNormal c θ)) τ := by
    have := hv.scomp τ hdt
    simpa [kss, unitNormal, Function.comp_def, neg_mul] using this
  have h2 := h1.sub hdxi.ofReal_comp
  have h3 := h2.div hdlam.ofReal_comp (by exact_mod_cast hlam.ne' : ((lam τ : ℝ) : ℂ) ≠ 0)
  have hV : HasDerivAt (fun σ => frameCurve γ t lam xi (σ, θ))
      (-(kss Γ θ : ℂ) * ν + ((1 / 4 - a τ : ℝ) : ℂ) * Γ θ + (b τ : ℂ)) τ := by
    refine h3.congr_deriv ?_
    have hl : ((lam τ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
    rw [hk, hν]
    simp only [Γ, frameCurve, c, Complex.real_smul, Pi.sub_apply]
    push_cast
    field_simp
    ring
  refine ⟨hV, ?_⟩
  rw [hV.deriv]
  -- normal component
  have hreg : deriv c θ ≠ 0 := h.reg (t τ) ht θ
  have hν1 : ‖ν‖ = 1 := by
    rw [hν, unitNormal, norm_mul, Complex.norm_I, one_mul]
    exact norm_unitTangent hreg
  have e : -(kss Γ θ : ℂ) * ν + ((1 / 4 - a τ : ℝ) : ℂ) * Γ θ + (b τ : ℂ) =
      (-kss Γ θ) • ν + (1 / 4 - a τ) • Γ θ + (b τ) • (1 : ℂ) := by
    simp only [Complex.real_smul]; push_cast; ring
  rw [e, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hν1]
  ring

/-- info: 'CWFlow.Hairclip.rescaledFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rescaledFrame

end CWFlow.Hairclip
