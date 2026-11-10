import CWFlow.Weinstein.Bridge

/-!
# The Moser vector field in cotangent coordinates

On `W = E × E` (`E` a finite-dimensional inner product space), `omegaCan = d(λ_can)` is the 2-form
`ω_can(a, b) = ⟨a₂, b₁⟩ − ⟨b₂, a₁⟩`. It is nondegenerate: `v ↦ ι_v ω_can` is a linear isomorphism
`W ≃L W [⋀^Fin 1]→L ℝ` (`omegaCanEquiv`).

For a 1-form `β` (a field of functionals) and `Ω_t(q) = ω_can + t·dβ(q)`, the Moser field is
`X_t(q) = −(ι_· Ω_t(q))⁻¹ (β q)`; where `ι_· Ω_t(q)` is invertible, `Ω_t(q)(X_t(q), b) = −β q b`
(`moserField_spec`). Invertibility is open, so it holds near any point where `Ω_t(q) = ω_can`, e.g. on
the zero section, where `dβ = Φ₀*ω₀ − ω_can = 0`.
-/

open ContinuousAlternatingMap Filter

open scoped InnerProductSpace RealInnerProductSpace Topology ContDiff

set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace CWFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `ω_can = d(λ_can)` as an alternating 2-form on `E × E`. -/
def omegaCan : (E × E) [⋀^Fin 2]→L[ℝ] ℝ := extDeriv (toAlt1 (lamCan (E := E))) 0

theorem omegaCan_apply (a b : E × E) : omegaCan ![a, b] = ⟪a.2, b.1⟫ - ⟪b.2, a.1⟫ := by
  rw [omegaCan, extDeriv_toAlt1 (differentiableAt_lamCan 0), dOne_lamCan]

theorem extDeriv_lamCan (q : E × E) :
    extDeriv (toAlt1 (lamCan (E := E))) q = omegaCan := by
  ext v
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [hv, extDeriv_toAlt1 (differentiableAt_lamCan q), omegaCan_apply, dOne_lamCan]

theorem omegaCan_curryLeft_injective : Function.Injective (omegaCan (E := E)).curryLeft := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h : ∀ b, omegaCan ![v, b] = 0 := fun b => by
    have := congrArg (fun f => f ![b]) hv
    simpa [curryLeft_apply_apply] using this
  have h1 := h (v.2, 0)
  have h2 := h (0, v.1)
  rw [omegaCan_apply] at h1 h2
  simp at h1 h2
  exact Prod.ext h2 h1

instance finiteDimensional_alt1 : FiniteDimensional ℝ ((E × E) [⋀^Fin 1]→L[ℝ] ℝ) :=
  LinearEquiv.finiteDimensional
    (ofSubsingletonLIE (𝕜 := ℝ) (E := E × E) (F := ℝ) (0 : Fin 1)).toLinearEquiv

theorem finrank_alt1 :
    Module.finrank ℝ ((E × E) [⋀^Fin 1]→L[ℝ] ℝ) = Module.finrank ℝ (E × E) := by
  rw [← (ofSubsingletonLIE (𝕜 := ℝ) (E := E × E) (F := ℝ) (0 : Fin 1)).toLinearEquiv.finrank_eq,
    ← (LinearMap.toContinuousLinearMap : Module.Dual ℝ (E × E) ≃ₗ[ℝ] (E × E →L[ℝ] ℝ)).finrank_eq,
    Subspace.dual_finrank_eq]

/-- `v ↦ ι_v ω_can`, a linear isomorphism. -/
def omegaCanEquiv : (E × E) ≃L[ℝ] ((E × E) [⋀^Fin 1]→L[ℝ] ℝ) :=
  (LinearMap.linearEquivOfInjective ((omegaCan (E := E)).curryLeft : (E × E) →ₗ[ℝ] _)
    omegaCan_curryLeft_injective (finrank_alt1 (E := E)).symm).toContinuousLinearEquiv

theorem coe_omegaCanEquiv :
    (omegaCanEquiv (E := E) : (E × E) →L[ℝ] ((E × E) [⋀^Fin 1]→L[ℝ] ℝ)) = (omegaCan (E := E)).curryLeft :=
  ContinuousLinearMap.ext fun _ => rfl

end CWFlow

namespace CWFlow

/-! ### The Moser field, for a nondegenerate constant 2-form `σ₀` on a normed space `W` -/

section Generic

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
variable (σ₀ : W [⋀^Fin (1 + 1)]→L[ℝ] ℝ)

/-- `Ω_t(q) = σ₀ + t·dβ(q)`. -/
def omegaT (β : W → W →L[ℝ] ℝ) (t : ℝ) (q : W) : W [⋀^Fin (1 + 1)]→L[ℝ] ℝ :=
  σ₀ + t • extDeriv (toAlt1 β) q

/-- `v ↦ ι_v Ω_t(q)`. -/
def iotaT (β : W → W →L[ℝ] ℝ) (t : ℝ) (q : W) : W →L[ℝ] (W [⋀^Fin 1]→L[ℝ] ℝ) :=
  curryLeftLI (𝕜 := ℝ) (E := W) (F := ℝ) (n := 1) (omegaT σ₀ β t q)

/-- The Moser field `X_t(q) = −(ι_· Ω_t(q))⁻¹ β(q)`. -/
def moserField (β : W → W →L[ℝ] ℝ) (t : ℝ) (q : W) : W :=
  -(ContinuousLinearMap.inverse (iotaT σ₀ β t q)) (toAlt1 β q)

variable {σ₀}

/-- Where `ι_· Ω_t(q)` is invertible, `Ω_t(q)(X_t(q), b) = −β q b`. -/
theorem moserField_spec {β : W → W →L[ℝ] ℝ} {t : ℝ} {q : W}
    (hinv : ∃ e : W ≃L[ℝ] (W [⋀^Fin 1]→L[ℝ] ℝ), (e : _ →L[ℝ] _) = iotaT σ₀ β t q)
    (b : W) : omegaT σ₀ β t q ![moserField σ₀ β t q, b] = -β q b := by
  obtain ⟨e, he⟩ := hinv
  have h1 : omegaT σ₀ β t q ![moserField σ₀ β t q, b] = iotaT σ₀ β t q (moserField σ₀ β t q) ![b] := rfl
  rw [h1, moserField, ← he, ContinuousLinearMap.inverse_equiv, map_neg]
  simp

/-- Invertibility at a point where `dβ(q) = 0`, given that `ι_· σ₀` is invertible. -/
theorem iotaT_invertible_of_extDeriv_zero {e₀ : W ≃L[ℝ] (W [⋀^Fin 1]→L[ℝ] ℝ)}
    (he₀ : (e₀ : _ →L[ℝ] _) = curryLeftLI (𝕜 := ℝ) (E := W) (F := ℝ) (n := 1) σ₀)
    {β : W → W →L[ℝ] ℝ} (t : ℝ) {q : W} (h0 : extDeriv (toAlt1 β) q = 0) :
    ∃ e : W ≃L[ℝ] (W [⋀^Fin 1]→L[ℝ] ℝ), (e : _ →L[ℝ] _) = iotaT σ₀ β t q :=
  ⟨e₀, by rw [he₀, iotaT, omegaT, h0, smul_zero, add_zero]⟩

theorem contDiffAt_omegaT {β : W → W →L[ℝ] ℝ} {t₀ : ℝ} {q₀ : W} (hβ : ContDiffAt ℝ ∞ β q₀) :
    ContDiffAt ℝ ∞ (fun p : ℝ × W => omegaT σ₀ β p.1 p.2) (t₀, q₀) := by
  have hb := contDiffAt_toAlt1 hβ
  have hf := hb.fderiv_right (m := ∞) le_rfl
  have hD : ContDiffAt ℝ ∞ (extDeriv (toAlt1 β)) q₀ := by
    exact ((alternatizeUncurryFinCLM ℝ W ℝ).contDiff.contDiffAt).comp q₀ hf
  have hD' : ContDiffAt ℝ ∞ (fun p : ℝ × W => extDeriv (toAlt1 β) p.2) (t₀, q₀) := by
    exact ContDiffAt.comp (g := extDeriv (toAlt1 β)) (f := Prod.snd) (t₀, q₀) hD contDiffAt_snd
  exact contDiffAt_const.add (contDiffAt_fst.smul hD')

theorem contDiffAt_iotaT {β : W → W →L[ℝ] ℝ} {t₀ : ℝ} {q₀ : W} (hβ : ContDiffAt ℝ ∞ β q₀) :
    ContDiffAt ℝ ∞ (fun p : ℝ × W => iotaT σ₀ β p.1 p.2) (t₀, q₀) := by
  have hc := LinearIsometry.contDiff (𝕜 := ℝ) (E := W [⋀^Fin (1 + 1)]→L[ℝ] ℝ)
    (F := W →L[ℝ] W [⋀^Fin 1]→L[ℝ] ℝ) (n := ∞) (curryLeftLI (𝕜 := ℝ) (E := W) (F := ℝ) (n := 1))
  exact ContDiffAt.comp (t₀, q₀) hc.contDiffAt (contDiffAt_omegaT hβ)

/-- The Moser field is smooth in `(t, q)` near a point where `ι_· Ω_t(q)` is invertible. -/
theorem contDiffAt_moserField {β : W → W →L[ℝ] ℝ} {t₀ : ℝ} {q₀ : W} (hβ : ContDiffAt ℝ ∞ β q₀)
    (hinv : ∃ e : W ≃L[ℝ] (W [⋀^Fin 1]→L[ℝ] ℝ), (e : _ →L[ℝ] _) = iotaT σ₀ β t₀ q₀) :
    ContDiffAt ℝ ∞ (fun p : ℝ × W => moserField σ₀ β p.1 p.2) (t₀, q₀) := by
  obtain ⟨e, he⟩ := hinv
  have hI : ContDiffAt ℝ ∞ (fun p : ℝ × W => ContinuousLinearMap.inverse (iotaT σ₀ β p.1 p.2))
      (t₀, q₀) := by
    have h0 := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) e
    rw [he] at h0
    exact h0.comp (t₀, q₀) (contDiffAt_iotaT hβ)
  have hb : ContDiffAt ℝ ∞ (fun p : ℝ × W => toAlt1 β p.2) (t₀, q₀) := by
    exact ContDiffAt.comp (g := toAlt1 β) (f := Prod.snd) (t₀, q₀) (contDiffAt_toAlt1 hβ)
      contDiffAt_snd
  exact (hI.clm_apply hb).neg

/-- Invertibility of `ι_· Ω_t(q)` is an open condition in `(t, q)`. -/
theorem eventually_iotaT_invertible {β : W → W →L[ℝ] ℝ} {t₀ : ℝ} {q₀ : W}
    (hβ : ContDiffAt ℝ ∞ β q₀)
    (hinv : ∃ e : W ≃L[ℝ] (W [⋀^Fin 1]→L[ℝ] ℝ), (e : _ →L[ℝ] _) = iotaT σ₀ β t₀ q₀) :
    ∀ᶠ p : ℝ × W in 𝓝 (t₀, q₀),
      ∃ e : W ≃L[ℝ] (W [⋀^Fin 1]→L[ℝ] ℝ), (e : _ →L[ℝ] _) = iotaT σ₀ β p.1 p.2 := by
  have hΛ := (contDiffAt_iotaT (σ₀ := σ₀) (t₀ := t₀) hβ).continuousAt
  obtain ⟨e, he⟩ := hinv
  have hmem : iotaT σ₀ β t₀ q₀ ∈ Set.range ((↑) : (W ≃L[ℝ] (W [⋀^Fin 1]→L[ℝ] ℝ)) → _) := ⟨e, he⟩
  filter_upwards [hΛ.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds hmem)] with p hp
  exact hp

end Generic

end CWFlow
