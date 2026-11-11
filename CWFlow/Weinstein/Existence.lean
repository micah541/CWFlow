import CWFlow.Weinstein.Interface
import CWFlow.Moser.Theorem

/-!
# The Weinstein step, independent of the target

On cotangent coordinates `E × E*`, `λ_can(x, ξ)(a) = ξ a₁` (`lamCan`; defined as a function rather than as a
continuous linear map of `(x, ξ)`, since `fderiv` of a coerced `→L`-valued `→L` hits the instance mismatch noted in
`Moser/Forms.lean`), and `dλ_can = ω_can` is nondegenerate
(`extDeriv_lamCan`, `curryLeft_lamCan_injective`).

`exists_isLocalWeinstein`: let `Ω` be any field of 2-forms on `V`. Suppose `Φ₀` and `β` are smooth on an open
`O ⊆ E × E*`, with `Φ₀(x, 0) = F x` and `β(x, 0) = 0` on the zero section and `Φ₀*Ω = ω_can + dβ` on `O`. Suppose
also that `Φ₀*Ω = ω_can` along `K × {0}` for a compact `K`. Then `Ψ = Φ₀ ∘ ψ₁` is a local Weinstein map on an
open `U ⊇ K × {0}`, where `ψ₁` comes from `exists_moser_map`. The target enters only through the pair
`(Φ₀, β)`: for `ℂⁿ`, see `Weinstein/Cn.lean`.
-/

open ContinuousAlternatingMap Filter Set

open scoped Topology ContDiff

noncomputable section

namespace CWFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Liouville form `λ_can(x, ξ)(a) = ξ a₁`. -/
def lamCan (q : E × (E →L[ℝ] ℝ)) : E × (E →L[ℝ] ℝ) →L[ℝ] ℝ :=
  q.2.comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ))

@[simp] theorem lamCan_apply (q a : E × (E →L[ℝ] ℝ)) : lamCan q a = q.2 a.1 := rfl

theorem contDiff_lamCan : ContDiff ℝ ∞ (lamCan (E := E)) :=
  contDiff_snd.clm_comp contDiff_const

theorem fderiv_lamCan_apply (q a b : E × (E →L[ℝ] ℝ)) : fderiv ℝ lamCan q a b = a.2 b.1 := by
  have h := (hasFDerivAt_snd (p := q)).clm_comp
    (hasFDerivAt_const (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)) q)
  have e : (lamCan (E := E)) = fun q => q.2.comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)) := rfl
  rw [e, h.fderiv]
  simp

theorem dOne_lamCan (q a b : E × (E →L[ℝ] ℝ)) : dOne lamCan q a b = omegaCanVal a b := by
  rw [dOne, fderiv_lamCan_apply, fderiv_lamCan_apply]
  rfl

/-- `dλ_can = ω_can`. -/
theorem extDeriv_lamCan (q a b : E × (E →L[ℝ] ℝ)) :
    extDeriv (toAlt1 (lamCan (E := E))) q ![a, b] = omegaCanVal a b := by
  rw [extDeriv_toAlt1 (contDiff_lamCan.differentiable (by simp) q), dOne_lamCan]

/-- `ω_can` is nondegenerate. -/
theorem curryLeft_lamCan_injective (q : E × (E →L[ℝ] ℝ)) :
    Function.Injective (extDeriv (toAlt1 (lamCan (E := E))) q).curryLeft := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h : ∀ b, omegaCanVal v b = 0 := fun b => by
    have h := congrArg (fun f => f ![b]) hv
    simp only [curryLeft_apply_apply] at h
    have e : (Matrix.vecCons v ![b] : Fin 2 → E × (E →L[ℝ] ℝ)) = ![v, b] := rfl
    rw [← extDeriv_lamCan q]
    simpa [e] using h
  have h2 : v.2 = 0 := by
    ext u
    simpa [omegaCanVal] using h (u, 0)
  have h1 : v.1 = 0 := by
    refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun f => ?_
    simpa [omegaCanVal, h2] using h (0, f)
  exact Prod.ext h1 h2

variable [FiniteDimensional ℝ E]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The Weinstein step for an arbitrary target form `Ω`**, given a first guess `Φ₀` and a primitive `β` of
`Φ₀*Ω − ω_can` vanishing on the zero section. -/
theorem exists_isLocalWeinstein {Ω : V → V [⋀^Fin 2]→L[ℝ] ℝ} {F : E → V}
    {Φ₀ : E × (E →L[ℝ] ℝ) → V} {β : E × (E →L[ℝ] ℝ) → (E × (E →L[ℝ] ℝ)) →L[ℝ] ℝ}
    {O : Set (E × (E →L[ℝ] ℝ))} (hO : IsOpen O) (hΦ₀ : ContDiffOn ℝ ∞ Φ₀ O)
    (hβ : ContDiffOn ℝ ∞ β O) (hΦF : ∀ x, (x, 0) ∈ O → Φ₀ (x, 0) = F x)
    (hβ0 : ∀ x, (x, 0) ∈ O → β (x, 0) = 0)
    (hprim : ∀ q ∈ O, ∀ a b, pullback2 Ω Φ₀ q ![a, b] = omegaCanVal a b + dOne β q a b)
    {K : Set E} (hK : IsCompact K) (hKO : ∀ x ∈ K, (x, 0) ∈ O)
    (hsymp : ∀ x ∈ K, ∀ a b, pullback2 Ω Φ₀ (x, 0) ![a, b] = omegaCanVal a b) :
    ∃ U Ψ, IsLocalWeinstein Ω F U Ψ ∧ K ×ˢ {(0 : E →L[ℝ] ℝ)} ⊆ U := by
  have hβd : ∀ y ∈ O, DifferentiableAt ℝ β y := fun y hy =>
    (hβ.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)
  have hKO' : K ×ˢ {(0 : E →L[ℝ] ℝ)} ⊆ O := by
    rintro ⟨x, ξ⟩ ⟨hx, hξ⟩
    rw [mem_singleton_iff] at hξ
    subst hξ
    exact hKO x hx
  have hβK : ∀ k ∈ K ×ˢ {(0 : E →L[ℝ] ℝ)}, β k = 0 := by
    rintro ⟨x, ξ⟩ ⟨hx, hξ⟩
    rw [mem_singleton_iff] at hξ
    subst hξ
    exact hβ0 x (hKO x hx)
  have hdβK : ∀ k ∈ K ×ˢ {(0 : E →L[ℝ] ℝ)}, extDeriv (toAlt1 β) k = 0 := by
    rintro ⟨x, ξ⟩ hk
    obtain ⟨hx, hξ⟩ := hk
    rw [mem_singleton_iff] at hξ
    subst hξ
    ext v
    have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
    have h := hprim _ (hKO x hx) (v 0) (v 1)
    rw [hsymp x hx] at h
    have h0 : dOne β (x, 0) (v 0) (v 1) = 0 := by linarith
    rw [hv, extDeriv_toAlt1 (hβd _ (hKO x hx)), h0]
    simp
  obtain ⟨U, ψ, hU, hKU, hUO, hψ, hfix, hmaps, hmain⟩ :=
    exists_moser_map hO contDiff_lamCan.contDiffOn hβ (hK.prod isCompact_singleton) hKO' hβK hdβK
      (fun k _ => curryLeft_lamCan_injective k)
  have hΩ1 : ∀ y ∈ O, ∀ c d, omegaT lamCan β 1 y ![c, d] = omegaCanVal c d + dOne β y c d := by
    intro y hy c d
    simp only [omegaT, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      one_smul]
    rw [extDeriv_lamCan, extDeriv_toAlt1 (hβd y hy)]
  refine ⟨U, Φ₀ ∘ ψ, ⟨hU, hΦ₀.comp hψ.contDiffOn hmaps, fun x hx => ?_, fun q hq a b => ?_⟩, hKU⟩
  · rw [Function.comp_apply, hfix _ (hβ0 x (hUO hx)), hΦF x (hUO hx)]
  · have hΦd : DifferentiableAt ℝ Φ₀ (ψ q) :=
      (hΦ₀.contDiffAt (hO.mem_nhds (hmaps hq))).differentiableAt (by simp)
    rw [pullback2_apply, fderiv_comp q hΦd (hψ.differentiable (by simp) q)]
    simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
    rw [← pullback2_apply, hprim _ (hmaps hq), ← hΩ1 _ (hmaps hq), hmain q hq, extDeriv_lamCan]

end CWFlow
