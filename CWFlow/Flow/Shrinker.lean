import CWFlow.Flow.NormalFlow
import CWFlow.Scalar.Scaling
import CWFlow.Flow.UniqueMain

/-!
# Closed self-shrinkers move by homothety

A Lagrangian immersion `F : M → V` of a closed manifold is a *self-shrinker with constant `c`* if, in every
chart, `J∇div(JH) = −c F^⊥` (`IsShrinker`). For such an `F` and `r₀ > 0` let
`ρ(t) = (r₀⁴ − 4ct)^{1/4}` (`shrinkRadius`), the solution of `ρ' = −c ρ⁻³`, `ρ(0) = r₀`.

* `exists_homothetic_flow`: on every `[0, T]` with `4cT < r₀⁴` there is a family of diffeomorphisms `χ t`,
  `χ 0 = id`, such that `t ↦ ρ(t) F ∘ χ t` is a solution of the flow (the homothety has the right normal
  velocity by the scaling law, and `exists_flow_of_normal_family` removes the tangential part);
* `homothetic_flow_unique`: every solution of the flow starting at `r₀ F` is of this form;
* `range_flow_of_shrinker`: in particular its image at time `t` is `ρ(t) F(M)`.

No assumption on the sign of `c`: for `c > 0` this is a shrinking solution on `[0, T]`, `T < r₀⁴/4c`.
-/

open Set Filter
open scoped InnerProductSpace RealInnerProductSpace Topology ContDiff Manifold

noncomputable section

set_option linter.unusedSectionVars false

namespace CWFlow

/-! ### The radius -/

/-- The radius `ρ(t) = (r₀⁴ − 4ct)^{1/4}`. -/
def shrinkRadius (c r₀ t : ℝ) : ℝ := (r₀ ^ 4 - 4 * c * t) ^ ((1 : ℝ) / 4)

theorem shrinkRadius_zero {c r₀ : ℝ} (hr₀ : 0 ≤ r₀) : shrinkRadius c r₀ 0 = r₀ := by
  rw [shrinkRadius, mul_zero, sub_zero, ← Real.rpow_natCast, ← Real.rpow_mul hr₀]
  norm_num

theorem shrinkRadius_pos {c r₀ t : ℝ} (h : 4 * c * t < r₀ ^ 4) : 0 < shrinkRadius c r₀ t :=
  Real.rpow_pos_of_pos (by linarith) _

theorem shrinkRadius_pow_four {c r₀ t : ℝ} (h : 4 * c * t ≤ r₀ ^ 4) :
    shrinkRadius c r₀ t ^ 4 = r₀ ^ 4 - 4 * c * t := by
  rw [shrinkRadius, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  norm_num

/-- `ρ' = −c ρ⁻³`. -/
theorem hasDerivAt_shrinkRadius {c r₀ t : ℝ} (h : 4 * c * t < r₀ ^ 4) :
    HasDerivAt (shrinkRadius c r₀) (-c / shrinkRadius c r₀ t ^ 3) t := by
  have hb : 0 < r₀ ^ 4 - 4 * c * t := by linarith
  have h1 : HasDerivAt (fun s : ℝ => r₀ ^ 4 - 4 * c * s) (-(4 * c)) t := by
    simpa using ((hasDerivAt_id t).const_mul (4 * c)).const_sub (r₀ ^ 4)
  have h2 := h1.rpow_const (p := (1 : ℝ) / 4) (Or.inl hb.ne')
  refine HasDerivAt.congr_deriv (f := shrinkRadius c r₀) h2 ?_
  have hρ := shrinkRadius_pos h
  have h4 := shrinkRadius_pow_four h.le
  have e : (r₀ ^ 4 - 4 * c * t) ^ ((1 : ℝ) / 4 - 1) =
      shrinkRadius c r₀ t / (r₀ ^ 4 - 4 * c * t) := by
    rw [Real.rpow_sub hb, Real.rpow_one]; rfl
  rw [e, ← h4]
  field_simp

theorem four_mul_lt_of_mem_Icc {c r₀ T : ℝ} (hr₀ : 0 < r₀) (hTc : 4 * c * T < r₀ ^ 4) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) : 4 * c * t < r₀ ^ 4 := by
  rcases le_total 0 c with hc | hc
  · have h : c * t ≤ c * T := mul_le_mul_of_nonneg_left ht.2 hc
    linarith
  · have h : c * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc ht.1
    have h4 : 0 < r₀ ^ 4 := pow_pos hr₀ 4
    linarith

theorem contDiffOn_shrinkRadius {c r₀ T : ℝ} (h : ∀ t ∈ Icc (0 : ℝ) T, 4 * c * t < r₀ ^ 4) :
    ContDiffOn ℝ ∞ (shrinkRadius c r₀) (Icc 0 T) := by
  intro t ht
  have hb : r₀ ^ 4 - 4 * c * t ≠ 0 := by
    have := h t ht
    linarith
  have h1 : ContDiffAt ℝ ∞ (fun s : ℝ => r₀ ^ 4 - 4 * c * s) t :=
    contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)
  exact (h1.rpow_const_of_ne hb).contDiffWithinAt

/-! ### Self-shrinkers -/

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable (E) in
/-- `F` is a self-shrinker with constant `c`: `J∇div(JH) = −c F^⊥` in every chart. -/
def IsShrinker (J : V →L[ℝ] V) (F : M → V) (c : ℝ) : Prop :=
  ∀ z : M, ∀ y ∈ (chart E z).target,
    flowVel J (chartRep E F z) y =
      -c • perpOf (fderiv ℝ (chartRep E F z) y) (chartRep E F z y)

theorem isLagImmersion_smul {J : V →L[ℝ] V} {F : M → V} {r : ℝ} (hr : r ≠ 0)
    (hF : IsLagImmersion E J F) : IsLagImmersion E J (fun x => r • F x) := by
  have hrep : ∀ z, chartRep E (fun x => r • F x) z = fun y => r • chartRep E F z y := fun z => rfl
  refine ⟨fun z => ?_, fun z y hy => ?_, fun z y hy a b => ?_⟩
  · rw [hrep]
    exact contDiffOn_const.smul (hF.smooth z)
  · rw [hrep, fderiv_smul_fun']
    intro a b hab
    simp only [ContinuousLinearMap.smul_apply] at hab
    exact hF.inj z y hy (smul_right_injective V hr hab)
  · rw [hrep, fderiv_smul_fun']
    simp only [ContinuousLinearMap.smul_apply, map_smul, real_inner_smul_left,
      real_inner_smul_right, hF.lag z y hy a b, mul_zero]

/-- **A closed self-shrinker moves by homothety**, up to reparametrization: `t ↦ ρ(t) F ∘ χ t` solves the
flow on `[0, T]` whenever `4cT < r₀⁴`. -/
theorem exists_homothetic_flow {J : V →L[ℝ] V} {F : M → V} (hF : IsLagImmersion E J F) {c : ℝ}
    (hS : IsShrinker E J F c) {r₀ T : ℝ} (hr₀ : 0 < r₀) (hT : 0 < T)
    (hTc : 4 * c * T < r₀ ^ 4) :
    ∃ χ : ℝ → (M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M), (∀ x, χ 0 x = x) ∧
      IsFlow E J T (fun t x => shrinkRadius c r₀ t • F (χ t x)) := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hpos : ∀ t ∈ Icc (0 : ℝ) T, 4 * c * t < r₀ ^ 4 := fun t ht =>
    four_mul_lt_of_mem_Icc hr₀ hTc ht
  refine exists_flow_of_normal_family (G := fun t x => shrinkRadius c r₀ t • F x) hT
    (fun α => ?_) (fun t ht => ?_) (fun t ht α x hx => ?_)
  · have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × E => shrinkRadius c r₀ p.1)
        (Icc 0 T ×ˢ (chart E α).target) :=
      (contDiffOn_shrinkRadius hpos).comp contDiffOn_fst fun p hp => hp.1
    have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × E => chartRep E F α p.2)
        (Icc 0 T ×ˢ (chart E α).target) :=
      (hF.smooth α).comp contDiffOn_snd fun p hp => hp.2
    exact h1.smul h2
  · exact isLagImmersion_smul (shrinkRadius_pos (hpos t ht)).ne' hF
  · have hy : chart E α x ∈ (chart E α).target := (chart E α).map_source hx
    have hρ : 0 < shrinkRadius c r₀ t := shrinkRadius_pos (hpos t ht)
    have hd : dtW (flowRep E (fun t x => shrinkRadius c r₀ t • F x) α) T (t, chart E α x) =
        (-c / shrinkRadius c r₀ t ^ 3) • chartRep E F α (chart E α x) := by
      show derivWithin (fun s => shrinkRadius c r₀ s • chartRep E F α (chart E α x)) (Icc 0 T) t = _
      exact (((hasDerivAt_shrinkRadius (hpos t ht)).smul_const
        (chartRep E F α (chart E α x))).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hT t ht)
    refine ⟨(-c / shrinkRadius c r₀ t ^ 3 / shrinkRadius c r₀ t) •
      tanPart (fderiv ℝ (chartRep E F α) (chart E α x)) (chartRep E F α (chart E α x)), ?_⟩
    show dtW (flowRep E (fun t x => shrinkRadius c r₀ t • F x) α) T (t, chart E α x) =
      flowVel J (fun z => shrinkRadius c r₀ t • chartRep E F α z) (chart E α x) +
        fderiv ℝ (fun z => shrinkRadius c r₀ t • chartRep E F α z) (chart E α x) _
    rw [hd, flowVel_smul hρ.ne', hS α _ hy, fderiv_smul_fun', perpOf_eq_sub_tanPart]
    simp only [ContinuousLinearMap.smul_apply, map_smul, smul_smul, smul_sub]
    match_scalars <;> field_simp <;> ring

/-- **The flow of a closed self-shrinker is the homothety**: every solution starting at `r₀ F` is
`ρ(t) F ∘ χ t` for a family of diffeomorphisms `χ t`, `χ 0 = id`. -/
theorem homothetic_flow_unique {J : V →L[ℝ] V} (hJi : ∀ u v, ⟪J u, J v⟫ = ⟪u, v⟫)
    (hJJ : ∀ v, J (J v) = -v) (hdim : Module.finrank ℝ V = 2 * Module.finrank ℝ E) {F : M → V}
    (hF : IsLagImmersion E J F) {c : ℝ} (hS : IsShrinker E J F c) {r₀ T : ℝ} (hr₀ : 0 < r₀)
    (hT : 0 < T) (hTc : 4 * c * T < r₀ ^ 4) {Φ : ℝ → M → V} (hΦ : IsFlow E J T Φ)
    (h0 : Φ 0 = fun x => r₀ • F x) :
    ∃ χ : ℝ → (M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M), (∀ x, χ 0 x = x) ∧
      ∀ t ∈ Icc (0 : ℝ) T, Φ t = fun x => shrinkRadius c r₀ t • F (χ t x) := by
  obtain ⟨χ, h0χ, hχ⟩ := exists_homothetic_flow hF hS hr₀ hT hTc
  refine ⟨χ, h0χ, fun t ht => flow_unique_of_immersion hJi hJJ hdim hΦ hχ ?_ t ht⟩
  rw [h0]
  funext x
  simp only [h0χ, shrinkRadius_zero hr₀.le]

/-- The image of the flow of a closed self-shrinker at time `t` is `ρ(t) F(M)`. -/
theorem range_flow_of_shrinker {J : V →L[ℝ] V} (hJi : ∀ u v, ⟪J u, J v⟫ = ⟪u, v⟫)
    (hJJ : ∀ v, J (J v) = -v) (hdim : Module.finrank ℝ V = 2 * Module.finrank ℝ E) {F : M → V}
    (hF : IsLagImmersion E J F) {c : ℝ} (hS : IsShrinker E J F c) {r₀ T : ℝ} (hr₀ : 0 < r₀)
    (hT : 0 < T) (hTc : 4 * c * T < r₀ ^ 4) {Φ : ℝ → M → V} (hΦ : IsFlow E J T Φ)
    (h0 : Φ 0 = fun x => r₀ • F x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Set.range (Φ t) = (fun v => shrinkRadius c r₀ t • v) '' Set.range F := by
  obtain ⟨χ, -, h⟩ := homothetic_flow_unique hJi hJJ hdim hF hS hr₀ hT hTc hΦ h0
  rw [h t ht]
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨F (χ t x), ⟨_, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨(χ t).symm x, by simp⟩

end CWFlow
