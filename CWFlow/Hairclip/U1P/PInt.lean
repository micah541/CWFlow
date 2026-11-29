import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# WP-19: smoothness of parametric integrals `q ↦ ∫ₐᵇ g(x) F(q, x) dx`

Generic analysis for (P2′)(a) (`v44/U1_regularity_v44.tex:153`: "`c_j` is `C^∞` in `(t, λ, ξ)` … the integrand is
supported in `|x| ≤ 34.25`, a compact set, and `f_jρ` is fixed"). The weight `g` is only continuous (the test function
`f₃` is only `C³`, `ψ̂₃, ĥ₂` only `C⁴`); `F` is `C^∞` on `𝒩 × v` with `v ⊇ [a, b]`, `𝒩` open in a proper space.
Proof: differentiation under the integral (Mathlib `intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le`,
the bound from compactness of `closedBall × [a, b]`) and induction on the order, with the derivative again of the same
form (`pdE F`, valued in `E →L[ℝ] G`). Records `writeup/lean_wp/WP19/`.
-/

open Set Filter Topology MeasureTheory Metric intervalIntegral
open scoped ContDiff Interval

noncomputable section

namespace CWFlow.Hairclip.U1P

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- The partial derivative in the parameter: `D_q F(q, x) = DF(q, x) ∘ inl`. -/
def pdE {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (F : E × ℝ → G) (q : E × ℝ) : E →L[ℝ] G :=
  (fderiv ℝ F q).comp (ContinuousLinearMap.inl ℝ E ℝ)

theorem pdE_smooth {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {O : Set (E × ℝ)} (hO : IsOpen O)
    {F : E × ℝ → G} (hF : ContDiffOn ℝ ∞ F O) : ContDiffOn ℝ ∞ (pdE F) O :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen hO).1 hF).2.clm_comp contDiffOn_const

/-- The parametric integral. -/
def pint {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (a b : ℝ) (g : ℝ → ℝ) (F : E × ℝ → G) (q : E) : G :=
  ∫ x in a..b, g x • F (q, x)

theorem hasFDerivAt_pint {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {a b : ℝ}
    (hab : a ≤ b) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) {𝒩 : Set E} (h𝒩 : IsOpen 𝒩) {v : Set ℝ}
    (hv : IsOpen v) (hsub : Icc a b ⊆ v) {F : E × ℝ → G} (hF : ContDiffOn ℝ ∞ F (𝒩 ×ˢ v)) {q₀ : E}
    (hq₀ : q₀ ∈ 𝒩) : HasFDerivAt (pint a b g F) (pint a b g (pdE F) q₀) q₀ := by
  have hO : IsOpen (𝒩 ×ˢ v) := h𝒩.prod hv
  obtain ⟨ε, hε, hεN⟩ := Metric.isOpen_iff.1 h𝒩 q₀ hq₀
  have hcb : closedBall q₀ (ε / 2) ⊆ 𝒩 := (closedBall_subset_ball (half_lt_self hε)).trans hεN
  have hK : IsCompact (closedBall q₀ (ε / 2) ×ˢ Icc a b) := (isCompact_closedBall _ _).prod isCompact_Icc
  have hKsub : closedBall q₀ (ε / 2) ×ˢ Icc a b ⊆ 𝒩 ×ˢ v := prod_mono hcb hsub
  have hpdc : ContinuousOn (pdE F) (𝒩 ×ˢ v) := (pdE_smooth hO hF).continuousOn
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hpdc.mono hKsub)
  obtain ⟨Cg, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hIoc : Ι a b ⊆ Icc a b := by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self
  have hslice : ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {Φ : E × ℝ → H},
      ContinuousOn Φ (𝒩 ×ˢ v) → ∀ q ∈ 𝒩, ContinuousOn (fun x => g x • Φ (q, x)) (Icc a b) :=
    fun hΦ q hq => hg.smul (hΦ.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hq, hsub hx⟩)
  have hmeas : ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {Φ : E × ℝ → H},
      ContinuousOn Φ (𝒩 ×ˢ v) → ∀ q ∈ 𝒩,
        AEStronglyMeasurable (fun x => g x • Φ (q, x)) (volume.restrict (Ι a b)) := fun hΦ q hq =>
    ((hslice hΦ q hq).aestronglyMeasurable measurableSet_Icc).mono_measure (Measure.restrict_mono hIoc le_rfl)
  have hs : ball q₀ (ε / 2) ∈ 𝓝 q₀ := ball_mem_nhds _ (half_pos hε)
  have hbs : ∀ q ∈ ball q₀ (ε / 2), q ∈ 𝒩 := fun q hq => hcb (ball_subset_closedBall hq)
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun q x => g x • F (q, x))
    (F' := fun q x => g x • pdE F (q, x)) (bound := fun _ => Cg * C) hs
    (Filter.eventually_of_mem hs fun q hq => hmeas hF.continuousOn q (hbs q hq))
    ((hslice hF.continuousOn q₀ hq₀).intervalIntegrable_of_Icc hab) (hmeas hpdc q₀ hq₀) ?_
    intervalIntegrable_const ?_
  · refine Filter.Eventually.of_forall fun x hx q hq => ?_
    rw [norm_smul]
    have h1 : ‖g x‖ ≤ Cg := hCg x (hIoc hx)
    have h2 : ‖pdE F (q, x)‖ ≤ C := hC (q, x) ⟨ball_subset_closedBall hq, hIoc hx⟩
    exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
  · refine Filter.Eventually.of_forall fun x hx q hq => ?_
    have hqv : (q, x) ∈ 𝒩 ×ˢ v := ⟨hbs q hq, hsub (hIoc hx)⟩
    have hd : HasFDerivAt F (fderiv ℝ F (q, x)) (q, x) :=
      ((hF.contDiffAt (hO.mem_nhds hqv)).differentiableAt (by simp)).hasFDerivAt
    exact (hd.comp q (hasFDerivAt_prodMk_left q x)).const_smul (g x)

/-- **Parametric integrals of `C^∞` integrands against a continuous weight are `C^∞`.** -/
theorem contDiffOn_pint_nat {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) {𝒩 : Set E}
    (h𝒩 : IsOpen 𝒩) {v : Set ℝ} (hv : IsOpen v) (hsub : Icc a b ⊆ v) :
    ∀ n : ℕ, ∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (F : E × ℝ → G),
      ContDiffOn ℝ ∞ F (𝒩 ×ˢ v) → ContDiffOn ℝ n (pint a b g F) 𝒩
  | 0 => fun G _ _ _ F hF => by
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun q hq => (hasFDerivAt_pint hab hg h𝒩 hv hsub hF hq).continuousAt.continuousWithinAt
  | n + 1 => fun G _ _ _ F hF => by
    have hd : ∀ q ∈ 𝒩, HasFDerivAt (pint a b g F) (pint a b g (pdE F) q) q := fun q hq =>
      hasFDerivAt_pint hab hg h𝒩 hv hsub hF hq
    have ih := contDiffOn_pint_nat hab hg h𝒩 hv hsub n (E →L[ℝ] G) (pdE F) (pdE_smooth (h𝒩.prod hv) hF)
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen h𝒩]
    refine ⟨fun q hq => (hd q hq).differentiableAt.differentiableWithinAt, fun h => ?_, ?_⟩
    · exact absurd h (by simp)
    · exact ih.congr fun q hq => (hd q hq).fderiv

theorem contDiffOn_pint {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {a b : ℝ}
    (hab : a ≤ b) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) {𝒩 : Set E} (h𝒩 : IsOpen 𝒩) {v : Set ℝ}
    (hv : IsOpen v) (hsub : Icc a b ⊆ v) {F : E × ℝ → G} (hF : ContDiffOn ℝ ∞ F (𝒩 ×ˢ v)) :
    ContDiffOn ℝ ∞ (pint a b g F) 𝒩 :=
  contDiffOn_infty.2 fun n => contDiffOn_pint_nat hab hg h𝒩 hv hsub n G F hF

/-- The scalar form `q ↦ ∫ₐᵇ g(x) F(q, x) dx`. -/
theorem contDiffOn_param_integral {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b))
    {𝒩 : Set E} (h𝒩 : IsOpen 𝒩) {v : Set ℝ} (hv : IsOpen v) (hsub : Icc a b ⊆ v) {F : E × ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F (𝒩 ×ˢ v)) : ContDiffOn ℝ ∞ (fun q => ∫ x in a..b, g x * F (q, x)) 𝒩 :=
  (contDiffOn_pint hab hg h𝒩 hv hsub hF).congr fun q _ => by simp only [pint, smul_eq_mul]

/-- info: 'CWFlow.Hairclip.U1P.contDiffOn_param_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contDiffOn_param_integral

end CWFlow.Hairclip.U1P
