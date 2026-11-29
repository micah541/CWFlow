import CWFlow.Hairclip.U1P.Graph2

/-!
# WP-19: GS-4, the limit argument, for one limit curve (no Arzelà–Ascoli)

`v44/GS_lemma_v44.tex`, Lemma GS:lem:boot, "Closed" (the text uses Arzelà–Ascoli); `U1_regularity_v44.tex:157`.
Records `writeup/lean_wp/WP19/` (LOG, "Bmod" entries).

`gs_limit_curve`: if `c` is a `C^∞`, `2π`-periodic regular curve whose tip point `c(θtip)` is real, and curves `cₙ`
with (GS) charts converge to `c` in `C¹` uniformly on `ℝ`, then (GS) holds for `c`. Route: a periodic lower bound
`|c′| ≥ c₀`; along a (GS) chart `|θₙ′| ≤ 5/c₀` and `|⟨cₙ′(θₙ), T⟩| ≥ c₀/10` (`chart_vec`); for `n` large, in a window of
fixed width `ρ` around `θₙ(x)` the foot-point function `F(x, ·) = ⟨c − S₁(x), T(x)⟩` is strictly monotone with
slope `≥ c₀/40` and `|F(x, θₙ(x))| ≤ ε`, so it has a unique root `θ(x)` there (`|θ − θₙ| ≤ 40ε/c₀`); `θ` is locally the
implicit function (WP-15b `exists_implicit_E`), hence `C^∞`; `θ(0) = θtip`; Rolle gives injectivity. All these charts
coincide (WP-8 `tipChart_unique`), so `uₙ → u`, `uₙ′ → u′` pointwise and the closed bounds pass to the limit.
-/

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.U1P

open CWFlow.Curve CWFlow.Hairclip Step3 U1 GraphOp Lift

/-- Differentiating `c(θ(x)) = Ψ(x, u(x))` within `[−L, L]`: `θ′ c′(θ) = (1 − ku) T + u′ ν`. -/
theorem chart_vec (S : Shrinker) {c : ℝ → ℂ} {L : ℝ} (hL : 0 < L) {u θ : ℝ → ℝ}
    (hu : DifferentiableOn ℝ u (Icc (-L) L)) (hθ : DifferentiableOn ℝ θ (Icc (-L) L))
    (hg : ∀ x ∈ Icc (-L) L, c (θ x) = S.Psi x (u x)) {x : ℝ} (hx : x ∈ Icc (-L) L) {c' : ℂ}
    (hc : HasDerivAt c c' (θ x)) :
    derivWithin θ (Icc (-L) L) x • c' =
      (alG (S.k x) (u x) : ℂ) * S.T x + ((derivWithin u (Icc (-L) L) x : ℝ) : ℂ) * S.nu x := by
  have hI : UniqueDiffWithinAt ℝ (Icc (-L) L) x := uniqueDiffOn_Icc (by linarith) x hx
  have hθ' : HasDerivWithinAt θ (derivWithin θ (Icc (-L) L) x) (Icc (-L) L) x := (hθ x hx).hasDerivWithinAt
  have hu' : HasDerivWithinAt u (derivWithin u (Icc (-L) L) x) (Icc (-L) L) x := (hu x hx).hasDerivWithinAt
  have h1 : HasDerivWithinAt (c ∘ θ) (derivWithin θ (Icc (-L) L) x • c') (Icc (-L) L) x :=
    hc.scomp_hasDerivWithinAt x hθ'
  have h2 : HasDerivWithinAt (fun y => S.Psi y (u y))
      ((alG (S.k x) (u x) : ℂ) * S.T x + ((derivWithin u (Icc (-L) L) x : ℝ) : ℂ) * S.nu x) (Icc (-L) L) x := by
    have := (NormalChart.Geom.hasDerivAt_Γ S x).hasDerivWithinAt.add
      (hu'.ofReal_comp.mul (NormalChart.Geom.hasDerivAt_nu S x).hasDerivWithinAt)
    refine this.congr_deriv ?_
    simp only [alG]; push_cast; ring
  have h1' : HasDerivWithinAt (fun y => S.Psi y (u y)) (derivWithin θ (Icc (-L) L) x • c')
      (Icc (-L) L) x := h1.congr_of_mem (fun y hy => (hg y hy).symm) hx
  exact hI.eq_deriv _ h1' h2

theorem chart_T (S : Shrinker) {c : ℝ → ℂ} {L : ℝ} (hL : 0 < L) {u θ : ℝ → ℝ}
    (hu : DifferentiableOn ℝ u (Icc (-L) L)) (hθ : DifferentiableOn ℝ θ (Icc (-L) L))
    (hg : ∀ x ∈ Icc (-L) L, c (θ x) = S.Psi x (u x)) {x : ℝ} (hx : x ∈ Icc (-L) L) {c' : ℂ}
    (hc : HasDerivAt c c' (θ x)) :
    derivWithin θ (Icc (-L) L) x * ⟪c', S.T x⟫ = alG (S.k x) (u x) ∧
      derivWithin θ (Icc (-L) L) x * ⟪c', S.nu x⟫ = derivWithin u (Icc (-L) L) x ∧
      |derivWithin θ (Icc (-L) L) x| * ‖c'‖ ≤ |alG (S.k x) (u x)| + |derivWithin u (Icc (-L) L) x| := by
  have hv := chart_vec S hL hu hθ hg hx hc
  have hT : ⟪derivWithin θ (Icc (-L) L) x • c', S.T x⟫ = _ := congrArg (fun z => ⟪z, S.T x⟫) hv
  have hN : ⟪derivWithin θ (Icc (-L) L) x • c', S.nu x⟫ = _ := congrArg (fun z => ⟪z, S.nu x⟫) hv
  rw [real_inner_smul_left, inner_add_left, ← Complex.real_smul, ← Complex.real_smul,
    real_inner_smul_left, real_inner_smul_left, S.inner_T_T, S.inner_nu_T] at hT
  rw [real_inner_smul_left, inner_add_left, ← Complex.real_smul, ← Complex.real_smul,
    real_inner_smul_left, real_inner_smul_left, S.inner_nu_nu, inner_T_nu S] at hN
  refine ⟨by rw [hT]; ring, by rw [hN]; ring, ?_⟩
  have hn := congrArg norm hv
  rw [norm_smul, Real.norm_eq_abs] at hn
  rw [hn]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, S.norm_T, S.norm_nu, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_one, mul_one]

/-- The foot-point function `F(x, θ) = ⟨c(θ) − S₁(x), T(x)⟩`. -/
def footF (S : Shrinker) (c : ℝ → ℂ) (x θ : ℝ) : ℝ := ⟪c θ - S.Γ x, S.T x⟫

theorem hasDerivAt_footF (S : Shrinker) {c : ℝ → ℂ} (hc : Differentiable ℝ c) (x θ : ℝ) :
    HasDerivAt (footF S c x) ⟪deriv c θ, S.T x⟫ θ := by
  have h := ((hc θ).hasDerivAt.sub_const (S.Γ x)).inner ℝ (hasDerivAt_const θ (S.T x))
  exact h.congr_deriv (by simp)

/-- The root of `F(x, ·)` in the window around `θa(x)` (junk `θa(x)` if none). -/
def rootIn (F : ℝ → ℝ → ℝ) (θa : ℝ → ℝ) (ρ x : ℝ) : ℝ := by
  classical exact if h : ∃ θ ∈ Icc (θa x - ρ) (θa x + ρ), F x θ = 0 then h.choose else θa x

theorem rootIn_spec {F : ℝ → ℝ → ℝ} {θa : ℝ → ℝ} {ρ x : ℝ} (h : ∃ θ ∈ Icc (θa x - ρ) (θa x + ρ), F x θ = 0) :
    rootIn F θa ρ x ∈ Icc (θa x - ρ) (θa x + ρ) ∧ F x (rootIn F θa ρ x) = 0 := by
  unfold rootIn; rw [dif_pos h]; exact h.choose_spec

/-- A periodic, continuous, nowhere-zero `c′` has a positive lower bound. -/
theorem exists_lower_bound_deriv {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (hper : ∀ θ, c (θ + 2 * Real.pi) = c θ)
    (hreg : ∀ θ, deriv c θ ≠ 0) : ∃ c0 : ℝ, 0 < c0 ∧ ∀ θ, c0 ≤ ‖deriv c θ‖ := by
  have hdc : Continuous (deriv c) := hc.continuous_deriv (by simp)
  obtain ⟨θm, -, hm⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_isMinOn
    (nonempty_Icc.2 (by positivity)) (continuous_norm.comp hdc).continuousOn
  have hp : Function.Periodic (fun θ => ‖deriv c θ‖) (2 * Real.pi) := by
    intro θ
    have hf : c = fun y => c (y + 2 * Real.pi) := funext fun y => (hper y).symm
    show ‖deriv c (θ + 2 * Real.pi)‖ = ‖deriv c θ‖
    conv_rhs => rw [hf]
    rw [deriv_comp_add_const]
  refine ⟨‖deriv c θm‖, norm_pos_iff.2 (hreg θm), fun θ => ?_⟩
  obtain ⟨y, hy, hθy⟩ := hp.exists_mem_Ico₀ (by positivity) θ
  rw [show ‖deriv c θ‖ = ‖deriv c y‖ from hθy]
  exact hm (Ico_subset_Icc_self hy)

end CWFlow.Hairclip.U1P
