import CWFlow.Hairclip.Lift.WindowRoot
import CWFlow.Hairclip.NormalChartGeom
import CWFlow.Hairclip.GSUnique

/-!
# WP-15b: the tip charts of a smooth family of curves form one jointly smooth chart (H1, H2 of K5)

`writeup/lean_wp/K5_VERDICT/K5_VERDICT.md`, condition C1 (a), (b) and note A; records `writeup/lean_wp/WP15b/`.
Sources (`v44/` = `writeup/lemmaU/bulk/fix27_texts_v44/`):

* `v44/U1_regularity_v44.tex:133` (proof of Lemma `U:lem:graph`): "Write `Ψ⁻¹ ∘ G = (X, N)` near the arc …
  Under (GS), `θ ↦ X(P, θ)` is a `C¹` bijection … The implicit function theorem applied to `X(P, θ) − x = 0` gives
  `θ = Θ(P, x)` smooth near each point, hence `𝒰 = N(P, Θ(P, x))` smooth; the local solutions agree on overlaps by
  uniqueness of `θ(x)`, and compactness of `[−X_S, X_S]` gives a uniform neighbourhood";
* `v44/GS_lemma_v44.tex:107–114` (Lemma `GS:lem:open`: `∂_θ X > 0`, local inverses glued by uniqueness of `θ(x)`).

**No tube injectivity.** `S₁` self-crosses, so `Ψ` is not injective on any tube over `[−60, 60]`. The argument here
never inverts `Ψ` globally. The chart parameter `θ = Θ(τ, x)` is the root of the scalar foot-point equation
`⟨Γ(τ, θ) − S₁(x), T(x)⟩ = 0` (equivalent to `Γ(τ, θ) = Ψ(x, n)` for some `n`, and then `n = ⟨Γ(τ, θ) − S₁(x), ν(x)⟩`),
followed *along the arc* from the given tip chart: `WindowRoot.window_root` (implicit function theorem at each point,
uniqueness in a window of fixed width around a continuous reference root, compactness). Its `θ`-derivative is
`⟨Γ_θ, T⟩ = (1 − ku)/θ′ ≠ 0` on the arc (`tip_inner`), which is the text's `∂_θ X ≠ 0`.

The two steps:

1. `local_family` (one time `τ₀`): the tip chart at `τ₀` continues to a chart for all `τ` near `τ₀`; by WP-8's
   `tipChart_unique` every (GS°)-type tip chart at such `τ` with the same tip parameter *is* this chart. Hence the tip
   parameter maps `θ_τ(x)` of a family of (GS°) charts are jointly continuous in `(τ, x)`.
2. `chart_family` (**headline**): given a (GS°)-type tip chart at every `τ ∈ [ta, tb]`, there are an open
   `W ⊇ [ta, tb] × [−L, L]` and `Θ, 𝒰` `C^∞` on `W` with `Γ(τ, Θ) = Ψ(x, 𝒰)`, `∂ₓΘ ≠ 0`, `1 − k𝒰 ≠ 0` on `W`, and
   `𝒰 = u` on the closed rectangle. `W` is open, so the chart extends past `x = ±L` and past `τ = ta, tb`: this is the
   uniform `ε′` of `GS:lem:open` (K5 H3) and needs nothing beyond (GS°) on the closed interval (K5 H4).
-/

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace CWFlow.Hairclip.Lift

open CWFlow.Curve GraphOp Step3

variable {S : Shrinker} {Γ : ℝ × ℝ → ℂ} {U : Set (ℝ × ℝ)}

/-! ### The foot-point equation -/

/-- The foot-point equation `G((τ, x), θ) = σ ⟨Γ(τ, θ) − S₁(x), T(x)⟩` (`σ = ±1` fixes the orientation). -/
def footEq (S : Shrinker) (Γ : ℝ × ℝ → ℂ) (σ : ℝ) (q : (ℝ × ℝ) × ℝ) : ℝ :=
  σ * ⟪Γ (q.1.1, q.2) - S.Γ q.1.2, S.T q.1.2⟫

/-- The normal coordinate of the point `Γ(τ, Θ(τ, x))` over `S₁(x)`: `⟨Γ(τ, Θ) − S₁(x), ν(x)⟩`. -/
def footN (S : Shrinker) (Γ : ℝ × ℝ → ℂ) (Θ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ⟪Γ (p.1, Θ p) - S.Γ p.2, S.nu p.2⟫

/-- The domain `{((τ, x), θ) : (τ, θ) ∈ U}` of the foot-point equation. -/
def liftDom (U : Set (ℝ × ℝ)) : Set ((ℝ × ℝ) × ℝ) := {q | (q.1.1, q.2) ∈ U}

theorem isOpen_liftDom (hU : IsOpen U) : IsOpen (liftDom U) :=
  hU.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)

theorem contDiffOn_footEq (hU : IsOpen U) (hΓ : ContDiffOn ℝ ∞ Γ U) (σ : ℝ) :
    ContDiffOn ℝ ∞ (footEq S Γ σ) (liftDom U) := by
  have hm : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => ((q.1.1, q.2) : ℝ × ℝ)) :=
    (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  have h1 : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => Γ (q.1.1, q.2)) (liftDom U) :=
    hΓ.comp hm.contDiffOn fun q hq => hq
  have hx : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => q.1.2) := contDiff_snd.comp contDiff_fst
  have h2 : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => S.Γ q.1.2) (liftDom U) :=
    (S.smooth.comp hx).contDiffOn
  have h3 : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => S.T q.1.2) (liftDom U) :=
    (S.contDiff_T.comp hx).contDiffOn
  exact contDiffOn_const.mul ((h1.sub h2).inner ℝ h3)

theorem pz_footEq (hU : IsOpen U) (hΓ : ContDiffOn ℝ ∞ Γ U) (σ : ℝ) {q : (ℝ × ℝ) × ℝ}
    (hq : q ∈ liftDom U) : pz (footEq S Γ σ) q = σ * ⟪pθ Γ (q.1.1, q.2), S.T q.1.2⟫ := by
  obtain ⟨⟨τ, x⟩, θ⟩ := q
  have hq' : (τ, θ) ∈ U := hq
  have hdG : DifferentiableAt ℝ Γ (τ, θ) :=
    (hΓ.contDiffAt (hU.mem_nhds hq')).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (footEq S Γ σ) ((τ, x), θ) :=
    ((contDiffOn_footEq hU hΓ σ).contDiffAt ((isOpen_liftDom hU).mem_nhds hq)).differentiableAt (by simp)
  have h1 : HasDerivAt (fun z => footEq S Γ σ ((τ, x), z)) (σ * ⟪pθ Γ (τ, θ), S.T x⟫) θ := by
    have hΓz : HasDerivAt (fun z => Γ (τ, z) - S.Γ x) (pθ Γ (τ, θ)) θ := (hasDerivAt_pθ hdG).sub_const _
    have := (hΓz.inner ℝ (hasDerivAt_const θ (S.T x))).const_mul σ
    simpa [footEq] using this
  exact (hasDerivAt_slice hd).unique h1

theorem contDiffOn_footN (hΓ : ContDiffOn ℝ ∞ Γ U) {Θ : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)}
    (hΘ : ContDiffOn ℝ ∞ Θ W) (hWU : ∀ p ∈ W, (p.1, Θ p) ∈ U) : ContDiffOn ℝ ∞ (footN S Γ Θ) W := by
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Γ (p.1, Θ p)) W :=
    hΓ.comp (contDiffOn_fst.prodMk hΘ) fun p hp => hWU p hp
  have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => S.Γ p.2) W := (S.smooth.comp contDiff_snd).contDiffOn
  have h3 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => S.nu p.2) W :=
    ((NormalChart.Geom.contDiff_nu S).comp contDiff_snd).contDiffOn
  exact (h1.sub h2).inner ℝ h3

/-- A point with `⟨z − S₁(x), T(x)⟩ = 0` is `Ψ(x, n)` with `n = ⟨z − S₁(x), ν(x)⟩`. -/
theorem eq_Psi_of_inner_T {z : ℂ} {x : ℝ} (h : ⟪z - S.Γ x, S.T x⟫ = 0) :
    z = S.Psi x ⟪z - S.Γ x, S.nu x⟫ := by
  have hd := NormalChart.Geom.frame_decomp (z := z - S.Γ x) (S.norm_T x)
  rw [h] at hd
  simp only [Complex.ofReal_zero, zero_mul, zero_add] at hd
  simp only [Shrinker.Psi, Shrinker.nu]
  linear_combination hd

/-! ### The tip chart at one time -/

/-- Differentiating `c(θ(x)) = Ψ(x, u(x))` (one-sided at `±L`): `θ′(x) ⟨c′(θ(x)), T(x)⟩ = 1 − k(x)u(x)`. -/
theorem tip_inner {c : ℝ → ℂ} {L : ℝ} (hL : 0 < L) {u θ : ℝ → ℝ} (h : IsTipChart S c L u θ)
    {x : ℝ} (hx : x ∈ Icc (-L) L) {c' : ℂ} (hc : HasDerivAt c c' (θ x)) :
    derivWithin θ (Icc (-L) L) x * ⟪c', S.T x⟫ = alG (S.k x) (u x) := by
  have hI : UniqueDiffWithinAt ℝ (Icc (-L) L) x := uniqueDiffOn_Icc (by linarith) x hx
  have hθ : HasDerivWithinAt θ (derivWithin θ (Icc (-L) L) x) (Icc (-L) L) x :=
    ((h.θ_contDiffOn.differentiableOn one_ne_zero) x hx).hasDerivWithinAt
  have hu : HasDerivWithinAt u (derivWithin u (Icc (-L) L) x) (Icc (-L) L) x :=
    ((h.u_contDiffOn.differentiableOn one_ne_zero) x hx).hasDerivWithinAt
  have h1 : HasDerivWithinAt (c ∘ θ) (derivWithin θ (Icc (-L) L) x • c') (Icc (-L) L) x :=
    hc.scomp_hasDerivWithinAt x hθ
  have h2 : HasDerivWithinAt (fun y => S.Psi y (u y))
      ((alG (S.k x) (u x) : ℂ) * S.T x + ((derivWithin u (Icc (-L) L) x : ℝ) : ℂ) * S.nu x) (Icc (-L) L) x := by
    have := (NormalChart.Geom.hasDerivAt_Γ S x).hasDerivWithinAt.add
      (hu.ofReal_comp.mul (NormalChart.Geom.hasDerivAt_nu S x).hasDerivWithinAt)
    refine this.congr_deriv ?_
    simp only [alG]; push_cast; ring
  have h1' : HasDerivWithinAt (fun y => S.Psi y (u y)) (derivWithin θ (Icc (-L) L) x • c')
      (Icc (-L) L) x := h1.congr_of_mem (fun y hy => (h.graph y hy).symm) hx
  have heq := hI.eq_deriv _ h1' h2
  have hin : ⟪derivWithin θ (Icc (-L) L) x • c', S.T x⟫ =
      ⟪(alG (S.k x) (u x) : ℂ) * S.T x + ((derivWithin u (Icc (-L) L) x : ℝ) : ℂ) * S.nu x, S.T x⟫ := by
    rw [heq]
  rw [real_inner_smul_left, inner_add_left, ← Complex.real_smul, ← Complex.real_smul,
    real_inner_smul_left, real_inner_smul_left, S.inner_T_T, S.inner_nu_T] at hin
  rw [hin]; ring

/-- A continuous function without zeros on a preconnected set has a constant sign. -/
theorem exists_sign {s : Set ℝ} {f : ℝ → ℝ} (hs : IsPreconnected s) (hf : ContinuousOn f s)
    (hne : ∀ x ∈ s, f x ≠ 0) : ∃ σ : ℝ, σ ≠ 0 ∧ ∀ x ∈ s, 0 < σ * f x := by
  by_cases hpos : ∀ x ∈ s, 0 < f x
  · exact ⟨1, one_ne_zero, fun x hx => by simpa using hpos x hx⟩
  · push Not at hpos
    obtain ⟨b, hb, hfb⟩ := hpos
    have hfb' : f b < 0 := lt_of_le_of_ne hfb (hne b hb)
    refine ⟨-1, by norm_num, fun x hx => ?_⟩
    by_contra hcon
    have hfx : 0 < f x := by
      have : 0 ≤ f x := by nlinarith
      exact lt_of_le_of_ne this (hne x hx).symm
    obtain ⟨y, hy, hy0⟩ := hs.intermediate_value hb hx hf ⟨hfb'.le, hfx.le⟩
    exact hne y hy hy0

theorem exists_sign₂ {s : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (hs : IsPreconnected s) (hf : ContinuousOn f s)
    (hne : ∀ x ∈ s, f x ≠ 0) : ∃ σ : ℝ, σ ≠ 0 ∧ ∀ x ∈ s, 0 < σ * f x := by
  by_cases hpos : ∀ x ∈ s, 0 < f x
  · exact ⟨1, one_ne_zero, fun x hx => by simpa using hpos x hx⟩
  · push Not at hpos
    obtain ⟨b, hb, hfb⟩ := hpos
    have hfb' : f b < 0 := lt_of_le_of_ne hfb (hne b hb)
    refine ⟨-1, by norm_num, fun x hx => ?_⟩
    by_contra hcon
    have hfx : 0 < f x := by
      have : 0 ≤ f x := by nlinarith
      exact lt_of_le_of_ne this (hne x hx).symm
    obtain ⟨y, hy, hy0⟩ := hs.intermediate_value hb hx hf ⟨hfb'.le, hfx.le⟩
    exact hne y hy hy0

theorem alG_pos {k u : ℝ} (h : |k * u| < 1) : 0 < alG k u := by
  unfold alG; have := (abs_lt.1 h).2; linarith

/-- If `Θ` is differentiable at `(τ, x)` and `Θ(τ, ·) = g` on `[−L, L] ∋ x`, then `∂ₓΘ(τ, x)` is the one-sided
derivative of `g` within `[−L, L]`. -/
theorem pθ_eq_derivWithin {Θ : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {L τ x : ℝ} (hL : 0 < L) (hx : x ∈ Icc (-L) L)
    (hd : DifferentiableAt ℝ Θ (τ, x)) (heq : ∀ y ∈ Icc (-L) L, Θ (τ, y) = g y) :
    pθ Θ (τ, x) = derivWithin g (Icc (-L) L) x := by
  have h1 : HasDerivWithinAt g (pθ Θ (τ, x)) (Icc (-L) L) x :=
    (hasDerivAt_pθ hd).hasDerivWithinAt.congr_of_mem (fun y hy => (heq y hy).symm) hx
  exact (h1.derivWithin (uniqueDiffOn_Icc (by linarith) x hx)).symm

/-! ### Step 1: the chart near one time; joint continuity of the tip parameter -/

/-- **The tip chart at `τ₀` continues to nearby times**, and every (GS°)-type tip chart at a nearby time with the same
tip parameter is the continued one (`U1_regularity_v44.tex:133`, "the local solutions agree … by uniqueness of
`θ(x)`"; WP-8 `tipChart_unique`). -/
theorem local_family (hU : IsOpen U) (hΓ : ContDiffOn ℝ ∞ Γ U) {L : ℝ} (hL : 0 < L) {τ₀ : ℝ}
    {u₀ θ₀ : ℝ → ℝ} (hc : IsTipChart S (fun θ => Γ (τ₀, θ)) L u₀ θ₀)
    (hk : ∀ x ∈ Icc (-L) L, |S.k x * u₀ x| < 1) (hUθ : ∀ x ∈ Icc (-L) L, (τ₀, θ₀ x) ∈ U) :
    ∃ (uo : Set ℝ) (Θ : ℝ × ℝ → ℝ), IsOpen uo ∧ τ₀ ∈ uo ∧ ContinuousOn Θ (uo ×ˢ Icc (-L) L) ∧
      ∀ τ ∈ uo, ∀ u' θ' : ℝ → ℝ, IsTipChart S (fun θ => Γ (τ, θ)) L u' θ' → θ' 0 = θ₀ 0 →
        (∀ x ∈ Icc (-L) L, |S.k x * u' x| < 1) → ∀ x ∈ Icc (-L) L, θ' x = Θ (τ, x) := by
  have hLL : -L ≤ L := by linarith
  have hθc : ContinuousOn θ₀ (Icc (-L) L) := hc.θ_contDiffOn.continuousOn
  -- the reference root `c₀(τ, x) = θ₀(clamp x)`
  set c₀ : ℝ × ℝ → ℝ := fun p => θ₀ (projIcc (-L) L hLL p.2) with hc₀
  have hc₀c : Continuous c₀ :=
    hθc.comp_continuous ((continuous_subtype_val.comp continuous_projIcc).comp continuous_snd)
      fun p => (projIcc (-L) L hLL p.2).2
  have hc₀K : ∀ x ∈ Icc (-L) L, c₀ (τ₀, x) = θ₀ x := fun x hx => by
    simp [hc₀, projIcc_of_mem hLL hx]
  -- `f(x) = ⟨Γ_θ(τ₀, θ₀ x), T x⟩` has a sign, and `θ₀′ f = 1 − k u₀ > 0`
  have hpθc : ContinuousOn (pθ Γ) U := (contDiffOn_pθ hU hΓ).continuousOn
  set f : ℝ → ℝ := fun x => ⟪pθ Γ (τ₀, θ₀ x), S.T x⟫ with hf
  have hfc : ContinuousOn f (Icc (-L) L) :=
    (hpθc.comp (continuousOn_const.prodMk hθc) fun x hx => hUθ x hx).inner S.continuous_T.continuousOn
  have hdiffΓ : ∀ q ∈ U, DifferentiableAt ℝ Γ q := fun q hq =>
    (hΓ.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
  have hprod : ∀ x ∈ Icc (-L) L, derivWithin θ₀ (Icc (-L) L) x * f x = alG (S.k x) (u₀ x) := fun x hx =>
    tip_inner hL hc hx (hasDerivAt_pθ (hdiffΓ _ (hUθ x hx)))
  have hfne : ∀ x ∈ Icc (-L) L, f x ≠ 0 := fun x hx h0 => by
    have := hprod x hx; rw [h0, mul_zero] at this; exact (alG_pos (hk x hx)).ne this
  obtain ⟨σ, hσ, hσf⟩ := exists_sign isPreconnected_Icc hfc hfne
  have hσθ : ∀ x ∈ Icc (-L) L, 0 < σ * derivWithin θ₀ (Icc (-L) L) x := by
    intro x hx
    have h1 : 0 < (σ * derivWithin θ₀ (Icc (-L) L) x) * (σ * f x) := by
      have : (σ * derivWithin θ₀ (Icc (-L) L) x) * (σ * f x) = σ ^ 2 * alG (S.k x) (u₀ x) := by
        rw [← hprod x hx]; ring
      rw [this]; exact mul_pos (by positivity) (alG_pos (hk x hx))
    exact (mul_pos_iff_of_pos_right (hσf x hx)).1 h1
  -- the window root around `K₀ = {τ₀} × [−L, L]`
  set K₀ : Set (ℝ × ℝ) := {τ₀} ×ˢ Icc (-L) L with hK₀
  have hK₀c : IsCompact K₀ := isCompact_singleton.prod isCompact_Icc
  have hKO : ∀ p ∈ K₀, (p, c₀ p) ∈ liftDom U := by
    rintro ⟨τ, x⟩ ⟨hτ, hx⟩
    have hτ' : τ = τ₀ := hτ; rw [hτ']
    show (τ₀, c₀ (τ₀, x)) ∈ U
    rw [hc₀K x hx]; exact hUθ x hx
  have hroot : ∀ p ∈ K₀, footEq S Γ σ (p, c₀ p) = 0 := by
    rintro ⟨τ, x⟩ ⟨hτ, hx⟩
    have hτ' : τ = τ₀ := hτ; rw [hτ']
    simp only [footEq]
    rw [hc₀K x hx, hc.graph x hx, S.inner_Psi_sub_T, mul_zero]
  have hpos : ∀ p ∈ K₀, 0 < pz (footEq S Γ σ) (p, c₀ p) := by
    rintro ⟨τ, x⟩ ⟨hτ, hx⟩
    have hτ' : τ = τ₀ := hτ; rw [hτ']
    rw [pz_footEq hU hΓ σ (hKO (τ₀, x) ⟨mem_singleton _, hx⟩)]
    simp only
    rw [hc₀K x hx]; exact hσf x hx
  obtain ⟨W, Θ, ρ, hWo, hKW, hρ, hΘ, hWprop, hWuniq, hΘK⟩ :=
    window_root (isOpen_liftDom hU) (contDiffOn_footEq hU hΓ σ) hK₀c hc₀c hKO hroot hpos
  -- `σ ∂ₓΘ > 0` near `K₀`
  have hpθΘc : ContinuousOn (fun q => σ * pθ Θ q) W := continuousOn_const.mul (contDiffOn_pθ hWo hΘ).continuousOn
  set W' : Set (ℝ × ℝ) := W ∩ (fun q => σ * pθ Θ q) ⁻¹' Ioi 0 with hW'
  have hW'o : IsOpen W' := hpθΘc.isOpen_inter_preimage hWo isOpen_Ioi
  have hdΘ : ∀ q ∈ W, DifferentiableAt ℝ Θ q := fun q hq =>
    (hΘ.contDiffAt (hWo.mem_nhds hq)).differentiableAt (by simp)
  have hKW' : K₀ ⊆ W' := by
    rintro ⟨τ, x⟩ ⟨hτ, hx⟩
    have hτ' : τ = τ₀ := hτ; rw [hτ']
    refine ⟨hKW ⟨mem_singleton _, hx⟩, ?_⟩
    show 0 < σ * pθ Θ (τ₀, x)
    rw [pθ_eq_derivWithin hL hx (hdΘ _ (hKW ⟨mem_singleton _, hx⟩)) fun y hy => by
      rw [hΘK _ ⟨mem_singleton _, hy⟩, hc₀K y hy]]
    exact hσθ x hx
  obtain ⟨uo, v, huo, hv, hτ₀, hIv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hW'o hKW'
  have hτ₀' : τ₀ ∈ uo := hτ₀ rfl
  refine ⟨uo, Θ, huo, hτ₀', (hΘ.continuousOn.mono fun q hq => (huv ⟨hq.1, hIv hq.2⟩).1), ?_⟩
  intro τ hτ u' θ' hc' h0 hk' x hx
  have hmem : ∀ y ∈ v, (τ, y) ∈ W' := fun y hy => huv ⟨hτ, hy⟩
  -- the continued chart at `τ`
  set θ₁ : ℝ → ℝ := fun y => Θ (τ, y) with hθ₁
  set u₁ : ℝ → ℝ := fun y => footN S Γ Θ (τ, y) with hu₁
  have hsl : ContDiff ℝ ∞ (fun y : ℝ => ((τ, y) : ℝ × ℝ)) := contDiff_const.prodMk contDiff_id
  have hθ₁s : ContDiffOn ℝ ∞ θ₁ v := hΘ.comp hsl.contDiffOn fun y hy => (hmem y hy).1
  have hWU : ∀ q ∈ W, (q.1, Θ q) ∈ U := fun q hq => (hWprop q hq).1
  have hu₁s : ContDiffOn ℝ ∞ u₁ v :=
    (contDiffOn_footN hΓ hΘ hWU).comp hsl.contDiffOn fun y hy => (hmem y hy).1
  have hθ₁d : ∀ y ∈ v, HasDerivAt θ₁ (pθ Θ (τ, y)) y := fun y hy => hasDerivAt_pθ (hdΘ _ (hmem y hy).1)
  have hgraph₁ : ∀ y ∈ v, Γ (τ, θ₁ y) = S.Psi y (u₁ y) := by
    intro y hy
    have h := (hWprop _ (hmem y hy).1).2.1
    simp only [footEq] at h
    have h' : ⟪Γ (τ, Θ (τ, y)) - S.Γ y, S.T y⟫ = 0 := by
      rcases mul_eq_zero.1 h with h1 | h1
      · exact absurd h1 hσ
      · exact h1
    exact eq_Psi_of_inner_T h'
  have hchart₁ : IsTipChart S (fun θ => Γ (τ, θ)) L u₁ θ₁ := by
    refine ⟨(hu₁s.mono hIv).of_le (by simp), (hθ₁s.mono hIv).of_le (by simp), ?_, ?_, fun y hy => hgraph₁ y (hIv hy)⟩
    · have hmono : StrictMonoOn (fun y => σ * θ₁ y) (Icc (-L) L) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        · exact fun y hy => ((hθ₁d y (hIv hy)).const_mul σ).continuousAt.continuousWithinAt
        · intro y hy
          have hy' := hIv (interior_subset hy)
          rw [((hθ₁d y hy').const_mul σ).deriv]
          exact (hmem y hy').2
      intro a ha b hb hab
      exact hmono.injOn ha hb (by simp only [hab])
    · intro y hy
      rw [(hθ₁d y (hIv hy)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by linarith) y hy)]
      intro h0
      have := (hmem y (hIv hy)).2
      simp only [mem_preimage, mem_Ioi] at this
      rw [h0, mul_zero] at this; exact lt_irrefl _ this
  -- the base point: `Θ(τ, 0) = θ₀ 0`
  have h0I : (0 : ℝ) ∈ Icc (-L) L := ⟨by linarith, hL.le⟩
  have hbase : θ₁ 0 = θ₀ 0 := by
    have hG0 : footEq S Γ σ ((τ, 0), θ₀ 0) = 0 := by
      simp only [footEq]
      rw [← h0, hc'.graph 0 h0I, S.inner_Psi_sub_T, mul_zero]
    have hw : |θ₀ 0 - c₀ (τ, 0)| ≤ ρ := by
      simp [hc₀, projIcc_of_mem hLL h0I, hρ.le]
    exact (hWuniq _ (hmem 0 (hIv h0I)).1 _ hw hG0).symm
  exact (tipChart_unique S _ L u' θ' u₁ θ₁ hc' hchart₁ (h0.trans hbase.symm) hk' x hx).1

/-! ### Step 2: one jointly smooth chart over `[ta, tb] × [−L, L]` -/

/-- **WP-15b headline (H1, H2, H3, H4 of K5 for a smooth family of curves).** Let `Γ` be `C^∞` on an open `U` and,
for every `τ ∈ [ta, tb]`, let `u(τ, ·)` be the graph function of a (GS°)-type tip chart of `Γ(τ, ·)` on `[−L, L]`:
a tip chart `θ_τ` with `θ_τ(0) = θ_tip`, `|k u(τ, ·)| < 1`, and `(τ, θ_τ(x)) ∈ U`. Then there are an open
`W ⊇ [ta, tb] × [−L, L]` and `Θ, 𝒰`, `C^∞` on `W`, with `(τ, Θ) ∈ U`, `Γ(τ, Θ(τ, x)) = Ψ(x, 𝒰(τ, x))`,
`∂ₓΘ ≠ 0` and `1 − k𝒰 ≠ 0` on `W`, and `𝒰 = u` on `[ta, tb] × [−L, L]`. -/
theorem chart_family (hU : IsOpen U) (hΓ : ContDiffOn ℝ ∞ Γ U) {L : ℝ} (hL : 0 < L) {ta tb : ℝ}
    (hab : ta ≤ tb) {θtip : ℝ} {u : ℝ × ℝ → ℝ}
    (hGS : ∀ τ ∈ Icc ta tb, ∃ θ : ℝ → ℝ, IsTipChart S (fun θ' => Γ (τ, θ')) L (fun x => u (τ, x)) θ ∧
      θ 0 = θtip ∧ (∀ x ∈ Icc (-L) L, |S.k x * u (τ, x)| < 1) ∧ (∀ x ∈ Icc (-L) L, (τ, θ x) ∈ U)) :
    ∃ (W : Set (ℝ × ℝ)) (Θ 𝒰 : ℝ × ℝ → ℝ), IsOpen W ∧ Icc ta tb ×ˢ Icc (-L) L ⊆ W ∧
      ContDiffOn ℝ ∞ Θ W ∧ ContDiffOn ℝ ∞ 𝒰 W ∧
      (∀ p ∈ W, (p.1, Θ p) ∈ U ∧ Γ (p.1, Θ p) = S.Psi p.2 (𝒰 p) ∧ pθ Θ p ≠ 0 ∧
        alG (S.k p.2) (𝒰 p) ≠ 0) ∧
      (∀ p ∈ Icc ta tb ×ˢ Icc (-L) L, 𝒰 p = u p) := by
  have hLL : -L ≤ L := by linarith
  choose! θf hθf using hGS
  set K : Set (ℝ × ℝ) := Icc ta tb ×ˢ Icc (-L) L with hK
  set θs : ℝ × ℝ → ℝ := fun p => θf p.1 p.2 with hθs
  -- joint continuity of the tip parameter
  have hcont : ContinuousOn θs K := by
    rintro ⟨τ₀, x₀⟩ ⟨hτ₀, hx₀⟩
    obtain ⟨hc, h0, hk, hUθ⟩ := hθf τ₀ hτ₀
    obtain ⟨uo, Θ₀, huo, hτuo, hΘc, hsame⟩ := local_family hU hΓ hL hc hk hUθ
    have hnhds : uo ×ˢ Icc (-L) L ∈ 𝓝[K] (τ₀, x₀) := by
      rw [mem_nhdsWithin]
      exact ⟨uo ×ˢ univ, huo.prod isOpen_univ, ⟨hτuo, mem_univ _⟩, fun q hq => ⟨hq.1.1, hq.2.2⟩⟩
    have hev : θs =ᶠ[𝓝[K] (τ₀, x₀)] Θ₀ := by
      have hn' : uo ×ˢ univ ∈ 𝓝 (τ₀, x₀) := (huo.prod isOpen_univ).mem_nhds ⟨hτuo, mem_univ _⟩
      filter_upwards [nhdsWithin_le_nhds hn', self_mem_nhdsWithin] with q hq hqK
      obtain ⟨hc', h0', hk', -⟩ := hθf q.1 hqK.1
      exact hsame q.1 hq.1 _ _ hc' (h0'.trans h0.symm) hk' q.2 hqK.2
    have hx : θs (τ₀, x₀) = Θ₀ (τ₀, x₀) := hev.self_of_nhdsWithin ⟨hτ₀, hx₀⟩
    exact ((hΘc (τ₀, x₀) ⟨hτuo, hx₀⟩).mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq hev hx
  -- the reference root on `ℝ²`
  set c : ℝ × ℝ → ℝ := fun p => θs ((projIcc ta tb hab p.1 : ℝ), (projIcc (-L) L hLL p.2 : ℝ)) with hcdef
  have hcc : Continuous c :=
    hcont.comp_continuous
      (((continuous_subtype_val.comp continuous_projIcc).comp continuous_fst).prodMk
        ((continuous_subtype_val.comp continuous_projIcc).comp continuous_snd))
      fun p => ⟨(projIcc ta tb hab p.1).2, (projIcc (-L) L hLL p.2).2⟩
  have hcK : ∀ p ∈ K, c p = θs p := by
    rintro ⟨τ, x⟩ ⟨hτ, hx⟩
    simp [hcdef, projIcc_of_mem hab hτ, projIcc_of_mem hLL hx]
  have hUK : ∀ p ∈ K, (p.1, θs p) ∈ U := fun p hp => (hθf p.1 hp.1).2.2.2 p.2 hp.2
  -- the sign of `⟨Γ_θ, T⟩` on `K`
  have hpθc : ContinuousOn (pθ Γ) U := (contDiffOn_pθ hU hΓ).continuousOn
  have hdiffΓ : ∀ q ∈ U, DifferentiableAt ℝ Γ q := fun q hq =>
    (hΓ.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
  set f : ℝ × ℝ → ℝ := fun p => ⟪pθ Γ (p.1, θs p), S.T p.2⟫ with hfdef
  have hfc : ContinuousOn f K :=
    (hpθc.comp (continuousOn_fst.prodMk hcont) hUK).inner (S.continuous_T.comp continuous_snd).continuousOn
  have hprod : ∀ p ∈ K, derivWithin (θf p.1) (Icc (-L) L) p.2 * f p = alG (S.k p.2) (u p) := by
    rintro ⟨τ, x⟩ ⟨hτ, hx⟩
    exact tip_inner hL (hθf τ hτ).1 hx (hasDerivAt_pθ (hdiffΓ _ (hUK _ ⟨hτ, hx⟩)))
  have hfne : ∀ p ∈ K, f p ≠ 0 := fun p hp h0 => by
    have := hprod p hp; rw [h0, mul_zero] at this
    exact (alG_pos ((hθf p.1 hp.1).2.2.1 p.2 hp.2)).ne this
  obtain ⟨σ, hσ, hσf⟩ := exists_sign₂ (isPreconnected_Icc.prod isPreconnected_Icc) hfc hfne
  -- the window root around `K`
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKO : ∀ p ∈ K, (p, c p) ∈ liftDom U := fun p hp => by
    show (p.1, c p) ∈ U; rw [hcK p hp]; exact hUK p hp
  have hroot : ∀ p ∈ K, footEq S Γ σ (p, c p) = 0 := by
    rintro ⟨τ, x⟩ hp
    simp only [footEq]
    rw [hcK _ hp, show θs (τ, x) = θf τ x from rfl, (hθf τ hp.1).1.graph x hp.2, S.inner_Psi_sub_T, mul_zero]
  have hpos : ∀ p ∈ K, 0 < pz (footEq S Γ σ) (p, c p) := by
    intro p hp
    rw [pz_footEq hU hΓ σ (hKO p hp)]
    simp only
    rw [hcK p hp]; exact hσf p hp
  obtain ⟨W, Θ, ρ, hWo, hKW, hρ, hΘ, hWprop, -, hΘK⟩ :=
    window_root (isOpen_liftDom hU) (contDiffOn_footEq hU hΓ σ) hKc hcc hKO hroot hpos
  have hWU : ∀ q ∈ W, (q.1, Θ q) ∈ U := fun q hq => (hWprop q hq).1
  have h𝒰 : ContDiffOn ℝ ∞ (footN S Γ Θ) W := contDiffOn_footN hΓ hΘ hWU
  have hgraph : ∀ q ∈ W, Γ (q.1, Θ q) = S.Psi q.2 (footN S Γ Θ q) := by
    intro q hq
    have h := (hWprop q hq).2.1
    simp only [footEq] at h
    have h' : ⟪Γ (q.1, Θ q) - S.Γ q.2, S.T q.2⟫ = 0 := by
      rcases mul_eq_zero.1 h with h1 | h1
      · exact absurd h1 hσ
      · exact h1
    exact eq_Psi_of_inner_T h'
  have hΘKs : ∀ p ∈ K, Θ p = θs p := fun p hp => (hΘK p hp).trans (hcK p hp)
  have h𝒰K : ∀ p ∈ K, footN S Γ Θ p = u p := by
    rintro ⟨τ, x⟩ hp
    simp only [footN]
    rw [hΘKs _ hp, show θs (τ, x) = θf τ x from rfl, (hθf τ hp.1).1.graph x hp.2, S.inner_Psi_sub_nu]
  have hdΘ : ∀ q ∈ W, DifferentiableAt ℝ Θ q := fun q hq =>
    (hΘ.contDiffAt (hWo.mem_nhds hq)).differentiableAt (by simp)
  -- shrink `W` to where `∂ₓΘ ≠ 0` and `1 − k𝒰 ≠ 0`
  have hc1 : ContinuousOn (pθ Θ) W := (contDiffOn_pθ hWo hΘ).continuousOn
  have hc2 : ContinuousOn (fun q : ℝ × ℝ => alG (S.k q.2) (footN S Γ Θ q)) W := by
    unfold alG
    exact continuousOn_const.sub ((S.continuous_k.comp continuous_snd).continuousOn.mul h𝒰.continuousOn)
  set W₁ : Set (ℝ × ℝ) := W ∩ pθ Θ ⁻¹' {0}ᶜ with hW₁
  have hW₁o : IsOpen W₁ := hc1.isOpen_inter_preimage hWo isOpen_compl_singleton
  set W₂ : Set (ℝ × ℝ) := W₁ ∩ (fun q : ℝ × ℝ => alG (S.k q.2) (footN S Γ Θ q)) ⁻¹' {0}ᶜ with hW₂
  have hW₂o : IsOpen W₂ := (hc2.mono inter_subset_left).isOpen_inter_preimage hW₁o isOpen_compl_singleton
  have hKW₂ : K ⊆ W₂ := by
    rintro ⟨τ, x⟩ hp
    refine ⟨⟨hKW hp, ?_⟩, ?_⟩
    · show pθ Θ (τ, x) ≠ 0
      rw [pθ_eq_derivWithin hL hp.2 (hdΘ _ (hKW hp)) fun y hy => hΘKs _ ⟨hp.1, hy⟩]
      exact (hθf τ hp.1).1.θ_deriv_ne x hp.2
    · show alG (S.k x) (footN S Γ Θ (τ, x)) ≠ 0
      rw [h𝒰K _ hp]; exact (alG_pos ((hθf τ hp.1).2.2.1 x hp.2)).ne'
  refine ⟨W₂, Θ, footN S Γ Θ, hW₂o, hKW₂, hΘ.mono fun q hq => hq.1.1, h𝒰.mono fun q hq => hq.1.1,
    fun q hq => ⟨hWU q hq.1.1, hgraph q hq.1.1, hq.1.2, hq.2⟩, h𝒰K⟩

/-- info: 'CWFlow.Hairclip.Lift.local_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms local_family

/-- info: 'CWFlow.Hairclip.Lift.chart_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chart_family

end CWFlow.Hairclip.Lift
