import CWFlow.Hairclip.Lift.TipLift
import CWFlow.Hairclip.RescaledFrameStatement

/-!
# WP-15b: the (GS°) chart is jointly `C^∞` in the frame point (K5 C1 (e); Lemma `GS:lem:open`)

`writeup/lean_wp/K5_VERDICT/K5_VERDICT.md`, condition C1 (e): "the chart jointly smooth in `(t, λ, ξ, x)` (IFT1D with a
3-dimensional parameter), which WP-19 needs anyway". Records `writeup/lean_wp/WP15b/`.
Source: `writeup/lemmaU/bulk/fix27_texts_v44/GS_lemma_v44.tex:107–114` (Lemma `GS:lem:open`: "If `GS°(P₀)` holds, …
`u = 𝒰(P; x)` is jointly `C^∞` on a neighbourhood of `{P₀} × [−60, 60]`"), and `U1_regularity_v44.tex:131` (Lemma
`U:lem:graph`: "`u = 𝒰(t, λ, ξ; x)` is `C^∞` jointly in `(t, λ, ξ, x)`").

`local_chart_E` is `TipLift.local_family` for a family of curves `Γ(p, θ)` with parameter `p` in any normed space `E`,
with the smoothness kept in the conclusion: near `p₀` there is one chart `(Θ, 𝒰)`, `C^∞` on `𝒩 × v` (`v` an open
neighbourhood of `[−L, L]`, so past the ends), through the given tip chart at `p₀`, and every (GS°)-type tip chart at
`p ∈ 𝒩` with the same tip parameter *is* `(Θ(p, ·), 𝒰(p, ·))` on `[−L, L]`.

`gs_chart_joint` applies it to the rescaled curve `Γ_P(θ) = (γ(t, θ) − ξ)/λ` with `p = (t, λ, ξ)`.

Not proved here (and not claimed): that (GS°) itself persists for `P` near `P₀`. The tip condition `θ(0) = θ_tip`
needs the tip of `Γ_P` on the normal line of `S₁` at `x = 0`, which the texts get from the symmetry
(`U1_regularity_v44.tex`, "Evenness: Lemma U:lem:sym"); along the bootstrap, (GS) at every `P(τ)` is the hypothesis
supplied by Lemma `GS:lem:boot` [hand].
-/

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace CWFlow.Hairclip.Lift

open CWFlow.Curve GraphOp Step3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {S : Shrinker}

/-- `∂_θ` of `G : E × ℝ → F` (vector-valued `pz`). -/
def pzF {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (G : E × ℝ → F) (q : E × ℝ) : F :=
  fderiv ℝ G q (0, 1)

theorem hasDerivAt_sliceF {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E × ℝ → F} {p : E}
    {θ : ℝ} (h : DifferentiableAt ℝ G (p, θ)) : HasDerivAt (fun z => G (p, z)) (pzF G (p, θ)) θ := by
  have hc : HasDerivAt (fun z : ℝ => ((p, z) : E × ℝ)) ((0, 1) : E × ℝ) θ :=
    (hasDerivAt_const θ p).prodMk (hasDerivAt_id θ)
  exact h.hasFDerivAt.comp_hasDerivAt θ hc

theorem continuousOn_pzF {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E × ℝ → F}
    {O : Set (E × ℝ)} (hO : IsOpen O) (hG : ContDiffOn ℝ ∞ G O) : ContinuousOn (pzF G) O := by
  have h : ContinuousOn (fderiv ℝ G) O := hG.continuousOn_fderiv_of_isOpen hO (by simp)
  exact h.clm_apply continuousOn_const

/-- The foot-point equation for a family `Γ(p, θ)`: `σ ⟨Γ(p, θ) − S₁(x), T(x)⟩` at `((p, x), θ)`. -/
def footEqE (S : Shrinker) (Γ : E × ℝ → ℂ) (σ : ℝ) (q : (E × ℝ) × ℝ) : ℝ :=
  σ * ⟪Γ (q.1.1, q.2) - S.Γ q.1.2, S.T q.1.2⟫

/-- `⟨Γ(p, Θ) − S₁(x), ν(x)⟩`. -/
def footNE (S : Shrinker) (Γ : E × ℝ → ℂ) (Θ : E × ℝ → ℝ) (q : E × ℝ) : ℝ :=
  ⟪Γ (q.1, Θ q) - S.Γ q.2, S.nu q.2⟫

def liftDomE (U : Set (E × ℝ)) : Set ((E × ℝ) × ℝ) := {q | (q.1.1, q.2) ∈ U}

variable {Γ : E × ℝ → ℂ} {U : Set (E × ℝ)}

theorem isOpen_liftDomE (hU : IsOpen U) : IsOpen (liftDomE U) :=
  hU.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)

theorem contDiffOn_footEqE (hU : IsOpen U) (hΓ : ContDiffOn ℝ ∞ Γ U) (σ : ℝ) :
    ContDiffOn ℝ ∞ (footEqE S Γ σ) (liftDomE U) := by
  have hm : ContDiff ℝ ∞ (fun q : (E × ℝ) × ℝ => ((q.1.1, q.2) : E × ℝ)) :=
    (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  have h1 : ContDiffOn ℝ ∞ (fun q : (E × ℝ) × ℝ => Γ (q.1.1, q.2)) (liftDomE U) :=
    hΓ.comp hm.contDiffOn fun q hq => hq
  have hx : ContDiff ℝ ∞ (fun q : (E × ℝ) × ℝ => q.1.2) := contDiff_snd.comp contDiff_fst
  have h2 : ContDiffOn ℝ ∞ (fun q : (E × ℝ) × ℝ => S.Γ q.1.2) (liftDomE U) :=
    (S.smooth.comp hx).contDiffOn
  have h3 : ContDiffOn ℝ ∞ (fun q : (E × ℝ) × ℝ => S.T q.1.2) (liftDomE U) :=
    (S.contDiff_T.comp hx).contDiffOn
  exact contDiffOn_const.mul ((h1.sub h2).inner ℝ h3)

theorem pz_footEqE (hU : IsOpen U) (hΓ : ContDiffOn ℝ ∞ Γ U) (σ : ℝ) {q : (E × ℝ) × ℝ}
    (hq : q ∈ liftDomE U) : pz (footEqE S Γ σ) q = σ * ⟪pzF Γ (q.1.1, q.2), S.T q.1.2⟫ := by
  obtain ⟨⟨p, x⟩, θ⟩ := q
  have hq' : (p, θ) ∈ U := hq
  have hdG : DifferentiableAt ℝ Γ (p, θ) :=
    (hΓ.contDiffAt (hU.mem_nhds hq')).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (footEqE S Γ σ) ((p, x), θ) :=
    ((contDiffOn_footEqE hU hΓ σ).contDiffAt ((isOpen_liftDomE hU).mem_nhds hq)).differentiableAt (by simp)
  have h1 : HasDerivAt (fun z => footEqE S Γ σ ((p, x), z)) (σ * ⟪pzF Γ (p, θ), S.T x⟫) θ := by
    have hΓz : HasDerivAt (fun z => Γ (p, z) - S.Γ x) (pzF Γ (p, θ)) θ := (hasDerivAt_sliceF hdG).sub_const _
    have := (hΓz.inner ℝ (hasDerivAt_const θ (S.T x))).const_mul σ
    simpa [footEqE] using this
  exact (hasDerivAt_slice hd).unique h1

theorem contDiffOn_footNE (hΓ : ContDiffOn ℝ ∞ Γ U) {Θ : E × ℝ → ℝ} {W : Set (E × ℝ)}
    (hΘ : ContDiffOn ℝ ∞ Θ W) (hWU : ∀ q ∈ W, (q.1, Θ q) ∈ U) : ContDiffOn ℝ ∞ (footNE S Γ Θ) W := by
  have h1 : ContDiffOn ℝ ∞ (fun q : E × ℝ => Γ (q.1, Θ q)) W :=
    hΓ.comp (contDiffOn_fst.prodMk hΘ) fun q hq => hWU q hq
  have h2 : ContDiffOn ℝ ∞ (fun q : E × ℝ => S.Γ q.2) W := (S.smooth.comp contDiff_snd).contDiffOn
  have h3 : ContDiffOn ℝ ∞ (fun q : E × ℝ => S.nu q.2) W :=
    ((NormalChart.Geom.contDiff_nu S).comp contDiff_snd).contDiffOn
  exact (h1.sub h2).inner ℝ h3

theorem pz_eq_derivWithin {Θ : E × ℝ → ℝ} {g : ℝ → ℝ} {L : ℝ} {p : E} {x : ℝ} (hL : 0 < L)
    (hx : x ∈ Icc (-L) L) (hd : DifferentiableAt ℝ Θ (p, x)) (heq : ∀ y ∈ Icc (-L) L, Θ (p, y) = g y) :
    pz Θ (p, x) = derivWithin g (Icc (-L) L) x := by
  have h1 : HasDerivWithinAt g (pz Θ (p, x)) (Icc (-L) L) x :=
    (hasDerivAt_slice hd).hasDerivWithinAt.congr_of_mem (fun y hy => (heq y hy).symm) hx
  exact (h1.derivWithin (uniqueDiffOn_Icc (by linarith) x hx)).symm

/-- The continuous reference root `c₀(p, x) = θ₀(proj_{[−L, L]} x)`. -/
def refC {L : ℝ} (θ₀ : ℝ → ℝ) (hLL : -L ≤ L) (q : E × ℝ) : ℝ := θ₀ (projIcc (-L) L hLL q.2)

theorem refC_eq {L : ℝ} {θ₀ : ℝ → ℝ} (hLL : -L ≤ L) (p : E) {x : ℝ} (hx : x ∈ Icc (-L) L) :
    refC θ₀ hLL (p, x) = θ₀ x := by
  simp only [refC, projIcc_of_mem hLL hx]

theorem continuous_refC {L : ℝ} {θ₀ : ℝ → ℝ} (hLL : -L ≤ L) (hθc : ContinuousOn θ₀ (Icc (-L) L)) :
    Continuous (refC (E := E) θ₀ hLL) :=
  hθc.comp_continuous ((continuous_subtype_val.comp continuous_projIcc).comp continuous_snd)
    fun q => (projIcc (-L) L hLL q.2).2

/-- Orientation for `window_E`: a constant sign `σ` of `⟨∂_θΓ, T⟩` along the given tip chart, and then `σ θ₀′ > 0`. -/
theorem window_E_sign (hU : IsOpen U) (hΓ : ContDiffOn ℝ ∞ Γ U) {L : ℝ} (hL : 0 < L) {p₀ : E}
    {u₀ θ₀ : ℝ → ℝ} (hc : IsTipChart S (fun θ => Γ (p₀, θ)) L u₀ θ₀)
    (hk : ∀ x ∈ Icc (-L) L, |S.k x * u₀ x| < 1) (hUθ : ∀ x ∈ Icc (-L) L, (p₀, θ₀ x) ∈ U) :
    ∃ σ : ℝ, σ ≠ 0 ∧ (∀ x ∈ Icc (-L) L, 0 < σ * ⟪pzF Γ (p₀, θ₀ x), S.T x⟫) ∧
      ∀ x ∈ Icc (-L) L, 0 < σ * derivWithin θ₀ (Icc (-L) L) x := by
  have hθc : ContinuousOn θ₀ (Icc (-L) L) := hc.θ_contDiffOn.continuousOn
  have hpθc : ContinuousOn (pzF Γ) U := continuousOn_pzF hU hΓ
  have hfc : ContinuousOn (fun x => ⟪pzF Γ (p₀, θ₀ x), S.T x⟫) (Icc (-L) L) :=
    (hpθc.comp (continuousOn_const.prodMk hθc) fun x hx => hUθ x hx).inner S.continuous_T.continuousOn
  have hprod : ∀ x ∈ Icc (-L) L,
      derivWithin θ₀ (Icc (-L) L) x * ⟪pzF Γ (p₀, θ₀ x), S.T x⟫ = alG (S.k x) (u₀ x) := fun x hx =>
    tip_inner hL hc hx (hasDerivAt_sliceF
      ((hΓ.contDiffAt (hU.mem_nhds (hUθ x hx))).differentiableAt (by simp)))
  have hfne : ∀ x ∈ Icc (-L) L, ⟪pzF Γ (p₀, θ₀ x), S.T x⟫ ≠ 0 := fun x hx h0 => by
    have := hprod x hx; rw [h0, mul_zero] at this; exact (alG_pos (hk x hx)).ne this
  obtain ⟨σ, hσ, hσf⟩ := exists_sign isPreconnected_Icc hfc hfne
  refine ⟨σ, hσ, hσf, fun x hx => ?_⟩
  have h1 : 0 < (σ * derivWithin θ₀ (Icc (-L) L) x) * (σ * ⟪pzF Γ (p₀, θ₀ x), S.T x⟫) := by
    have e : (σ * derivWithin θ₀ (Icc (-L) L) x) * (σ * ⟪pzF Γ (p₀, θ₀ x), S.T x⟫) =
        σ ^ 2 * alG (S.k x) (u₀ x) := by
      rw [← hprod x hx]; ring
    rw [e]; exact mul_pos (by positivity) (alG_pos (hk x hx))
  exact (mul_pos_iff_of_pos_right (hσf x hx)).1 h1

theorem window_E_K (hU : IsOpen U) (hΓ : ContDiffOn ℝ ∞ Γ U) {L : ℝ} (hLL : -L ≤ L) {p₀ : E}
    {u₀ θ₀ : ℝ → ℝ} (hc : IsTipChart S (fun θ => Γ (p₀, θ)) L u₀ θ₀)
    (hUθ : ∀ x ∈ Icc (-L) L, (p₀, θ₀ x) ∈ U) {σ : ℝ}
    (hσf : ∀ x ∈ Icc (-L) L, 0 < σ * ⟪pzF Γ (p₀, θ₀ x), S.T x⟫) :
    ∀ q ∈ ({p₀} ×ˢ Icc (-L) L : Set (E × ℝ)), (q, refC θ₀ hLL q) ∈ liftDomE U ∧
      footEqE S Γ σ (q, refC θ₀ hLL q) = 0 ∧ 0 < pz (footEqE S Γ σ) (q, refC θ₀ hLL q) := by
  rintro ⟨p, x⟩ ⟨hp, hx⟩
  have hp' : p = p₀ := hp
  subst hp'
  have hm : ((p, x), refC θ₀ hLL (p, x)) ∈ liftDomE U := by
    show (p, refC θ₀ hLL (p, x)) ∈ U
    rw [refC_eq hLL p hx]; exact hUθ x hx
  refine ⟨hm, ?_, ?_⟩
  · simp only [footEqE]
    rw [refC_eq hLL p hx, hc.graph x hx, S.inner_Psi_sub_T, mul_zero]
  · rw [pz_footEqE hU hΓ σ hm]
    simp only
    rw [refC_eq hLL p hx]; exact hσf x hx

/-- Step A of `local_chart_E`: the window root around `{p₀} × [−L, L]`, with its orientation. -/
theorem window_E (hU : IsOpen U) (hΓ : ContDiffOn ℝ ∞ Γ U) {L : ℝ} (hL : 0 < L) (hLL : -L ≤ L) {p₀ : E}
    {u₀ θ₀ : ℝ → ℝ} (hc : IsTipChart S (fun θ => Γ (p₀, θ)) L u₀ θ₀)
    (hk : ∀ x ∈ Icc (-L) L, |S.k x * u₀ x| < 1) (hUθ : ∀ x ∈ Icc (-L) L, (p₀, θ₀ x) ∈ U) :
    ∃ (σ ρ : ℝ) (W : Set (E × ℝ)) (Θ : E × ℝ → ℝ), σ ≠ 0 ∧ IsOpen W ∧ 0 < ρ ∧ ContDiffOn ℝ ∞ Θ W ∧
      (∀ q ∈ W, (q.1, Θ q) ∈ U ∧ footEqE S Γ σ (q, Θ q) = 0) ∧
      (∀ q ∈ W, ∀ θ, |θ - refC θ₀ hLL q| ≤ ρ → footEqE S Γ σ (q, θ) = 0 → θ = Θ q) ∧
      (∀ x ∈ Icc (-L) L, (p₀, x) ∈ W ∧ Θ (p₀, x) = θ₀ x ∧ 0 < σ * pz Θ (p₀, x)) := by
  obtain ⟨σ, hσ, hσf, hσθ⟩ := window_E_sign hU hΓ hL hc hk hUθ
  have hKc : IsCompact ({p₀} ×ˢ Icc (-L) L : Set (E × ℝ)) := isCompact_singleton.prod isCompact_Icc
  have hK := window_E_K hU hΓ hLL hc hUθ hσf
  obtain ⟨W, Θ, ρ, hWo, hKW, hρ, hΘ, hWprop, hWuniq, hΘK⟩ :=
    window_root (E := E × ℝ) (G := footEqE S Γ σ) (K := {p₀} ×ˢ Icc (-L) L) (c := refC θ₀ hLL)
      (isOpen_liftDomE hU) (contDiffOn_footEqE hU hΓ σ) hKc
      (continuous_refC hLL hc.θ_contDiffOn.continuousOn) (fun q hq => (hK q hq).1)
      (fun q hq => (hK q hq).2.1) (fun q hq => (hK q hq).2.2)
  have hΘp₀ : ∀ x ∈ Icc (-L) L, Θ (p₀, x) = θ₀ x := fun x hx => by
    rw [hΘK _ ⟨mem_singleton _, hx⟩, refC_eq hLL p₀ hx]
  refine ⟨σ, ρ, W, Θ, hσ, hWo, hρ, hΘ, fun q hq => ⟨(hWprop q hq).1, (hWprop q hq).2.1⟩,
    fun q hq θ hθ hG => hWuniq q hq θ hθ hG, fun x hx => ⟨hKW ⟨mem_singleton _, hx⟩, hΘp₀ x hx, ?_⟩⟩
  have hd : DifferentiableAt ℝ Θ (p₀, x) :=
    (hΘ.contDiffAt (hWo.mem_nhds (hKW ⟨mem_singleton _, hx⟩))).differentiableAt (by simp)
  rw [pz_eq_derivWithin hL hx hd hΘp₀]
  exact hσθ x hx

/-- Step B of `local_chart_E`: on a slice where `σ ∂ₓΘ > 0`, the window root is a tip chart. -/
theorem tipChart_of_slice {σ : ℝ} (hσ : σ ≠ 0) {L : ℝ} (hL : 0 < L) {W : Set (E × ℝ)} (hWo : IsOpen W)
    {Θ : E × ℝ → ℝ} (hΘ : ContDiffOn ℝ ∞ Θ W) (hWU : ∀ q ∈ W, (q.1, Θ q) ∈ U)
    (hW0 : ∀ q ∈ W, footEqE S Γ σ (q, Θ q) = 0) (hΓ : ContDiffOn ℝ ∞ Γ U) {p : E} {v : Set ℝ}
    (hIv : Icc (-L) L ⊆ v) (hmem : ∀ y ∈ v, (p, y) ∈ W ∧ 0 < σ * pz Θ (p, y)) :
    IsTipChart S (fun θ => Γ (p, θ)) L (fun y => footNE S Γ Θ (p, y)) (fun y => Θ (p, y)) := by
  have hdΘ : ∀ q ∈ W, DifferentiableAt ℝ Θ q := fun q hq =>
    (hΘ.contDiffAt (hWo.mem_nhds hq)).differentiableAt (by simp)
  have hsl : ContDiff ℝ ∞ (fun y : ℝ => ((p, y) : E × ℝ)) := contDiff_const.prodMk contDiff_id
  have h𝒰 : ContDiffOn ℝ ∞ (footNE S Γ Θ) W := contDiffOn_footNE hΓ hΘ hWU
  have hθ₁s : ContDiffOn ℝ ∞ (fun y => Θ (p, y)) v := hΘ.comp hsl.contDiffOn fun y hy => (hmem y hy).1
  have hu₁s : ContDiffOn ℝ ∞ (fun y => footNE S Γ Θ (p, y)) v :=
    h𝒰.comp hsl.contDiffOn fun y hy => (hmem y hy).1
  have hθ₁d : ∀ y ∈ v, HasDerivAt (fun y => Θ (p, y)) (pz Θ (p, y)) y := fun y hy =>
    hasDerivAt_slice (hdΘ _ (hmem y hy).1)
  refine ⟨(hu₁s.mono hIv).of_le (by simp), (hθ₁s.mono hIv).of_le (by simp), ?_, ?_, fun y hy => ?_⟩
  · have hmono : StrictMonoOn (fun y => σ * Θ (p, y)) (Icc (-L) L) := by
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
    rw [h0, mul_zero] at this; exact lt_irrefl _ this
  · have h := hW0 _ (hmem y (hIv hy)).1
    simp only [footEqE] at h
    have h' : ⟪Γ (p, Θ (p, y)) - S.Γ y, S.T y⟫ = 0 := by
      rcases mul_eq_zero.1 h with h1 | h1
      · exact absurd h1 hσ
      · exact h1
    exact eq_Psi_of_inner_T h'

/-- **The tip chart near a parameter `p₀`, jointly smooth** (`GS_lemma_v44.tex`, Lemma `GS:lem:open`, smoothness part;
`U1_regularity_v44.tex:131–133`). -/
theorem local_chart_E (hU : IsOpen U) (hΓ : ContDiffOn ℝ ∞ Γ U) {L : ℝ} (hL : 0 < L) {p₀ : E}
    {u₀ θ₀ : ℝ → ℝ} (hc : IsTipChart S (fun θ => Γ (p₀, θ)) L u₀ θ₀)
    (hk : ∀ x ∈ Icc (-L) L, |S.k x * u₀ x| < 1) (hUθ : ∀ x ∈ Icc (-L) L, (p₀, θ₀ x) ∈ U) :
    ∃ (𝒩 : Set E) (v : Set ℝ) (Θ 𝒰 : E × ℝ → ℝ), IsOpen 𝒩 ∧ p₀ ∈ 𝒩 ∧ IsOpen v ∧ Icc (-L) L ⊆ v ∧
      ContDiffOn ℝ ∞ Θ (𝒩 ×ˢ v) ∧ ContDiffOn ℝ ∞ 𝒰 (𝒩 ×ˢ v) ∧
      (∀ q ∈ 𝒩 ×ˢ v, (q.1, Θ q) ∈ U ∧ Γ (q.1, Θ q) = S.Psi q.2 (𝒰 q) ∧ pz Θ q ≠ 0) ∧
      (∀ x ∈ Icc (-L) L, Θ (p₀, x) = θ₀ x ∧ 𝒰 (p₀, x) = u₀ x) ∧
      ∀ p ∈ 𝒩, ∀ u' θ' : ℝ → ℝ, IsTipChart S (fun θ => Γ (p, θ)) L u' θ' → θ' 0 = θ₀ 0 →
        (∀ x ∈ Icc (-L) L, |S.k x * u' x| < 1) → ∀ x ∈ Icc (-L) L, θ' x = Θ (p, x) ∧ u' x = 𝒰 (p, x) := by
  have hLL : -L ≤ L := by linarith
  obtain ⟨σ, ρ, W, Θ, hσ, hWo, hρ, hΘ, hWprop, hWuniq, hK⟩ := window_E hU hΓ hL hLL hc hk hUθ
  have hWU : ∀ q ∈ W, (q.1, Θ q) ∈ U := fun q hq => (hWprop q hq).1
  have hpθΘc : ContinuousOn (fun q => σ * pz Θ q) W := continuousOn_const.mul (continuousOn_pz hWo hΘ)
  set W' : Set (E × ℝ) := W ∩ (fun q => σ * pz Θ q) ⁻¹' Ioi 0 with hW'
  have hW'o : IsOpen W' := hpθΘc.isOpen_inter_preimage hWo isOpen_Ioi
  have hKW' : {p₀} ×ˢ Icc (-L) L ⊆ W' := by
    rintro ⟨p, x⟩ ⟨hp, hx⟩
    have hp' : p = p₀ := hp
    rw [hp']
    exact ⟨(hK x hx).1, (hK x hx).2.2⟩
  obtain ⟨𝒩, v, h𝒩, hv, hp₀, hIv, h𝒩v⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hW'o hKW'
  have hp₀' : p₀ ∈ 𝒩 := hp₀ rfl
  have hsub : 𝒩 ×ˢ v ⊆ W := fun q hq => (h𝒩v hq).1
  have hgraph : ∀ q ∈ W, Γ (q.1, Θ q) = S.Psi q.2 (footNE S Γ Θ q) := by
    intro q hq
    have h := (hWprop q hq).2
    simp only [footEqE] at h
    have h' : ⟪Γ (q.1, Θ q) - S.Γ q.2, S.T q.2⟫ = 0 := by
      rcases mul_eq_zero.1 h with h1 | h1
      · exact absurd h1 hσ
      · exact h1
    exact eq_Psi_of_inner_T h'
  have h𝒰 : ContDiffOn ℝ ∞ (footNE S Γ Θ) W := contDiffOn_footNE hΓ hΘ hWU
  have hslice : ∀ p ∈ 𝒩, ∀ y ∈ v, (p, y) ∈ W ∧ 0 < σ * pz Θ (p, y) := fun p hp y hy => h𝒩v ⟨hp, hy⟩
  refine ⟨𝒩, v, Θ, footNE S Γ Θ, h𝒩, hp₀', hv, hIv, hΘ.mono hsub, h𝒰.mono hsub, fun q hq => ⟨hWU q (hsub hq),
    hgraph q (hsub hq), fun h0 => ?_⟩, fun x hx => ⟨(hK x hx).2.1, ?_⟩, ?_⟩
  · have := (h𝒩v hq).2
    simp only [mem_preimage, mem_Ioi] at this
    rw [h0, mul_zero] at this; exact lt_irrefl _ this
  · simp only [footNE]; rw [(hK x hx).2.1, hc.graph x hx, S.inner_Psi_sub_nu]
  intro p hp u' θ' hc' h0 hk'
  have hchart₁ := tipChart_of_slice hσ hL hWo hΘ hWU (fun q hq => (hWprop q hq).2) hΓ hIv (hslice p hp)
  have h0I : (0 : ℝ) ∈ Icc (-L) L := ⟨by linarith, hL.le⟩
  have hbase : Θ (p, 0) = θ₀ 0 := by
    have hG0 : footEqE S Γ σ ((p, 0), θ₀ 0) = 0 := by
      simp only [footEqE]
      rw [← h0, hc'.graph 0 h0I, S.inner_Psi_sub_T, mul_zero]
    have hw : |θ₀ 0 - refC θ₀ hLL (p, 0)| ≤ ρ := by
      rw [refC_eq hLL p h0I, sub_self, abs_zero]; exact hρ.le
    exact (hWuniq _ (hslice p hp 0 (hIv h0I)).1 _ hw hG0).symm
  intro x hx
  exact tipChart_unique S _ L u' θ' _ _ hc' hchart₁ (h0.trans hbase.symm) hk' x hx

/-! ### The rescaled curve as a function of `(t, λ, ξ)` -/

/-- The rescaled curve `Γ_P(θ) = (γ(t, θ) − ξ)/λ` as a function of `((t, λ, ξ), θ)`
(`U1_regularity_v44.tex:123`, `:133`: "`G(t, λ, ξ, θ) = (Φ(t − t₁, θ) − ξ e₁)/λ`"). -/
def frameFam (γ : ℝ × ℝ → ℂ) (q : (ℝ × ℝ × ℝ) × ℝ) : ℂ :=
  (γ (q.1.1, q.2) - (q.1.2.2 : ℂ)) / (q.1.2.1 : ℂ)

theorem frameFam_eq (γ : ℝ × ℝ → ℂ) (t lam xi : ℝ → ℝ) (τ θ : ℝ) :
    frameFam γ ((t τ, lam τ, xi τ), θ) = frameCurve γ t lam xi (τ, θ) := rfl

/-- The domain `{t ∈ I, λ ≠ 0}` of the rescaled curve. -/
def frameDom (I : Set ℝ) : Set ((ℝ × ℝ × ℝ) × ℝ) := {q | q.1.1 ∈ I ∧ q.1.2.1 ≠ 0}

theorem frameFam_smooth {I : Set ℝ} {γ : ℝ × ℝ → ℂ} (hγ : IsCDF I γ) :
    IsOpen (frameDom I) ∧ ContDiffOn ℝ ∞ (frameFam γ) (frameDom I) := by
  have ht : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => q.1.1 := continuous_fst.comp continuous_fst
  have hl : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => q.1.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_fst)
  refine ⟨(hγ.isOpen.preimage ht).inter (isOpen_ne_fun hl continuous_const), ?_⟩
  have hm : ContDiff ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℝ => ((q.1.1, q.2) : ℝ × ℝ)) :=
    (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  have hg : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℝ => γ (q.1.1, q.2)) (frameDom I) :=
    hγ.smooth.comp hm.contDiffOn fun q hq => ⟨hq.1, mem_univ _⟩
  have hc : ∀ {f : (ℝ × ℝ × ℝ) × ℝ → ℝ}, ContDiff ℝ ∞ f →
      ContDiffOn ℝ ∞ (fun q => ((f q : ℝ) : ℂ)) (frameDom I) :=
    fun hf => (Complex.ofRealCLM.contDiff.comp hf).contDiffOn
  have hxi : ContDiff ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℝ => q.1.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
  have hlam : ContDiff ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℝ => q.1.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
  have hli : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℝ => ((q.1.2.1 : ℝ) : ℂ)⁻¹) (frameDom I) :=
    (hc hlam).inv fun q hq => by exact_mod_cast hq.2
  refine ((hg.sub (hc hxi)).mul hli).congr fun q _ => ?_
  simp only [frameFam, div_eq_mul_inv]

/-- **The (GS°) chart is jointly `C^∞` in `(t, λ, ξ, x)`** (`GS_lemma_v44.tex`, Lemma `GS:lem:open`, smoothness
part; K5 C1 (e)). If (GS°) holds at `P₀ = (t₀, λ₀, ξ₀, α₀)` with `t₀ ∈ I`, `λ₀ ≠ 0`, there are an open `𝒩 ∋ (t₀, λ₀, ξ₀)`,
an open `v ⊇ [−60, 60]` and `𝒰`, `C^∞` on `𝒩 × v`, such that for every `(t, λ, ξ) ∈ 𝒩` and every `α`, every tip chart
of `Γ_P` on `|x| ≤ 60` with the tip parameter of `P₀` and `|k u| < 1` has graph function `𝒰((t, λ, ξ), ·)` on
`[−60, 60]`; at `P₀` that is the (GS°) graph function. -/
theorem gs_chart_joint {I : Set ℝ} {γ : ℝ × ℝ → ℂ} (hγ : IsCDF I γ) {θtip : ℝ} {P₀ : FramePt}
    (hI : P₀.t ∈ I) (hl : P₀.lam ≠ 0) (hGS : GSoAt S γ θtip P₀) :
    ∃ (𝒩 : Set (ℝ × ℝ × ℝ)) (v : Set ℝ) (𝒰 : (ℝ × ℝ × ℝ) × ℝ → ℝ), IsOpen 𝒩 ∧ (P₀.t, P₀.lam, P₀.xi) ∈ 𝒩 ∧
      IsOpen v ∧ Icc (-XS) XS ⊆ v ∧ ContDiffOn ℝ ∞ 𝒰 (𝒩 ×ˢ v) ∧
      ∀ P : FramePt, (P.t, P.lam, P.xi) ∈ 𝒩 → ∀ u' θ' : ℝ → ℝ, IsTipChart S (P.curve γ) XS u' θ' →
        θ' 0 = θtip → (∀ x ∈ Icc (-XS) XS, |S.k x * u' x| < 1) →
          ∀ x ∈ Icc (-XS) XS, u' x = 𝒰 ((P.t, P.lam, P.xi), x) := by
  obtain ⟨u₀, θ₀, hc, h0, hk, -⟩ := hGS
  obtain ⟨hDo, hDs⟩ := frameFam_smooth hγ
  have hcurve : ∀ P : FramePt, P.curve γ = fun θ => frameFam γ ((P.t, P.lam, P.xi), θ) := fun P => rfl
  rw [hcurve] at hc
  obtain ⟨𝒩, v, Θ, 𝒰, h𝒩, hp₀, hv, hIv, -, h𝒰s, -, -, huniq⟩ :=
    local_chart_E hDo hDs (by norm_num [XS] : (0 : ℝ) < XS) hc hk fun x _ => ⟨hI, hl⟩
  refine ⟨𝒩, v, 𝒰, h𝒩, hp₀, hv, hIv, h𝒰s, fun P hP u' θ' hc' h0' hk' x hx => ?_⟩
  rw [hcurve] at hc'
  exact (huniq _ hP u' θ' hc' (h0'.trans h0.symm) hk' x hx).2

/-- info: 'CWFlow.Hairclip.Lift.local_chart_E' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms local_chart_E

/-- info: 'CWFlow.Hairclip.Lift.gs_chart_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gs_chart_joint

end CWFlow.Hairclip.Lift
