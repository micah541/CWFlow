import CWFlow.Hairclip.U1.U1Statement
import CWFlow.Hairclip.K5JoinV2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# WP-19: the chart along a frame path (U-1 (a), first part)

`v44/U1_regularity_v44.tex:164–169`, proof of (a) (U1:178). Records `writeup/lean_wp/WP19/`.

From the hypotheses of `U1_statement` (WP-19-S, `U1/U1Statement.lean`): the path extends to a `C^∞` solution of the
frame ODE on an open interval (WP-15b `frame_path_extend`), the rescaled curve of the extended path is `C^∞`
(WP-15 `frameCurve_smooth`), and one jointly `C^∞` chart `(Θ, 𝒰)` lives on an open `W₀ ⊇ [τ₁, τ′] × [−60, 60]`
(WP-15b `chart_family`), equal to the (GS°) graph function `gsU` on the rectangle. A tube lemma gives an open
`T ⊇ [τ₁, τ′]` and `δ > 0` with `T × (−60 − δ, 60 + δ) ⊆ W₀`. All this is recorded in `PathChart`.

**The chart function of U-1** is `uCOf C (τ, x) = φ_δ(x) 𝒰(τ, x)` with a `C^∞` bump `φ_δ` (`= 1` on
`|x| ≤ 60 + δ/3`, `= 0` on `|x| ≥ 60 + 2δ/3`). It is `C^∞` on `T × ℝ` (not only near the rectangle), so every
slice `uC(τ, ·)`, `τ ∈ T`, is `C^∞` on all of `ℝ`. This is how RC3 F-2 (`EIReg` wants `(−1, 61)`) is resolved: the
existential chart function of U-1 is chosen cut off and extended by `0`; no statement is changed.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.U1P

open CWFlow.Curve CWFlow.Hairclip Step3 U1 GraphOp NormalChart

/-! ### The (GS°) graph function -/

theorem gsU_spec {S : Shrinker} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} {P : FramePt} (h : GSoAt S γ θtip P) :
    ∃ θ : ℝ → ℝ, IsTipChart S (P.curve γ) XS (gsU S γ θtip P) θ ∧ θ 0 = θtip ∧
      (∀ x ∈ Icc (-XS) XS, |S.k x * gsU S γ θtip P x| < 1) ∧
      (∀ x ∈ Icc (-XS) XS, |derivWithin (gsU S γ θtip P) (Icc (-XS) XS) x| < 2) := by
  unfold gsU
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- Every (GS°)-type tip chart of `Γ_P` with tip parameter `θtip` has the graph function `gsU` on `[−60, 60]`. -/
theorem eq_gsU {S : Shrinker} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} {P : FramePt} (h : GSoAt S γ θtip P)
    {u' θ' : ℝ → ℝ} (hc : IsTipChart S (P.curve γ) XS u' θ') (h0 : θ' 0 = θtip) :
    ∀ x ∈ Icc (-XS) XS, u' x = gsU S γ θtip P x := by
  obtain ⟨θ, hθ, hθ0, hk, -⟩ := gsU_spec h
  intro x hx
  exact (tipChart_unique S _ XS (gsU S γ θtip P) θ u' θ' hθ hc (hθ0.trans h0.symm) hk x hx).2.symm

/-! ### A `C^∞` bump in `x` -/

/-- `φ_δ(x) = s(((60 + 2δ/3)² − x²)/((60 + 2δ/3)² − (60 + δ/3)²))`, `s` Mathlib's `smoothTransition`. -/
def bumpX (δ x : ℝ) : ℝ :=
  Real.smoothTransition (((XS + 2 * δ / 3) ^ 2 - x ^ 2) / ((XS + 2 * δ / 3) ^ 2 - (XS + δ / 3) ^ 2))

theorem bumpX_den_pos {δ : ℝ} (hδ : 0 < δ) : 0 < (XS + 2 * δ / 3) ^ 2 - (XS + δ / 3) ^ 2 := by
  have h1 : 0 < XS + δ / 3 := by unfold XS; linarith
  have h2 : XS + δ / 3 < XS + 2 * δ / 3 := by linarith
  nlinarith

theorem bumpX_one {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : |x| ≤ XS + δ / 3) : bumpX δ x = 1 := by
  unfold bumpX
  apply Real.smoothTransition.one_of_one_le
  have hd := bumpX_den_pos hδ
  rw [one_le_div hd]
  have : x ^ 2 ≤ (XS + δ / 3) ^ 2 := by
    rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  linarith

theorem bumpX_zero {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : XS + 2 * δ / 3 ≤ |x|) : bumpX δ x = 0 := by
  unfold bumpX
  apply Real.smoothTransition.zero_of_nonpos
  have hd := bumpX_den_pos hδ
  have h0 : 0 ≤ XS + 2 * δ / 3 := by unfold XS; linarith
  have : (XS + 2 * δ / 3) ^ 2 ≤ x ^ 2 := by
    rw [← sq_abs x]; exact pow_le_pow_left₀ h0 hx 2
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le

theorem contDiff_bumpX (δ : ℝ) : ContDiff ℝ ∞ (bumpX δ) := by
  unfold bumpX
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact hs.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)

/-! ### The chart data along the path -/

/-- **The chart along a frame path** (output of WP-15b's `frame_path_extend`, WP-15's `frameCurve_smooth`, WP-15b's
`chart_family` and a tube lemma). -/
structure PathChart (S : Shrinker) (D : SlowData) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (𝒪 : Set P4)
    (Aa Ab Aβ : P4 → ℝ) (t lam xi α : ℝ → ℝ) (τ₁ τ' : ℝ) where
  t' : ℝ → ℝ
  lam' : ℝ → ℝ
  xi' : ℝ → ℝ
  α' : ℝ → ℝ
  ε : ℝ
  V : Set ℝ
  W0 : Set (ℝ × ℝ)
  Θ : ℝ × ℝ → ℝ
  𝒰 : ℝ × ℝ → ℝ
  T : Set ℝ
  δ : ℝ
  ε_pos : 0 < ε
  eq : ∀ τ ∈ Icc τ₁ τ', t' τ = t τ ∧ lam' τ = lam τ ∧ xi' τ = xi τ ∧ α' τ = α τ
  t_sm : ContDiffOn ℝ ∞ t' (Ioo (τ₁ - ε) (τ' + ε))
  lam_sm : ContDiffOn ℝ ∞ lam' (Ioo (τ₁ - ε) (τ' + ε))
  xi_sm : ContDiffOn ℝ ∞ xi' (Ioo (τ₁ - ε) (τ' + ε))
  α_sm : ContDiffOn ℝ ∞ α' (Ioo (τ₁ - ε) (τ' + ε))
  ode : ∀ τ ∈ Ioo (τ₁ - ε) (τ' + ε), (t' τ, lam' τ, xi' τ, α' τ) ∈ 𝒪 ∧
    HasDerivAt t' (lam' τ ^ 4) τ ∧
    HasDerivAt lam' (-(1 / 4 - Aa (t' τ, lam' τ, xi' τ, α' τ)) * lam' τ) τ ∧
    HasDerivAt xi' (-(lam' τ * Ab (t' τ, lam' τ, xi' τ, α' τ))) τ ∧
    HasDerivAt α' (D.lamt * α' τ + Aβ (t' τ, lam' τ, xi' τ, α' τ)) τ
  V_open : IsOpen V
  V_sub : ∀ τ ∈ V, τ ∈ Ioo (τ₁ - ε) (τ' + ε) ∧ 0 < lam' τ ∧ t' τ ∈ I
  Icc_V : Icc τ₁ τ' ⊆ V
  Γ_sm : ContDiffOn ℝ ∞ (frameCurve γ t' lam' xi') (V ×ˢ univ)
  W0_open : IsOpen W0
  rect_W0 : rect τ₁ τ' ⊆ W0
  Θ_sm : ContDiffOn ℝ ∞ Θ W0
  𝒰_sm : ContDiffOn ℝ ∞ 𝒰 W0
  W0_prop : ∀ p ∈ W0, (p.1, Θ p) ∈ V ×ˢ (univ : Set ℝ) ∧
    frameCurve γ t' lam' xi' (p.1, Θ p) = S.Psi p.2 (𝒰 p) ∧ pθ Θ p ≠ 0 ∧ alG (S.k p.2) (𝒰 p) ≠ 0
  𝒰_gsU : ∀ p ∈ rect τ₁ τ', 𝒰 p = gsU S γ θtip ⟨t p.1, lam p.1, xi p.1, α p.1⟩ p.2
  T_open : IsOpen T
  Icc_T : Icc τ₁ τ' ⊆ T
  δ_pos : 0 < δ
  tube : T ×ˢ Ioo (-XS - δ) (XS + δ) ⊆ W0

/-- `Ioo (−60 − δ) (60 + δ)` from the thickening of `[−60, 60]`. -/
theorem Ioo_subset_of_thickening {v : Set ℝ} {δ : ℝ} (hδ : 0 < δ) (h : Metric.thickening δ (Icc (-XS) XS) ⊆ v) :
    Ioo (-XS - δ) (XS + δ) ⊆ v := by
  intro y hy
  apply h
  rw [Metric.mem_thickening_iff]
  refine ⟨max (-XS) (min y XS), ⟨le_max_left _ _, max_le (by unfold XS; norm_num) (min_le_right _ _)⟩, ?_⟩
  rw [Real.dist_eq]
  rcases le_or_gt y XS with h1 | h1
  · rcases le_or_gt (-XS) y with h2 | h2
    · rw [min_eq_left h1, max_eq_right h2, sub_self, abs_zero]; exact hδ
    · rw [min_eq_left h1, max_eq_left h2.le, abs_of_neg (by linarith)]; linarith [hy.1]
  · rw [min_eq_right h1.le, max_eq_right (by unfold XS at *; linarith), abs_of_pos (by linarith)]
    linarith [hy.2]

/-- **Existence of the chart along the path** (U1:178). -/
theorem exists_pathChart (S : Shrinker) (D : SlowData) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ)
    (hγ : IsCDF I γ) (𝒪 : Set P4) (Aa Ab Aβ : P4 → ℝ) (h𝒪 : IsOpen 𝒪)
    (hAa : ContDiffOn ℝ ∞ Aa 𝒪) (hAb : ContDiffOn ℝ ∞ Ab 𝒪) (hAβ : ContDiffOn ℝ ∞ Aβ 𝒪)
    (t lam xi α : ℝ → ℝ) (τ₁ τ' : ℝ) (hlt : τ₁ < τ')
    (hpath : ∀ τ ∈ Icc τ₁ τ', K5.framePt4 t lam xi α τ ∈ 𝒪 ∧ t τ ∈ I ∧ 0 < lam τ ∧
      HasDerivWithinAt t (lam τ ^ 4) (Icc τ₁ τ') τ ∧
      HasDerivWithinAt lam (-(1 / 4 - Aa (K5.framePt4 t lam xi α τ)) * lam τ) (Icc τ₁ τ') τ ∧
      HasDerivWithinAt xi (-(lam τ * Ab (K5.framePt4 t lam xi α τ))) (Icc τ₁ τ') τ ∧
      HasDerivWithinAt α (D.lamt * α τ + Aβ (K5.framePt4 t lam xi α τ)) (Icc τ₁ τ') τ)
    (hGS : ∀ τ ∈ Icc τ₁ τ', GSoAt S γ θtip ⟨t τ, lam τ, xi τ, α τ⟩) :
    Nonempty (PathChart S D I γ θtip 𝒪 Aa Ab Aβ t lam xi α τ₁ τ') := by
  -- 1. the path, extended and smooth
  obtain ⟨t', lam', xi', α', ε, hε, heq, ht's, hl's, hx's, hα's, hode⟩ :=
    Lift.frame_path_extend (lamt := D.lamt) h𝒪 hAa hAb hAβ hlt fun τ hτ => by
      obtain ⟨h1, -, -, h2, h3, h4, h5⟩ := hpath τ hτ
      exact ⟨h1, h2, h3, h4, h5⟩
  set J : Set ℝ := Ioo (τ₁ - ε) (τ' + ε) with hJ
  have hIJ : ∀ τ ∈ Icc τ₁ τ', τ ∈ J := fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  -- 2. the rescaled curve of the extended path is smooth
  set O : Set ℝ := J ∩ lam' ⁻¹' Ioi 0 with hO
  have hOo : IsOpen O := hl's.continuousOn.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
  obtain ⟨hVo, hΓs⟩ := frameCurve_smooth I γ hγ t' lam' xi' O hOo
    (ht's.mono inter_subset_left) (hl's.mono inter_subset_left) (hx's.mono inter_subset_left)
    fun τ hτ => ne_of_gt hτ.2
  set V : Set ℝ := {τ | τ ∈ O ∧ t' τ ∈ I} with hV
  set U : Set (ℝ × ℝ) := V ×ˢ univ with hU
  have hUo : IsOpen U := hVo.prod isOpen_univ
  have hIV : ∀ τ ∈ Icc τ₁ τ', τ ∈ V := by
    intro τ hτ
    obtain ⟨e1, e2, -, -⟩ := heq τ hτ
    obtain ⟨-, hI, hl, -⟩ := hpath τ hτ
    refine ⟨⟨hIJ τ hτ, ?_⟩, ?_⟩
    · show 0 < lam' τ; rw [e2]; exact hl
    · rw [e1]; exact hI
  have hΓeq : ∀ τ ∈ Icc τ₁ τ', (fun θ => frameCurve γ t' lam' xi' (τ, θ)) =
      FramePt.curve ⟨t τ, lam τ, xi τ, α τ⟩ γ := by
    intro τ hτ
    obtain ⟨e1, e2, e3, -⟩ := heq τ hτ
    funext θ
    simp only [frameCurve, FramePt.curve, e1, e2, e3]
  -- 3. one jointly smooth chart over `[τ₁, τ′] × [−60, 60]`
  have hXS : (0 : ℝ) < XS := by norm_num [XS]
  set u : ℝ × ℝ → ℝ := fun p => gsU S γ θtip ⟨t p.1, lam p.1, xi p.1, α p.1⟩ p.2 with hu
  obtain ⟨W, Θ, 𝒰, hWo, hKW, hΘs, h𝒰s, hWprop, h𝒰u⟩ :=
    Lift.chart_family (S := S) hUo hΓs hXS hlt.le (θtip := θtip) (u := u) fun τ hτ => by
      obtain ⟨θ, hc, h0, hk, -⟩ := gsU_spec (hGS τ hτ)
      refine ⟨θ, ?_, h0, hk, fun x _ => ⟨hIV τ hτ, mem_univ _⟩⟩
      rw [hΓeq τ hτ]; exact hc
  -- 4. tube
  obtain ⟨T, v, hTo, hvo, hTsub, hvsub, hTv⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_Icc hWo hKW
  obtain ⟨δ, hδ, hδv⟩ := (isCompact_Icc (a := -XS) (b := XS)).exists_thickening_subset_open hvo hvsub
  exact ⟨⟨t', lam', xi', α', ε, V, W, Θ, 𝒰, T, δ, hε, heq, ht's, hl's, hx's, hα's, hode, hVo,
    fun τ hτ => ⟨hτ.1.1, hτ.1.2, hτ.2⟩, hIV, hΓs, hWo, hKW, hΘs, h𝒰s, hWprop, h𝒰u, hTo, hTsub, hδ,
    fun p hp => hTv ⟨hp.1, Ioo_subset_of_thickening hδ hδv hp.2⟩⟩⟩

/-! ### The cut-off chart function -/

namespace PathChart

variable {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} {𝒪 : Set P4}
  {Aa Ab Aβ : P4 → ℝ} {t lam xi α : ℝ → ℝ} {τ₁ τ' : ℝ}
  (C : PathChart S D I γ θtip 𝒪 Aa Ab Aβ t lam xi α τ₁ τ')

/-- **The chart function of U-1**: `uC(τ, x) = φ_δ(x) 𝒰(τ, x)`. -/
def uC : ℝ × ℝ → ℝ := fun p => bumpX C.δ p.2 * C.𝒰 p

/-- The near set `T × (−60 − δ/3, 60 + δ/3)`, open, where `uC = 𝒰`. -/
def Near : Set (ℝ × ℝ) := C.T ×ˢ Ioo (-XS - C.δ / 3) (XS + C.δ / 3)

theorem near_open : IsOpen C.Near := C.T_open.prod isOpen_Ioo

theorem near_sub_W0 : C.Near ⊆ C.W0 := fun p hp =>
  C.tube ⟨hp.1, by linarith [hp.2.1, C.δ_pos], by linarith [hp.2.2, C.δ_pos]⟩

theorem rect_sub_near : rect τ₁ τ' ⊆ C.Near := fun p hp =>
  ⟨C.Icc_T hp.1, by linarith [hp.2.1, C.δ_pos], by linarith [hp.2.2, C.δ_pos]⟩

theorem uC_eq_on_near {p : ℝ × ℝ} (hp : p ∈ C.Near) : C.uC p = C.𝒰 p := by
  unfold uC
  rw [bumpX_one C.δ_pos (abs_le.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩), one_mul]

theorem uC_eventuallyEq {p : ℝ × ℝ} (hp : p ∈ C.Near) : C.uC =ᶠ[𝓝 p] C.𝒰 :=
  Filter.eventuallyEq_of_mem (C.near_open.mem_nhds hp) fun _ hq => C.uC_eq_on_near hq

/-- **`uC` is `C^∞` on `T × ℝ`.** -/
theorem uC_smooth : ContDiffOn ℝ ∞ C.uC (C.T ×ˢ univ) := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  rcases lt_or_ge |p.2| (XS + 5 * C.δ / 6) with h | h
  · have hpW : p ∈ C.W0 := C.tube ⟨hp.1, by linarith [(abs_lt.1 h).1, C.δ_pos],
      by linarith [(abs_lt.1 h).2, C.δ_pos]⟩
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => bumpX C.δ q.2) p :=
      (contDiff_bumpX C.δ).contDiffAt.comp p contDiffAt_snd
    exact h1.mul (C.𝒰_sm.contDiffAt (C.W0_open.mem_nhds hpW))
  · -- `uC = 0` near `p`
    have hev : C.uC =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
      have hO : IsOpen {q : ℝ × ℝ | XS + 3 * C.δ / 4 < |q.2|} :=
        isOpen_lt continuous_const (continuous_abs.comp continuous_snd)
      have hpO : p ∈ {q : ℝ × ℝ | XS + 3 * C.δ / 4 < |q.2|} := by
        show XS + 3 * C.δ / 4 < |p.2|; linarith [C.δ_pos]
      filter_upwards [hO.mem_nhds hpO] with q hq
      have hq' : XS + 2 * C.δ / 3 ≤ |q.2| := by
        have : XS + 3 * C.δ / 4 < |q.2| := hq
        linarith [C.δ_pos]
      unfold uC
      rw [bumpX_zero C.δ_pos hq', zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev

end PathChart

end CWFlow.Hairclip.U1P
