import CWFlow.Tier3.LimitTAK
import CWFlow.Tier3.ChartGraphEvolAKFamily
import CWFlow.AK.GraphFamilyLocal
import CWFlow.Extension.LimitMAux
import CWFlow.Extension.GraphLocal

/-!
# The flow at the final time in a net chart (tier 3, P14l-b)

Almost Kähler version of `Extension/LimitMAux.lean`.  A flow `Φ` of Lagrangian immersions of `M` into `N`
(`IsFlowAKM`) is read along a parametrization `σ` of `M` and a net chart `(p, Υ, r)` of `N` as
`Yfam Φ σ p Υ = Υ⁻¹ ∘ chart p ∘ Φ t ∘ σ`, which moves by `κ • velH (scPull (A.d p) r Υ)`, `κ = ((r²)⁻¹)²`
(`cgf_hasDerivAt_Y`).  Here:

* `lmA_chart_T` (= `lm_chart_T`): if `Ybar` is smooth on `[t₁, T] × B̄₂`, equals `Yfam` for `t < T`, stays in a closed
  `K ⊆ ball 0 10` and has `‖horCL U0 D Yfam_t − 1‖ ≤ 1/8`, then `Ybar_T` is a Lagrangian immersion for
  `scPull (A.d p) r Υ` on `B₂` with the same bound, and `∂ₜ Ybar = κ • velH` holds at `T` (`limit_chart_at_T_AK`);
* `lmA_local_T` (= `lm_local_T`): transfer of these facts to the pair of charts `(α, p)` of `(M, N)`: if
  `chart p (F s (σ y)) = Υ (Y (s, y))`, then in the chart `α` of `M` the chart expression `chartMap (F T) α p` is
  a Lagrangian immersion for `A.d p` near `y` and `∂ₜ flowRepAK F α p = velH (A.d p) (chartMap (F T) α p)` at `T`
  (through `velH_target`, `velH_scaleAK`, `velH_comp`);
* `lmA_isLagH_unscale`.

Remaining for the glue (`lm_glue`): the passage from the net chart `p` to an arbitrary chart `p'` of `N`
(`IsAKMfd.compat`, `velH_target`).
-/

open Metric Set Filter Function
open CWFlow.Extension
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

theorem lmA_isLagH_unscale {d : AKData ι} {c : ℝ} (hc : c ≠ 0) {X : 𝔼 → 𝕍} {Ω : Set 𝔼}
    (h : IsLagH (scaleAK c d) X Ω) : IsLagH d X Ω := by
  refine ⟨h.isOpen, h.smooth, h.inj, fun x hx a b => ?_⟩
  have := h.lag x hx a b
  simp only [scaleAK, Matrix.smul_apply, smul_eq_mul] at this
  have e : ∑ k, ∑ l, c * d.om (X x) k l * dXi X x a k * dXi X x b l =
      c * ∑ k, ∑ l, d.om (X x) k l * dXi X x a k * dXi X x b l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [e] at this
  exact (mul_eq_zero.mp this).resolve_left hc

theorem lmA_isLagH_congr {d : AKData ι} {X X' : 𝔼 → 𝕍} {Ω Ω' : Set 𝔼}
    (hX : IsLagH d X Ω) (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) (heq : ∀ z ∈ Ω', X' z = X z) :
    IsLagH d X' Ω' := by
  have hev : ∀ z ∈ Ω', X' =ᶠ[nhds z] X := fun z hz => by
    filter_upwards [hΩ'.mem_nhds hz] with y hy using heq y hy
  refine ⟨hΩ', (hX.smooth.mono hsub).congr heq, fun z hz => ?_, fun z hz a b => ?_⟩
  · rw [(hev z hz).fderiv_eq]
    exact hX.inj z (hsub hz)
  · have h1 := hX.lag z (hsub hz) a b
    simp only [dXi_congr (hev z hz), (hev z hz).eq_of_nhds]
    exact h1

section Chart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  {A : AKMfd ι N} {Φ : ℝ → M → N} {I : Set ℝ}
  {σ : EuclideanSpace ℝ (Fin n) → M}

/-- **`lm_chart_T` in a net chart.** -/
theorem lmA_chart_T (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A)
    (hΦ : IsFlowAKM (n := n) A I Φ) (hσ : IsParam (ide n) (ball (0 : 𝔼) 6) σ)
    {r : ℝ} (hr : 0 < r) {p : N} {Υ : 𝕎 → 𝕍} (hOK : NetChartOKS A r p Υ) {t₁ T : ℝ} (hT : t₁ < T)
    (hI : Ioo t₁ T ⊆ I)
    (hgood : ∀ t ∈ Ioo t₁ T, ∀ y ∈ ball (0 : 𝔼) 2,
      (t, y) ∈ GoodSet I (ball (0 : 𝔼) 6) Φ σ p Υ)
    {y₀ : 𝕎} {K : Set 𝕎} (hKc : IsClosed K) (hKO : K ⊆ ball (0 : 𝕎) 10)
    (hYK : ∀ t ∈ Ioo t₁ T, ∀ y ∈ ball (0 : 𝔼) 2, Yfam Φ σ p Υ (t, y) ∈ K)
    (hq : ∀ t ∈ Ioo t₁ T, ∀ y ∈ ball (0 : 𝔼) 2,
      ‖fderiv ℝ (fun y' => horC U0 y₀ (Yfam Φ σ p Υ (t, y'))) y - ContinuousLinearMap.id ℝ _‖ ≤ 1 / 8)
    {Y : ℝ × 𝔼 → 𝕎} (hY : ContDiffOn ℝ ∞ Y (Icc t₁ T ×ˢ closedBall (0 : 𝔼) 2))
    (hYeq : EqOn Y (Yfam Φ σ p Υ) (Ioo t₁ T ×ˢ ball (0 : 𝔼) 2)) :
    IsLagH (scPull (n := n) (A.d p) r Υ) (fun y => Y (T, y)) (ball (0 : 𝔼) 2) ∧
    ∀ y ∈ ball (0 : 𝔼) 2, Y (T, y) ∈ K ∧
      ‖horCL U0 ∘L fderiv ℝ (fun y' => Y (T, y')) y - ContinuousLinearMap.id ℝ _‖ ≤ 1 / 8 ∧
      HasDerivWithinAt (fun s => Y (s, y))
        (((r ^ 2)⁻¹) ^ 2 • velH (scPull (n := n) (A.d p) r Υ) (fun y' => Y (T, y')) y)
        (Icc t₁ T) T := by
  have hGo := isOpen_GoodSet hΦ hσ hOK (r := r) (p := p) (Υ := Υ)
  have hsl : ∀ t ∈ Ioo t₁ T, ∀ y ∈ ball (0 : 𝔼) 2,
      (fun y' => Y (t, y')) =ᶠ[nhds y] fun y' => Yfam Φ σ p Υ (t, y') := by
    intro t ht y hy
    filter_upwards [isOpen_ball.mem_nhds hy] with y' hy'
    exact hYeq (show ((t, y') : ℝ × 𝔼) ∈ _ from ⟨ht, hy'⟩)
  have hdiff : ∀ t ∈ Ioo t₁ T, ∀ y ∈ ball (0 : 𝔼) 2,
      DifferentiableAt ℝ (fun y' => Yfam Φ σ p Υ (t, y')) y := by
    intro t ht y hy
    have hat := (cgf_contDiffOn_Y hΦ hσ hOK).contDiffAt (hGo.mem_nhds (hgood t ht y hy))
    exact (hat.comp y (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt (by simp)
  have hq' : ∀ t ∈ Ioo t₁ T, ∀ y ∈ ball (0 : 𝔼) 2,
      ‖horCL U0 ∘L fderiv ℝ (fun y' => Y (t, y')) y - ContinuousLinearMap.id ℝ _‖ ≤ 1 / 8 := by
    intro t ht y hy
    have h3 : HasFDerivAt (fun y' => horC U0 y₀ (Yfam Φ σ p Υ (t, y')))
        ((horCL U0).comp (fderiv ℝ (fun y' => Yfam Φ σ p Υ (t, y')) y)) y :=
      HasFDerivAt.comp (g := horC U0 y₀) (f := fun y' => Yfam Φ σ p Υ (t, y')) y
        (hasFDerivAt_horC (U := U0) (y₀ := y₀) (Yfam Φ σ p Υ (t, y)))
        (hdiff t ht y hy).hasFDerivAt
    have h2 : fderiv ℝ (fun y' => horC U0 y₀ (Yfam Φ σ p Υ (t, y'))) y =
        horCL U0 ∘L fderiv ℝ (fun y' => Yfam Φ σ p Υ (t, y')) y := h3.fderiv
    rw [(hsl t ht y hy).fderiv_eq, ← h2]
    exact hq t ht y hy
  have hX : ∀ t ∈ Ioo t₁ T, IsLagH (scPull (n := n) (A.d p) r Υ) (fun y => Y (t, y))
      (ball (0 : 𝔼) 2) := by
    intro t ht
    refine lmA_isLagH_congr (cgf_isLagH_Y hA hΦ hσ hOK (hI ht)) isOpen_ball
      (fun y hy => hgood t ht y hy) (fun z hz => ?_)
    exact hYeq (show ((t, z) : ℝ × 𝔼) ∈ _ from ⟨ht, hz⟩)
  have hvel : ∀ t ∈ Ioo t₁ T, ∀ y ∈ ball (0 : 𝔼) 2,
      HasDerivAt (fun s => Y (s, y))
        (((r ^ 2)⁻¹) ^ 2 • velH (scPull (n := n) (A.d p) r Υ) (fun y' => Y (t, y')) y) t := by
    intro t ht y hy
    have h1 := cgf_hasDerivAt_Y hdim hA hΦ hσ hr hOK (hI ht) (hgood t ht y hy)
    rw [velH_congr (hsl t ht y hy)]
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact hYeq (show ((s, y) : ℝ × 𝔼) ∈ _ from ⟨hs, hy⟩)
  have hYK' : ∀ t ∈ Ioo t₁ T, ∀ y ∈ ball (0 : 𝔼) 2, Y (t, y) ∈ K := fun t ht y hy => by
    rw [hYeq (show ((t, y) : ℝ × 𝔼) ∈ _ from ⟨ht, hy⟩)]
    exact hYK t ht y hy
  exact limit_chart_at_T_AK (hOK.darboux.toIsAK) hKc hKO _ hT hY (horCL U0) hq' hX hYK' hvel

/-- **`lm_local_T` in a net chart.** -/
theorem lmA_local_T (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) {F : ℝ → M → N}
    (hσ : IsParam (ide n) (ball (0 : 𝔼) 6) σ) {r : ℝ} (hr : 0 < r) {p : N} {Υ : 𝕎 → 𝕍}
    (hOK : NetChartOKS A r p Υ) {K : Set 𝕎} (hKO : K ⊆ ball (0 : 𝕎) 10) {t₁ T : ℝ} (hT : t₁ < T)
    {Y : ℝ × 𝔼 → 𝕎} (hY : ContDiffOn ℝ ∞ Y (Icc t₁ T ×ˢ closedBall (0 : 𝔼) 2))
    (hYK : ∀ s ∈ Icc t₁ T, ∀ y ∈ ball (0 : 𝔼) 2, Y (s, y) ∈ K)
    (hYF : ∀ s ∈ Icc t₁ T, ∀ y ∈ ball (0 : 𝔼) 2,
      F s (σ y) ∈ (chart (EuclideanSpace ℝ ι) p).source ∧
        chart (EuclideanSpace ℝ ι) p (F s (σ y)) = Υ (Y (s, y)))
    (hLag : IsLagH (scPull (n := n) (A.d p) r Υ) (fun y => Y (T, y)) (ball (0 : 𝔼) 2))
    (hvl : ∀ y ∈ ball (0 : 𝔼) 2, HasDerivWithinAt (fun s => Y (s, y))
      (((r ^ 2)⁻¹) ^ 2 • velH (scPull (n := n) (A.d p) r Υ) (fun y' => Y (T, y')) y)
      (Icc t₁ T) T)
    {α : M} {y x₀ : 𝔼} (hy : y ∈ chartDomE (ide n) α) (hx₀ : x₀ ∈ ball (0 : 𝔼) 2)
    (hσx : σ x₀ = chartInv (ide n) α y) :
    ∃ N' : Set 𝔼, IsOpen N' ∧ y ∈ N' ∧ N' ⊆ chartDomE (ide n) α ∧
      ContDiffWithinAt ℝ ∞ (flowRepAK (n := n) (ι := ι) F α p) (Icc t₁ T ×ˢ N') (T, y) ∧
      IsLagH (A.d p) (chartMap (n := n) (F T) α p) N' ∧
      HasDerivWithinAt (fun s => flowRepAK (n := n) (ι := ι) F α p (s, y))
        (velH (A.d p) (chartMap (n := n) (F T) α p) y) (Icc t₁ T) T := by
  classical
  have hTt : T ∈ Icc t₁ T := right_mem_Icc.mpr hT.le
  obtain ⟨τ, N', hN, hyN, hNdom, hτ, hmaps, hdet, hτy, hinv⟩ := lm_local_rep (ide n) hσ hy hx₀ hσx
  set c : ℝ := (r ^ 2)⁻¹ with hc
  have hcpos : 0 < c := inv_pos.2 (pow_pos hr 2)
  have hd₀ := hA.isAK p
  have hds : IsAK (scPull (n := n) (A.d p) r Υ) (ball (0 : 𝕎) 10) := hOK.darboux.toIsAK
  have hAKsc : IsAK (scaleAK c (A.d p)) (chart (EuclideanSpace ℝ ι) p).target :=
    isAK_scaleAK hcpos hd₀
  have hinvB : ∀ w ∈ ball (0 : 𝕎) 10, ∃ B : Matrix (Fin n ⊕ Fin n) ι ℝ,
      B * jacW Υ w = 1 ∧ jacW Υ w * B = 1 := fun w hw => hinv_scPull hdim hOK.darboux hw
  have hpb := (isAK_pullData hAKsc isOpen_ball hOK.smooth hOK.maps_target hinvB).2
  -- the identity at the points of `N'`
  have hrep : ∀ s ∈ Icc t₁ T, ∀ w ∈ N',
      F s ((chart (EuclideanSpace ℝ (Fin n)) α).symm w) ∈ (chart (EuclideanSpace ℝ ι) p).source ∧
        chart (EuclideanSpace ℝ ι) p (F s ((chart (EuclideanSpace ℝ (Fin n)) α).symm w)) =
          Υ (Y (s, τ w)) := by
    intro s hs w hw
    have e : (chart (EuclideanSpace ℝ (Fin n)) α).symm w = σ (τ w) := hinv w hw
    rw [e]
    exact hYF s hs (τ w) (hmaps w hw)
  have hτd : ∀ z ∈ N', (fderiv ℝ τ z).det ≠ 0 := fun z hz => by
    rw [im_det_eq_jacM]; exact hdet z hz
  have hΥat : ContDiffAt ℝ ∞ Υ (Y (T, x₀)) :=
    hOK.smooth.contDiffAt (isOpen_ball.mem_nhds (hKO (hYK T hTt x₀ hx₀)))
  have hZ : IsLagH (scPull (n := n) (A.d p) r Υ) (fun w => Y (T, τ w)) N' :=
    gf_isLagH_comp (X := fun y => Y (T, y)) hLag hN hτ hmaps (fun z hz => ir_inj_tau (hdet z hz))
  have hZO : ∀ w ∈ N', (fun w => Y (T, τ w)) w ∈ ball (0 : 𝕎) 10 := fun w hw =>
    hKO (hYK T hTt (τ w) (hmaps w hw))
  have hΥZ : IsLagH (scaleAK c (A.d p)) (Υ ∘ fun w => Y (T, τ w)) N' :=
    gf_isLagH_target isOpen_ball hOK.smooth hpb (fun w hw => (hinvB w hw).imp fun B hB => hB.1)
      hZ hZO
  have hΥZ' : IsLagH (A.d p) (Υ ∘ fun w => Y (T, τ w)) N' :=
    lmA_isLagH_unscale hcpos.ne' hΥZ
  have hchart : ∀ w ∈ N', chartMap (n := n) (F T) α p w = (Υ ∘ fun w => Y (T, τ w)) w := by
    intro w hw
    exact (hrep T hTt w hw).2
  have hLagN : IsLagH (A.d p) (chartMap (n := n) (F T) α p) N' :=
    lmA_isLagH_congr hΥZ' hN (subset_refl _) hchart
  refine ⟨N', hN, hyN, hNdom, ?_, hLagN, ?_⟩
  · -- smoothness
    have hf : ContDiffWithinAt ℝ ∞ (fun q : ℝ × 𝔼 => (q.1, τ q.2)) (Icc t₁ T ×ˢ N') (T, y) := by
      refine contDiffWithinAt_fst.prodMk ?_
      exact ((hτ.contDiffAt (hN.mem_nhds hyN)).comp (T, y) contDiffAt_snd).contDiffWithinAt
    have hg : ContDiffWithinAt ℝ ∞ Y (Icc t₁ T ×ˢ closedBall (0 : 𝔼) 2) (T, τ y) :=
      hY _ ⟨hTt, ball_subset_closedBall (hmaps y hyN)⟩
    have hcomp : ContDiffWithinAt ℝ ∞ (fun q : ℝ × 𝔼 => Y (q.1, τ q.2)) (Icc t₁ T ×ˢ N') (T, y) :=
      ContDiffWithinAt.comp (g := Y) (f := fun q : ℝ × 𝔼 => (q.1, τ q.2)) (T, y) hg hf (by
        rintro ⟨s, w⟩ ⟨hs, hw⟩
        exact ⟨hs, ball_subset_closedBall (hmaps w hw)⟩)
    have hΥ' : ContDiffAt ℝ ∞ Υ (Y (T, τ y)) := by rw [hτy]; exact hΥat
    have h2 := hΥ'.comp_contDiffWithinAt (g := Υ) (f := fun q : ℝ × 𝔼 => Y (q.1, τ q.2)) (T, y)
      hcomp
    refine h2.congr (fun q hq => ?_) ?_
    · exact (hrep q.1 hq.1 q.2 hq.2).2
    · exact (hrep T hTt y hyN).2
  · -- the velocity
    have hx0 : τ y = x₀ := hτy
    have h1 := hvl x₀ hx₀
    have hΥd : HasFDerivAt Υ (fderiv ℝ Υ (Y (T, x₀))) (Y (T, x₀)) :=
      (hΥat.differentiableAt (by simp)).hasFDerivAt
    have hcomp := hΥd.comp_hasDerivWithinAt T h1
    -- the value
    have hv1 : velH (A.d p) (chartMap (n := n) (F T) α p) y =
        velH (A.d p) (Υ ∘ fun w => Y (T, τ w)) y :=
      velH_congr (Filter.eventuallyEq_of_mem (hN.mem_nhds hyN) hchart)
    have hv2 : velH (scaleAK c (A.d p)) (Υ ∘ fun w => Y (T, τ w)) y =
        fderiv ℝ Υ ((fun w => Y (T, τ w)) y) (velH (scPull (n := n) (A.d p) r Υ)
          (fun w => Y (T, τ w)) y) :=
      velH_target hds hAKsc hOK.smooth hOK.maps_target hpb hinvB hZ hZO hyN
    have hv3 : velH (scaleAK c (A.d p)) (Υ ∘ fun w => Y (T, τ w)) y =
        (c⁻¹ ^ 2) • velH (A.d p) (Υ ∘ fun w => Y (T, τ w)) y :=
      velH_scaleAK hcpos hd₀ hΥZ' (fun w hw => hOK.maps_target _ (hZO w hw)) hyN
    have hv4 : velH (scPull (n := n) (A.d p) r Υ) (fun w => Y (T, τ w)) y =
        velH (scPull (n := n) (A.d p) r Υ) (fun y' => Y (T, y')) x₀ := by
      have := velH_comp hds hLag (fun x hx => hKO (hYK T hTt x hx)) hN hτ hmaps hτd hyN
      rw [← hx0]
      exact this
    have hval : velH (A.d p) (chartMap (n := n) (F T) α p) y =
        fderiv ℝ Υ (Y (T, x₀)) (c ^ 2 • velH (scPull (n := n) (A.d p) r Υ) (fun y' => Y (T, y')) x₀) := by
      rw [hv1, map_smul]
      have h5 : (c⁻¹ ^ 2) • velH (A.d p) (Υ ∘ fun w => Y (T, τ w)) y =
          fderiv ℝ Υ (Y (T, x₀)) (velH (scPull (n := n) (A.d p) r Υ) (fun y' => Y (T, y')) x₀) := by
        rw [← hv3, hv2]
        show fderiv ℝ Υ (Y (T, τ y)) _ = _
        rw [hx0, hv4]
      have hcne : c⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hcpos.ne')
      have h6 : velH (A.d p) (Υ ∘ fun w => Y (T, τ w)) y =
          (c⁻¹ ^ 2)⁻¹ • fderiv ℝ Υ (Y (T, x₀))
            (velH (scPull (n := n) (A.d p) r Υ) (fun y' => Y (T, y')) x₀) := by
        rw [← h5, smul_smul, inv_mul_cancel₀ hcne, one_smul]
      rw [h6, inv_pow, inv_inv]
    rw [hval]
    refine hcomp.congr (fun s hs => ?_) ?_
    · show flowRepAK (n := n) (ι := ι) F α p (s, y) = Υ (Y (s, x₀))
      rw [← hx0]
      exact (hrep s hs y hyN).2
    · show flowRepAK (n := n) (ι := ι) F α p (T, y) = Υ (Y (T, x₀))
      rw [← hx0]
      exact (hrep T hTt y hyN).2

end Chart

/-- info: 'CWFlow.AK.lmA_chart_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lmA_chart_T

/-- info: 'CWFlow.AK.lmA_local_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lmA_local_T

end CWFlow.AK
