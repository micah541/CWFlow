import CWFlow.Tier3.SeamCheckAK

/-!
# Chart derivative of the cut-off energy, with `μ` independent of `Λ, ε` (P14k)

`exists_const_chart_energy_derivAKU` is `exists_const_chart_energy_derivAK` with the quantifiers reordered
(`μ` first, then `Λ`, `ε`, then `C`); the proof is that of `exists_const_chart_energy_derivAK`, copied.
`exists_const_net_energy_derivAK`: the same uniformly over the charts `k : Fin D.K` of a Darboux net, with the factor
`(eFacAK r n l)⁻¹ ((r²)⁻¹)²` absorbed: `lam`, `ε`, `C` do not depend on the chart.
-/

open Set Function Metric MeasureTheory TopologicalSpace
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Matrix Topology Manifold RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

section Main

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
  {A : AKMfd ι N}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

theorem exists_const_chart_energy_derivAKU [FiniteDimensional ℝ 𝕎]
    (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) {r : ℝ} (hr : 0 < r) {pk : N} {Υ : 𝕎 → 𝕍}
    (hOK : NetChartOKS A r pk Υ) (l : ℕ) (hl : 1 ≤ l)
    {c₀ K₃ δ : ℝ} (hc₀ : c₀ ≤ 1 / 100) (hδ : δ ≤ 1 / 8) (hK₃ : K₃ ≤ 1) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (Λ : ℝ) (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {I : Set ℝ} {Φ : ℝ → M → N}, IsFlowAKM (n := n) A I Φ → ∀ {t₀ : ℝ}, t₀ ∈ I →
      ∀ {y₀ : 𝕎} {σ : 𝔼 → M} {φ₀ : 𝔼 → ℝ}, GraphChartDataS pk Υ (Φ t₀) c₀ δ y₀ σ φ₀ →
      (∀ x ∈ ball (0 : 𝔼) 6, ‖jet 3 φ₀ x‖ ≤ K₃) →
      ∀ {ρ : 𝔼 → ℝ}, IsCutoff ρ Λ → tsupport ρ ⊆ ball (0 : 𝔼) (7 / 4) →
      ∃ D : ℝ,
        HasDerivAt (fun s => ∫ x in ball (0 : 𝔼) 6,
          ρ x ^ 2 * densAtAK A (fun d X => eDensH d X l) (Φ s) σ x) D t₀ ∧
        D ≤ (eFacAK r n l)⁻¹ * ((r ^ 2)⁻¹) ^ 2 *
          (-(2 * μ) * (∫ x, ρ x ^ 2 * ‖jet (l + 5) φ₀ x‖ ^ 2)
            + ε * (∫ x in ball (0 : 𝔼) (9 / 4), ‖jet (l + 5) φ₀ x‖ ^ 2)
            + ε * energy3 (l + 2) (7 / 2) φ₀ + C * (1 + energy3 (l + 1) (7 / 2) φ₀)) := by
  classical
  have hfpos : 0 < (eFacAK r n l)⁻¹ := inv_pos.2 (eFacAK_pos hr n l)
  set d := scPull (n := n) (A.d pk) r Υ with hddef
  have hd : IsDarboux d (ball (0 : 𝕎) 10) := hOK.darboux
  set N' : ℕ := l + 7 with hN'
  obtain ⟨μ, hμ, hμC⟩ := exists_const_local_evolutionH hd (N := N') (k := l) hl le_rfl
    isCompact_KstdH KstdH_subset_UH 4
  obtain ⟨A₀, hAd, hsub⟩ :=
    exists_admH_of_compact (N := N') hd.isOpen isCompact_KstdH KstdH_subset_UH 4
  refine ⟨μ, hμ, fun Λ ε hε => ?_⟩
  obtain ⟨C₁, hC₁0, hC₁⟩ := hμC Λ (half_pos hε)
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_const_gauge_termH (k := l) hl le_rfl hd.toIsAK hAd Λ (half_pos hε)
  refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, ?_⟩
  intro I Φ hΦ t₀ ht₀ y₀ σ φ₀ hch hK ρ hρ hρs
  have hy₀n : ‖y₀‖ ≤ 1 / 8 := hch.norm_lt.le.trans hδ
  have hh8 : ‖hpartS y₀‖ ≤ 1 / 8 := (norm_hpartS_le y₀).trans hy₀n
  obtain ⟨δ', hδ', hδI, hgood, ξ, Ψ, hGE, hΨs, hξs, hΨ0, hξ0, hper⟩ :=
    exists_chart_graphEvolAK hdim hA hr hOK N' (by omega) hc₀ hδ hK₃ hΦ ht₀ hch hK
  set κ : ℝ := ((r ^ 2)⁻¹) ^ 2 with hκdef
  have hκ : 0 < κ := by positivity
  set h := hpartS y₀ with hhdef
  set T : Set ℝ := Ioo (t₀ - δ') (t₀ + δ') with hT
  have hTo : IsOpen T := isOpen_Ioo
  have ht₀T : t₀ ∈ T := ⟨by linarith, by linarith⟩
  set Y := Yfam Φ σ pk Υ with hYdef
  have hb236 : ball (0 : 𝔼) (23 / 4) ⊆ ball (0 : 𝔼) 6 := ball_subset_ball (by norm_num)
  have hYT : ContDiffOn ℝ ∞ Y (T ×ˢ ball (0 : 𝔼) (23 / 4)) :=
    (cgf_contDiffOn_Y hΦ hch.param hOK).mono fun q hq => hgood q.1 hq.1 q.2 hq.2
  have hvelY : ∀ t ∈ T, ∀ y ∈ ball (0 : 𝔼) (23 / 4),
      HasDerivAt (fun s => Y (s, y)) (κ • velH d (fun y' => Y (t, y')) y) t := fun t ht y hy =>
    cgf_hasDerivAt_Y hdim hA hΦ hch.param hr hOK (hδI ht) (hgood t ht y hy)
  have hYO : ∀ t ∈ T, ∀ y ∈ ball (0 : 𝔼) (23 / 4), Y (t, y) ∈ ball (0 : 𝕎) 10 := fun t ht y hy =>
    (invFunOn_pos (hgood t ht y hy).2).1
  have hY0 : ∀ y ∈ ball (0 : 𝔼) 6, Y (t₀, y) = y₀ + graphH φ₀ y := by
    intro y hy
    obtain ⟨-, hchart, hball, -, -⟩ := hch.graph y hy
    show invFunOn Υ (ball (0 : 𝕎) 10) (chart (EuclideanSpace ℝ ι) pk (Φ t₀ (σ y))) = _
    rw [hchart]
    exact invFunOn_apply_image hOK.injOn hball
  have hgraph0 : ∀ y ∈ ball (0 : 𝔼) (23 / 4), horC U0 y₀ (Y (t₀, y)) = y := fun y hy => by
    rw [hY0 y (hb236 hy)]; exact horC_graphH _ _ _
  have hκs : ∀ t : ℝ, t₀ + κ * (t - t₀) / κ = t := fun t => by field_simp; ring
  -- admissibility in `t`-time
  have hadmT : ∀ t ∈ T, ∀ w ∈ ball (0 : 𝔼) 3,
      jp N' (fun y => Ψ (t, y - h)) w ∈ admSetH n N' (KstdH n) 4 := by
    intro t ht w hw
    have hs : κ * (t - t₀) ∈ (fun s => t₀ + s / κ) ⁻¹' T := by
      show t₀ + κ * (t - t₀) / κ ∈ T
      rw [hκs]; exact ht
    have := hGE.adm _ hs w hw
    simpa only [hκs] using this
  have hρh : IsCutoff (fun w => ρ (w - h)) Λ := isCutoff_shift hρ hρs hh8
  have hρ0 : ∀ y, y ∉ ball (0 : 𝔼) 2 → ρ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport (fun hy' => hy (hρ.supp hy'))
  have hΨ₀ : ContDiff ℝ ∞ (fun y => Ψ (t₀, y)) := contDiff_slice hTo hΨs ht₀T
  have hΨh₀ : ContDiff ℝ ∞ (fun y => Ψ (t₀, y - h)) := hΨ₀.comp (contDiff_id.sub contDiff_const)
  -- the local evolution inequality (time rescaled)
  set Φt : ℝ × 𝔼 → ℝ := fun q => Ψ (t₀ + q.1 / κ, q.2 - h) with hΦt
  have h0T' : (0 : ℝ) ∈ (fun s => t₀ + s / κ) ⁻¹' T := by
    show t₀ + 0 / κ ∈ T
    simpa using ht₀T
  obtain ⟨D₁s, hD₁s, hD₁le⟩ := hC₁ ((fun s => t₀ + s / κ) ⁻¹' T) Φt hGE (fun w => ρ (w - h)) hρh 0 h0T'
  have hF₁w : HasDerivAt (fun t : ℝ => ∫ w, ρ (w - h) ^ 2 * eSymH d l (jp N' (fun y => Ψ (t, y - h)) w))
      (κ * D₁s) t₀ := by
    have hl' : HasDerivAt (fun t : ℝ => κ * (t - t₀)) κ t₀ := by
      simpa using ((hasDerivAt_id t₀).sub_const t₀).const_mul κ
    have hD : HasDerivAt (fun s : ℝ => ∫ x, (fun w => ρ (w - h)) x ^ 2 *
        eSymH d l (jp N' (fun y => Φt (s, y)) x)) D₁s ((fun t : ℝ => κ * (t - t₀)) t₀) := by
      have : (fun t : ℝ => κ * (t - t₀)) t₀ = 0 := by simp
      rw [this]; exact hD₁s
    have := hD.scomp t₀ hl'
    have hfun : ((fun s : ℝ => ∫ x, (fun w => ρ (w - h)) x ^ 2 *
        eSymH d l (jp N' (fun y => Φt (s, y)) x)) ∘ fun t : ℝ => κ * (t - t₀)) =
        fun t : ℝ => ∫ w, ρ (w - h) ^ 2 * eSymH d l (jp N' (fun y => Ψ (t, y - h)) w) := by
      funext t
      simp only [Function.comp_apply, hΦt, hκs]
    rw [hfun] at this
    simpa [smul_eq_mul, mul_comm] using this
  -- the integrand in the variable `z`
  set Eq' : ℝ × 𝔼 → ℝ := fun q => eSymH d l (jp N' (fun y => Ψ (q.1, y - h)) (q.2 + h)) with hEq
  have hF₁ : HasDerivAt (fun t : ℝ => ∫ z, ρ z ^ 2 * Eq' (t, z)) (κ * D₁s) t₀ := by
    refine hF₁w.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    show (∫ z, ρ z ^ 2 * eSymH d l (jp N' (fun y => Ψ (t, y - h)) (z + h))) =
      ∫ w, ρ (w - h) ^ 2 * eSymH d l (jp N' (fun y => Ψ (t, y - h)) w)
    have := integral_shift (fun w => ρ (w - h) ^ 2 * eSymH d l (jp N' (fun y => Ψ (t, y - h)) w)) h
    simp only [add_sub_cancel_right] at this
    exact this
  -- smoothness of the energy density along the graph family
  have hΨ' : ContDiffOn ℝ ∞ (fun q : ℝ × 𝔼 => Ψ (q.1, q.2 - h)) (T ×ˢ (univ : Set 𝔼)) :=
    hΨs.comp (contDiffOn_fst.prodMk (contDiffOn_snd.sub contDiffOn_const))
      (fun q hq => ⟨hq.1, mem_univ _⟩)
  have hAo := isSymbol_eSymH hd.toIsAK hAd l (by omega : l + 3 ≤ N')
  have hOT : IsOpen (T ×ˢ ball (0 : 𝔼) (23 / 8)) := hTo.prod isOpen_ball
  have hOT5 : IsOpen (T ×ˢ ball (0 : 𝔼) 5) := hTo.prod isOpen_ball
  have hz3 : ∀ z ∈ ball (0 : 𝔼) (23 / 8), z + h ∈ ball (0 : 𝔼) 3 := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    calc ‖z + h‖ ≤ ‖z‖ + ‖h‖ := norm_add_le _ _
      _ < 3 := by linarith
  have hEs : ContDiffOn ℝ ∞ Eq' (T ×ˢ ball (0 : 𝔼) (23 / 8)) := by
    have h1 := contDiffOn_symbol_slice hAo hTo hΨ'
    have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × 𝔼 => ((q.1, q.2 + h) : ℝ × 𝔼))
        (T ×ˢ ball (0 : 𝔼) (23 / 8)) := by fun_prop
    refine (h1.comp h2 ?_).congr (fun q _ => rfl)
    intro q hq
    exact ⟨⟨hq.1, mem_univ _⟩, hsub (hadmT q.1 hq.1 (q.2 + h) (hz3 q.2 hq.2))⟩
  have hG : ContDiffOn ℝ ∞ (fun q : ℝ × 𝔼 => (ρ (ξ q) ^ 2 - ρ q.2 ^ 2) * Eq' q)
      (T ×ˢ ball (0 : 𝔼) (23 / 8)) := by
    have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × 𝔼 => ρ (ξ q)) (T ×ˢ ball (0 : 𝔼) (23 / 8)) :=
      hρ.smooth.comp_contDiffOn (hξs.mono (prod_mono subset_rfl (ball_subset_ball (by norm_num))))
    have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × 𝔼 => ρ q.2) (T ×ˢ ball (0 : 𝔼) (23 / 8)) :=
      hρ.smooth.comp_contDiffOn contDiffOn_snd
    exact ((h1.pow 2).sub (h2.pow 2)).mul hEs
  -- a cutoff equal to one on the ball of radius `11/4`
  obtain ⟨ρ', hρ'c, hρ'cs, hρ'1, hρ'ts⟩ : ∃ ρ' : 𝔼 → ℝ, Continuous ρ' ∧ HasCompactSupport ρ' ∧
      (∀ x ∈ closedBall (0 : 𝔼) (11 / 4), ρ' x = 1) ∧ tsupport ρ' ⊆ ball (0 : 𝔼) (23 / 8) := by
    let b : ContDiffBump (0 : 𝔼) := ⟨11 / 4, 14 / 5, by norm_num, by norm_num⟩
    refine ⟨b, b.continuous, b.hasCompactSupport, fun x hx => b.one_of_mem_closedBall hx, ?_⟩
    rw [b.tsupport_eq]
    exact closedBall_subset_ball (by norm_num : (14 / 5 : ℝ) < 23 / 8)
  have hρ'0 : ∀ x, x ∉ ball (0 : 𝔼) 3 → ρ' x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h' => hx (ball_subset_ball (by norm_num) (hρ'ts h')))
  have hB : HasDerivAt (fun s : ℝ => ∫ x, ρ' x * ((ρ (ξ (s, x)) ^ 2 - ρ x ^ 2) * Eq' (s, x)))
      (∫ x, ρ' x * fderiv ℝ (fun q : ℝ × 𝔼 => (ρ (ξ q) ^ 2 - ρ q.2 ^ 2) * Eq' q) (t₀, x) (1, 0)) t₀ :=
    hasDerivAt_integral_mul_slice hOT hG hρ'c hρ'cs (fun x hx => ⟨ht₀T, hρ'ts hx⟩)
  -- the value of the derivative of the reparametrization term
  have hjpA : ∀ x ∈ ball (0 : 𝔼) (23 / 8), jp N' (fun y => Ψ (t₀, y - h)) (x + h) ∈ A₀ :=
    fun x hx => hsub (hadmT t₀ ht₀T (x + h) (hz3 x hx))
  have hpt : ∀ x ∈ ball (0 : 𝔼) (23 / 8),
      fderiv ℝ (fun q : ℝ × 𝔼 => (ρ (ξ q) ^ 2 - ρ q.2 ^ 2) * Eq' q) (t₀, x) (1, 0) =
      -(κ * (Eq' (t₀, x) * ∑ c : Fin n, fderiv ℝ (fun y => ρ y ^ 2) x (EuclideanSpace.single c 1) *
        vSymH d (jp N' (fun y => Ψ (t₀, y - h)) (x + h)) c)) := by
    intro x hx
    have hx5 : x ∈ ball (0 : 𝔼) 5 := ball_subset_ball (by norm_num) hx
    have hx4 : x ∈ ball (0 : 𝔼) 4 := ball_subset_ball (by norm_num) hx
    have hm5 : (t₀, x) ∈ T ×ˢ ball (0 : 𝔼) 5 := ⟨ht₀T, hx5⟩
    have hm3 : (t₀, x) ∈ T ×ˢ ball (0 : 𝔼) (23 / 8) := ⟨ht₀T, hx⟩
    have hξd : DifferentiableAt ℝ ξ (t₀, x) :=
      (hξs.contDiffAt (hOT5.mem_nhds hm5)).differentiableAt (by simp)
    have hed : DifferentiableAt ℝ Eq' (t₀, x) :=
      (hEs.contDiffAt (hOT.mem_nhds hm3)).differentiableAt (by simp)
    have hGd : DifferentiableAt ℝ (fun q : ℝ × 𝔼 => (ρ (ξ q) ^ 2 - ρ q.2 ^ 2) * Eq' q) (t₀, x) :=
      (hG.contDiffAt (hOT.mem_nhds hm3)).differentiableAt (by simp)
    rw [cd_dG hρ.smooth (hξ0 x hx5) hξd hed hGd]
    have hdt := cdA_dtxi hTo ht₀T hYT hξs hξ0 (fun t ht x hx => ((hper t ht).2.2.1 x hx))
      (V := fun y => κ • velH d (fun y' => Y (t₀, y')) y) (fun y hy => hvelY t₀ ht₀T y hy) hgraph0 hx5
    -- the velocity at `t₀`
    have hYg : ∀ u ∈ ball (0 : 𝔼) 4, Y (t₀, u) = y₀ + graphH (fun x' => Ψ (t₀, x')) u := by
      intro u hu
      have := ((hper t₀ ht₀T).2.2.2.1 u hu)
      rwa [hξ0 u (ball_subset_ball (by norm_num) hu)] at this
    have hvel : velH d (fun y' => Y (t₀, y')) x =
        velH d (fun u => y₀ + graphH (fun x' => Ψ (t₀, x')) u) x := by
      refine velH_congr ?_
      filter_upwards [isOpen_ball.mem_nhds hx4] with u hu using hYg u hu
    have hxO : y₀ + graphH (fun x' => Ψ (t₀, x')) x ∈ ball (0 : 𝕎) 10 := by
      rw [← hYg x hx4]
      exact hYO t₀ ht₀T x (ball_subset_ball (by norm_num) hx)
    rw [velH_shift_graphH hd hΨ₀ hch.hor hxO] at hvel
    have hhor : ∀ c, velH d (graphH (fun w => Ψ (t₀, w - h))) (x + h) (Sum.inl c) =
        vSymH d (jp N' (fun y => Ψ (t₀, y - h)) (x + h)) c := fun c =>
      horC_velH_graphH hd hAd hΨh₀ (by omega) (hjpA x hx) c
    have hm := cd_match (fderiv ℝ (fun y => ρ y ^ 2) x) (fderiv ℝ ξ (t₀, x) (1, 0))
      (fun c => κ * vSymH d (jp N' (fun y => Ψ (t₀, y - h)) (x + h)) c) (fun c => by
        have := congrArg (fun v : 𝔼 => v c) hdt
        simp only [PiLp.neg_apply, horCL_U0, PiLp.smul_apply, smul_eq_mul] at this
        rw [this, hvel, hhor c]) (Eq' (t₀, x))
    rw [hm]
    congr 1
    have : ∑ c, fderiv ℝ (fun y => ρ y ^ 2) x (EuclideanSpace.single c 1) *
        (κ * vSymH d (jp N' (fun y => Ψ (t₀, y - h)) (x + h)) c) =
        κ * ∑ c, fderiv ℝ (fun y => ρ y ^ 2) x (EuclideanSpace.single c 1) *
          vSymH d (jp N' (fun y => Ψ (t₀, y - h)) (x + h)) c := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [this]; ring
  -- the gauge term
  set gaugeFn : 𝔼 → ℝ := fun x => Eq' (t₀, x) * ∑ c : Fin n,
    fderiv ℝ (fun y => ρ y ^ 2) x (EuclideanSpace.single c 1) *
      vSymH d (jp N' (fun y => Ψ (t₀, y - h)) (x + h)) c with hgaugeFn
  have hρ'0b : ∀ x, x ∉ ball (0 : 𝔼) (23 / 8) → ρ' x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h' => hx (hρ'ts h'))
  have hBd : (∫ x, ρ' x * fderiv ℝ (fun q : ℝ × 𝔼 => (ρ (ξ q) ^ 2 - ρ q.2 ^ 2) * Eq' q) (t₀, x) (1, 0)) =
      -(κ * ∫ x, gaugeFn x) := by
    rw [← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx3 : x ∈ ball (0 : 𝔼) (23 / 8)
    · simp only
      rw [hpt x hx3]
      by_cases hxs : x ∈ tsupport ρ
      · have hx74 : x ∈ ball (0 : 𝔼) (7 / 4) := hρs hxs
        rw [hρ'1 x (ball_subset_closedBall (ball_subset_ball (by norm_num) hx74))]
        simp only [hgaugeFn]
        ring
      · simp only [hgaugeFn]
        rw [cd_fderiv_sq_zero hxs]
        simp
    · simp only
      rw [hρ'0b x hx3]
      have : x ∉ tsupport ρ := fun h' => hx3 (ball_subset_ball (by norm_num) (hρs h'))
      simp only [hgaugeFn]
      rw [cd_fderiv_sq_zero this]
      simp
  have hgi : (∫ x, gaugeFn x) = ∫ w, eSymH d l (jp N' (fun y => Ψ (t₀, y - h)) w) *
      ∑ c : Fin n, fderiv ℝ (fun y => ρ (y - h) ^ 2) w (EuclideanSpace.single c 1) *
        vSymH d (jp N' (fun y => Ψ (t₀, y - h)) w) c := by
    have := integral_shift (fun w => eSymH d l (jp N' (fun y => Ψ (t₀, y - h)) w) *
      ∑ c : Fin n, fderiv ℝ (fun y => ρ (y - h) ^ 2) w (EuclideanSpace.single c 1) *
        vSymH d (jp N' (fun y => Ψ (t₀, y - h)) w) c) h
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have e := fderiv_sq_shift ρ h (x + h)
    simp only [add_sub_cancel_right] at e
    simp only [hgaugeFn, hEq]
    congr 2
    funext c
    rw [e]
  have hgb := hC₂ (fun w => ρ (w - h)) hρh (fun y => Ψ (t₀, y - h)) hΨh₀
    (fun x hx => hsub (hadmT t₀ ht₀T x hx))
  have hgb' : |∫ x, gaugeFn x| ≤ ε / 2 * energy3 (l + 2) 3 (fun y => Ψ (t₀, y - h)) + C₂ := by
    rw [hgi]; exact hgb
  -- smallness of the chart map at the origin
  obtain ⟨δ'', hδ'', hδ''δ, hsmall⟩ := small_origin hTo ht₀T hT hYT (hgraph0 0 (mem_ball_self (by norm_num))) hδ'
  have hT''T : Ioo (t₀ - δ'') (t₀ + δ'') ⊆ T :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have hmem : Ioo (t₀ - δ'') (t₀ + δ'') ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  -- the identity of the integrals for `s` near `t₀`
  obtain ⟨hρ2c, hρ2cs, hts2⟩ := cutoff_sq_facts hρ
  have hev : ∀ s ∈ Ioo (t₀ - δ'') (t₀ + δ''),
      (∫ x in ball (0 : 𝔼) 6, ρ x ^ 2 * densAtAK A (fun d X => eDensH d X l) (Φ s) σ x) =
        (eFacAK r n l)⁻¹ * ((∫ x, ρ x ^ 2 * Eq' (s, x)) +
          ∫ x, ρ' x * ((ρ (ξ (s, x)) ^ 2 - ρ x ^ 2) * Eq' (s, x))) := by
    intro s hs
    have hsT : s ∈ T := hT''T hs
    obtain ⟨hinj, hder, hpos, hgr, hleft⟩ := hper s hsT
    have hΨslice : ContDiff ℝ ∞ (fun y => Ψ (s, y)) := contDiff_slice hTo hΨs hsT
    have hYs : ContDiffOn ℝ ∞ (fun y => Y (s, y)) (ball (0 : 𝔼) (23 / 4)) :=
      hYT.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y hy => ⟨hsT, hy⟩)
    have h116 : ball (0 : 𝔼) (11 / 2) ⊆ ball (0 : 𝔼) (23 / 4) := ball_subset_ball (by norm_num)
    have hYs11 := hYs.mono h116
    have hχsm : ContDiffOn ℝ ∞ (fun y => horC U0 y₀ (Y (s, y))) (ball (0 : 𝔼) (11 / 2)) :=
      (cd_contDiff_horC U0 y₀).comp_contDiffOn hYs11
    have hχd : ∀ y ∈ ball (0 : 𝔼) (11 / 2),
        HasFDerivAt (fun y' => horC U0 y₀ (Y (s, y')))
          (fderiv ℝ (fun y' => horC U0 y₀ (Y (s, y'))) y) y := fun y hy =>
      cd_hasFDerivAt_of_contDiffOn isOpen_ball hχsm hy
    have hclose : ∀ y ∈ ball (0 : 𝔼) 2, ‖horC U0 y₀ (Y (s, y))‖ < 11 / 4 := fun y hy =>
      cd_close (χ := fun y' => horC U0 y₀ (Y (s, y'))) (fun y hy => (hχd y hy).differentiableAt)
        (fun y hy => (hder y hy).2) (hsmall s hs) hy
    have hmap4 : ∀ y ∈ ball (0 : 𝔼) 2, horC U0 y₀ (Y (s, y)) ∈ ball (0 : 𝔼) 4 := fun y hy => by
      rw [mem_ball_zero_iff]; linarith [hclose y hy]
    have hmap5 : ∀ y ∈ ball (0 : 𝔼) 2, horC U0 y₀ (Y (s, y)) ∈ ball (0 : 𝔼) 5 := fun y hy => by
      rw [mem_ball_zero_iff]; linarith [hclose y hy]
    have hD : ∀ y ∈ ball (0 : 𝔼) 2,
        eDensH d (fun y' => Y (s, y')) l y = Eq' (s, horC U0 y₀ (Y (s, y))) *
          |(fderiv ℝ (fun y' => horC U0 y₀ (Y (s, y'))) y).det| := fun y hy =>
      cdA_pointwise hd hch.hor hΨslice hYs11 (fun y hy => hYO s hsT y (h116 hy))
        (fun y hy => (hder y hy).1) hgr hleft hmap4 l (by omega) hy
    have hcov := cd_cov (fun y => horC U0 y₀ (Y (s, y))) (fun x => ξ (s, x)) ρ
      (fun y => eDensH d (fun y' => Y (s, y')) l y) (fun x => Eq' (s, x))
      hχd hinj (fun x hx => hpos x hx) (fun y hy h5 => hleft y hy h5) hρ0 hmap5 hD
    have hvan : ∀ x ∈ ball (0 : 𝔼) 5, x ∉ closedBall (0 : 𝔼) (11 / 4) → ρ (ξ (s, x)) = 0 := by
      intro x hx hxc
      by_contra hne
      have hmem' : ξ (s, x) ∈ ball (0 : 𝔼) 2 := hρ.supp (subset_tsupport ρ hne)
      have h1 := hclose _ hmem'
      rw [(hpos x hx).2] at h1
      exact hxc (by rw [mem_closedBall, dist_zero_right]; exact h1.le)
    have hi1 : IntegrableOn (fun x => ρ x ^ 2 * Eq' (s, x)) (ball (0 : 𝔼) 5) := by
      have hc : Continuous fun x => ρ x ^ 2 * Eq' (s, x) :=
        slc_continuous_mul (ρ := fun x => ρ x ^ 2) hOT hEs.continuousOn hρ2c
          (fun x hx => ⟨hsT, ball_subset_ball (by norm_num : (7 / 4 : ℝ) ≤ 23 / 8) (hρs (hts2 hx))⟩)
      exact (hc.integrable_of_hasCompactSupport hρ2cs.mul_right).integrableOn
    have hi2 : IntegrableOn (fun x => ρ' x * ((ρ (ξ (s, x)) ^ 2 - ρ x ^ 2) * Eq' (s, x)))
        (ball (0 : 𝔼) 5) := by
      have hc : Continuous fun x => ρ' x * ((ρ (ξ (s, x)) ^ 2 - ρ x ^ 2) * Eq' (s, x)) :=
        slc_continuous_mul (G := fun q : ℝ × 𝔼 => (ρ (ξ q) ^ 2 - ρ q.2 ^ 2) * Eq' q) hOT
          hG.continuousOn hρ'c (fun x hx => ⟨hsT, hρ'ts hx⟩)
      exact (hc.integrable_of_hasCompactSupport hρ'cs.mul_right).integrableOn
    have hsplit := cd_split ρ ρ' (fun x => Eq' (s, x)) (fun x => ξ (s, x)) hρ0 hρ'1 hρ'0 hvan hi1 hi2
    have hlhs : (∫ x in ball (0 : 𝔼) 6, ρ x ^ 2 * densAtAK A (fun d X => eDensH d X l) (Φ s) σ x) =
        (eFacAK r n l)⁻¹ * ∫ y in ball (0 : 𝔼) 6, ρ y ^ 2 * eDensH d (fun y' => Y (s, y')) l y := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
      by_cases hx2 : x ∈ ball (0 : 𝔼) 2
      · rw [densAtAK_eq_scaledY hdim hA hΦ hch.param hr hOK (hδI hsT)
          (hgood s hsT x (ball_subset_ball (by norm_num) hx2)) l]
        ring
      · simp only [hρ0 x hx2]; simp
    rw [hlhs, hcov, hsplit]
  -- the derivative
  have hMain := (hF₁.add hB).const_mul (eFacAK r n l)⁻¹
  refine ⟨(eFacAK r n l)⁻¹ * (κ * D₁s +
    ∫ x, ρ' x * fderiv ℝ (fun q : ℝ × 𝔼 => (ρ (ξ q) ^ 2 - ρ q.2 ^ 2) * Eq' q) (t₀, x) (1, 0)),
    hMain.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [hmem] with s hs
    exact hev s hs
  -- the bound
  rw [hBd]
  have hΦ0 : (fun y => Φt (0, y)) = fun y => Ψ (t₀, y - h) := by
    funext y; simp [hΦt]
  rw [hΦ0] at hD₁le
  have hJa : (∫ x, ρ (x - h) ^ 2 * ‖jet (l + 5) (fun y => Ψ (t₀, y - h)) x‖ ^ 2) =
      ∫ z, ρ z ^ 2 * ‖jet (l + 5) φ₀ z‖ ^ 2 :=
    cdJ_integral_main (ψ := fun y => Ψ (t₀, y)) hch.smooth hΨ0 hρ0 h (m := l + 5) (by omega)
  have hJb : (∫ x in ball (0 : 𝔼) 2, ‖jet (l + 5) (fun y => Ψ (t₀, y - h)) x‖ ^ 2) ≤
      ∫ x in ball (0 : 𝔼) (9 / 4), ‖jet (l + 5) φ₀ x‖ ^ 2 :=
    cdJ_integral_le (ψ := fun y => Ψ (t₀, y)) hch.smooth hΨ₀ hΨ0 hh8
      (R := 2) (R' := 9 / 4) (by norm_num) (by norm_num) (m := l + 5) (by omega)
  have hJc : energy3 (l + 2) 3 (fun y => Ψ (t₀, y - h)) ≤ energy3 (l + 2) (7 / 2) φ₀ :=
    cdJ_energy3_le (ψ := fun y => Ψ (t₀, y)) hch.smooth hΨ₀ hΨ0 hh8 (l + 2)
  have hJd : energy3 (l + 1) 3 (fun y => Ψ (t₀, y - h)) ≤ energy3 (l + 1) (7 / 2) φ₀ :=
    cdJ_energy3_le (ψ := fun y => Ψ (t₀, y)) hch.smooth hΨ₀ hΨ0 hh8 (l + 1)
  have hJ2 : 0 ≤ ∫ x in ball (0 : 𝔼) (9 / 4), ‖jet (l + 5) φ₀ x‖ ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun x _ => sq_nonneg _
  have hE1 := energy3_nonneg' (n := n) (l + 1) (7 / 2) φ₀
  have hε2 : 0 < ε / 2 := half_pos hε
  have p1 := mul_le_mul_of_nonneg_left hJb hε2.le
  have p2 := mul_le_mul_of_nonneg_left hJc hε2.le
  have p3 := mul_le_mul_of_nonneg_left hJd hC₁0
  have p4 := mul_nonneg hC₂0 hE1
  have p5 := mul_nonneg hε.le hJ2
  have hg1 := (abs_le.1 hgb').1
  rw [hJa] at hD₁le
  have hmain : D₁s - (∫ x, gaugeFn x) ≤
      -(2 * μ) * (∫ x, ρ x ^ 2 * ‖jet (l + 5) φ₀ x‖ ^ 2) +
        ε * (∫ x in ball (0 : 𝔼) (9 / 4), ‖jet (l + 5) φ₀ x‖ ^ 2) +
        ε * energy3 (l + 2) (7 / 2) φ₀ + (C₁ + C₂) * (1 + energy3 (l + 1) (7 / 2) φ₀) := by
    linarith [hD₁le, p1, p2, p3, p4, p5, hg1]
  calc (eFacAK r n l)⁻¹ * (κ * D₁s + -(κ * ∫ x, gaugeFn x))
      = (eFacAK r n l)⁻¹ * κ * (D₁s - ∫ x, gaugeFn x) := by ring
    _ ≤ (eFacAK r n l)⁻¹ * κ * (-(2 * μ) * (∫ x, ρ x ^ 2 * ‖jet (l + 5) φ₀ x‖ ^ 2) +
        ε * (∫ x in ball (0 : 𝔼) (9 / 4), ‖jet (l + 5) φ₀ x‖ ^ 2) +
        ε * energy3 (l + 2) (7 / 2) φ₀ + (C₁ + C₂) * (1 + energy3 (l + 1) (7 / 2) φ₀)) :=
      mul_le_mul_of_nonneg_left hmain (mul_nonneg hfpos.le hκ.le)


/-- The chart derivative inequality uniformly over the charts of a Darboux net, with the constant factor absorbed. -/
theorem exists_const_net_energy_derivAK [FiniteDimensional ℝ 𝕎]
    (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) {r : ℝ} (hr : 0 < r) (D : DarbouxNet n A r)
    {ε₀ δ : ℝ} (hD : IsDarbouxNet D ε₀ δ) (l : ℕ) (hl : 1 ≤ l)
    {c₀ K₃ : ℝ} (hc₀ : c₀ ≤ 1 / 100) (hδ : δ ≤ 1 / 8) (hK₃ : K₃ ≤ 1) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ (Λ : ℝ) (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {I : Set ℝ} {Φ : ℝ → M → N}, IsFlowAKM (n := n) A I Φ → ∀ {t₀ : ℝ}, t₀ ∈ I →
      ∀ {kj : Fin D.K} {y₀ : 𝕎} {σ : 𝔼 → M} {φ₀ : 𝔼 → ℝ},
        GraphChartDataS (D.p kj) (D.Υ kj) (Φ t₀) c₀ δ y₀ σ φ₀ →
      (∀ x ∈ ball (0 : 𝔼) 6, ‖jet 3 φ₀ x‖ ≤ K₃) →
      ∀ {ρ : 𝔼 → ℝ}, IsCutoff ρ Λ → tsupport ρ ⊆ ball (0 : 𝔼) (7 / 4) →
      ∃ D' : ℝ,
        HasDerivAt (fun s => ∫ x in ball (0 : 𝔼) 6,
          ρ x ^ 2 * densAtAK A (fun d X => eDensH d X l) (Φ s) σ x) D' t₀ ∧
        D' ≤ -lam * (∫ x, ρ x ^ 2 * ‖jet (l + 5) φ₀ x‖ ^ 2)
            + ε * (∫ x in ball (0 : 𝔼) (9 / 4), ‖jet (l + 5) φ₀ x‖ ^ 2)
            + ε * energy3 (l + 2) (7 / 2) φ₀ + C * (1 + energy3 (l + 1) (7 / 2) φ₀) := by
  classical
  have hfpos : 0 < (eFacAK r n l)⁻¹ * ((r ^ 2)⁻¹) ^ 2 :=
    mul_pos (inv_pos.2 (eFacAK_pos hr n l)) (pow_pos (inv_pos.2 (pow_pos hr 2)) 2)
  set f : ℝ := (eFacAK r n l)⁻¹ * ((r ^ 2)⁻¹) ^ 2 with hf
  choose μk hμk hCk using fun kj : Fin D.K =>
    exists_const_chart_energy_derivAKU (M := M) hdim hA hr (netChartOKS_of_isDarbouxNet D hD kj) l hl hc₀ hδ hK₃
  have hS0 : 0 ≤ ∑ kj, (μk kj)⁻¹ := Finset.sum_nonneg fun kj _ => (inv_pos.2 (hμk kj)).le
  obtain ⟨μ0, hμ0, hμ0le⟩ : ∃ μ0 : ℝ, 0 < μ0 ∧ ∀ kj, μ0 ≤ μk kj := by
    refine ⟨(1 + ∑ kj, (μk kj)⁻¹)⁻¹, inv_pos.2 (by linarith), fun kj => ?_⟩
    have h1 : (μk kj)⁻¹ ≤ ∑ kj, (μk kj)⁻¹ :=
      Finset.single_le_sum (f := fun kj => (μk kj)⁻¹) (fun kj _ => (inv_pos.2 (hμk kj)).le)
        (Finset.mem_univ kj)
    exact (inv_le_comm₀ (by linarith) (hμk kj)).2 (by linarith)
  refine ⟨2 * f * μ0, mul_pos (mul_pos two_pos hfpos) hμ0, fun Λ ε hε => ?_⟩
  have hε' : 0 < ε / f := div_pos hε hfpos
  choose Ck hCk0 hCkb using fun kj : Fin D.K => hCk kj Λ (ε / f) hε'
  have hC0 : 0 ≤ ∑ kj, Ck kj := Finset.sum_nonneg fun kj _ => hCk0 kj
  refine ⟨f * ∑ kj, Ck kj, mul_nonneg hfpos.le hC0, ?_⟩
  intro I Φ hΦ t₀ ht₀ kj y₀ σ φ₀ hch hK ρ hρ hρs
  obtain ⟨Dd, hDd, hle⟩ := hCkb kj hΦ ht₀ hch hK hρ hρs
  refine ⟨Dd, hDd, ?_⟩
  obtain ⟨I0, hI0⟩ : ∃ I0 : ℝ, I0 = ∫ x, ρ x ^ 2 * ‖jet (l + 5) φ₀ x‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨B0, hB0⟩ : ∃ B0 : ℝ, B0 = ∫ x in ball (0 : 𝔼) (9 / 4), ‖jet (l + 5) φ₀ x‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ e2 : ℝ, e2 = energy3 (l + 2) (7 / 2) φ₀ := ⟨_, rfl⟩
  obtain ⟨e1, he1⟩ : ∃ e1 : ℝ, e1 = energy3 (l + 1) (7 / 2) φ₀ := ⟨_, rfl⟩
  rw [← hI0, ← hB0, ← he2, ← he1] at hle ⊢
  have hI : 0 ≤ I0 := by
    rw [hI0]; exact integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have he1n : 0 ≤ e1 := by rw [he1]; exact energy3_nonneg' _ _ _
  have e : f * (ε / f) = ε := by field_simp
  have key : f * (-(2 * μk kj) * I0 + ε / f * B0 + ε / f * e2 + Ck kj * (1 + e1)) =
      -(2 * f * μk kj) * I0 + ε * B0 + ε * e2 + f * (Ck kj * (1 + e1)) := by
    linear_combination (B0 + e2) * e
  have hsingle : Ck kj ≤ ∑ kj, Ck kj :=
    Finset.single_le_sum (f := Ck) (fun kj _ => hCk0 kj) (Finset.mem_univ kj)
  have h1 : f * (μ0 * I0) ≤ f * (μk kj * I0) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hμ0le kj) hI) hfpos.le
  have h2 : f * (Ck kj * (1 + e1)) ≤ f * ((∑ kj, Ck kj) * (1 + e1)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsingle (by linarith)) hfpos.le
  nlinarith [hle, key, h1, h2]

end Main

end CWFlow.AK

/-- info: 'CWFlow.AK.exists_const_net_energy_derivAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.exists_const_net_energy_derivAK
