import CWFlow.Tier3.ChartDerivAKDens

/-!
# The derivative of a cut-off chart energy in a net chart of an almost Kähler manifold (tier 3, P14j, part 2)

Almost Kähler version of `Extension/ChartDeriv.lean`. For a flow `Φ` (`IsFlowAKM`) read in a graph chart at time
`t₀` in the net chart `(pk, Υ)` of scale `r`, the cut-off energy `∫ ρ² eDensH` is, for `t` near `t₀`, the integral
of `ρ(ξ_t)² · eSymH d l (jp Ψ_t(· − h) (· + h))` (`d = scPull (A.d pk) r Υ`, `h = hpartS y₀`): a change of variables
(`cd_cov`) followed by the splitting `ρ(ξ)² = ρ² + (ρ(ξ)² − ρ²)`. The main term is handled by the local evolution
inequality (`exists_const_local_evolutionH`, for the shifted cut-off `ρ(· − h)` and the time rescaled
`GraphEvolH`), the remainder is a gauge term (`exists_const_gauge_termH`).

`exists_const_chart_energy_derivAK`: `d/dt ∫ ρ² densAtAK (eDensH · · l) (Φ t) σ` exists at `t₀` and is bounded by
`eFacAK⁻¹ · κ · (−2μ ∫ ρ² |∇^{l+5} φ₀|² + ε ∫_{B_{9/4}} |∇^{l+5} φ₀|² + ε E_{l+2}(B_{7/2}) + C (1 + E_{l+1}(B_{7/2})))`
with `κ = ((r²)⁻¹)²`; `μ` is the coercivity constant of the chart and `C` depends on `ε, Λ, l` and the chart only.
The cut-off `ρ` must be supported in `ball 0 (7/4)` (so that its translate by `h`, `‖h‖ ≤ 1/8`, is a cut-off).
-/

open Set Function Metric MeasureTheory TopologicalSpace
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Matrix Topology Manifold RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

theorem energy3_nonneg' {n : ℕ} (m : ℕ) (R : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) : 0 ≤ energy3 m R f :=
  Finset.sum_nonneg fun i _ => setIntegral_nonneg measurableSet_ball fun x _ => sq_nonneg _

theorem small_origin {n : ℕ} {y₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)} {T : Set ℝ} {t₀ δ' : ℝ}
    (hTo : IsOpen T) (ht₀T : t₀ ∈ T) (hT : T = Ioo (t₀ - δ') (t₀ + δ'))
    {Y : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hYT : ContDiffOn ℝ ∞ Y (T ×ˢ ball (0 : EuclideanSpace ℝ (Fin n)) (23 / 4)))
    (hval : horC U0 y₀ (Y (t₀, 0)) = 0) (hδ' : 0 < δ') :
    ∃ δ'' : ℝ, 0 < δ'' ∧ δ'' ≤ δ' ∧
      ∀ t ∈ Ioo (t₀ - δ'') (t₀ + δ''), ‖horC U0 y₀ (Y (t, 0))‖ < 1 / 4 := by
  have h0b : (0 : EuclideanSpace ℝ (Fin n)) ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (23 / 4) :=
    mem_ball_self (by norm_num)
  have hY : ContinuousAt Y (t₀, 0) :=
    hYT.continuousOn.continuousAt ((hTo.prod isOpen_ball).mem_nhds ⟨ht₀T, h0b⟩)
  have hcont : ContinuousAt (fun s : ℝ => Y (s, 0)) t₀ :=
    hY.comp (f := fun s : ℝ => ((s, (0 : EuclideanSpace ℝ (Fin n))) : ℝ × EuclideanSpace ℝ (Fin n)))
      (continuousAt_id.prodMk continuousAt_const)
  have hc2 : ContinuousAt (fun s => horC U0 y₀ (Y (s, 0))) t₀ :=
    (cd_contDiff_horC U0 y₀).continuous.continuousAt.comp hcont
  have hev : ∀ᶠ s in 𝓝 t₀, ‖horC U0 y₀ (Y (s, 0))‖ < 1 / 4 :=
    hc2.norm.eventually_lt continuousAt_const (by rw [hval]; norm_num)
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min δ' e, lt_min hδ' he, min_le_left _ _, fun t ht => hball ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [ht.1, ht.2, min_le_right δ' e]

theorem cutoff_sq_facts {n : ℕ} {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {Λ : ℝ} (hρ : IsCutoff ρ Λ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) => ρ x ^ 2) ∧
    HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) => ρ x ^ 2) ∧
    tsupport (fun x : EuclideanSpace ℝ (Fin n) => ρ x ^ 2) ⊆ tsupport ρ :=
  ⟨hρ.smooth.continuous.pow 2,
    (ibb_hasCompactSupport hρ).comp_left (g := fun a : ℝ => a ^ 2) (by simp),
    closure_mono (fun x hx => by simpa using hx)⟩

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

theorem exists_const_chart_energy_derivAK [FiniteDimensional ℝ 𝕎]
    (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) {r : ℝ} (hr : 0 < r) {pk : N} {Υ : 𝕎 → 𝕍}
    (hOK : NetChartOKS A r pk Υ) (l : ℕ) (hl : 1 ≤ l) (Λ : ℝ) {ε : ℝ} (hε : 0 < ε)
    {c₀ K₃ δ : ℝ} (hc₀ : c₀ ≤ 1 / 100) (hδ : δ ≤ 1 / 8) (hK₃ : K₃ ≤ 1) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ C : ℝ, 0 ≤ C ∧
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
  obtain ⟨C₁, hC₁0, hC₁⟩ := hμC Λ (half_pos hε)
  obtain ⟨A₀, hAd, hsub⟩ :=
    exists_admH_of_compact (N := N') hd.isOpen isCompact_KstdH KstdH_subset_UH 4
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_const_gauge_termH (k := l) hl le_rfl hd.toIsAK hAd Λ (half_pos hε)
  refine ⟨μ, hμ, C₁ + C₂, add_nonneg hC₁0 hC₂0, ?_⟩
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

end Main

/-- info: 'CWFlow.AK.exists_const_chart_energy_derivAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_const_chart_energy_derivAK

end CWFlow.AK
