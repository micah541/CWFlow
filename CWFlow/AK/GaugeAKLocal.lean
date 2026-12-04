import CWFlow.AK.Manifold
import CWFlow.AK.Flow
import CWFlow.AK.WeinsteinAKData
import CWFlow.Flow.Gauge
import CWFlow.Flow.LiftTopology

/-!
# The graph gauge in an almost Kähler manifold, locally in a chart (tier 2, UA1)

The almost Kähler version of `Flow/Gauge.lean`. The Weinstein map of the chart `α` of `M` is
`Ψ α : 𝕎 → N`, and cotangent points `(y, ξ)` are encoded as `graphPt y ξ`.

* `injective_fderiv_of_pbAt`: a map pulling an almost Kähler `d'` back to Darboux data (`ω = ω_can`) has an
  injective derivative if `#ι = 2n` (this is the `hΨinj` of tier 1, from `inv_of_symp`).
* `exists_local_gaugeAK_flat`: tier 1's `exists_local_gauge` for `Ψ : 𝕎 → V` (transported along `toWL`).
* `exists_local_gauge_chartAK`: in the chart `α` of `M`, with the chart of `N` at `F α`: a smooth family `Γ` with
  `Γ 0 = F` is, for short time and near `chart α α`, after a reparametrization `ζ_t`, a section
  `Ψ α (graphPt y ξ(t, y))`; the solution is unique among pairs in open sets `O`, `A`.
-/

open Set Filter
open scoped ContDiff Matrix Topology Manifold

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

/-- A pullback of an almost Kähler `d'` at `w` to data with `ω = ω_can`, by a map into a space of dimension
`2n`, has an injective derivative. -/
theorem injective_fderiv_of_pbAt {ι : Type*} [Fintype ι] [DecidableEq ι] (hdim : Fintype.card ι = n + n)
    {d : AKData (Fin n ⊕ Fin n)} {d' : AKData ι} {T : 𝕎 → EuclideanSpace ℝ ι} {w : 𝕎}
    (hom : d.om w = omegaCan n) (hpb : PbAt d d' T w) : Function.Injective (fderiv ℝ T w) := by
  obtain ⟨-, -, hω⟩ := hpb
  have h : (jacW T w)ᵀ * d'.om (T w) * jacW T w = omegaCan n := by rw [← hω, hom]
  obtain ⟨B, hB, -⟩ := inv_of_symp hdim h
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h1 : (jacW T w).mulVec v.ofLp = 0 := by
    funext j
    have h3 := iv_jac_apply T w v j
    rw [hv] at h3
    simpa [Matrix.mulVec, dotProduct] using h3.symm
  have h2 : v.ofLp = 0 := by
    have h4 := congrArg B.mulVec h1
    rw [Matrix.mulVec_mulVec, hB, Matrix.one_mulVec, Matrix.mulVec_zero] at h4
    exact h4
  ext i
  simpa using congrFun h2 i

/-- **The local gauge** (tier 1's `exists_local_gauge`), for `Ψ : 𝕎 → V` and cotangent points `graphPt y ξ`. -/
theorem exists_local_gaugeAK_flat {ι : Type*} [Fintype ι] [DecidableEq ι] (hdim : Fintype.card ι = n + n)
    {Ψ : 𝕎 → EuclideanSpace ℝ ι} {Q : Set 𝕎} (hQ : IsOpen Q) (hΨ : ContDiffOn ℝ ∞ Ψ Q)
    (hΨinj : ∀ w ∈ Q, Function.Injective (fderiv ℝ Ψ w))
    {T : ℝ} (hT : 0 < T) {U : Set 𝔼} (hU : IsOpen U) {X : ℝ × 𝔼 → EuclideanSpace ℝ ι}
    (hX : ContDiffOn ℝ ∞ X (Icc 0 T ×ˢ U)) (hX0 : ∀ z ∈ U, X (0, z) = Ψ (graphPt z 0))
    (hU0 : ∀ z ∈ U, graphPt z 0 ∈ Q) {y₀ : 𝔼} (hy₀ : y₀ ∈ U) :
    ∃ ε, 0 < ε ∧ ε ≤ T ∧ ∃ B : Set 𝔼, IsOpen B ∧ y₀ ∈ B ∧ B ⊆ U ∧
      ∃ (ζ : ℝ × 𝔼 → 𝔼) (ξ : ℝ × 𝔼 → (𝔼 →L[ℝ] ℝ)) (O : Set (ℝ × 𝔼)) (A : Set (𝔼 × (𝔼 →L[ℝ] ℝ))),
        IsOpen O ∧ IsOpen A ∧ (∀ q ∈ A, graphPt q.1 q.2 ∈ Q) ∧
        ContDiffOn ℝ ∞ ζ (Icc 0 ε ×ˢ B) ∧ ContDiffOn ℝ ∞ ξ (Icc 0 ε ×ˢ B) ∧
        (∀ y ∈ B, ζ (0, y) = y ∧ ξ (0, y) = 0) ∧
        (∀ t ∈ Icc (0 : ℝ) ε, ∀ y ∈ B, ζ (t, y) ∈ U ∧ (t, ζ (t, y)) ∈ O ∧ (y, ξ (t, y)) ∈ A ∧
          X (t, ζ (t, y)) = Ψ (graphPt y (ξ (t, y)))) ∧
        (∀ t ∈ Icc (0 : ℝ) ε, ∀ y ∈ B, ∀ (z : 𝔼) (ξ' : 𝔼 →L[ℝ] ℝ), (t, z) ∈ O → (y, ξ') ∈ A →
          X (t, z) = Ψ (graphPt y ξ') → z = ζ (t, y) ∧ ξ' = ξ (t, y)) := by
  have hg : ∀ q : 𝔼 × (𝔼 →L[ℝ] ℝ), (Ψ ∘ ⇑toWL) q = Ψ (graphPt q.1 q.2) := fun q => by
    simp only [Function.comp_apply, toWL_apply]
    rfl
  have hdim' : Module.finrank ℝ (EuclideanSpace ℝ ι) = 2 * Module.finrank ℝ 𝔼 := by
    simp [finrank_euclideanSpace, hdim, two_mul]
  have hinj : ∀ q ∈ toWL ⁻¹' Q, Function.Injective (fderiv ℝ (Ψ ∘ ⇑toWL) q) := by
    intro q hq
    have hd : DifferentiableAt ℝ Ψ (toWL q) :=
      (hΨ.contDiffAt (hQ.mem_nhds hq)).differentiableAt (by simp)
    rw [(hd.hasFDerivAt.comp q toWL.hasFDerivAt).fderiv]
    exact (hΨinj _ hq).comp toWL.injective
  obtain ⟨ε, hε, hεT, B, hB, hy, hBU, ζ, ξ, O, A, hO, hA, hAQ, hζ, hξ, h0, hsol, huniq⟩ :=
    CWFlow.exists_local_gauge (E := 𝔼) (V := EuclideanSpace ℝ ι) hdim' (Ψ := Ψ ∘ ⇑toWL)
      (Q := toWL ⁻¹' Q) (hQ.preimage toWL.continuous)
      (hΨ.comp toWL.contDiff.contDiffOn (fun q hq => hq)) hinj hT hU hX
      (fun z hz => (hX0 z hz).trans (hg (z, 0)).symm)
      (fun z hz => by
        show toWL (z, 0) ∈ Q
        rw [toWL_apply]
        exact hU0 z hz) hy₀
  refine ⟨ε, hε, hεT, B, hB, hy, hBU, ζ, ξ, O, A, hO, hA, fun q hq => ?_, hζ, hξ, h0, ?_, ?_⟩
  · have h := hAQ hq
    rw [mem_preimage, toWL_apply] at h
    exact h
  · intro t ht y hy'
    obtain ⟨a, b, c, d⟩ := hsol t ht y hy'
    exact ⟨a, b, c, d.trans (hg (y, ξ (t, y)))⟩
  · intro t ht y hy' z ξ' hzO hA' hEq
    exact huniq t ht y hy' z ξ' hzO hA' (hEq.trans (hg (y, ξ')).symm)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]

theorem mem_chartDomF_iff {F : M → N} {α : M} {p : N} {y : 𝔼} :
    y ∈ chartDomF (n := n) (ι := ι) F α p ↔
      y ∈ (chart 𝔼 α).target ∧ F ((chart 𝔼 α).symm y) ∈ (chart (EuclideanSpace ℝ ι) p).source :=
  Iff.rfl

theorem mem_flowDomAK_iff {T : ℝ} {Γ : ℝ → M → N} {α : M} {p : N} {q : ℝ × 𝔼} :
    q ∈ flowDomAK (n := n) (ι := ι) T Γ α p ↔
      q.1 ∈ Icc 0 T ∧ q.2 ∈ chartDomF (n := n) (ι := ι) (Γ q.1) α p :=
  Iff.rfl

/-- **The local gauge in the chart `α`.** A family `Γ` of maps `M → N`, smooth in all charts, with `Γ 0 = F`: near
`chart α α` and for short time `ε`, there are smooth `ζ`, `ξ` with
`Γ t ((chart α)⁻¹ (ζ (t, y))) = Ψ α (graphPt y (ξ (t, y)))`, `ζ (0, y) = y`, `ξ (0, y) = 0`, unique among
`(z, ξ')` with `(t, z) ∈ O`, `(y, ξ') ∈ A`. -/
theorem exists_local_gauge_chartAK (hdim : Fintype.card ι = n + n)
    {A : AKMfd ι N} {F : M → N} {D : CotDarboux n M}
    {Ψ : M → EuclideanSpace ℝ (Fin n ⊕ Fin n) → N}
    (hD : IsCotDarboux D) (hΨ : IsWeinsteinFamily A F D Ψ)
    {T : ℝ} (hT : 0 < T) {Γ : ℝ → M → N}
    (hc : ContinuousOn (fun q : ℝ × M => Γ q.1 q.2) (Icc 0 T ×ˢ univ))
    (hsm : ∀ α p, ContDiffOn ℝ ∞ (flowRepAK (n := n) (ι := ι) Γ α p)
      (flowDomAK (n := n) (ι := ι) T Γ α p))
    (hΓ0 : Γ 0 = F) (α : M) :
    ∃ ε, 0 < ε ∧ ε ≤ T ∧ ∃ B : Set 𝔼, IsOpen B ∧ chart 𝔼 α α ∈ B ∧ B ⊆ (chart 𝔼 α).target ∧
      ∃ (ζ : ℝ × 𝔼 → 𝔼) (ξ : ℝ × 𝔼 → (𝔼 →L[ℝ] ℝ)) (O : Set (ℝ × 𝔼))
        (A' : Set (𝔼 × (𝔼 →L[ℝ] ℝ))),
        IsOpen O ∧ IsOpen A' ∧ (∀ q ∈ A', graphPt q.1 q.2 ∈ D.O α) ∧
        ContDiffOn ℝ ∞ ζ (Icc 0 ε ×ˢ B) ∧ ContDiffOn ℝ ∞ ξ (Icc 0 ε ×ˢ B) ∧
        (∀ y ∈ B, ζ (0, y) = y ∧ ξ (0, y) = 0) ∧
        (∀ t ∈ Icc (0 : ℝ) ε, ∀ y ∈ B, ζ (t, y) ∈ (chart 𝔼 α).target ∧ (t, ζ (t, y)) ∈ O ∧
          (y, ξ (t, y)) ∈ A' ∧
          Γ t ((chart 𝔼 α).symm (ζ (t, y))) = Ψ α (graphPt y (ξ (t, y)))) ∧
        (∀ t ∈ Icc (0 : ℝ) ε, ∀ y ∈ B, ∀ (z : 𝔼) (ξ' : 𝔼 →L[ℝ] ℝ), (t, z) ∈ O → (y, ξ') ∈ A' →
          Γ t ((chart 𝔼 α).symm z) = Ψ α (graphPt y ξ') → z = ζ (t, y) ∧ ξ' = ξ (t, y)) := by
  classical
  have hFc : Continuous F := by
    have h := hc.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => (⟨⟨le_rfl, hT.le⟩, mem_univ x⟩ : ((0 : ℝ), x) ∈ Icc 0 T ×ˢ (univ : Set M)))
    have hF : F = Γ 0 := hΓ0.symm
    rw [hF]
    exact h
  have hU₀ : IsOpen (chartDomF (n := n) (ι := ι) F α (F α)) :=
    (continuousOn_extChartAt_symm (I := 𝓘(ℝ, 𝔼)) α).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼)) α)
      (hFc.isOpen_preimage _ (isOpen_extChartAt_source (I := 𝓘(ℝ, EuclideanSpace ℝ ι)) (F α)))
  have hy₀U₀ : chart 𝔼 α α ∈ chartDomF (n := n) (ι := ι) F α (F α) := by
    refine mem_chartDomF_iff.2 ⟨mem_extChartAt_target (I := 𝓘(ℝ, 𝔼)) α, ?_⟩
    have e : (chart 𝔼 α).symm (chart 𝔼 α α) = α := extChartAt_to_inv (I := 𝓘(ℝ, 𝔼)) α
    rw [e]
    exact mem_extChartAt_source (I := 𝓘(ℝ, EuclideanSpace ℝ ι)) (F α)
  obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.mp hU₀ _ hy₀U₀
  have hK : IsCompact (Metric.closedBall (chart 𝔼 α α) (r / 2)) := isCompact_closedBall _ _
  have hKU : Metric.closedBall (chart 𝔼 α α) (r / 2) ⊆ chartDomF (n := n) (ι := ι) F α (F α) :=
    (Metric.closedBall_subset_ball (by linarith)).trans hrb
  have hKt : ∀ z ∈ Metric.closedBall (chart 𝔼 α α) (r / 2), z ∈ (chart 𝔼 α).target ∧
      F ((chart 𝔼 α).symm z) ∈ (chart (EuclideanSpace ℝ ι) (F α)).source :=
    fun z hz => mem_chartDomF_iff.1 (hKU hz)
  have hsymm : ContinuousOn (fun q : ℝ × 𝔼 => (q.1, (chart 𝔼 α).symm q.2))
      (Icc 0 T ×ˢ Metric.closedBall (chart 𝔼 α α) (r / 2)) := by
    refine continuousOn_fst.prodMk ?_
    exact (continuousOn_extChartAt_symm (I := 𝓘(ℝ, 𝔼)) α).comp continuousOn_snd
      (fun q hq => (hKt q.2 hq.2).1)
  have hfc : ContinuousOn (fun q : ℝ × 𝔼 => Γ q.1 ((chart 𝔼 α).symm q.2))
      (Icc 0 T ×ˢ Metric.closedBall (chart 𝔼 α α) (r / 2)) :=
    ContinuousOn.comp (g := fun q : ℝ × M => Γ q.1 q.2)
      (f := fun q : ℝ × 𝔼 => (q.1, (chart 𝔼 α).symm q.2)) hc hsymm
      (fun q hq => ⟨hq.1, mem_univ _⟩)
  obtain ⟨δ, hδ, hδT, hδK⟩ := exists_pos_forall_mem_of_isCompact hK hT
    (f := fun q : ℝ × 𝔼 => Γ q.1 ((chart 𝔼 α).symm q.2)) hfc
    (O := (chart (EuclideanSpace ℝ ι) (F α)).source)
    (isOpen_extChartAt_source (I := 𝓘(ℝ, EuclideanSpace ℝ ι)) (F α))
    (fun z hz => by
      simp only [hΓ0]
      exact (hKt z hz).2)
  have hUo : IsOpen (Metric.ball (chart 𝔼 α α) (r / 2)) := Metric.isOpen_ball
  have hUK : Metric.ball (chart 𝔼 α α) (r / 2) ⊆ Metric.closedBall (chart 𝔼 α α) (r / 2) :=
    Metric.ball_subset_closedBall
  have hUt : Metric.ball (chart 𝔼 α α) (r / 2) ⊆ (chart 𝔼 α).target :=
    fun z hz => (hKt z (hUK hz)).1
  have hy₀ : chart 𝔼 α α ∈ Metric.ball (chart 𝔼 α α) (r / 2) := Metric.mem_ball_self (by positivity)
  have hX : ContDiffOn ℝ ∞ (flowRepAK (n := n) (ι := ι) Γ α (F α))
      (Icc 0 δ ×ˢ Metric.ball (chart 𝔼 α α) (r / 2)) :=
    (hsm α (F α)).mono (fun q hq => mem_flowDomAK_iff.2 ⟨⟨hq.1.1, hq.1.2.trans hδT⟩,
      mem_chartDomF_iff.2 ⟨(hKt q.2 (hUK hq.2)).1, hδK q.1 hq.1 q.2 (hUK hq.2)⟩⟩)
  have hX0 : ∀ z ∈ Metric.ball (chart 𝔼 α α) (r / 2),
      flowRepAK (n := n) (ι := ι) Γ α (F α) (0, z) =
        (chart (EuclideanSpace ℝ ι) (F α) ∘ Ψ α) (graphPt z 0) := by
    intro z hz
    have ht := (hKt z (hUK hz)).1
    show chart (EuclideanSpace ℝ ι) (F α) (Γ 0 ((chart 𝔼 α).symm z)) =
      chart (EuclideanSpace ℝ ι) (F α) (Ψ α (graphPt z 0))
    rw [hΨ.zero_section α z ht, hΓ0]
  have hQo : IsOpen {w | w ∈ D.O α ∧ Ψ α w ∈ (chart (EuclideanSpace ℝ ι) (F α)).source} :=
    (hΨ.continuousOn α).isOpen_inter_preimage (hD.darboux α).toIsAK.isOpen
      (isOpen_extChartAt_source (I := 𝓘(ℝ, EuclideanSpace ℝ ι)) (F α))
  have hΨinj : ∀ w ∈ {w | w ∈ D.O α ∧ Ψ α w ∈ (chart (EuclideanSpace ℝ ι) (F α)).source},
      Function.Injective (fderiv ℝ (chart (EuclideanSpace ℝ ι) (F α) ∘ Ψ α) w) :=
    fun w hw => injective_fderiv_of_pbAt hdim ((hD.darboux α).om_can w hw.1)
      ((isPullback_iff_pbAt.1 (hΨ.pullback α (F α))) w hw)
  have hU0 : ∀ z ∈ Metric.ball (chart 𝔼 α α) (r / 2), graphPt z 0 ∈
      {w | w ∈ D.O α ∧ Ψ α w ∈ (chart (EuclideanSpace ℝ ι) (F α)).source} := by
    intro z hz
    have ht := (hKt z (hUK hz)).1
    refine ⟨hD.zero_mem α z ht, ?_⟩
    rw [hΨ.zero_section α z ht]
    exact (hKt z (hUK hz)).2
  obtain ⟨ε, hε, hεδ, B, hB, hBy, hBU, ζ, ξ, O, A', hO, hA, hAQ, hζ, hξ, h0', hsol, huniq⟩ :=
    exists_local_gaugeAK_flat hdim hQo (hΨ.smooth α (F α)) hΨinj hδ hUo hX hX0 hU0 hy₀
  refine ⟨ε, hε, hεδ.trans hδT, B, hB, hBy, hBU.trans hUt, ζ, ξ, O, A', hO, hA,
    fun q hq => (hAQ q hq).1, hζ, hξ, h0', ?_, ?_⟩
  · intro t ht y hy
    obtain ⟨a, b, c, d⟩ := hsol t ht y hy
    refine ⟨hUt a, b, c, ?_⟩
    have h1 : Γ t ((chart 𝔼 α).symm (ζ (t, y))) ∈ (chart (EuclideanSpace ℝ ι) (F α)).source :=
      hδK t ⟨ht.1, ht.2.trans hεδ⟩ _ (hUK a)
    have h2 : Ψ α (graphPt y (ξ (t, y))) ∈ (chart (EuclideanSpace ℝ ι) (F α)).source :=
      (hAQ _ c).2
    exact (chart (EuclideanSpace ℝ ι) (F α)).injOn h1 h2 d
  · intro t ht y hy z ξ' hzO hA' hEq
    exact huniq t ht y hy z ξ' hzO hA' (congrArg (chart (EuclideanSpace ℝ ι) (F α)) hEq)

end CWFlow.AK
