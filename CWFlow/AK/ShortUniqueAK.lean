import CWFlow.AK.GraphFamily
import CWFlow.AK.GaugeGraphAK
import CWFlow.AK.GraphUniqueAK
import CWFlow.Flow.LiftTopology
import CWFlow.Bridge.ScalarSolution

/-!
# Short-time uniqueness of the flow in an almost Kähler manifold (tier 2, UA4)

The almost Kähler version of `Flow/ShortUnique.lean`.

* `exists_time_graphDomAK`: a smooth family `f` with `f 0 = 0` has its jets in the `akOp` domain for a short time
  (tube lemma over the compact supports of the partition of unity).
* `potH_gaugeSec_atAK`, `Pf_gaugePotAK`: in a chart whose graph point lies in the Darboux domain,
  `(akOp D).Pf α f (chart α x) = potAtAK A Φ t (ψ_t x)` when `Φ_t ∘ ψ_t` is the graph of `d f` (invariance of
  `potH`, as in `potH_gaugeSecAK`, at a fixed time).
* `isSolution_gaugePotAK`: the gauge potential is a solution of the scalar equation for `akOp D`.
* `flow_unique_shortAK`: two flows from the same Lagrangian immersion agree for a short time.
-/

open Set Filter Bundle
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle ShortTime ShortTime.HFlow CWFlow.JetRec
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral DifferentialGeometry.Analysis.Elliptic
open scoped InnerProductSpace RealInnerProductSpace Topology ContDiff Manifold

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι

/-- A positive lower bound for finitely many positive numbers. -/
theorem exists_pos_le_finAK {κ : Type*} [Fintype κ] {δ : ℝ} (hδ : 0 < δ) {ε : κ → ℝ}
    (hε : ∀ i, 0 < ε i) : ∃ δ', 0 < δ' ∧ δ' ≤ δ ∧ ∀ i, δ' ≤ ε i := by
  classical
  have h : ∀ s : Finset κ, ∃ δ', 0 < δ' ∧ δ' ≤ δ ∧ ∀ i ∈ s, δ' ≤ ε i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨δ, hδ, le_rfl, by simp⟩
    | insert a s ha ih =>
      obtain ⟨d, h1, h2, h3⟩ := ih
      refine ⟨min d (ε a), lt_min h1 (hε a), (min_le_left _ _).trans h2, ?_⟩
      intro k hk
      rcases Finset.mem_insert.1 hk with hka | hk
      · rw [hka]
        exact min_le_right _ _
      · exact (min_le_left _ _).trans (h3 k hk)
  obtain ⟨d, h1, h2, h3⟩ := h Finset.univ
  exact ⟨d, h1, h2, fun i => h3 i (Finset.mem_univ i)⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]

section tube

variable [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
  [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]

/-- **The jets stay in the `akOp` domain for a short time.** -/
theorem exists_time_graphDomAK {D : CotDarboux n M} (hD : IsCotDarboux D) {f : ℝ → M → ℝ} {δ : ℝ}
    (hδ : 0 < δ)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => f q.1 q.2) (Icc 0 δ ×ˢ univ)) (hf0 : f 0 = 0) :
    ∃ δ', 0 < δ' ∧ δ' ≤ δ ∧ ∀ t ∈ Icc (0 : ℝ) δ', ∀ i : Bridge.PIdx 𝔼 M,
      ∀ x ∈ tsupport (Bridge.patchρ 𝔼 M i), (akOp D).GoodAt i.1 (f t) x := by
  have hstep : ∀ i : Bridge.PIdx 𝔼 M, ∃ ε, 0 < ε ∧ ε ≤ δ ∧ ∀ t ∈ Icc (0 : ℝ) ε,
      ∀ x ∈ tsupport (Bridge.patchρ 𝔼 M i),
        ((chart 𝔼 i.1 x, fderiv ℝ (fun z => f t ((chart 𝔼 i.1).symm z)) (chart 𝔼 i.1 x)) :
          𝔼 × (𝔼 →L[ℝ] ℝ)) ∈ (akOp D).dom i.1 := by
    intro i
    have hsrc : ∀ x ∈ tsupport (Bridge.patchρ 𝔼 M i), x ∈ (chart 𝔼 i.1).source := fun x hx =>
      (Bridge.tsupport_patchρ_subset i hx).1
    have hw : ContDiffOn ℝ ∞ (fun q : ℝ × 𝔼 => f q.1 ((chart 𝔼 i.1).symm q.2))
        (Icc 0 δ ×ˢ (chart 𝔼 i.1).target) :=
      contMDiffOn_iff_contDiffOn.mp (ContMDiffOn.comp (g := fun q : ℝ × M => f q.1 q.2) hf
        (contMDiffOn_chartPreAK i.1 δ) (fun p hp => ⟨hp.1, mem_univ _⟩))
    have hD' : ContinuousOn (fun p : ℝ × 𝔼 =>
        fderiv ℝ (fun z => f p.1 ((chart 𝔼 i.1).symm z)) p.2) (Icc 0 δ ×ˢ (chart 𝔼 i.1).target) :=
      (contDiffOn_slice_fderiv hδ (isOpen_chart_target (E := 𝔼) i.1) hw).continuousOn
    have hκ : ContinuousOn (fun q : ℝ × M => ((q.1, chart 𝔼 i.1 q.2) : ℝ × 𝔼))
        (Icc 0 δ ×ˢ tsupport (Bridge.patchρ 𝔼 M i)) :=
      continuous_fst.continuousOn.prodMk (ContinuousOn.comp (g := chart 𝔼 i.1)
        (f := fun q : ℝ × M => q.2) (continuousOn_extChartAt (I := 𝓘(ℝ, 𝔼)) i.1)
        continuous_snd.continuousOn (fun q hq => hsrc q.2 hq.2))
    have hmap : MapsTo (fun q : ℝ × M => ((q.1, chart 𝔼 i.1 q.2) : ℝ × 𝔼))
        (Icc 0 δ ×ˢ tsupport (Bridge.patchρ 𝔼 M i)) (Icc 0 δ ×ˢ (chart 𝔼 i.1).target) :=
      fun q hq => ⟨hq.1, (chart 𝔼 i.1).map_source (hsrc q.2 hq.2)⟩
    have hG : ContinuousOn (fun q : ℝ × M =>
        ((chart 𝔼 i.1 q.2, fderiv ℝ (fun z => f q.1 ((chart 𝔼 i.1).symm z)) (chart 𝔼 i.1 q.2)) :
          𝔼 × (𝔼 →L[ℝ] ℝ))) (Icc 0 δ ×ˢ tsupport (Bridge.patchρ 𝔼 M i)) :=
      (continuous_snd.comp_continuousOn hκ).prodMk
        (ContinuousOn.comp (g := fun p : ℝ × 𝔼 =>
          fderiv ℝ (fun z => f p.1 ((chart 𝔼 i.1).symm z)) p.2)
          (f := fun q : ℝ × M => ((q.1, chart 𝔼 i.1 q.2) : ℝ × 𝔼)) hD' hκ hmap)
    refine exists_pos_forall_mem_of_isCompact (isClosed_tsupport _).isCompact hδ hG
      ((isChartOp_akOp hD).isOpen_dom i.1) fun x hx => ?_
    have hc : (fun z => f 0 ((chart 𝔼 i.1).symm z)) = fun _ : 𝔼 => (0 : ℝ) := by
      funext z
      rw [hf0]
      rfl
    have h0 : fderiv ℝ (fun z => f 0 ((chart 𝔼 i.1).symm z)) (chart 𝔼 i.1 x) = 0 := by
      rw [hc]
      exact fderiv_const_apply (0 : ℝ)
    show ((chart 𝔼 i.1 x, fderiv ℝ (fun z => f 0 ((chart 𝔼 i.1).symm z)) (chart 𝔼 i.1 x)) :
      𝔼 × (𝔼 →L[ℝ] ℝ)) ∈ (akOp D).dom i.1
    rw [h0]
    exact (isChartOp_akOp hD).zero_mem i.1 _ ((chart 𝔼 i.1).map_source (hsrc x hx))
  choose ε hε hεδ hεmem using hstep
  obtain ⟨δ', hδ', hδ'δ, hδ'ε⟩ := exists_pos_le_finAK hδ hε
  exact ⟨δ', hδ', hδ'δ, fun t ht i x hx =>
    ⟨(Bridge.tsupport_patchρ_subset i hx).1,
      hεmem i t ⟨ht.1, ht.2.trans (hδ'ε i)⟩ x hx⟩⟩

end tube

/-! ### The potential of the graph at a fixed time -/

/-- `potH` of a Lagrangian section `Γ = gsecAK ζ` with `Φt ∘ φ = Ψ α ∘ Γ` is the potential of `Φt` at `φ(x)`. This
is `potH_gaugeSecAK` at a fixed time. -/
theorem potH_gaugeSec_atAK (hdim : Fintype.card ι = n + n) {A : AKMfd ι N} (hA : IsAKMfd A) {F : M → N}
    {D : CotDarboux n M} {Ψ : M → EuclideanSpace ℝ (Fin n ⊕ Fin n) → N} (hD : IsCotDarboux D)
    (hΨ : IsWeinsteinFamily A F D Ψ) {Φt : M → N} (hΦt : IsLagImmAK (n := n) A Φt) {φ : M → M}
    (hφ : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) ∞ φ) {α : M} {B : Set 𝔼} (hB : IsOpen B)
    (hBU : B ⊆ (chart 𝔼 α).target) {ζ : 𝔼 → (𝔼 →L[ℝ] ℝ)} (hζ : ContDiffOn ℝ ∞ ζ B)
    (hG : ∀ z ∈ B, gsecAK ζ z ∈ D.O α ∧ Φt (φ ((chart 𝔼 α).symm z)) = Ψ α (gsecAK ζ z))
    {y : 𝔼} (hy : y ∈ B) :
    potH (D.d α) (gsecAK ζ) y =
      potH (A.d (Φt (φ ((chart 𝔼 α).symm y))))
        (chartMap (n := n) (ι := ι) Φt (φ ((chart 𝔼 α).symm y)) (Φt (φ ((chart 𝔼 α).symm y))))
        (chart 𝔼 (φ ((chart 𝔼 α).symm y)) (φ ((chart 𝔼 α).symm y))) := by
  classical
  obtain ⟨β, hβ⟩ : ∃ β : M, β = φ ((chart 𝔼 α).symm y) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : N, p = Φt β := ⟨_, rfl⟩
  have hObp : IsOpen (obW (ι := ι) D Ψ α p) := isOpen_obW hD hΨ α p
  obtain ⟨N', hN'o, hyN', hN'B, hLX, hN'obW, hN'dom, hN'eq, hmaps, hinj⟩ :=
    gaugeSec_local hdim hD hΨ hΦt hφ hB hBU hζ hG hy hβ hp
  have hdO : IsAK (D.d α) (obW (ι := ι) D Ψ α p) :=
    cd_isAK_mono (hD.darboux α).toIsAK hObp fun w hw => hw.1
  have h1 := potH_target hdO (hA.isAK p) (hΨ.smooth α p)
    (fun w hw => (chart 𝕍 p).map_source hw.2) (hΨ.pullback α p)
    (fun w hw => jac_inv_obW hdim hD hΨ hw) hLX hN'obW hyN'
  have hX := hΦt.lag β p
  have hτ : ContDiffOn ℝ ∞ (diffeoRep 𝔼 φ α β) N' :=
    (contDiffOn_diffeoRepAK hφ α β).mono hN'dom
  have hdet : ∀ z ∈ N', (fderiv ℝ (diffeoRep 𝔼 φ α β) z).det ≠ 0 := fun z hz =>
    cd_det_ne_zero (LinearMap.linearEquivOfInjective
      (fderiv ℝ (diffeoRep 𝔼 φ α β) z : 𝔼 →ₗ[ℝ] 𝔼) (hinj z hz) rfl).toContinuousLinearEquiv
      (ContinuousLinearMap.ext fun _ => rfl)
  have h2 := potH_comp (hA.isAK p) hX (fun _ hx => nf_mem_target hx) hN'o hτ hmaps hdet hyN'
  have hevy : ((chart 𝕍 p ∘ Ψ α) ∘ gsecAK ζ) =ᶠ[𝓝 y]
      (chartMap (n := n) (ι := ι) Φt β p ∘ diffeoRep 𝔼 φ α β) := by
    filter_upwards [hN'o.mem_nhds hyN'] with z hz using hN'eq z hz
  have hτy : diffeoRep 𝔼 φ α β y = chart 𝔼 β β := by
    show chart 𝔼 β (φ ((chart 𝔼 α).symm y)) = chart 𝔼 β β
    rw [← hβ]
  have h3 : potH (A.d p) ((chart 𝕍 p ∘ Ψ α) ∘ gsecAK ζ) y =
      potH (A.d p) (chartMap (n := n) (ι := ι) Φt β p ∘ diffeoRep 𝔼 φ α β) y :=
    potH_congr hevy
  have h4 : potH (D.d α) (gsecAK ζ) y =
      potH (A.d p) (chartMap (n := n) (ι := ι) Φt β p) (chart 𝔼 β β) := by
    rw [← h1, h3, h2, hτy]
  rw [← hβ]
  show potH (D.d α) (gsecAK ζ) y = potH (A.d (Φt β)) _ _
  rw [← hp]
  exact h4

/-- **The operator on the jet of a graph is the potential of the flow**: if `Φ_t ∘ ψ_t` is the graph of `d f` and
the jet of `f` at `x` is good for `akOp D`, then `(akOp D).Pf α f (chart α x) = potAtAK A Φ t (ψ_t x)`. -/
theorem Pf_gaugePotAK (hdim : Fintype.card ι = n + n) {A : AKMfd ι N} (hA : IsAKMfd A) {F : M → N}
    {D : CotDarboux n M} {Ψ : M → EuclideanSpace ℝ (Fin n ⊕ Fin n) → N} (hD : IsCotDarboux D)
    (hΨ : IsWeinsteinFamily A F D Ψ) {Φ : ℝ → M → N} {ψ : ℝ → M → M} {t : ℝ}
    (hΦt : IsLagImmAK (n := n) A (Φ t)) (hψt : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) ∞ (ψ t)) {f : M → ℝ}
    (hfsm : ∀ β : M, ContDiffOn ℝ ∞ (chartRep 𝔼 f β) (chart 𝔼 β).target)
    (hgr : ∀ x' : M, (∃ α, CoversAK D f α x') ∧ Φ t (ψ t x') = graphMapAK D Ψ f x')
    {α x : M} (h : (akOp D).GoodAt α f x) :
    (akOp D).Pf α f (chart 𝔼 α x) = potAtAK (n := n) A Φ t (ψ t x) := by
  have hU := cd_isOpen_U hD hfsm α
  have hζ : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (chartRep 𝔼 f α) y) (chart 𝔼 α).target :=
    (hfsm α).fderiv_of_isOpen (isOpen_chart_target (E := 𝔼) α) (m := ∞) (by simp)
  have hG : ∀ z ∈ (chart 𝔼 α).target ∩ graphH (chartRep 𝔼 f α) ⁻¹' D.O α,
      gsecAK (fun y => fderiv ℝ (chartRep 𝔼 f α) y) z ∈ D.O α ∧
        Φ t (ψ t ((chart 𝔼 α).symm z)) =
          Ψ α (gsecAK (fun y => fderiv ℝ (chartRep 𝔼 f α) y) z) := by
    intro z hz
    have hcov : CoversAK D f α ((chart 𝔼 α).symm z) := by
      refine ⟨(chart 𝔼 α).map_target hz.1, ?_⟩
      rw [(chart 𝔼 α).right_inv hz.1]
      exact hz.2
    refine ⟨hz.2, ?_⟩
    rw [(hgr _).2, graphMapAK_eq hΨ hfsm hcov, (chart 𝔼 α).right_inv hz.1]
    rfl
  have hy : chart 𝔼 α x ∈ (chart 𝔼 α).target ∩ graphH (chartRep 𝔼 f α) ⁻¹' D.O α :=
    ⟨(chart 𝔼 α).map_source h.1, h.2⟩
  have key := potH_gaugeSec_atAK hdim hA hD hΨ hΦt hψt hU inter_subset_left (hζ.mono inter_subset_left) hG hy
  rw [(chart 𝔼 α).left_inv h.1] at key
  rw [Pf_akOp hD hfsm h]
  have e : graphH (chartRep 𝔼 f α) = gsecAK (fun y => fderiv ℝ (chartRep 𝔼 f α) y) := rfl
  rw [e]
  exact key

section solution

variable [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
  [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]

/-- **The potential of a gauged flow is a solution of the scalar equation for `akOp D`.** -/
theorem isSolution_gaugePotAK (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M)
    (hdim : Fintype.card ι = n + n) {A : AKMfd ι N} (hA : IsAKMfd A) {F : M → N} {D : CotDarboux n M}
    {Ψ : M → EuclideanSpace ℝ (Fin n ⊕ Fin n) → N} (hD : IsCotDarboux D)
    (hΨ : IsWeinsteinFamily A F D Ψ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {Φ : ℝ → M → N}
    (hlag : ∀ t ∈ Icc (0 : ℝ) δ, IsLagImmAK (n := n) A (Φ t)) {ψ : ℝ → M → M}
    (hψ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, 𝔼) ∞ (fun q : ℝ × M => ψ q.1 q.2)
      (Icc 0 δ ×ˢ univ))
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => gaugePotAK (n := n) A Φ ψ q.1 q.2) (Icc 0 δ ×ˢ univ))
    (hd : ∀ t ∈ Icc (0 : ℝ) δ, ∀ x : M, HasDerivWithinAt (fun s => gaugePotAK (n := n) A Φ ψ s x)
      (potAtAK (n := n) A Φ t (ψ t x)) (Icc 0 δ) t)
    (hg : ∀ t ∈ Icc (0 : ℝ) δ, ∀ x : M, (∃ α, CoversAK D (gaugePotAK (n := n) A Φ ψ t) α x) ∧
      Φ t (ψ t x) = graphMapAK D Ψ (gaugePotAK (n := n) A Φ ψ t) x)
    (hdom : ∀ t ∈ Icc (0 : ℝ) δ, ∀ i : Bridge.PIdx 𝔼 M, ∀ x ∈ tsupport (Bridge.patchρ 𝔼 M i),
      (akOp D).GoodAt i.1 (gaugePotAK (n := n) A Φ ψ t) x) :
    (OpBridge.opData g (isChartOp_akOp hD)).toEquationData.IsSolution g
      (Bridge.scalarFam g (gaugePotAK (n := n) A Φ ψ) 0) δ
      (Bridge.scalarFam g (gaugePotAK (n := n) A Φ ψ)) := by
  refine OpBridge.isSolution_scalarFam g (isChartOp_akOp hD) hδ hδ1 hf hdom
    fun t ht x α hα hgα => ?_
  have hsl := Bridge.contMDiff_slice_fn hf ht
  have hfsl : ∀ β : M, ContDiffOn ℝ ∞ (chartRep 𝔼 (gaugePotAK (n := n) A Φ ψ t) β)
      (chart 𝔼 β).target :=
    fun β => contMDiffOn_iff_contDiffOn.mp
      (hsl.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, 𝔼)) β))
  rw [Pf_gaugePotAK hdim hA hD hΨ (hlag t ht) (contMDiff_sliceAK hψ ht) hfsl (hg t ht) hgα]
  exact hd t ht x

/-- A smooth family of functions with `f 0 = 0` has `scalarFam g f 0 = 0`. -/
theorem scalarFam_zeroAK (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M) {f : ℝ → M → ℝ}
    (hs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) ∞ (f 0)) (h0 : ∀ x, f 0 x = 0) :
    Bridge.scalarFam g f 0 = 0 := by
  rw [Bridge.scalarFam_eq g hs]
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  change (Bridge.scalarTensor g (f 0) hs).toSection x = (0 : SmoothCcTensor g 0 0).toSection x
  rw [Bridge.scalarTensor_toSection, h0, zero_smul, SmoothCcTensor.toSection_zero]
  rfl

end solution

section unique

variable [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
  [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]

/-- **Short-time uniqueness of the flow in an almost Kähler manifold.** Two flows `Φ₁`, `Φ₂` on `[0, T]` with the
same initial Lagrangian immersion `F` agree on `[0, δ]` for some `δ > 0`. `g` is an auxiliary metric on `M`,
`(D, Ψ)` the output of the Weinstein step for `F`. -/
theorem flow_unique_shortAK (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M)
    (hdim : Fintype.card ι = n + n) {A : AKMfd ι N} (hA : IsAKMfd A) {F : M → N} {D : CotDarboux n M}
    {Ψ : M → EuclideanSpace ℝ (Fin n ⊕ Fin n) → N} (hD : IsCotDarboux D)
    (hΨ : IsWeinsteinFamily A F D Ψ) {T : ℝ} (hT : 0 < T) {Φ₁ Φ₂ : ℝ → M → N}
    (hΦ₁ : IsFlowAK (n := n) A T Φ₁) (hΦ₂ : IsFlowAK (n := n) A T Φ₂)
    (h₁ : Φ₁ 0 = F) (h₂ : Φ₂ 0 = F) :
    ∃ δ, 0 < δ ∧ δ ≤ T ∧ ∀ t ∈ Icc (0 : ℝ) δ, Φ₁ t = Φ₂ t := by
  obtain ⟨δ₁, hδ₁, hδ₁T, ψ₁, hψ₁, hψ₁0, hf₁, hd₁, hg₁⟩ :=
    exists_gauge_graphAK hdim hA hD hΨ hT hΦ₁ h₁
  obtain ⟨δ₂, hδ₂, hδ₂T, ψ₂, hψ₂, hψ₂0, hf₂, hd₂, hg₂⟩ :=
    exists_gauge_graphAK hdim hA hD hΨ hT hΦ₂ h₂
  obtain ⟨δ₀, hδ₀, hδ₀1, hδ₀2, hδ₀3⟩ : ∃ δ₀, 0 < δ₀ ∧ δ₀ ≤ δ₁ ∧ δ₀ ≤ δ₂ ∧ δ₀ ≤ 1 :=
    ⟨min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁ hδ₂) one_pos, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  have hsub₁ : Icc (0 : ℝ) δ₀ ×ˢ (univ : Set M) ⊆ Icc (0 : ℝ) δ₁ ×ˢ univ :=
    prod_mono (Icc_subset_Icc_right hδ₀1) subset_rfl
  have hsub₂ : Icc (0 : ℝ) δ₀ ×ˢ (univ : Set M) ⊆ Icc (0 : ℝ) δ₂ ×ˢ univ :=
    prod_mono (Icc_subset_Icc_right hδ₀2) subset_rfl
  obtain ⟨δa, hδa, hδa0, hdom₁⟩ := exists_time_graphDomAK hD hδ₀
    (f := gaugePotAK (n := n) A Φ₁ ψ₁) (hf₁.mono hsub₁)
    (funext fun x => gaugePotAK_zero (n := n) A Φ₁ ψ₁ x)
  obtain ⟨δb, hδb, hδb0, hdom₂⟩ := exists_time_graphDomAK hD hδ₀
    (f := gaugePotAK (n := n) A Φ₂ ψ₂) (hf₂.mono hsub₂)
    (funext fun x => gaugePotAK_zero (n := n) A Φ₂ ψ₂ x)
  obtain ⟨δ, hδ, hδa', hδb'⟩ : ∃ δ, 0 < δ ∧ δ ≤ δa ∧ δ ≤ δb :=
    ⟨min δa δb, lt_min hδa hδb, min_le_left _ _, min_le_right _ _⟩
  have hδδ₀ : δ ≤ δ₀ := hδa'.trans hδa0
  have hI₁ : Icc (0 : ℝ) δ ⊆ Icc (0 : ℝ) δ₁ := Icc_subset_Icc_right (hδδ₀.trans hδ₀1)
  have hI₂ : Icc (0 : ℝ) δ ⊆ Icc (0 : ℝ) δ₂ := Icc_subset_Icc_right (hδδ₀.trans hδ₀2)
  have hS₁ : Icc (0 : ℝ) δ ×ˢ (univ : Set M) ⊆ Icc (0 : ℝ) δ₁ ×ˢ univ := prod_mono hI₁ subset_rfl
  have hS₂ : Icc (0 : ℝ) δ ×ˢ (univ : Set M) ⊆ Icc (0 : ℝ) δ₂ ×ˢ univ := prod_mono hI₂ subset_rfl
  have hΦ₁δ : IsFlowAK (n := n) A δ Φ₁ := hΦ₁.mono ((hδδ₀.trans hδ₀1).trans hδ₁T)
  have hΦ₂δ : IsFlowAK (n := n) A δ Φ₂ := hΦ₂.mono ((hδδ₀.trans hδ₀2).trans hδ₂T)
  have hu₁ := isSolution_gaugePotAK g hdim hA hD hΨ hδ (hδδ₀.trans hδ₀3)
    (fun t ht => hΦ₁δ.lag t ht) (hψ₁.mono hS₁) (hf₁.mono hS₁)
    (fun t ht x => (hd₁ t (hI₁ ht) x).mono hI₁) (fun t ht x => hg₁ t (hI₁ ht) x)
    (fun t ht i x hx => hdom₁ t ⟨ht.1, ht.2.trans hδa'⟩ i x hx)
  have hu₂ := isSolution_gaugePotAK g hdim hA hD hΨ hδ (hδδ₀.trans hδ₀3)
    (fun t ht => hΦ₂δ.lag t ht) (hψ₂.mono hS₂) (hf₂.mono hS₂)
    (fun t ht x => (hd₂ t (hI₂ ht) x).mono hI₂) (fun t ht x => hg₂ t (hI₂ ht) x)
    (fun t ht i x hx => hdom₂ t ⟨ht.1, ht.2.trans hδb'⟩ i x hx)
  have hz₁ : Bridge.scalarFam g (gaugePotAK (n := n) A Φ₁ ψ₁) 0 = 0 :=
    scalarFam_zeroAK g (Bridge.contMDiff_slice_fn (hf₁.mono hS₁) (t := 0) ⟨le_rfl, hδ.le⟩)
      (fun x => gaugePotAK_zero (n := n) A Φ₁ ψ₁ x)
  have hz₂ : Bridge.scalarFam g (gaugePotAK (n := n) A Φ₂ ψ₂) 0 = 0 :=
    scalarFam_zeroAK g (Bridge.contMDiff_slice_fn (hf₂.mono hS₂) (t := 0) ⟨le_rfl, hδ.le⟩)
      (fun x => gaugePotAK_zero (n := n) A Φ₂ ψ₂ x)
  rw [hz₁] at hu₁
  rw [hz₂] at hu₂
  have huniq := akOp_solution_unique g hD 0 δ _ _ hu₁ hu₂
  have hN := isNormalFamilyAK_graphFam g hD hu₁ hdim hA hΨ
  have hG₁ : ∀ t ∈ Icc (0 : ℝ) δ, ∀ x : M, Φ₁ t (ψ₁ t x) =
      graphFamAK D Ψ g (Bridge.scalarFam g (gaugePotAK (n := n) A Φ₁ ψ₁)) t x := by
    intro t ht x
    show Φ₁ t (ψ₁ t x) = graphMapAK D Ψ
      (Bridge.fnOf g (Bridge.scalarFam g (gaugePotAK (n := n) A Φ₁ ψ₁) t)) x
    rw [Bridge.fnOf_scalarFam g (Bridge.contMDiff_slice_fn (hf₁.mono hS₁) ht)]
    exact (hg₁ t (hI₁ ht) x).2
  have hG₂ : ∀ t ∈ Icc (0 : ℝ) δ, ∀ x : M, Φ₂ t (ψ₂ t x) =
      graphFamAK D Ψ g (Bridge.scalarFam g (gaugePotAK (n := n) A Φ₁ ψ₁)) t x := by
    intro t ht x
    show Φ₂ t (ψ₂ t x) = graphMapAK D Ψ
      (Bridge.fnOf g (Bridge.scalarFam g (gaugePotAK (n := n) A Φ₁ ψ₁) t)) x
    rw [huniq t ht, Bridge.fnOf_scalarFam g (Bridge.contMDiff_slice_fn (hf₂.mono hS₂) ht)]
    exact (hg₂ t (hI₂ ht) x).2
  exact ⟨δ, hδ, (hδδ₀.trans hδ₀1).trans hδ₁T,
    flow_unique_of_reparamAK hA hδ hN hΦ₁δ hΦ₂δ (hψ₁.mono hS₁) (hψ₂.mono hS₂) hψ₁0 hψ₂0 hG₁ hG₂⟩

end unique

/-- info: 'CWFlow.AK.flow_unique_shortAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flow_unique_shortAK

end CWFlow.AK
