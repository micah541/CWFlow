import CWFlow.Tier3.NormalFlowAKS
import CWFlow.AK.GraphUniqueAK
import CWFlow.AK.GaugeGraphAK
import CWFlow.AK.GraphFamilyLocal

/-!
# Transport for a flow with velocity `κ • velH` (tier 3, P14m)

The `κ`-versions of `AK/GraphUniqueAK.lean` (copies; that file is not edited), together with the family-level
lemmas needed to apply them to the gauge of a reversed flow.

* `hasDerivWithinAt_chart_psi_chiAKS`, `psi_comp_chiAKS`: if `Φ` is an `IsFlowAKS κ`, `Φ_t ∘ ψ_t = G_t` for a
  normal family `G` (`IsNormalFamilyAKS κ`), then `ψ_t ∘ χ_t = id` for the flow `χ` of `tanFieldAK G`;
  only the normality of the velocity of `Φ` is used.
* `exists_chiAKS`: the flow `χ` of `tanFieldAK G` exists, as a family of diffeomorphisms of `M`.
* `contDiffOn_flowRepAK_reparamS`: `G t ∘ χ t` is jointly smooth in charts, `χ` smooth on `[0, T]` only.
* `fderiv_chartMap_comp_range`: the images of `D(chartMap (F ∘ φ))` and `D(chartMap F)` agree.
* `isNormalFamilyAKS_comp`: if `Φ` is an `IsFlowAKS κ`, `ψ` is jointly smooth and `Φ_t ∘ ψ_t` is a
  Lagrangian immersion for each `t`, then `Φ_t ∘ ψ_t` is an `IsNormalFamilyAKS κ`.
-/

open Set Filter Bundle
open scoped ContDiff Matrix Topology Manifold

noncomputable section

set_option linter.unusedSectionVars false

namespace CWFlow.AK

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
variable {A : AKMfd ι N} {κ T : ℝ} {G Φ : ℝ → M → N} {ψ : ℝ → M → M}

section transportS

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]

/-- **The reparametrized family is jointly smooth** in every pair of charts. -/
theorem contDiffOn_flowRepAK_reparamS (hG : IsFlowAKS (n := n) A κ T G) {χ : ℝ → M → M}
    (hχ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, 𝔼) ∞ (fun q : ℝ × M => χ q.1 q.2)
      (Icc 0 T ×ˢ univ)) (α : M) (p : N) :
    ContDiffOn ℝ ∞ (flowRepAK (n := n) (ι := ι) (fun t x => G t (χ t x)) α p)
      (flowDomAK (n := n) (ι := ι) T (fun t x => G t (χ t x)) α p) := by
  have hS0 : ∀ q ∈ flowDomAK (n := n) (ι := ι) T (fun t x => G t (χ t x)) α p,
      q.1 ∈ Icc 0 T ∧ q.2 ∈ chartDomF (n := n) (ι := ι) (fun x => G q.1 (χ q.1 x)) α p := fun q h => h
  obtain ⟨S0, hS0def⟩ : ∃ S0, S0 = flowDomAK (n := n) (ι := ι) T (fun t x => G t (χ t x)) α p := ⟨_, rfl⟩
  rw [← hS0def] at hS0 ⊢
  rintro ⟨t, y⟩ hq
  have hq' := hS0 (t, y) hq
  obtain ⟨β, hβdef⟩ : ∃ β : M, β = χ t ((chart 𝔼 α).symm y) := ⟨_, rfl⟩
  have hβ : χ t ((chart 𝔼 α).symm y) ∈ (chart 𝔼 β).source := by
    rw [hβdef]
    exact mem_extChartAt_source (I := 𝓘(ℝ, 𝔼)) _
  have hf1 : ContMDiffWithinAt 𝓘(ℝ, ℝ × 𝔼) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) ∞
      (fun q : ℝ × 𝔼 => (q.1, (chart 𝔼 α).symm q.2)) S0 (t, y) := by
    refine ContMDiffWithinAt.prodMk ?_ ?_
    · exact (contDiff_fst.contMDiff _).contMDiffWithinAt
    · exact ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, 𝔼)) α).comp contDiff_snd.contMDiff.contMDiffOn
        (fun q hq => (hS0 q hq).2.1)) (t, y) hq
  have hf2 : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, 𝔼) ∞ (fun q : ℝ × M => χ q.1 q.2)
      (Icc 0 T ×ˢ univ) (t, (chart 𝔼 α).symm y) :=
    hχ _ ⟨hq'.1, mem_univ _⟩
  have hf12 : ContMDiffWithinAt 𝓘(ℝ, ℝ × 𝔼) 𝓘(ℝ, 𝔼) ∞
      (fun q : ℝ × 𝔼 => χ q.1 ((chart 𝔼 α).symm q.2)) S0 (t, y) :=
    ContMDiffWithinAt.comp (g := fun q : ℝ × M => χ q.1 q.2)
      (f := fun q : ℝ × 𝔼 => (q.1, (chart 𝔼 α).symm q.2)) (t, y) hf2 hf1
      (fun q hq => ⟨(hS0 q hq).1, mem_univ _⟩)
  have hV : {q : ℝ × 𝔼 | χ q.1 ((chart 𝔼 α).symm q.2) ∈ (chart 𝔼 β).source} ∈ 𝓝[S0] (t, y) :=
    hf12.continuousWithinAt.preimage_mem_nhdsWithin
      ((isOpen_extChartAt_source (I := 𝓘(ℝ, 𝔼)) β).mem_nhds hβ)
  have hβ' : χ t ((chart 𝔼 α).symm y) ∈ (chartAt 𝔼 β).source := by
    have h := hβ
    rwa [extChartAt_source] at h
  have hmc : MapsTo (fun q : ℝ × 𝔼 => χ q.1 ((chart 𝔼 α).symm q.2))
      (S0 ∩ {q : ℝ × 𝔼 | χ q.1 ((chart 𝔼 α).symm q.2) ∈ (chart 𝔼 β).source}) (chartAt 𝔼 β).source := by
    intro q hq
    have h : χ q.1 ((chart 𝔼 α).symm q.2) ∈ (chart 𝔼 β).source := hq.2
    rwa [extChartAt_source] at h
  have hf3 : ContMDiffWithinAt 𝓘(ℝ, ℝ × 𝔼) 𝓘(ℝ, 𝔼) ∞
      (fun q : ℝ × 𝔼 => chart 𝔼 β (χ q.1 ((chart 𝔼 α).symm q.2)))
      (S0 ∩ {q : ℝ × 𝔼 | χ q.1 ((chart 𝔼 α).symm q.2) ∈ (chart 𝔼 β).source}) (t, y) :=
    ContMDiffWithinAt.comp (g := chart 𝔼 β) (f := fun q : ℝ × 𝔼 => χ q.1 ((chart 𝔼 α).symm q.2)) (t, y)
      (contMDiffOn_extChartAt (I := 𝓘(ℝ, 𝔼)) (n := ∞) (x := β) _ hβ') (hf12.mono inter_subset_left) hmc
  have hg3 := contMDiffWithinAt_iff_contDiffWithinAt.1 hf3
  have hψ : ContDiffWithinAt ℝ ∞ (fun q : ℝ × 𝔼 => (q.1, chart 𝔼 β (χ q.1 ((chart 𝔼 α).symm q.2))))
      (S0 ∩ {q : ℝ × 𝔼 | χ q.1 ((chart 𝔼 α).symm q.2) ∈ (chart 𝔼 β).source}) (t, y) :=
    contDiffWithinAt_fst.prodMk hg3
  have hmem : (t, chart 𝔼 β (χ t ((chart 𝔼 α).symm y))) ∈ flowDomAK (n := n) (ι := ι) T G β p :=
    ⟨hq'.1, nf_mem_chartDomF hβ hq'.2.2⟩
  have hw : ContDiffWithinAt ℝ ∞ (flowRepAK (n := n) (ι := ι) G β p) (flowDomAK (n := n) (ι := ι) T G β p)
      (t, chart 𝔼 β (χ t ((chart 𝔼 α).symm y))) := hG.smooth β p _ hmem
  have hmaps : MapsTo (fun q : ℝ × 𝔼 => (q.1, chart 𝔼 β (χ q.1 ((chart 𝔼 α).symm q.2))))
      (S0 ∩ {q : ℝ × 𝔼 | χ q.1 ((chart 𝔼 α).symm q.2) ∈ (chart 𝔼 β).source})
      (flowDomAK (n := n) (ι := ι) T G β p) :=
    fun q hq => ⟨(hS0 q hq.1).1, nf_mem_chartDomF hq.2 (hS0 q hq.1).2.2⟩
  have hcomp := ContDiffWithinAt.comp (g := flowRepAK (n := n) (ι := ι) G β p)
    (f := fun q : ℝ × 𝔼 => (q.1, chart 𝔼 β (χ q.1 ((chart 𝔼 α).symm q.2)))) (t, y) hw hψ hmaps
  have heq : ∀ q ∈ S0 ∩ {q : ℝ × 𝔼 | χ q.1 ((chart 𝔼 α).symm q.2) ∈ (chart 𝔼 β).source},
      flowRepAK (n := n) (ι := ι) (fun t x => G t (χ t x)) α p q =
        (flowRepAK (n := n) (ι := ι) G β p ∘
          fun q : ℝ × 𝔼 => (q.1, chart 𝔼 β (χ q.1 ((chart 𝔼 α).symm q.2)))) q := by
    intro q hq
    have h : χ q.1 ((chart 𝔼 α).symm q.2) ∈ (chart 𝔼 β).source := hq.2
    simp only [flowRepAK, Function.comp_apply]
    rw [(chart 𝔼 β).left_inv h]
  exact (hcomp.congr heq (heq _ ⟨hq, hβ⟩)).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hV)

/-- **The transport equation** `∂ₜψ + Dψ(X) = 0`, `X = tanFieldAK`, along a curve of the field: the chart
readings of `s ↦ ψ_s (χ_s x)` have zero derivative.

Differentiate `Φ_s (ψ_s (χ_s x)) = G_s (χ_s x)`: the right side moves by `velH(G_t)` (`hasDerivWithinAt_reparamAKS`),
the left by `velH(Φ_t) + DX_Φ(∂ₜ(ψ_s (χ_s x)))`; `velH(G_t) = velH(Φ_t)` at the corresponding point
(`velH_chartMap_comp_local`), and `DX_Φ` is injective. -/
theorem hasDerivWithinAt_chart_psi_chiAKS (hA : IsAKMfd A) (hT : 0 < T)
    (hG : IsNormalFamilyAKS (n := n) A κ T G) (hΦ : IsFlowAKS (n := n) A κ T Φ)
    (hψ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, 𝔼) ∞ (fun q : ℝ × M => ψ q.1 q.2)
      (Icc 0 T ×ˢ univ))
    (hGψ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M, Φ t (ψ t x) = G t x)
    {χ : ℝ → M → M} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {x : M}
    (hχ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼) (fun s => χ s x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (tanFieldAK (n := n) A T G t (χ t x))))
    {β : M} (hβ : ψ t (χ t x) ∈ (chart 𝔼 β).source) :
    HasDerivWithinAt (fun s => chart 𝔼 β (ψ s (χ s x))) 0 (Icc 0 T) t := by
  obtain ⟨d, hd⟩ := exists_hasDerivWithinAt_psi_curveAK hψ ht hχ.mdifferentiableAt hβ
  suffices hd0 : d = 0 by
    rw [hd0] at hd
    exact hd
  have hGt : G t = Φ t ∘ ψ t := funext fun y => (hGψ t ht y).symm
  obtain ⟨p, hpdef⟩ : ∃ p : N, p = G t (χ t x) := ⟨_, rfl⟩
  have hp : G t (χ t x) ∈ (chart 𝕍 p).source := by
    rw [hpdef]
    exact mem_extChartAt_source (I := 𝓘(ℝ, 𝕍)) _
  have hp' : Φ t (ψ t (χ t x)) ∈ (chart 𝕍 p).source := by
    rw [hGψ t ht]
    exact hp
  have hy0 : chart 𝔼 β (ψ t (χ t x)) ∈ chartDomF (n := n) (ι := ι) (Φ t) β p := nf_mem_chartDomF hβ hp'
  have hUD := uniqueDiffOn_Icc hT t ht
  -- neighbourhoods
  have hu : ContinuousWithinAt (fun s => ψ s (χ s x)) (Icc 0 T) t := by
    have h1 : ContinuousWithinAt (fun q : ℝ × M => ψ q.1 q.2) (Icc 0 T ×ˢ univ) (t, χ t x) :=
      (hψ (t, χ t x) ⟨ht, mem_univ _⟩).continuousWithinAt
    have h2 : ContinuousWithinAt (fun r => ((r, χ r x) : ℝ × M)) (Icc 0 T) t :=
      (continuousAt_id.prodMk hχ.continuousAt).continuousWithinAt
    exact ContinuousWithinAt.comp (g := fun q : ℝ × M => ψ q.1 q.2)
      (f := fun r => ((r, χ r x) : ℝ × M)) h1 h2 (fun r hr => ⟨hr, mem_univ _⟩)
  have N1 : {s | ψ s (χ s x) ∈ (chart 𝔼 β).source} ∈ 𝓝[Icc 0 T] t :=
    hu.preimage_mem_nhdsWithin ((isOpen_extChartAt_source (I := 𝓘(ℝ, 𝔼)) β).mem_nhds hβ)
  have N2 : {s | G s (χ s x) ∈ (chart 𝕍 p).source} ∈ 𝓝[Icc 0 T] t :=
    (nf_continuousWithinAt_curve hG.continuousOn ht hχ.continuousAt).preimage_mem_nhdsWithin
      ((isOpen_extChartAt_source (I := 𝓘(ℝ, 𝕍)) p).mem_nhds hp)
  -- the flow in the charts `β`, `p`
  obtain ⟨W, hW, hS⟩ := exists_open_flowDomAK (n := n) (ι := ι) hΦ.continuousOn β p
  have hq0 : (t, chart 𝔼 β (ψ t (χ t x))) ∈ flowDomAK (n := n) (ι := ι) T Φ β p := ⟨ht, hy0⟩
  have hF : HasFDerivWithinAt (flowRepAK (n := n) (ι := ι) Φ β p)
      (fderivWithin ℝ (flowRepAK (n := n) (ι := ι) Φ β p) (flowDomAK (n := n) (ι := ι) T Φ β p)
        (t, chart 𝔼 β (ψ t (χ t x)))) (flowDomAK (n := n) (ι := ι) T Φ β p)
      (t, chart 𝔼 β (ψ t (χ t x))) :=
    ((hΦ.smooth β p).differentiableOn (by simp) _ hq0).hasFDerivWithinAt
  have hc : HasDerivWithinAt (fun s => (s, chart 𝔼 β (ψ s (χ s x)))) ((1 : ℝ), d) (Icc 0 T) t :=
    (hasDerivWithinAt_id t (Icc 0 T)).prodMk hd
  have hm : MapsTo (fun s => (s, chart 𝔼 β (ψ s (χ s x))))
      (Icc 0 T ∩ ({s | ψ s (χ s x) ∈ (chart 𝔼 β).source} ∩ {s | G s (χ s x) ∈ (chart 𝕍 p).source}))
      (flowDomAK (n := n) (ι := ι) T Φ β p) := by
    intro s hs
    refine ⟨hs.1, nf_mem_chartDomF hs.2.1 ?_⟩
    have h : G s (χ s x) ∈ (chart 𝕍 p).source := hs.2.2
    rw [← hGψ s hs.1] at h
    exact h
  have h1 := HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s => (s, chart 𝔼 β (ψ s (χ s x)))) t hF
    (hc.mono inter_subset_left) hm
  have h2 := h1.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (inter_mem N1 N2))
  have hev : (fun s => chart 𝕍 p (G s (χ s x))) =ᶠ[𝓝[Icc 0 T] t]
      flowRepAK (n := n) (ι := ι) Φ β p ∘ fun s => (s, chart 𝔼 β (ψ s (χ s x))) := by
    filter_upwards [self_mem_nhdsWithin, N1] with s hs hs1
    have hs1' : ψ s (χ s x) ∈ (chart 𝔼 β).source := hs1
    simp only [flowRepAK, Function.comp_apply]
    rw [(chart 𝔼 β).left_inv hs1', hGψ s hs]
  have hL := h2.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin ht)
  -- the family `G ∘ χ` moves by `velH`
  have hR := hasDerivWithinAt_reparamAKS hA hT hG (χ := fun s x => χ s x) ht hχ
    (β := χ t x) (mem_extChartAt_source (I := 𝓘(ℝ, 𝔼)) (χ t x)) hp
  have heqD := (hL.derivWithin hUD).symm.trans (hR.derivWithin hUD)
  -- split the derivative of the flow
  have hsl : HasFDerivAt (chartMap (n := n) (ι := ι) (Φ t) β p)
      ((fderivWithin ℝ (flowRepAK (n := n) (ι := ι) Φ β p) (flowDomAK (n := n) (ι := ι) T Φ β p)
        (t, chart 𝔼 β (ψ t (χ t x)))).comp (ContinuousLinearMap.inr ℝ ℝ 𝔼))
      (chart 𝔼 β (ψ t (χ t x))) :=
    hasFDerivAt_slice_IW hW hS (hΦ.smooth β p) hq0
  have hsplit : ((1 : ℝ), d) = ((1 : ℝ), (0 : 𝔼)) + ((0 : ℝ), d) := by simp
  have hdtΦ : fderivWithin ℝ (flowRepAK (n := n) (ι := ι) Φ β p) (flowDomAK (n := n) (ι := ι) T Φ β p)
      (t, chart 𝔼 β (ψ t (χ t x))) ((1 : ℝ), (0 : 𝔼)) =
      κ • velH (A.d p) (chartMap (n := n) (ι := ι) (Φ t) β p) (chart 𝔼 β (ψ t (χ t x))) := by
    rw [← derivWithin_eq_IW hT hW hS (hΦ.smooth β p) hq0]
    exact (hΦ.vel t ht β p _ hy0).derivWithin hUD
  have h0e : fderivWithin ℝ (flowRepAK (n := n) (ι := ι) Φ β p) (flowDomAK (n := n) (ι := ι) T Φ β p)
      (t, chart 𝔼 β (ψ t (χ t x))) ((0 : ℝ), d) =
      fderiv ℝ (chartMap (n := n) (ι := ι) (Φ t) β p) (chart 𝔼 β (ψ t (χ t x))) d := by
    rw [hsl.fderiv]
    rfl
  rw [hsplit, map_add, hdtΦ, h0e] at heqD
  -- invariance of the velocity
  have hlag : IsLagImmAK (n := n) A (Φ t ∘ ψ t) := by
    rw [← hGt]
    exact hG.lag t ht
  have hloc := velH_chartMap_comp_local hA (hΦ.lag t ht) (contMDiff_sliceAK hψ ht) hlag
    (α := χ t x) (β := β) (p := p) (x := χ t x) (mem_extChartAt_source (I := 𝓘(ℝ, 𝔼)) (χ t x)) hβ hp'
  rw [← hGt] at hloc
  rw [hloc] at heqD
  have h0 : fderiv ℝ (chartMap (n := n) (ι := ι) (Φ t) β p) (chart 𝔼 β (ψ t (χ t x))) d = 0 :=
    add_left_cancel (a := κ • velH (A.d p) (chartMap (n := n) (ι := ι) (Φ t) β p) (chart 𝔼 β (ψ t (χ t x))))
      (by rw [add_zero]; exact heqD)
  exact ((hΦ.lag t ht).lag β p).inj _ hy0 (h0.trans (map_zero _).symm)

/-- **`ψ_t` is the inverse of the reparametrization `χ_t`**: `ψ_t ∘ χ_t = id` for every flow `χ` of the field
`tanFieldAK` starting at the identity. -/
theorem psi_comp_chiAKS [T2Space M] (hA : IsAKMfd A) (hT : 0 < T)
    (hG : IsNormalFamilyAKS (n := n) A κ T G) (hΦ : IsFlowAKS (n := n) A κ T Φ)
    (hψ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, 𝔼) ∞ (fun q : ℝ × M => ψ q.1 q.2)
      (Icc 0 T ×ˢ univ))
    (hψ0 : ∀ x, ψ 0 x = x)
    (hGψ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M, Φ t (ψ t x) = G t x)
    {χ : ℝ → M → M} (hχ0 : ∀ x, χ 0 x = x)
    (hχ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼) (fun s => χ s x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (tanFieldAK (n := n) A T G t (χ t x))))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : M) : ψ t (χ t x) = x := by
  have hc : ContinuousOn (fun s => ψ s (χ s x)) (Icc 0 T) := by
    intro s hs
    have h1 : ContinuousWithinAt (fun q : ℝ × M => ψ q.1 q.2) (Icc 0 T ×ˢ univ) (s, χ s x) :=
      (hψ (s, χ s x) ⟨hs, mem_univ _⟩).continuousWithinAt
    have h2 : ContinuousWithinAt (fun r => ((r, χ r x) : ℝ × M)) (Icc 0 T) s :=
      (continuousAt_id.prodMk (hχ s hs x).continuousAt).continuousWithinAt
    exact ContinuousWithinAt.comp (g := fun q : ℝ × M => ψ q.1 q.2)
      (f := fun r => ((r, χ r x) : ℝ × M)) h1 h2 (fun r hr => ⟨hr, mem_univ _⟩)
  have h := eq_of_chart_hasDerivWithinAt_zeroAK hc (fun s hs β hβ =>
    hasDerivWithinAt_chart_psi_chiAKS hA hT hG hΦ hψ hGψ hs (hχ s hs x) hβ) t ht
  have h' : ψ t (χ t x) = ψ 0 (χ 0 x) := h
  rw [h', hχ0, hψ0]

/-- **Existence of the reparametrization flow**: the flow `χ` of `tanFieldAK`, with `χ 0 = id`, as a family of
diffeomorphisms of `M`. -/
theorem exists_chiAKS [CompactSpace M] [T2Space M] (hA : IsAKMfd A) (hT : 0 < T)
    (hG : IsNormalFamilyAKS (n := n) A κ T G) :
    ∃ χ : ℝ → (M ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), 𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ M),
      (∀ x, χ 0 x = x) ∧
      ∀ t ∈ Icc (0 : ℝ) T, ∀ x, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼) (fun s => χ s x) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (tanFieldAK (n := n) A T G t (χ t x))) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- in dimension `0` every tangent vector vanishes
    refine ⟨fun _ => Diffeomorph.refl 𝓘(ℝ, 𝔼) M ∞, fun x => rfl, fun t ht x => ?_⟩
    have h0 : ∀ c : 𝔼, c = 0 := fun c => by
      ext i
      exact absurd i.2 (by omega)
    have hv : tanFieldAK (n := n) A T G t x = 0 := h0 _
    have h := hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, 𝔼)) x t
    have hz : (1 : ℝ →L[ℝ] ℝ).smulRight (tanFieldAK (n := n) A T G t x) = 0 := by
      rw [hv]
      ext
      simp
    show HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼) (fun _ => x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (tanFieldAK (n := n) A T G t x))
    rw [hz]
    exact h
  · have : NeZero (Module.finrank ℝ 𝔼) := ⟨by rw [finrank_euclideanSpace_fin]; exact hn.ne'⟩
    obtain ⟨Y, hYsm, hYeq⟩ := DifferentialGeometry.Analysis.ODE.seeley_time_extend (I := 𝓘(ℝ, 𝔼))
      (tanFieldAK (n := n) A T G) T hT (contMDiffOn_tanFieldAKS hA hT hG)
    obtain ⟨χ, h0, -, -, hode⟩ := exists_reparam_flow Y hYsm hT.le
    refine ⟨χ, h0, fun t ht x => ?_⟩
    have h := hode t (Icc_subset_Ioo_reparam ht) x
    rwa [hYeq t ht] at h

end transportS

/-! ### The gauge family of a flow is a normal family -/

/-- The images of `D(chartMap (F ∘ φ))` and `D(chartMap F)` coincide (the Jacobian of `φ` is invertible, since
`F ∘ φ` is an immersion between spaces of the same dimension). -/
theorem fderiv_chartMap_comp_range {F : M → N} (hF : IsLagImmAK (n := n) A F) {φ : M → M}
    (hφ : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) ∞ φ) (hFφ : IsLagImmAK (n := n) A (F ∘ φ))
    {α β : M} {p : N} {x : M} (hx : x ∈ (chart 𝔼 α).source) (hβ : φ x ∈ (chart 𝔼 β).source)
    (hp : F (φ x) ∈ (chart 𝕍 p).source) (d : 𝔼) :
    ∃ c : 𝔼, fderiv ℝ (chartMap (n := n) (ι := ι) (F ∘ φ) α p) (chart 𝔼 α x) c =
      fderiv ℝ (chartMap (n := n) (ι := ι) F β p) (chart 𝔼 β (φ x)) d := by
  have hU : IsOpen (diffeoDom 𝔼 φ α β ∩ chartDomF (n := n) (ι := ι) (F ∘ φ) α p) :=
    (isOpen_diffeoDomAK hφ.continuous α β).inter (isOpen_chartDomF (hF.continuous.comp hφ.continuous) α p)
  have hyU : chart 𝔼 α x ∈ diffeoDom 𝔼 φ α β ∩ chartDomF (n := n) (ι := ι) (F ∘ φ) α p :=
    ⟨mem_diffeoDom hx hβ, nf_mem_chartDomF hx hp⟩
  have hτ : ContDiffOn ℝ ∞ (diffeoRep 𝔼 φ α β)
      (diffeoDom 𝔼 φ α β ∩ chartDomF (n := n) (ι := ι) (F ∘ φ) α p) :=
    (contDiffOn_diffeoRepAK hφ α β).mono inter_subset_left
  have hmaps : ∀ z ∈ diffeoDom 𝔼 φ α β ∩ chartDomF (n := n) (ι := ι) (F ∘ φ) α p,
      diffeoRep 𝔼 φ α β z ∈ chartDomF (n := n) (ι := ι) F β p := fun z hz => nf_diffeoRep_mem hz.1 hz.2
  have heqz : ∀ z ∈ diffeoDom 𝔼 φ α β ∩ chartDomF (n := n) (ι := ι) (F ∘ φ) α p,
      chartMap (n := n) (ι := ι) (F ∘ φ) α p =ᶠ[𝓝 z]
        chartMap (n := n) (ι := ι) F β p ∘ diffeoRep 𝔼 φ α β := fun z hz =>
    Filter.eventuallyEq_of_mem (hU.mem_nhds hz) fun w hw => nf_chartMap_comp_eq hw.1
  have hρ : DifferentiableAt ℝ (diffeoRep 𝔼 φ α β) (chart 𝔼 α x) :=
    (hτ.contDiffAt (hU.mem_nhds hyU)).differentiableAt (by simp)
  have hXd : DifferentiableAt ℝ (chartMap (n := n) (ι := ι) F β p) (diffeoRep 𝔼 φ α β (chart 𝔼 α x)) :=
    ((hF.lag β p).smooth.contDiffAt ((hF.lag β p).isOpen.mem_nhds (hmaps _ hyU))).differentiableAt
      (by simp)
  have hcomp := fderiv_comp (chart 𝔼 α x) hXd hρ
  have hinj : Function.Injective (fderiv ℝ (diffeoRep 𝔼 φ α β) (chart 𝔼 α x)) := by
    intro a b hab
    apply (hFφ.lag α p).inj (chart 𝔼 α x) hyU.2
    rw [(heqz _ hyU).fderiv_eq, hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hab]
  have hsurj : Function.Surjective (fderiv ℝ (diffeoRep 𝔼 φ α β) (chart 𝔼 α x)) :=
    (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (diffeoRep 𝔼 φ α β) (chart 𝔼 α x) : 𝔼 →ₗ[ℝ] 𝔼))).mp hinj
  obtain ⟨c, hc⟩ := hsurj d
  refine ⟨c, ?_⟩
  rw [(heqz _ hyU).fderiv_eq, hcomp, ContinuousLinearMap.comp_apply, hc, diffeoRep_chart hx]

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]

/-- **A reparametrization of a flow is a normal family**: if `Φ` is an `IsFlowAKS κ`, `ψ` is jointly smooth on
`[0, T] × M` and every `Φ_t ∘ ψ_t` is a Lagrangian immersion, then `(t, x) ↦ Φ_t (ψ_t x)` is an
`IsNormalFamilyAKS κ`: its velocity is `κ • velH` plus the image of the tangent vector `D(chartMap Φ_t)(∂ₜψ)`
(`velH_chartMap_comp_local`). -/
theorem isNormalFamilyAKS_comp (hA : IsAKMfd A) (hT : 0 < T) (hΦ : IsFlowAKS (n := n) A κ T Φ)
    (hψ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, 𝔼) ∞ (fun q : ℝ × M => ψ q.1 q.2) (Icc 0 T ×ˢ univ))
    (hlag : ∀ t ∈ Icc (0 : ℝ) T, IsLagImmAK (n := n) A (fun x => Φ t (ψ t x))) :
    IsNormalFamilyAKS (n := n) A κ T (fun t x => Φ t (ψ t x)) where
  continuousOn := by
    have hc : ContinuousOn (fun q : ℝ × M => ((q.1, ψ q.1 q.2) : ℝ × M)) (Icc 0 T ×ˢ univ) :=
      continuousOn_fst.prodMk hψ.continuousOn
    exact ContinuousOn.comp (g := fun q : ℝ × M => Φ q.1 q.2)
      (f := fun q : ℝ × M => ((q.1, ψ q.1 q.2) : ℝ × M)) hΦ.continuousOn hc
      (fun q hq => ⟨hq.1, mem_univ _⟩)
  smooth α p := contDiffOn_flowRepAK_reparamS hΦ hψ α p
  lag := hlag
  vel t ht α p y hy := by
    have hy1 : y ∈ (chart 𝔼 α).target := hy.1
    have hyα : (chart 𝔼 α).symm y ∈ (chart 𝔼 α).source := (chart 𝔼 α).map_target hy1
    have hyc : chart 𝔼 α ((chart 𝔼 α).symm y) = y := (chart 𝔼 α).right_inv hy1
    have hp : Φ t (ψ t ((chart 𝔼 α).symm y)) ∈ (chart 𝕍 p).source := hy.2
    obtain ⟨β, hβdef⟩ : ∃ β : M, β = ψ t ((chart 𝔼 α).symm y) := ⟨_, rfl⟩
    have hβ : ψ t ((chart 𝔼 α).symm y) ∈ (chart 𝔼 β).source := by
      rw [hβdef]
      exact mem_extChartAt_source (I := 𝓘(ℝ, 𝔼)) _
    have hUD := uniqueDiffOn_Icc hT t ht
    -- the time derivative of `ψ` read in the charts `α`, `β`
    have hP := contDiffWithinAt_psiRepAK hψ (α := α) (β := β) ht hy1 hβ
    have hPd := (hP.differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hc0 : HasDerivWithinAt (fun s : ℝ => ((s, y) : ℝ × 𝔼)) ((1 : ℝ), (0 : 𝔼)) (Icc 0 T) t :=
      (hasDerivWithinAt_id t (Icc 0 T)).prodMk (hasDerivWithinAt_const t (Icc 0 T) y)
    have hm0 : MapsTo (fun s : ℝ => ((s, y) : ℝ × 𝔼)) (Icc 0 T) (Icc 0 T ×ˢ (chart 𝔼 α).target) :=
      fun s hs => ⟨hs, hy1⟩
    have hd := HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s : ℝ => ((s, y) : ℝ × 𝔼)) t hPd hc0 hm0
    obtain ⟨d, hdd⟩ : ∃ d : 𝔼, d = fderivWithin ℝ (psiRepAK ψ α β) (Icc 0 T ×ˢ (chart 𝔼 α).target) (t, y)
        ((1 : ℝ), (0 : 𝔼)) := ⟨_, rfl⟩
    rw [← hdd] at hd
    -- the flow in the charts `β`, `p`
    have hy0 : chart 𝔼 β (ψ t ((chart 𝔼 α).symm y)) ∈ chartDomF (n := n) (ι := ι) (Φ t) β p :=
      nf_mem_chartDomF hβ hp
    obtain ⟨W, hW, hS⟩ := exists_open_flowDomAK (n := n) (ι := ι) hΦ.continuousOn β p
    have hq0 : (t, chart 𝔼 β (ψ t ((chart 𝔼 α).symm y))) ∈ flowDomAK (n := n) (ι := ι) T Φ β p := ⟨ht, hy0⟩
    have hF : HasFDerivWithinAt (flowRepAK (n := n) (ι := ι) Φ β p)
        (fderivWithin ℝ (flowRepAK (n := n) (ι := ι) Φ β p) (flowDomAK (n := n) (ι := ι) T Φ β p)
          (t, chart 𝔼 β (ψ t ((chart 𝔼 α).symm y)))) (flowDomAK (n := n) (ι := ι) T Φ β p)
        (t, chart 𝔼 β (ψ t ((chart 𝔼 α).symm y))) :=
      ((hΦ.smooth β p).differentiableOn (by simp) _ hq0).hasFDerivWithinAt
    have hc : HasDerivWithinAt (fun s => (s, psiRepAK ψ α β (s, y))) ((1 : ℝ), d) (Icc 0 T) t :=
      (hasDerivWithinAt_id t (Icc 0 T)).prodMk hd
    have hcu : ContinuousWithinAt (fun s => ψ s ((chart 𝔼 α).symm y)) (Icc 0 T) t :=
      ContinuousWithinAt.comp (g := fun q : ℝ × M => ψ q.1 q.2)
        (f := fun s : ℝ => ((s, (chart 𝔼 α).symm y) : ℝ × M))
        (hψ (t, (chart 𝔼 α).symm y) ⟨ht, mem_univ _⟩).continuousWithinAt
        (continuousWithinAt_id.prodMk continuousWithinAt_const) (fun s hs => ⟨hs, mem_univ _⟩)
    have N1 : {s | ψ s ((chart 𝔼 α).symm y) ∈ (chart 𝔼 β).source} ∈ 𝓝[Icc 0 T] t :=
      hcu.preimage_mem_nhdsWithin ((isOpen_extChartAt_source (I := 𝓘(ℝ, 𝔼)) β).mem_nhds hβ)
    have N2 : {s | Φ s (ψ s ((chart 𝔼 α).symm y)) ∈ (chart 𝕍 p).source} ∈ 𝓝[Icc 0 T] t := by
      have hcc : ContinuousWithinAt (fun s => Φ s (ψ s ((chart 𝔼 α).symm y))) (Icc 0 T) t :=
        ContinuousWithinAt.comp (g := fun q : ℝ × M => Φ q.1 q.2)
          (f := fun s : ℝ => ((s, ψ s ((chart 𝔼 α).symm y)) : ℝ × M))
          (hΦ.continuousOn (t, ψ t ((chart 𝔼 α).symm y)) ⟨ht, mem_univ _⟩)
          (continuousWithinAt_id.prodMk hcu) (fun s hs => ⟨hs, mem_univ _⟩)
      exact hcc.preimage_mem_nhdsWithin ((isOpen_extChartAt_source (I := 𝓘(ℝ, 𝕍)) p).mem_nhds hp)
    have hm : MapsTo (fun s => (s, psiRepAK ψ α β (s, y)))
        (Icc 0 T ∩ ({s | ψ s ((chart 𝔼 α).symm y) ∈ (chart 𝔼 β).source} ∩
          {s | Φ s (ψ s ((chart 𝔼 α).symm y)) ∈ (chart 𝕍 p).source}))
        (flowDomAK (n := n) (ι := ι) T Φ β p) :=
      fun s hs => ⟨hs.1, nf_mem_chartDomF hs.2.1 hs.2.2⟩
    have h1 := HasFDerivWithinAt.comp_hasDerivWithinAt
      (f := fun s => (s, psiRepAK ψ α β (s, y))) t hF (hc.mono inter_subset_left) hm
    have h2 := h1.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (inter_mem N1 N2))
    have hev : (fun s => flowRepAK (n := n) (ι := ι) (fun t x => Φ t (ψ t x)) α p (s, y)) =ᶠ[𝓝[Icc 0 T] t]
        flowRepAK (n := n) (ι := ι) Φ β p ∘ fun s => (s, psiRepAK ψ α β (s, y)) := by
      filter_upwards [N1] with s hs
      have hs' : ψ s ((chart 𝔼 α).symm y) ∈ (chart 𝔼 β).source := hs
      simp only [flowRepAK, psiRepAK, Function.comp_apply]
      rw [(chart 𝔼 β).left_inv hs']
    have hL := h2.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin ht)
    -- split the derivative of the flow
    have hsl : HasFDerivAt (chartMap (n := n) (ι := ι) (Φ t) β p)
        ((fderivWithin ℝ (flowRepAK (n := n) (ι := ι) Φ β p) (flowDomAK (n := n) (ι := ι) T Φ β p)
          (t, chart 𝔼 β (ψ t ((chart 𝔼 α).symm y)))).comp (ContinuousLinearMap.inr ℝ ℝ 𝔼))
        (chart 𝔼 β (ψ t ((chart 𝔼 α).symm y))) :=
      hasFDerivAt_slice_IW hW hS (hΦ.smooth β p) hq0
    have hsplit : ((1 : ℝ), d) = ((1 : ℝ), (0 : 𝔼)) + ((0 : ℝ), d) := by simp
    have hdtΦ : fderivWithin ℝ (flowRepAK (n := n) (ι := ι) Φ β p) (flowDomAK (n := n) (ι := ι) T Φ β p)
        (t, chart 𝔼 β (ψ t ((chart 𝔼 α).symm y))) ((1 : ℝ), (0 : 𝔼)) =
        κ • velH (A.d p) (chartMap (n := n) (ι := ι) (Φ t) β p)
          (chart 𝔼 β (ψ t ((chart 𝔼 α).symm y))) := by
      rw [← derivWithin_eq_IW hT hW hS (hΦ.smooth β p) hq0]
      exact (hΦ.vel t ht β p _ hy0).derivWithin hUD
    have h0e : fderivWithin ℝ (flowRepAK (n := n) (ι := ι) Φ β p) (flowDomAK (n := n) (ι := ι) T Φ β p)
        (t, chart 𝔼 β (ψ t ((chart 𝔼 α).symm y))) ((0 : ℝ), d) =
        fderiv ℝ (chartMap (n := n) (ι := ι) (Φ t) β p) (chart 𝔼 β (ψ t ((chart 𝔼 α).symm y))) d := by
      rw [hsl.fderiv]
      rfl
    -- invariance of the velocity and of the range of the Jacobian
    have hlag' : IsLagImmAK (n := n) A (Φ t ∘ ψ t) := hlag t ht
    have hloc := velH_chartMap_comp_local hA (hΦ.lag t ht) (contMDiff_sliceAK hψ ht) hlag'
      (α := α) (β := β) (p := p) (x := (chart 𝔼 α).symm y) hyα hβ hp
    rw [hyc] at hloc
    obtain ⟨c, hcrange⟩ := fderiv_chartMap_comp_range (hΦ.lag t ht) (contMDiff_sliceAK hψ ht) hlag'
      (α := α) (β := β) (p := p) (x := (chart 𝔼 α).symm y) hyα hβ hp d
    rw [hyc] at hcrange
    refine ⟨c, hL.congr_deriv ?_⟩
    rw [hsplit, map_add, hdtΦ, h0e]
    show _ = κ • velH (A.d p) (chartMap (n := n) (ι := ι) (Φ t ∘ ψ t) α p) y +
      fderiv ℝ (chartMap (n := n) (ι := ι) (Φ t ∘ ψ t) α p) y c
    rw [hloc, hcrange]

/-- info: 'CWFlow.AK.isNormalFamilyAKS_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isNormalFamilyAKS_comp

/-- info: 'CWFlow.AK.psi_comp_chiAKS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms psi_comp_chiAKS

/-- info: 'CWFlow.AK.exists_chiAKS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_chiAKS

end CWFlow.AK
