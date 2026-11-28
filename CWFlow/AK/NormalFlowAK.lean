import CWFlow.AK.NormalFlowAKSmooth
import CWFlow.Flow.Reparam
import CWFlow.Flow.DiffeoChart
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.BoundaryExtension.SeeleyTimeExtension

/-!
# Claim 3.3 in an almost Kähler target (tier 2, blueprint Lemma `claim33`)

A normal family `G` (`IsNormalFamilyAK`: jointly smooth Lagrangian immersions whose time derivative, read in a pair
of charts, is `velH` plus a tangent vector) becomes a flow (`IsFlowAK`) after composing with the flow `χ t` of the
reparametrization field `tanFieldAK` (minus the tangential part of the velocity, `AK/NormalFlowAKField.lean`).
This is the almost Kähler version of `CWFlow/Flow/NormalFlow.lean`.

* `isLagImmAK_comp_diffeo`: a Lagrangian immersion composed with a diffeomorphism of `M` is one.
* `velH_chartMap_comp_diffeo`: the velocity of `F ∘ φ` in the chart `α` is the velocity of `F` at the moved point
  (`velH_comp`, Lemma `lem:inv`).
* `hasDerivWithinAt_reparamAK`: along a curve with velocity `tanFieldAK`, `G` moves by `velH`.
* `contDiffOn_flowRepAK_reparam`: `G t ∘ χ t` is jointly smooth in every pair of charts.
* `exists_flowAK_of_normal_family`: **Claim 3.3**.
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
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
variable {A : AKMfd ι N} {T : ℝ} {G : ℝ → M → N}

/-! ### Composition with a diffeomorphism of `M` -/

theorem isOpen_chartDomF {F : M → N} (hF : Continuous F) (α : M) (p : N) :
    IsOpen (chartDomF (n := n) (ι := ι) F α p) :=
  (continuousOn_extChartAt_symm (I := 𝓘(ℝ, 𝔼)) α).isOpen_inter_preimage
    (isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼)) α)
    ((isOpen_extChartAt_source (I := 𝓘(ℝ, 𝕍)) p).preimage hF)

theorem nf_diffeoRep_mem {F : M → N} {φ : M → M} {α β : M} {p : N} {z : 𝔼}
    (hz : z ∈ diffeoDom 𝔼 φ α β) (hz' : z ∈ chartDomF (n := n) (ι := ι) (F ∘ φ) α p) :
    diffeoRep 𝔼 φ α β z ∈ chartDomF (n := n) (ι := ι) F β p := by
  have h2 : φ ((chart 𝔼 α).symm z) ∈ (chart 𝔼 β).source := hz.2
  refine ⟨(chart 𝔼 β).map_source h2, ?_⟩
  rw [mem_preimage, mem_preimage]
  simp only [diffeoRep, Function.comp_apply]
  rw [(chart 𝔼 β).left_inv h2]
  exact hz'.2

theorem nf_chartMap_comp_eq {F : M → N} {φ : M → M} {α β : M} {p : N} {z : 𝔼}
    (hz : z ∈ diffeoDom 𝔼 φ α β) :
    chartMap (n := n) (ι := ι) (F ∘ φ) α p z = chartMap (n := n) (ι := ι) F β p (diffeoRep 𝔼 φ α β z) := by
  have h2 : φ ((chart 𝔼 α).symm z) ∈ (chart 𝔼 β).source := hz.2
  simp only [chartMap, diffeoRep, Function.comp_apply]
  rw [(chart 𝔼 β).left_inv h2]

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]

/-- Near a point of `chartDomF (F ∘ φ) α p`, the chart expression of `F ∘ φ` is that of `F` composed with the chart
expression `diffeoRep` of `φ`, a smooth map with invertible derivative. -/
theorem exists_local_diffeoRep {F : M → N} (hF : Continuous F) (φ : M ≃ₘ⟮𝓘(ℝ, 𝔼), 𝓘(ℝ, 𝔼)⟯ M)
    {α β : M} {p : N} {y : 𝔼} (hy : y ∈ chartDomF (n := n) (ι := ι) (F ∘ φ) α p)
    (hβ : φ ((chart 𝔼 α).symm y) ∈ (chart 𝔼 β).source) :
    ∃ U : Set 𝔼, IsOpen U ∧ y ∈ U ∧ ContDiffOn ℝ ∞ (diffeoRep 𝔼 φ α β) U ∧
      (∀ z ∈ U, diffeoRep 𝔼 φ α β z ∈ chartDomF (n := n) (ι := ι) F β p) ∧
      (∀ z ∈ U, chartMap (n := n) (ι := ι) (F ∘ φ) α p z =
        chartMap (n := n) (ι := ι) F β p (diffeoRep 𝔼 φ α β z)) ∧
      (∀ z ∈ U, (fderiv ℝ (diffeoRep 𝔼 φ α β) z).det ≠ 0) :=
  ⟨diffeoDom 𝔼 φ α β ∩ chartDomF (n := n) (ι := ι) (F ∘ φ) α p,
    (isOpen_diffeoDom (E := 𝔼) φ α β).inter (isOpen_chartDomF (hF.comp φ.continuous) α p),
    ⟨⟨hy.1, hβ⟩, hy⟩, (contDiffOn_diffeoRep (E := 𝔼) φ α β).mono inter_subset_left,
    fun z hz => nf_diffeoRep_mem hz.1 hz.2, fun z hz => nf_chartMap_comp_eq hz.1,
    fun z hz => by
      obtain ⟨e, he⟩ := exists_equiv_fderiv_diffeoRep (E := 𝔼) φ hz.1
      exact cd_det_ne_zero e he⟩

/-- **A Lagrangian immersion composed with a diffeomorphism of `M` is a Lagrangian immersion.** -/
theorem isLagImmAK_comp_diffeo {F : M → N} (hF : IsLagImmAK (n := n) A F) (φ : M ≃ₘ⟮𝓘(ℝ, 𝔼), 𝓘(ℝ, 𝔼)⟯ M) :
    IsLagImmAK (n := n) A (F ∘ φ) := by
  refine ⟨hF.continuous.comp φ.continuous, fun α p => ?_⟩
  have key : ∀ y ∈ chartDomF (n := n) (ι := ι) (F ∘ φ) α p, ∃ β : M, ∃ U : Set 𝔼, IsOpen U ∧ y ∈ U ∧
      ContDiffOn ℝ ∞ (diffeoRep 𝔼 φ α β) U ∧
      (∀ z ∈ U, diffeoRep 𝔼 φ α β z ∈ chartDomF (n := n) (ι := ι) F β p) ∧
      chartMap (n := n) (ι := ι) (F ∘ φ) α p =ᶠ[𝓝 y] chartMap (n := n) (ι := ι) F β p ∘ diffeoRep 𝔼 φ α β ∧
      ContDiffAt ℝ ∞ (diffeoRep 𝔼 φ α β) y ∧
      ContDiffAt ℝ ∞ (chartMap (n := n) (ι := ι) F β p) (diffeoRep 𝔼 φ α β y) ∧
      ∃ e : 𝔼 ≃L[ℝ] 𝔼, (e : 𝔼 →L[ℝ] 𝔼) = fderiv ℝ (diffeoRep 𝔼 φ α β) y := by
    intro y hy
    obtain ⟨U, hU, hyU, hτ, hmaps, heqU, -⟩ := exists_local_diffeoRep hF.continuous φ hy
      (mem_extChartAt_source (I := 𝓘(ℝ, 𝔼)) (φ ((chart 𝔼 α).symm y)))
    refine ⟨_, U, hU, hyU, hτ, hmaps, Filter.eventuallyEq_of_mem (hU.mem_nhds hyU) fun z hz => heqU z hz,
      hτ.contDiffAt (hU.mem_nhds hyU),
      (hF.lag _ p).smooth.contDiffAt ((hF.lag _ p).isOpen.mem_nhds (hmaps y hyU)), ?_⟩
    exact exists_equiv_fderiv_diffeoRep (E := 𝔼) φ ⟨hy.1, mem_extChartAt_source (I := 𝓘(ℝ, 𝔼)) _⟩
  refine ⟨isOpen_chartDomF (hF.continuous.comp φ.continuous) α p, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨β, U, hU, hyU, hτ, hmaps, heq, h1, h2, -⟩ := key y hy
    exact ((h2.comp y h1).congr_of_eventuallyEq heq).contDiffWithinAt
  · intro y hy
    obtain ⟨β, U, hU, hyU, hτ, hmaps, heq, h1, h2, e, he⟩ := key y hy
    rw [heq.fderiv_eq, fderiv_comp y (h2.differentiableAt (by simp)) (h1.differentiableAt (by simp))]
    rw [← he]
    exact ((hF.lag β p).inj _ (hmaps y hyU)).comp e.injective
  · intro y hy a b
    obtain ⟨β, U, hU, hyU, hτ, hmaps, heq, -, -, -⟩ := key y hy
    have hdx : ∀ c k, dXi (chartMap (n := n) (ι := ι) (F ∘ φ) α p) y c k =
        ∑ b', jacW (diffeoRep 𝔼 φ α β) y b' c * dXi (chartMap (n := n) (ι := ι) F β p) (diffeoRep 𝔼 φ α β y) b' k := by
      intro c k
      rw [dXi_congr heq]
      exact dXi_comp (hF.lag β p).isOpen (hF.lag β p).smooth hU hτ hmaps hyU c k
    rw [heq.eq_of_nhds]
    simp only [hdx, Function.comp_apply]
    rw [iv_bilin (fun k l => (A.d p).om (chartMap (n := n) (ι := ι) F β p (diffeoRep 𝔼 φ α β y)) k l)
      (fun c k => dXi (chartMap (n := n) (ι := ι) F β p) (diffeoRep 𝔼 φ α β y) c k)
      (fun c k => dXi (chartMap (n := n) (ι := ι) F β p) (diffeoRep 𝔼 φ α β y) c k)
      (fun c => jacW (diffeoRep 𝔼 φ α β) y c a) (fun c => jacW (diffeoRep 𝔼 φ α β) y c b)]
    simp only [(hF.lag β p).lag _ (hmaps y hyU), mul_zero, Finset.sum_const_zero]

/-- The velocity of `F ∘ φ` read in the chart `α` is the velocity of `F` at the moved point. -/
theorem velH_chartMap_comp_diffeo (hA : IsAKMfd A) {F : M → N} (hF : IsLagImmAK (n := n) A F)
    (φ : M ≃ₘ⟮𝓘(ℝ, 𝔼), 𝓘(ℝ, 𝔼)⟯ M) {α : M} {p : N} {y : 𝔼}
    (hy : y ∈ chartDomF (n := n) (ι := ι) (F ∘ φ) α p) :
    velH (A.d p) (chartMap (n := n) (ι := ι) (F ∘ φ) α p) y =
      velH (A.d p) (chartMap (n := n) (ι := ι) F (φ ((chart 𝔼 α).symm y)) p)
        (chart 𝔼 (φ ((chart 𝔼 α).symm y)) (φ ((chart 𝔼 α).symm y))) := by
  obtain ⟨U, hU, hyU, hτ, hmaps, heqU, hdet⟩ := exists_local_diffeoRep hF.continuous φ hy
    (mem_extChartAt_source (I := 𝓘(ℝ, 𝔼)) (φ ((chart 𝔼 α).symm y)))
  have heq : chartMap (n := n) (ι := ι) (F ∘ φ) α p =ᶠ[𝓝 y]
      chartMap (n := n) (ι := ι) F (φ ((chart 𝔼 α).symm y)) p ∘ diffeoRep 𝔼 φ α (φ ((chart 𝔼 α).symm y)) :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hyU) fun z hz => heqU z hz
  rw [velH_congr heq, velH_comp (hA.isAK p) (hF.lag _ p) (fun _ hx => nf_mem_target hx) hU hτ hmaps hdet hyU]
  rfl

/-! ### The reparametrized family -/

section reparam

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]

/-- **Along the reparametrization, the family moves by the flow velocity.** -/
theorem hasDerivWithinAt_reparamAK (hA : IsAKMfd A) (hT : 0 < T) (hG : IsNormalFamilyAK (n := n) A T G)
    {χ : ℝ → M → M} {t : ℝ} (ht : t ∈ Icc 0 T) {x : M}
    (hχ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼) (fun s => χ s x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (tanFieldAK (n := n) A T G t (χ t x))))
    {β : M} (hβ : χ t x ∈ (chart 𝔼 β).source) {p : N} (hp : G t (χ t x) ∈ (chart 𝕍 p).source) :
    HasDerivWithinAt (fun s => chart 𝕍 p (G s (χ s x)))
      (velH (A.d p) (chartMap (n := n) (ι := ι) (G t) β p) (chart 𝔼 β (χ t x))) (Icc 0 T) t := by
  have hs : χ t x ∈ (chartAt 𝔼 β).source := by
    have h := hβ
    rwa [extChartAt_source] at h
  have hch := (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, 𝔼)) hs).hasMFDerivAt
  have hcomp := hch.comp t hχ
  have hfd : HasFDerivAt (fun s => chart 𝔼 β (χ s x)) (_ : ℝ →L[ℝ] 𝔼) t :=
    hasMFDerivAt_iff_hasFDerivAt.mp hcomp
  have hread := trivAt_tanFieldAK hT hG hA ht hβ hp
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hs] at hread
  have hd : HasDerivAt (fun s => chart 𝔼 β (χ s x)) (eRepAK (n := n) A T G β p (t, chart 𝔼 β (χ t x))) t := by
    refine hfd.hasDerivAt.congr_deriv ?_
    rw [← hread]
    exact congrArg _ (one_smul ℝ _)
  have hc : HasDerivAt (fun s => (s, chart 𝔼 β (χ s x)))
      ((1 : ℝ), eRepAK (n := n) A T G β p (t, chart 𝔼 β (χ t x))) t := (hasDerivAt_id t).prodMk hd
  obtain ⟨W, hW, hS⟩ := exists_open_flowDomAK (n := n) (ι := ι) hG.continuousOn β p
  have hy0 : chart 𝔼 β (χ t x) ∈ chartDomF (n := n) (ι := ι) (G t) β p := nf_mem_chartDomF hβ hp
  have hq0 : (t, chart 𝔼 β (χ t x)) ∈ flowDomAK (n := n) (ι := ι) T G β p := ⟨ht, hy0⟩
  have hF : HasFDerivWithinAt (flowRepAK (n := n) (ι := ι) G β p)
      (fderivWithin ℝ (flowRepAK (n := n) (ι := ι) G β p) (flowDomAK (n := n) (ι := ι) T G β p)
        (t, chart 𝔼 β (χ t x))) (flowDomAK (n := n) (ι := ι) T G β p) (t, chart 𝔼 β (χ t x)) :=
    ((hG.smooth β p).differentiableOn (by simp) _ hq0).hasFDerivWithinAt
  have hN1 : {s | χ s x ∈ (chart 𝔼 β).source} ∈ 𝓝 t :=
    hχ.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source (I := 𝓘(ℝ, 𝔼)) β).mem_nhds hβ)
  have hN2 : {s | G s (χ s x) ∈ (chart 𝕍 p).source} ∈ 𝓝[Icc 0 T] t :=
    (nf_continuousWithinAt_curve hG.continuousOn ht hχ.continuousAt).preimage_mem_nhdsWithin
      ((isOpen_extChartAt_source (I := 𝓘(ℝ, 𝕍)) p).mem_nhds hp)
  have hm : MapsTo (fun s => (s, chart 𝔼 β (χ s x)))
      (Icc 0 T ∩ ({s | χ s x ∈ (chart 𝔼 β).source} ∩ {s | G s (χ s x) ∈ (chart 𝕍 p).source}))
      (flowDomAK (n := n) (ι := ι) T G β p) := fun s hs => ⟨hs.1, nf_mem_chartDomF hs.2.1 hs.2.2⟩
  have h1 := HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s => (s, chart 𝔼 β (χ s x))) t hF
    (hc.hasDerivWithinAt
      (s := Icc 0 T ∩ ({s | χ s x ∈ (chart 𝔼 β).source} ∩ {s | G s (χ s x) ∈ (chart 𝕍 p).source}))) hm
  have h2 := h1.mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (inter_mem (nhdsWithin_le_nhds hN1) hN2))
  have hev : (fun s => chart 𝕍 p (G s (χ s x))) =ᶠ[𝓝[Icc 0 T] t]
      flowRepAK (n := n) (ι := ι) G β p ∘ fun s => (s, chart 𝔼 β (χ s x)) := by
    filter_upwards [nhdsWithin_le_nhds hN1] with s hs
    have hs' : χ s x ∈ (chart 𝔼 β).source := hs
    simp only [flowRepAK, Function.comp_apply]
    rw [(chart 𝔼 β).left_inv hs']
  refine (h2.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin ht)).congr_deriv ?_
  have hsl : HasFDerivAt (chartMap (n := n) (ι := ι) (G t) β p)
      ((fderivWithin ℝ (flowRepAK (n := n) (ι := ι) G β p) (flowDomAK (n := n) (ι := ι) T G β p)
        (t, chart 𝔼 β (χ t x))).comp (ContinuousLinearMap.inr ℝ ℝ 𝔼)) (chart 𝔼 β (χ t x)) :=
    hasFDerivAt_slice_IW hW hS (hG.smooth β p) hq0
  have hsplit : ((1 : ℝ), eRepAK (n := n) A T G β p (t, chart 𝔼 β (χ t x))) =
      ((1 : ℝ), (0 : 𝔼)) + ((0 : ℝ), eRepAK (n := n) A T G β p (t, chart 𝔼 β (χ t x))) := by simp
  rw [hsplit, map_add, ← derivWithin_eq_IW hT hW hS (hG.smooth β p) hq0]
  have h0e : fderivWithin ℝ (flowRepAK (n := n) (ι := ι) G β p) (flowDomAK (n := n) (ι := ι) T G β p)
      (t, chart 𝔼 β (χ t x)) ((0 : ℝ), eRepAK (n := n) A T G β p (t, chart 𝔼 β (χ t x))) =
      fderiv ℝ (chartMap (n := n) (ι := ι) (G t) β p) (chart 𝔼 β (χ t x))
        (eRepAK (n := n) A T G β p (t, chart 𝔼 β (χ t x))) := by
    rw [hsl.fderiv]
    rfl
  rw [h0e]
  exact dt_add_fderiv_eRepAK hT hG hA ht hy0

/-- **The reparametrized family is jointly smooth** in every pair of charts. -/
theorem contDiffOn_flowRepAK_reparam (hG : IsNormalFamilyAK (n := n) A T G) {χ : ℝ → M → M}
    (hχ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, 𝔼) ∞ (fun q : ℝ × M => χ q.1 q.2)
      (Ioo (-1) (T + 1) ×ˢ univ)) (α : M) (p : N) :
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
      (Ioo (-1) (T + 1) ×ˢ univ) (t, (chart 𝔼 α).symm y) :=
    hχ _ ⟨Icc_subset_Ioo_reparam hq'.1, mem_univ _⟩
  have hf12 : ContMDiffWithinAt 𝓘(ℝ, ℝ × 𝔼) 𝓘(ℝ, 𝔼) ∞
      (fun q : ℝ × 𝔼 => χ q.1 ((chart 𝔼 α).symm q.2)) S0 (t, y) :=
    ContMDiffWithinAt.comp (g := fun q : ℝ × M => χ q.1 q.2)
      (f := fun q : ℝ × 𝔼 => (q.1, (chart 𝔼 α).symm q.2)) (t, y) hf2 hf1
      (fun q hq => ⟨Icc_subset_Ioo_reparam (hS0 q hq).1, mem_univ _⟩)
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

/-- **Chen–Warren, Claim 3.3, for an almost Kähler target** (blueprint Lemma `claim33`): a normal family `G` on
`[0, T]` (jointly smooth Lagrangian immersions whose velocity, read in every pair of charts, is the flow velocity
`J∇div(JH)` plus a tangent vector) becomes a flow after composing with a family `χ t` of diffeomorphisms of `M`
with `χ 0 = id` (the flow of minus the tangential part of the velocity). -/
theorem exists_flowAK_of_normal_family [CompactSpace M] [T2Space M] (hA : IsAKMfd A) (hT : 0 < T)
    (hG : IsNormalFamilyAK (n := n) A T G) :
    ∃ χ : ℝ → (M ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), 𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ M), (∀ x, χ 0 x = x) ∧
      IsFlowAK (n := n) A T (fun t x => G t (χ t x)) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- in dimension `0` every tangent vector vanishes, so `G` itself is a flow
    refine ⟨fun _ => Diffeomorph.refl 𝓘(ℝ, 𝔼) M ∞, fun x => rfl, ?_⟩
    have h0 : ∀ c : 𝔼, c = 0 := fun c => by
      ext i
      exact absurd i.2 (by omega)
    refine ⟨hG.continuousOn, hG.smooth, hG.lag, fun t ht α p y hy => ?_⟩
    obtain ⟨c, hc⟩ := hG.vel t ht α p y hy
    rw [h0 c, map_zero, add_zero] at hc
    exact hc
  · have : NeZero (Module.finrank ℝ 𝔼) := ⟨by rw [finrank_euclideanSpace_fin]; exact hn.ne'⟩
    obtain ⟨Y, hYsm, hYeq⟩ := DifferentialGeometry.Analysis.ODE.seeley_time_extend (I := 𝓘(ℝ, 𝔼))
      (tanFieldAK (n := n) A T G) T hT (contMDiffOn_tanFieldAK hA hT hG)
    obtain ⟨χ, h0, hχsm, -, hode⟩ := exists_reparam_flow Y hYsm hT.le
    refine ⟨χ, h0, ⟨?_, ?_, ?_, ?_⟩⟩
    · exact ContinuousOn.comp (g := fun q : ℝ × M => G q.1 q.2) (f := fun q : ℝ × M => (q.1, χ q.1 q.2))
        hG.continuousOn (continuousOn_fst.prodMk
          (hχsm.continuousOn.mono (prod_mono Icc_subset_Ioo_reparam subset_rfl)))
        (fun q hq => ⟨hq.1, mem_univ _⟩)
    · intro α p
      exact contDiffOn_flowRepAK_reparam hG (χ := fun t x => χ t x) hχsm α p
    · intro t ht
      exact isLagImmAK_comp_diffeo (hG.lag t ht) (χ t)
    · intro t ht α p y hy
      have hχ := hode t (Icc_subset_Ioo_reparam ht) ((chart 𝔼 α).symm y)
      rw [hYeq t ht] at hχ
      have hp : G t (χ t ((chart 𝔼 α).symm y)) ∈ (chart 𝕍 p).source := hy.2
      have h := hasDerivWithinAt_reparamAK hA hT hG (χ := fun s x => χ s x) ht hχ
        (mem_extChartAt_source (I := 𝓘(ℝ, 𝔼)) (χ t ((chart 𝔼 α).symm y))) hp
      have hv : velH (A.d p) (chartMap (n := n) (ι := ι) (fun x => G t (χ t x)) α p) y =
          velH (A.d p) (chartMap (n := n) (ι := ι) (G t) (χ t ((chart 𝔼 α).symm y)) p)
            (chart 𝔼 (χ t ((chart 𝔼 α).symm y)) (χ t ((chart 𝔼 α).symm y))) :=
        velH_chartMap_comp_diffeo hA (hG.lag t ht) (χ t) hy
      have key : HasDerivWithinAt (fun s => chart 𝕍 p (G s (χ s ((chart 𝔼 α).symm y))))
          (velH (A.d p) (chartMap (n := n) (ι := ι) (fun x => G t (χ t x)) α p) y) (Icc 0 T) t := by
        rw [hv]
        exact h
      exact key

end reparam

/-- info: 'CWFlow.AK.exists_flowAK_of_normal_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_flowAK_of_normal_family

end CWFlow.AK
