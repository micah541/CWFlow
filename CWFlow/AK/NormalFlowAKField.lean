import CWFlow.AK.NormalFlowAKAlg
import CWFlow.AK.NormalFamily

/-!
# The reparametrization field of a normal family (tier 2, blueprint Lemma `claim33`)

Let `G` be a normal family (`IsNormalFamilyAK`, `AK/NormalFamily.lean`): in a pair of charts `α` of `M` and `p` of `N`
its time derivative is `velH + DX(c)`, `X = chartMap (G t) α p`. The reparametrization must cancel the tangential
part `DX(c)`; by `tanCoef_velH_add`, `c = tanCoef (∂ₜ G)`.

* `dtAK T G α p (t, y)`: the one-sided time derivative of `flowRepAK G α p` on `[0, T]`;
  `eRepAK A T G α p (t, y) = −tanCoef (A.d p) X y (dtAK …)`: minus the tangential coefficient;
  `tanFieldAK A T G t x`: the tangent vector at `x` given by `eRepAK` in the charts at `x` and at `G t x`.
* `dt_add_fderiv_eRepAK`: `∂ₜG + DX(eRepAK) = velH`, the normal part of the velocity.
* `eRepAK_chart`: `eRepAK` does not depend on the chart `p` of `N` (`tanCoef_target`, `IsAKMfd.compat`);
  `eRepAK_transition`: it transforms as a tangent vector under the changes of chart of `M` (`tanCoef_comp`);
  `trivAt_tanFieldAK`: so `tanFieldAK` read in any chart `α` is `eRepAK` in that chart.
* `contDiffOn_eRepAK`, `contMDiffOn_tanFieldAK`: the field is jointly smooth on `[0, T] × M`.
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

/-- The one-sided time derivative on `[0, T]` of `G` read in the charts `α` and `p`. -/
def dtAK (T : ℝ) (G : ℝ → M → N) (α : M) (p : N) (q : ℝ × EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ ι :=
  derivWithin (fun s => flowRepAK (n := n) (ι := ι) G α p (s, q.2)) (Icc 0 T) q.1

/-- Minus the tangential coefficient of the velocity of `G`, read in the charts `α` and `p`. -/
def eRepAK (A : AKMfd ι N) (T : ℝ) (G : ℝ → M → N) (α : M) (p : N) (q : ℝ × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  -tanCoef (A.d p) (chartMap (n := n) (G q.1) α p) q.2 (dtAK (n := n) (ι := ι) T G α p q)

/-- **The reparametrization field**: minus the tangential part of the velocity of `G` at `x`, computed in the
charts at `x` and at `G t x`. -/
def tanFieldAK (A : AKMfd ι N) (T : ℝ) (G : ℝ → M → N) (t : ℝ) (x : M) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x :=
  (show EuclideanSpace ℝ (Fin n) from eRepAK (n := n) A T G x (G t x) (t, chart 𝔼 x x))

variable {A : AKMfd ι N} {T : ℝ} {G : ℝ → M → N}

theorem eRepAK_apply (α : M) (p : N) (t : ℝ) (y : 𝔼) :
    eRepAK (n := n) A T G α p (t, y) =
      -tanCoef (A.d p) (chartMap (n := n) (G t) α p) y (dtAK (n := n) (ι := ι) T G α p (t, y)) := rfl

theorem nf_mem_chartDomF {F : M → N} {α x : M} {p : N} (hα : x ∈ (chart 𝔼 α).source)
    (hp : F x ∈ (chart 𝕍 p).source) : chart 𝔼 α x ∈ chartDomF (n := n) (ι := ι) F α p := by
  refine ⟨(chart 𝔼 α).map_source hα, ?_⟩
  rw [mem_preimage, mem_preimage, (chart 𝔼 α).left_inv hα]
  exact hp

theorem nf_mem_target {F : M → N} {α : M} {p : N} {y : 𝔼} (hy : y ∈ chartDomF (n := n) (ι := ι) F α p) :
    chartMap (n := n) F α p y ∈ (chart 𝕍 p).target :=
  (chart 𝕍 p).map_source hy.2

theorem nf_symm_chartMap {F : M → N} {α : M} {p : N} {y : 𝔼} (hy : y ∈ chartDomF (n := n) (ι := ι) F α p) :
    (chart 𝕍 p).symm (chartMap (n := n) F α p y) = F ((chart 𝔼 α).symm y) :=
  (chart 𝕍 p).left_inv hy.2

theorem nf_continuousWithinAt_curve (hc : ContinuousOn (fun q : ℝ × M => G q.1 q.2) (Icc 0 T ×ˢ univ))
    {c : ℝ → M} {t : ℝ} (ht : t ∈ Icc 0 T) (hcc : ContinuousAt c t) :
    ContinuousWithinAt (fun s => G s (c s)) (Icc 0 T) t := by
  have h1 : ContinuousWithinAt (fun s => (s, c s)) (Icc 0 T) t :=
    (continuousAt_id.prodMk hcc).continuousWithinAt
  exact ContinuousWithinAt.comp (g := fun q : ℝ × M => G q.1 q.2) (f := fun s => (s, c s)) (x := t) (hc (t, c t) ⟨ht, mem_univ _⟩) h1
    (fun s hs => ⟨hs, mem_univ _⟩)

/-- The natural domain of `flowRepAK G α p` is relatively open in `[0, T] × 𝔼`. -/
theorem exists_open_flowDomAK (hc : ContinuousOn (fun q : ℝ × M => G q.1 q.2) (Icc 0 T ×ˢ univ))
    (α : M) (p : N) :
    ∃ W : Set (ℝ × 𝔼), IsOpen W ∧ flowDomAK (n := n) (ι := ι) T G α p = (Icc 0 T ×ˢ univ) ∩ W := by
  have hf : ContinuousOn (fun q : ℝ × 𝔼 => G q.1 ((chart 𝔼 α).symm q.2)) (Icc 0 T ×ˢ (chart 𝔼 α).target) :=
    hc.comp (continuousOn_fst.prodMk
      ((continuousOn_extChartAt_symm (I := 𝓘(ℝ, 𝔼)) α).comp continuousOn_snd fun q hq => hq.2))
      fun q hq => ⟨hq.1, mem_univ _⟩
  obtain ⟨u, hu, hequ⟩ := continuousOn_iff'.1 hf _ (isOpen_extChartAt_source (I := 𝓘(ℝ, 𝕍)) p)
  refine ⟨u ∩ (univ ×ˢ (chart 𝔼 α).target),
    hu.inter (isOpen_univ.prod (isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼)) α)), ?_⟩
  ext q
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hq : q ∈ (fun q : ℝ × 𝔼 => G q.1 ((chart 𝔼 α).symm q.2)) ⁻¹' (chart 𝕍 p).source ∩
        (Icc 0 T ×ˢ (chart 𝔼 α).target) := ⟨h3, h1, h2⟩
    rw [hequ] at hq
    exact ⟨⟨h1, mem_univ _⟩, hq.1, mem_univ _, h2⟩
  · rintro ⟨⟨h1, -⟩, hu', -, h2⟩
    have hq : q ∈ u ∩ (Icc 0 T ×ˢ (chart 𝔼 α).target) := ⟨hu', h1, h2⟩
    rw [← hequ] at hq
    exact ⟨h1, h2, hq.1⟩

section family

variable (hT : 0 < T) (hG : IsNormalFamilyAK (n := n) A T G)
include hG

theorem hasDerivWithinAt_dtAK {t : ℝ} (ht : t ∈ Icc 0 T) {α : M} {p : N} {y : 𝔼}
    (hy : y ∈ chartDomF (n := n) (ι := ι) (G t) α p) :
    HasDerivWithinAt (fun s => flowRepAK (n := n) (ι := ι) G α p (s, y))
      (dtAK (n := n) (ι := ι) T G α p (t, y)) (Icc 0 T) t := by
  obtain ⟨c, hc⟩ := hG.vel t ht α p y hy
  exact hc.differentiableWithinAt.hasDerivWithinAt

include hT in
/-- **The normal part of the velocity is the flow velocity**: `∂ₜG + DX(eRepAK) = velH`. -/
theorem dt_add_fderiv_eRepAK (hA : IsAKMfd A) {t : ℝ} (ht : t ∈ Icc 0 T) {α : M} {p : N} {y : 𝔼}
    (hy : y ∈ chartDomF (n := n) (ι := ι) (G t) α p) :
    dtAK (n := n) (ι := ι) T G α p (t, y) + fderiv ℝ (chartMap (n := n) (G t) α p) y (eRepAK (n := n) A T G α p (t, y)) =
      velH (A.d p) (chartMap (n := n) (G t) α p) y := by
  obtain ⟨c, hc⟩ := hG.vel t ht α p y hy
  have hdt : dtAK (n := n) (ι := ι) T G α p (t, y) =
      velH (A.d p) (chartMap (n := n) (G t) α p) y + fderiv ℝ (chartMap (n := n) (G t) α p) y c :=
    hc.derivWithin (uniqueDiffOn_Icc hT t ht)
  rw [eRepAK_apply, hdt, tanCoef_velH_add (hA.isAK p) ((hG.lag t ht).lag α p) (fun _ hx => nf_mem_target hx) hy,
    map_neg, add_neg_cancel_right]

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]

include hT in
/-- **Independence of the chart of `N`**. -/
theorem eRepAK_chart (hA : IsAKMfd A) {t : ℝ} (ht : t ∈ Icc 0 T) {α : M} {p q : N} {y : 𝔼}
    (hp : y ∈ chartDomF (n := n) (ι := ι) (G t) α p) (hq : y ∈ chartDomF (n := n) (ι := ι) (G t) α q) :
    eRepAK (n := n) A T G α p (t, y) = eRepAK (n := n) A T G α q (t, y) := by
  have hL := hG.lag t ht
  have hΩ : IsOpen (chartDomF (n := n) (ι := ι) (G t) α p ∩ chartDomF (n := n) (ι := ι) (G t) α q) :=
    (hL.lag α p).isOpen.inter (hL.lag α q).isOpen
  have hXO : ∀ z ∈ chartDomF (n := n) (ι := ι) (G t) α p ∩ chartDomF (n := n) (ι := ι) (G t) α q,
      chartMap (n := n) (G t) α p z ∈ overlap 𝕍 p q := fun z hz =>
    ⟨nf_mem_target hz.1, by rw [mem_preimage, nf_symm_chartMap hz.1]; exact hz.2.2⟩
  have heq : chartMap (n := n) (G t) α q =ᶠ[𝓝 y] transition 𝕍 p q ∘ chartMap (n := n) (G t) α p := by
    filter_upwards [hΩ.mem_nhds ⟨hp, hq⟩] with z hz
    show chart 𝕍 q (G t ((chart 𝔼 α).symm z)) =
      chart 𝕍 q ((chart 𝕍 p).symm (chartMap (n := n) (G t) α p z))
    rw [nf_symm_chartMap hz.1]
  have hxy := hXO y ⟨hp, hq⟩
  have hτd : DifferentiableAt ℝ (transition 𝕍 p q) (chartMap (n := n) (G t) α p y) :=
    ((contDiffOn_transition (E := 𝕍) p q).contDiffAt
      ((isOpen_overlap (E := 𝕍) p q).mem_nhds hxy)).differentiableAt (by simp)
  have hdt : dtAK (n := n) (ι := ι) T G α q (t, y) =
      fderiv ℝ (transition 𝕍 p q) (chartMap (n := n) (G t) α p y) (dtAK (n := n) (ι := ι) T G α p (t, y)) := by
    have h1 := hτd.hasFDerivAt.comp_hasDerivWithinAt t (hasDerivWithinAt_dtAK hG ht hp)
    have hc := nf_continuousWithinAt_curve hG.continuousOn ht
      (continuousAt_const (y := (chart 𝔼 α).symm y))
    have hev : (fun s => flowRepAK (n := n) (ι := ι) G α q (s, y)) =ᶠ[𝓝[Icc 0 T] t]
        (transition 𝕍 p q ∘ fun s => flowRepAK (n := n) (ι := ι) G α p (s, y)) := by
      filter_upwards [hc.preimage_mem_nhdsWithin
        ((isOpen_extChartAt_source (I := 𝓘(ℝ, 𝕍)) p).mem_nhds hp.2)] with s hs
      have hs' : G s ((chart 𝔼 α).symm y) ∈ (chart 𝕍 p).source := hs
      simp only [Function.comp_apply, flowRepAK, transition]
      rw [(chart 𝕍 p).left_inv hs']
    exact (h1.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin ht)).derivWithin (uniqueDiffOn_Icc hT t ht)
  rw [eRepAK_apply, eRepAK_apply, hdt, tanCoef_congr heq,
    tanCoef_target (isOpen_overlap (E := 𝕍) p q) (contDiffOn_transition (E := 𝕍) p q) (hA.compat p q) hΩ
      ((hL.lag α p).smooth.mono inter_subset_left) hXO ⟨hp, hq⟩]

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]

/-- **`eRepAK` transforms as a tangent vector** under the changes of chart of `M`. -/
theorem eRepAK_transition {t : ℝ} (ht : t ∈ Icc 0 T) {α β x : M} {p : N} (hα : x ∈ (chart 𝔼 α).source)
    (hβ : x ∈ (chart 𝔼 β).source) (hp : G t x ∈ (chart 𝕍 p).source) :
    fderiv ℝ (transition 𝔼 α β) (chart 𝔼 α x) (eRepAK (n := n) A T G α p (t, chart 𝔼 α x)) =
      eRepAK (n := n) A T G β p (t, chart 𝔼 β x) := by
  have hL := hG.lag t ht
  have hyα : chart 𝔼 α x ∈ overlap 𝔼 α β := by
    refine ⟨(chart 𝔼 α).map_source hα, ?_⟩
    rw [mem_preimage, (chart 𝔼 α).left_inv hα]
    exact hβ
  have hτ : transition 𝔼 α β (chart 𝔼 α x) = chart 𝔼 β x := by
    simp only [transition, Function.comp_apply]
    rw [(chart 𝔼 α).left_inv hα]
  have hyβ : chart 𝔼 β x ∈ chartDomF (n := n) (ι := ι) (G t) β p := nf_mem_chartDomF hβ hp
  have hdt : dtAK (n := n) (ι := ι) T G α p (t, chart 𝔼 α x) = dtAK (n := n) (ι := ι) T G β p (t, chart 𝔼 β x) := by
    simp only [dtAK, flowRepAK]
    rw [(chart 𝔼 α).left_inv hα, (chart 𝔼 β).left_inv hβ]
  have heq : chartMap (n := n) (ι := ι) (G t) α p =ᶠ[𝓝 (chart 𝔼 α x)]
      chartMap (n := n) (ι := ι) (G t) β p ∘ transition 𝔼 α β := by
    filter_upwards [(isOpen_overlap (E := 𝔼) α β).mem_nhds hyα] with z hz
    have hz' : (chart 𝔼 α).symm z ∈ (chart 𝔼 β).source := hz.2
    simp only [chartMap, transition, Function.comp_apply]
    rw [(chart 𝔼 β).left_inv hz']
  have hXd : DifferentiableAt ℝ (chartMap (n := n) (ι := ι) (G t) β p) (transition 𝔼 α β (chart 𝔼 α x)) := by
    rw [hτ]
    exact ((hL.lag β p).smooth.contDiffAt ((hL.lag β p).isOpen.mem_nhds hyβ)).differentiableAt (by simp)
  have hτd : DifferentiableAt ℝ (transition 𝔼 α β) (chart 𝔼 α x) :=
    ((contDiffOn_transition (E := 𝔼) α β).contDiffAt
      ((isOpen_overlap (E := 𝔼) α β).mem_nhds hyα)).differentiableAt (by simp)
  obtain ⟨e, he⟩ := exists_equiv_fderiv_transition (E := 𝔼) hyα
  have hdet : IsUnit (jacW (transition 𝔼 α β) (chart 𝔼 α x)).det := by
    rw [iv_det_jac]
    exact isUnit_iff_ne_zero.2 (cd_det_ne_zero e he)
  rw [eRepAK_apply, eRepAK_apply, map_neg, tanCoef_congr heq, tanCoef_comp hXd hτd hdet, hτ, hdt]

include hT in
/-- `tanFieldAK` read in any chart `α` of `M` (and any chart `p` of `N` at `G t x`) is `eRepAK`. -/
theorem trivAt_tanFieldAK (hA : IsAKMfd A) {t : ℝ} (ht : t ∈ Icc 0 T) {α x : M} {p : N}
    (hα : x ∈ (chart 𝔼 α).source) (hp : G t x ∈ (chart 𝕍 p).source) :
    (trivializationAt 𝔼 (TangentSpace 𝓘(ℝ, 𝔼)) α).continuousLinearMapAt ℝ x (tanFieldAK (n := n) A T G t x) =
      eRepAK (n := n) A T G α p (t, chart 𝔼 α x) := by
  have hs : x ∈ (chartAt 𝔼 α).source := by rwa [extChartAt_source] at hα
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hs,
    tangentBundleCore_coordChange_achart, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  exact (eRepAK_transition hG ht (mem_extChartAt_source (I := 𝓘(ℝ, 𝔼)) x) hα
    (mem_extChartAt_source (I := 𝓘(ℝ, 𝕍)) (G t x))).trans
    (eRepAK_chart hT hG hA ht (nf_mem_chartDomF hα (mem_extChartAt_source (I := 𝓘(ℝ, 𝕍)) (G t x)))
      (nf_mem_chartDomF hα hp))

end family

end CWFlow.AK
