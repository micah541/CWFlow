import CWFlow.OpBridge.Defs
import CWFlow.Bridge.Realizable

/-!
# The generic chart operator on jets of functions

The generic analogue of the first half of `Bridge/Realizable.lean`. For a function `u` (a `SmoothCcTensor g 0 0`,
read as `fnOf g u : M → ℝ`), at a point `x` of the patch of `α` where the jet is good:

* `Fi_covJet`, `Ci_covJet`: the chart operator and cometric at the covariant jet are `P α` and `C α` of the
  coordinate jet `jetOf (chartRep (fnOf g u) α) (chart α x)`;
* `cometricAtC_chart_indep`, `cometricAtC_covJet_indep`, `mmEf_covJet`: the cometrics of the charts agree, so the
  glued principal coefficient is the cometric of any one chart;
* `lam_frameSum_cometricAtC`: MM's contraction of the top component with the cometric is `−tr_C tr_C`;
* `lam_frameSum_cometricAtC_eq`: for a good jet with symmetric second-order part, that contraction is
  `Fi ζ − Fi (zeroTopC ζ)` (from `IsChartOp.P_add_top`).
-/

open Set Filter Bundle
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle ShortTime ShortTime.HFlow CWFlow.JetRec
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral DifferentialGeometry.Analysis.Elliptic
open CWFlow.Bridge
open scoped InnerProductSpace RealInnerProductSpace Topology ContDiff Manifold

noncomputable section

set_option linter.unusedSectionVars false

namespace CWFlow.OpBridge

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] [SigmaCompactSpace M]

/-! ### Projections of jets (stated for a variable jet, so that no `cJet` is ever unfolded) -/

theorem permTop_fst (z : SJet E) : (permTop z).1 = z.1 := rfl

theorem permTop_snd_fst (z : SJet E) : (permTop z).2.1 = z.2.1 := rfl

theorem ChartOp.Cz_congr (op : ChartOp E M) (α : M) (y : E) {z z' : SJet E} (h1 : z.1 = z'.1)
    (h2 : z.2.1 = z'.2.1) : op.Cz α y z = op.Cz α y z' := by
  simp only [ChartOp.Cz, h1, h2]

/-! ### The frame sum of a cometric -/

/-- **MM's contraction is the double trace**, for a symmetric cometric `C` in the chart at `α`. -/
theorem lam_frameSum_cometricAtC {α x : M} (hx : x ∈ (chartAt E α).source) {C : (E →L[ℝ] ℝ) →L[ℝ] E}
    (hC : ∀ ξ η : E →L[ℝ] ℝ, ξ (C η) = η (C ξ)) (ζ : TensorRSSpace 0 (0 + 2 * 2) 𝓘(ℝ, E) x) :
    lam x (frameSum 2 x (fun _ => cometricAtC α x C) (stdFrame x) (stdCoframe x) ζ) =
      - trC C (fun a c => trC C fun b d => rd4 α x ζ ![a, c, b, d]) := by
  have hx' := mem_tangent_baseSet hx
  rw [frameSum_eq_frameSum 2 x _ (stdFrame x) (coordFrame (I := 𝓘(ℝ, E)) α x) (stdCoframe x)
    (coordCoframe (I := 𝓘(ℝ, E)) α x) (stdCoframe_stdFrame x)
    (coordCoframe_coordFrame (I := 𝓘(ℝ, E)) α x hx') ζ]
  have h3 : ((-1 : ℝ) ^ (2 + 1)) = -1 := by norm_num
  simp only [frameSum, map_smul, map_sum, smul_eq_mul, Fin.prod_univ_two, cometricAtC_eq α x hC,
    chartCovec_coordCoframe hx, lam_evalFirst_interleave, sum_fin_two_arrow, Matrix.cons_val_zero,
    Matrix.cons_val_one, h3, neg_one_mul, neg_inj]
  simp only [trC]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [cml4_expand]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  congr 2 <;> exact hC _ _

/-- The symmetrized cometric transforms correctly under a change of chart. -/
theorem cometricAtC_chart_indep {α β x : M} (hα : x ∈ (chart E α).source)
    (hβ : x ∈ (chart E β).source) {Cα Cβ : (E →L[ℝ] ℝ) →L[ℝ] E}
    (hC : ∀ η : E →L[ℝ] ℝ, fderiv ℝ (transition E α β) (chart E α x)
      (Cα (η.comp (fderiv ℝ (transition E α β) (chart E α x)))) = Cβ η) :
    cometricAtC α x Cα = cometricAtC β x Cβ := by
  have hy : chart E α x ∈ overlap E α β :=
    ⟨(chart E α).map_source hα, by
      show (chart E α).symm (chart E α x) ∈ (chart E β).source
      rw [(chart E α).left_inv hα]
      exact hβ⟩
  obtain ⟨e, he⟩ := exists_equiv_fderiv_transition (E := E) hy
  have hα' : x ∈ (chartAt E α).source := by rwa [extChartAt_source] at hα
  have hβ' : x ∈ (chartAt E β).source := by rwa [extChartAt_source] at hβ
  have hsymm : ∀ v : E, (trivializationAt E (TangentSpace 𝓘(ℝ, E)) α).symmL ℝ x v =
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) β).symmL ℝ x (e v) := by
    intro v
    have hcore : (tangentBundleCore 𝓘(ℝ, E) M).coordChange (achart E α) (achart E β) x v = e v := by
      rw [tangentBundleCore_coordChange_achart, ModelWithCorners.range_eq_univ, fderivWithin_univ]
      show fderiv ℝ (transition E α β) (chart E α x) v = e v
      rw [← he]
      rfl
    rw [TangentBundle.symmL_trivializationAt_eq_core hα',
      TangentBundle.symmL_trivializationAt_eq_core hβ', ← hcore]
    exact ((tangentBundleCore 𝓘(ℝ, E) M).coordChange_comp (achart E α) (achart E β) (achart E x) x
      ⟨⟨hα', hβ'⟩, mem_chart_source E x⟩ v).symm
  have hcov : ∀ ξ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ,
      chartCovec α x ξ = (chartCovec β x ξ).comp (e : E →L[ℝ] E) := by
    intro ξ
    ext v
    simp only [chartCovec, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [hsymm v]
  have hkey : ∀ ξ η : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ,
      chartCovec α x ξ (Cα (chartCovec α x η)) = chartCovec β x ξ (Cβ (chartCovec β x η)) := by
    intro ξ η
    rw [hcov ξ, hcov η, ← hC (chartCovec β x η), ← he]
    rfl
  refine LinearMap.ext fun ξ => LinearMap.ext fun η => ?_
  rw [cometricAtC_apply, cometricAtC_apply, hkey ξ η, hkey η ξ]

variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {op : ChartOp E M}

/-! ### On jets of functions -/

/-- A good jet of a function at a point of the patch is good in the sense of the interface. -/
theorem goodAt_of_good (u : SmoothCcTensor g 0 0) {α x : M} (hx : x ∈ patchU E α)
    (hgood : good g op α x (covJet g 0 0 (2 * 2) u x)) : op.GoodAt α (fnOf g u) x := by
  refine ⟨hx.1, ?_⟩
  unfold good at hgood
  rw [cJet_covJet g u hx] at hgood
  exact hgood

/-- The chart operator on the jet of a function is `P α` of the coordinate jet. -/
theorem Fi_covJet (u : SmoothCcTensor g 0 0) {α x : M} (hx : x ∈ patchU E α) :
    Fi g op α x (covJet g 0 0 (2 * 2) u x) = op.Pf α (fnOf g u) (chart E α x) := by
  unfold Fi
  rw [cJet_covJet g u hx, permTop_jetOf (contDiffAt_chartRep_fnOf g u hx.1)]

/-- The cometric of the chart on the jet of a function is `C α` of the coordinate jet. -/
theorem Ci_covJet (u : SmoothCcTensor g 0 0) {α x : M} (hx : x ∈ patchU E α) :
    Ci g op α x (covJet g 0 0 (2 * 2) u x) = op.Cf α (fnOf g u) (chart E α x) := by
  unfold Ci
  rw [cJet_covJet g u hx]

variable {g}
variable (hop : IsChartOp op)
include hop

/-- **Chart independence of the operator** on jets of functions. -/
theorem Fi_covJet_indep (u : SmoothCcTensor g 0 0) {α β x : M} (hα : x ∈ patchU E α)
    (hβ : x ∈ patchU E β) (hgα : good g op α x (covJet g 0 0 (2 * 2) u x))
    (hgβ : good g op β x (covJet g 0 0 (2 * 2) u x)) :
    Fi g op α x (covJet g 0 0 (2 * 2) u x) = Fi g op β x (covJet g 0 0 (2 * 2) u x) := by
  rw [Fi_covJet g u hα, Fi_covJet g u hβ]
  exact hop.P_transition (fnOf g u) (contDiffOn_chartRep_fnOf g u) (goodAt_of_good g u hα hgα)
    (goodAt_of_good g u hβ hgβ)

/-- **The cometrics of two charts agree on jets of functions.** -/
theorem cometricAtC_covJet_indep (u : SmoothCcTensor g 0 0) {α β x : M} (hα : x ∈ patchU E α)
    (hβ : x ∈ patchU E β) (hgα : good g op α x (covJet g 0 0 (2 * 2) u x))
    (hgβ : good g op β x (covJet g 0 0 (2 * 2) u x)) :
    cometricAtC α x (Ci g op α x (covJet g 0 0 (2 * 2) u x)) =
      cometricAtC β x (Ci g op β x (covJet g 0 0 (2 * 2) u x)) := by
  rw [Ci_covJet g u hα, Ci_covJet g u hβ]
  exact cometricAtC_chart_indep hα.1 hβ.1
    (hop.C_transition (fnOf g u) (contDiffOn_chartRep_fnOf g u) (goodAt_of_good g u hα hgα)
      (goodAt_of_good g u hβ hgβ))

/-- **The glued cometric on the jet of a function is the cometric of any chart.** -/
theorem mmEf_covJet (u : SmoothCcTensor g 0 0) (t : ℝ) {α x : M}
    (hζ : covJet g 0 0 (2 * 2) u x ∈ mmDom g op t x) (hα : x ∈ patchU E α)
    (hgα : good g op α x (covJet g 0 0 (2 * 2) u x)) :
    mmEf g op t x (covJet g 0 0 (2 * 2) u x) =
      cometricAtC α x (Ci g op α x (covJet g 0 0 (2 * 2) u x)) := by
  unfold mmEf
  have h : ∀ i : PIdx E M, patchρ E M i x •
      cometricAtC i.1 x (Ci g op i.1 x (covJet g 0 0 (2 * 2) u x)) =
      patchρ E M i x • cometricAtC α x (Ci g op α x (covJet g 0 0 (2 * 2) u x)) := by
    intro i
    by_cases h0 : patchρ E M i x = 0
    · rw [h0, zero_smul, zero_smul]
    · have hx : x ∈ tsupport (patchρ E M i) := subset_tsupport _ (Function.mem_support.2 h0)
      rw [cometricAtC_covJet_indep hop u (tsupport_patchρ_subset i hx) hα (hζ i hx) hgα]
  rw [Finset.sum_congr rfl fun i _ => h i, ← Finset.sum_smul]
  have h1 : ∑ i : PIdx E M, patchρ E M i x = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact (patchρ E M).sum_eq_one (mem_univ x)
  rw [h1, one_smul]

/-- **MM's contraction of the top component is the top-order part of the chart operator**, for every good jet
with symmetric second-order part. -/
theorem lam_frameSum_cometricAtC_eq {α x : M} (hx : x ∈ (chartAt E α).source)
    {ζ : CovJetFiber 𝓘(ℝ, E) 0 0 (2 * 2) x} (hgood : good g op α x ζ)
    (hsym : ∀ a b, (cJet g α x ζ).2.1 ![a, b] = (cJet g α x ζ).2.1 ![b, a]) :
    lam x (frameSum 2 x (fun _ => cometricAtC α x (Ci g op α x ζ)) (stdFrame x) (stdCoframe x)
      (ζ (Fin.last (2 * 2)))) = Fi g op α x ζ - Fi g op α x (zeroTopC ζ) := by
  have hlow := cJet_lower g α x (ζ := zeroTopC ζ) (ζ' := ζ) fun _ hk => zeroTopC_apply_of_ne ζ hk
  set z0 := cJet g α x (zeroTopC ζ) with hz0
  set T := topRead (rdJet α x ζ (Fin.last 4)) with hT
  have hc : cJet g α x ζ = addTop z0 T := by
    rw [hz0, hT]
    unfold cJet
    rw [rdJet_zeroTopC]
    exact coordJet_eq_addTop g α (chart E α x) (rdJet α x ζ)
  have hq : (chart E α x, (permTop z0).1) ∈ op.dom α := by
    rw [permTop_fst, hlow.1]
    exact hgood
  have hsym0 : ∀ a b, (permTop z0).2.1 ![a, b] = (permTop z0).2.1 ![b, a] := by
    intro a b
    rw [permTop_snd_fst, hlow.2.1]
    exact hsym a b
  have hC0 : op.Cz α (chart E α x) (permTop z0) = Ci g op α x ζ :=
    op.Cz_congr α _ (by rw [permTop_fst, hlow.1]) (by rw [permTop_snd_fst, hlow.2.1])
  have hFi : Fi g op α x ζ = Fi g op α x (zeroTopC ζ) -
      trC (Ci g op α x ζ) fun a c => trC (Ci g op α x ζ) fun b d =>
        (T.domDomCongr σ4) ![a, b, d, c] := by
    have h := hop.P_add_top α (chart E α x) (permTop z0) hq hsym0 (T.domDomCongr σ4)
    rw [hC0] at h
    unfold Fi
    rw [hc, permTop_addTop]
    exact h
  have hCs : ∀ ξ η : E →L[ℝ] ℝ, ξ (Ci g op α x ζ η) = η (Ci g op α x ζ ξ) :=
    hop.C_symm α _ hgood
  rw [lam_frameSum_cometricAtC hx hCs, hFi]
  have hrd : ∀ a b c d : E, (T.domDomCongr σ4) ![a, b, d, c] =
      rd4 α x (ζ (Fin.last (2 * 2))) ![a, c, b, d] := by
    intro a b c d
    rw [rd4_eq_trivAt hx, hT, ContinuousMultilinearMap.domDomCongr_apply, topRead_apply]
    exact congrArg _ (funext fun i => by fin_cases i <;> rfl)
  simp only [hrd]
  ring

end CWFlow.OpBridge
