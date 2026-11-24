import CWFlow.OpBridge.Fields
import CWFlow.Bridge.Smooth

/-!
# The Mantegazza–Martinazzi data of a chart operator: openness and smoothness

The analogue of `Bridge/Smooth.lean` for `OpBridge/Defs.lean`. The chart readings `rdQ`, `cJQ` and the
smoothness lemmas about them are those of `Bridge/Smooth.lean`.

* `mmDom_relOpen`: the domain is relatively open;
* `contMDiffOn_mmEf`, `contMDiffOn_mmb`: the coefficients are smooth on the domain.
-/

open Set Filter Bundle
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle ShortTime ShortTime.HFlow CWFlow.JetRec
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open CWFlow.Bridge ContinuousLinearMap
open scoped InnerProductSpace RealInnerProductSpace Topology ContDiff Manifold

noncomputable section

set_option linter.unusedSectionVars false

namespace CWFlow.OpBridge

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] [SigmaCompactSpace M]

set_option quotPrecheck false in
/-- The model of MM's local coordinates `(t, x, z)`. -/
local notation "𝓠" => (𝓘(ℝ, ℝ).prod ((𝓘(ℝ, E)).prod 𝓘(ℝ, JetModel E 0 0 (2 * 2))))

variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (op : ChartOp E M)

/-! ### Openness of the domain -/

/-- The good points of the chart at `α`, in the local coordinates at `x₀`. -/
def goodQ (x₀ α : M) : Set (ℝ × M × JetModel E 0 0 (2 * 2)) :=
  {q | q.2.1 ∈ jetBase (I := 𝓘(ℝ, E)) 0 0 (2 * 2) x₀ ∧ q.2.1 ∈ patchU E α ∧
    good g op α q.2.1 (jetOfModel 0 0 (2 * 2) x₀ q.2.1 q.2.2)}

variable {g op}
variable (hop : IsChartOp op)
include hop

theorem isOpen_goodQ (x₀ α : M) : IsOpen (goodQ g op x₀ α) := by
  rw [isOpen_iff_mem_nhds]
  rintro q ⟨h₀, hα, hg⟩
  have hc : ContinuousAt (fun q : ℝ × M × JetModel E 0 0 (2 * 2) =>
      ((cJQ g id x₀ α q).1, (cJQ g id x₀ α q).2.1)) q := by
    have h := (contMDiffAt_cJQ g contDiff_id x₀ α h₀ hα).continuousAt
    exact (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt.comp h
  have hx : ContinuousAt (fun q : ℝ × M × JetModel E 0 0 (2 * 2) => q.2.1) q :=
    (continuous_fst.comp continuous_snd).continuousAt
  filter_upwards [hx.preimage_mem_nhds ((isOpen_jetBase (I := 𝓘(ℝ, E)) (s := 0) (2 * 2) x₀).mem_nhds h₀),
    hx.preimage_mem_nhds ((isOpen_patchU α).mem_nhds hα),
    hc.preimage_mem_nhds ((hop.isOpen_dom α).mem_nhds hg)] with q' h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- **The domain is relatively open** (`MMData.dom_relOpen`). -/
theorem mmDom_relOpen (T₀ : ℝ) (x₀ : M) : ∃ U : Set (ℝ × M × JetModel E 0 0 (2 * 2)), IsOpen U ∧
    localDom 0 0 (2 * 2) T₀ (mmDom g op) x₀ = U ∩ localSlab (I := 𝓘(ℝ, E)) 0 0 (2 * 2) T₀ x₀ := by
  refine ⟨⋂ i : PIdx E M, ({q | q.2.1 ∉ tsupport (patchρ E M i)} ∪ goodQ g op x₀ i.1),
    isOpen_iInter_of_finite fun i => IsOpen.union ?_ (isOpen_goodQ hop x₀ i.1), ?_⟩
  · exact (isClosed_tsupport _).isOpen_compl.preimage (continuous_fst.comp continuous_snd)
  · ext q
    simp only [localDom, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union]
    constructor
    · rintro ⟨hs, hd⟩
      refine ⟨fun i => ?_, hs⟩
      by_cases hx : q.2.1 ∈ tsupport (patchρ E M i)
      · exact Or.inr ⟨hs.2, tsupport_patchρ_subset i hx, hd i hx⟩
      · exact Or.inl hx
    · rintro ⟨hU, hs⟩
      refine ⟨hs, fun i hx => ?_⟩
      rcases hU i with h | h
      · exact absurd hx h
      · exact h.2.2

/-! ### Smoothness of the principal coefficient -/

/-- The cometric of the chart is smooth in MM's local coordinates, at good points. -/
theorem contMDiffAt_Ci (x₀ α : M) {q : ℝ × M × JetModel E 0 0 (2 * 2)} (hq : q ∈ goodQ g op x₀ α) :
    ContMDiffAt 𝓠 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] E) ∞ (fun q : ℝ × M × JetModel E 0 0 (2 * 2) =>
      Ci g op α q.2.1 (jetOfModel 0 0 (2 * 2) x₀ q.2.1 q.2.2)) q := by
  have hC : ContDiffAt ℝ ∞ (op.C α)
      ((cJQ g id x₀ α q).1, (cJQ g id x₀ α q).2.1, (cJQ g id x₀ α q).2.2.1) :=
    hop.contDiffAt_C α _ hq.2.2
  have hf : ContDiff ℝ ∞ (fun p : E × SJet E => (p.1, p.2.1, p.2.2.1)) :=
    contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))
  exact hC.comp_contMDiffAt
    (f := fun q => ((cJQ g id x₀ α q).1, (cJQ g id x₀ α q).2.1, (cJQ g id x₀ α q).2.2.1))
    (hf.contDiffAt.comp_contMDiffAt (contMDiffAt_cJQ g contDiff_id x₀ α hq.1 hq.2.1))

/-- An entry of the cometric of one chart is smooth at good points. -/
theorem contMDiffAt_cometricAtC (x₀ α : M) (a b : Fin (Module.finrank ℝ E))
    {q : ℝ × M × JetModel E 0 0 (2 * 2)} (hq : q ∈ goodQ g op x₀ α) :
    ContMDiffAt 𝓠 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M × JetModel E 0 0 (2 * 2) =>
      cometricAtC α q.2.1 (Ci g op α q.2.1 (jetOfModel 0 0 (2 * 2) x₀ q.2.1 q.2.2))
        (coordCoframe (I := 𝓘(ℝ, E)) x₀ q.2.1 a) (coordCoframe (I := 𝓘(ℝ, E)) x₀ q.2.1 b)) q := by
  have hs : q.2.1 ∈ (chartAt E α).source := by
    have := patchU_subset_source α hq.2.1
    rwa [extChartAt_source] at this
  have h₀ : q.2.1 ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet :=
    (mem_jetBase_iff (I := 𝓘(ℝ, E))).1 hq.1
  have hα := mem_tangent_baseSet hs
  have hG := contMDiffAt_Ci hop x₀ α hq
  have ha := contMDiffAt_chartCovec x₀ α h₀ hα a
  have hb := contMDiffAt_chartCovec x₀ α h₀ hα b
  have h1 := ha.clm_apply (hG.clm_apply hb)
  have h2 := hb.clm_apply (hG.clm_apply ha)
  have h3 : ContMDiffAt 𝓠 𝓘(ℝ, ℝ) ∞ (fun _ : ℝ × M × JetModel E 0 0 (2 * 2) => (1 / 2 : ℝ)) q :=
    contMDiffAt_const
  exact h3.mul (h1.add h2)

/-- **The principal coefficient is smooth** (`MMData.Ef_smooth`). -/
theorem contMDiffOn_mmEf (T₀ : ℝ) (x₀ : M) (a b : Fin (Module.finrank ℝ E)) :
    ContMDiffOn 𝓠 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M × JetModel E 0 0 (2 * 2) =>
        mmEf g op q.1 q.2.1 (jetOfModel 0 0 (2 * 2) x₀ q.2.1 q.2.2)
          (coordCoframe (I := 𝓘(ℝ, E)) x₀ q.2.1 a) (coordCoframe (I := 𝓘(ℝ, E)) x₀ q.2.1 b))
      (localDom 0 0 (2 * 2) T₀ (mmDom g op) x₀) := by
  intro q hq
  refine ContMDiffAt.contMDiffWithinAt ?_
  simp only [mmEf_apply]
  refine contMDiffAt_finsetSum fun i _ => contMDiffAt_bump_mul i fun hx => ?_
  exact contMDiffAt_cometricAtC hop x₀ i.1 a b ⟨hq.1.2, tsupport_patchρ_subset i hx, hq.2 i hx⟩

/-! ### Smoothness of the lower-order term -/

/-- The chart operator at the jet with top component `0` is smooth at good points. -/
theorem contMDiffAt_Fi (x₀ α : M) {q : ℝ × M × JetModel E 0 0 (2 * 2)} (hq : q ∈ goodQ g op x₀ α) :
    ContMDiffAt 𝓠 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M × JetModel E 0 0 (2 * 2) =>
      Fi g op α q.2.1 (zeroTopC (jetOfModel 0 0 (2 * 2) x₀ q.2.1 q.2.2))) q := by
  have hgood : good g op α q.2.1 (zeroTopC (jetOfModel 0 0 (2 * 2) x₀ q.2.1 q.2.2)) :=
    (good_zeroTopC g op α q.2.1 _).2 hq.2.2
  have hpt : ((cJQ g zeroTop x₀ α q).1, (permTop (cJQ g zeroTop x₀ α q).2).1) ∈ op.dom α := by
    rw [cJQ_zeroTop]
    exact hgood
  have hP : ContDiffAt ℝ ∞ (op.P α)
      ((cJQ g zeroTop x₀ α q).1, permTop (cJQ g zeroTop x₀ α q).2) :=
    hop.contDiffAt_P α _ hpt
  have hperm : ContDiff ℝ ∞ (fun p : E × SJet E => (p.1, permTop p.2)) :=
    contDiff_fst.prodMk (contDiff_permTop.comp contDiff_snd)
  have h := hP.comp_contMDiffAt (f := fun q => ((cJQ g zeroTop x₀ α q).1, permTop (cJQ g zeroTop x₀ α q).2))
    (hperm.contDiffAt.comp_contMDiffAt (contMDiffAt_cJQ g contDiff_zeroTop x₀ α hq.1 hq.2.1))
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun q' => ?_)
  show Fi g op α q'.2.1 (zeroTopC (jetOfModel 0 0 (2 * 2) x₀ q'.2.1 q'.2.2)) =
    op.P α ((cJQ g zeroTop x₀ α q').1, permTop (cJQ g zeroTop x₀ α q').2)
  rw [cJQ_zeroTop]
  rfl

/-- The scalar lower-order term is smooth on the domain. -/
theorem contMDiffAt_mmbS (T₀ : ℝ) (x₀ : M) {q : ℝ × M × JetModel E 0 0 (2 * 2)}
    (hq : q ∈ localDom 0 0 (2 * 2) T₀ (mmDom g op) x₀) :
    ContMDiffAt 𝓠 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M × JetModel E 0 0 (2 * 2) =>
      mmbS g op q.2.1 (jetOfModel 0 0 (2 * 2) x₀ q.2.1 q.2.2)) q := by
  simp only [mmbS]
  refine contMDiffAt_finsetSum fun i _ => contMDiffAt_bump_mul i fun hx => ?_
  exact contMDiffAt_Fi hop x₀ i.1 ⟨hq.1.2, tsupport_patchρ_subset i hx, hq.2 i hx⟩

omit hop in
/-- The local representative of `b` is its scalar value times the identity. -/
theorem localRep_mmb (x₀ : M) {q : ℝ × M × JetModel E 0 0 (2 * 2)}
    (hq : q.2.1 ∈ jetBase (I := 𝓘(ℝ, E)) 0 0 (2 * 2) x₀) :
    localRep 0 0 (2 * 2) (mmb g op) x₀ q =
      mmbS g op q.2.1 (jetOfModel 0 0 (2 * 2) x₀ q.2.1 q.2.2) •
        (ContinuousLinearMap.id ℝ (Tensor0SModel 0 ℝ E) : TensorRSModel 0 0 ℝ E) := by
  have hs : q.2.1 ∈ (extChartAt 𝓘(ℝ, E) x₀).source := by
    rw [extChartAt_source, ← TangentBundle.trivializationAt_baseSet (I := 𝓘(ℝ, E))]
    exact (mem_jetBase_iff (I := 𝓘(ℝ, E))).1 hq
  rw [eq_scal_smul_id (localRep 0 0 (2 * 2) (mmb g op) x₀ q)]
  congr 1
  show scal E ((trivAt 𝓘(ℝ, E) M 0 0 x₀).continuousLinearMapAt ℝ q.2.1 (mmb g op q.1 q.2.1 _)) = _
  rw [scal_trivAt hs, lam_mmb]

/-- **The lower-order term is smooth** (`MMData.b_smooth`). -/
theorem contMDiffOn_mmb (T₀ : ℝ) (x₀ : M) :
    ContMDiffOn 𝓠 𝓘(ℝ, TensorRSModel 0 0 ℝ E) ∞ (localRep 0 0 (2 * 2) (mmb g op) x₀)
      (localDom 0 0 (2 * 2) T₀ (mmDom g op) x₀) := by
  have h : ContMDiffOn 𝓠 𝓘(ℝ, TensorRSModel 0 0 ℝ E) ∞
      (fun q : ℝ × M × JetModel E 0 0 (2 * 2) =>
        mmbS g op q.2.1 (jetOfModel 0 0 (2 * 2) x₀ q.2.1 q.2.2) •
          (ContinuousLinearMap.id ℝ (Tensor0SModel 0 ℝ E) : TensorRSModel 0 0 ℝ E))
      (localDom 0 0 (2 * 2) T₀ (mmDom g op) x₀) := fun q hq =>
    ((contMDiffAt_mmbS hop T₀ x₀ hq).smul contMDiffAt_const).contMDiffWithinAt
  exact h.congr fun q hq => localRep_mmb x₀ hq.1.2

end CWFlow.OpBridge
