import CWFlow.OpBridge.Defs
import CWFlow.Bridge.Realizable

/-!
# Tier 1 is a chart operator

The flow in `ℂⁿ` is an instance of the abstract interface `IsChartOp` of `OpBridge/Defs.lean`: the chart
operators are `−div(JH)` of the graph through the Weinstein map of the chart (`Pjet`), and the cometric is
`g⁻¹ = ginvOf (DF)` of the graph. The comparison lemmas identify the glued fields of `OpBridge/Defs.lean` for
`cwOp` with those of `Bridge/Defs.lean`.
-/

open Set Filter Bundle
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle ShortTime ShortTime.HFlow CWFlow.JetRec
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open ContinuousLinearMap
open scoped InnerProductSpace RealInnerProductSpace Topology ContDiff Manifold

noncomputable section

set_option linter.unusedSectionVars false

namespace CWFlow.OpBridge

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Tier 1's chart operators: `−div(JH)` of the graph through the Weinstein map of the chart. -/
def cwOp (J : V →L[ℝ] V) (F : M → V) : ChartOp E M where
  dom α := chartDom E J F α
  C α p := ginvOf (LOf (chartPsi E J F α) p.1 (p.2.1, p.2.2, 0, 0))
  P α p := Pjet J (chartPsi E J F α) p

section Instance

variable {J : V →L[ℝ] V} {F : M → V}
variable (hJi : ∀ u v, ⟪J u, J v⟫ = ⟪u, v⟫) (hJJ : ∀ v, J (J v) = -v) (hF : IsLagImmersion E J F)
include hJi hJJ hF

/-- The differential of the graph at the jet of a function is the differential of the chart graph. -/
theorem LOf_jetOf_eq_fderiv_chartGraph {f : M → ℝ}
    (hf : ∀ α : M, ContDiffOn ℝ ∞ (chartRep E f α) (chart E α).target) {α : M} {y : E}
    (hy : y ∈ graphDom E J F f α) :
    LOf (chartPsi E J F α) y (jetOf (chartRep E f α) y) = fderiv ℝ (chartGraph E J F f α) y := by
  have h1 := iteratedFDeriv_graphFu_eq_TkOf (isOpen_chartDom hJi hJJ hF α)
    (contDiffOn_chartPsi hJi hJJ hF α) (isOpen_graphDom' hf hJi hJJ hF α)
    ((hf α).mono fun w hw => hw.1) (fun w hw => hw.2) hy (k := 1) (by norm_num)
  unfold LOf
  rw [← h1]
  ext a
  rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
  rfl

/-- The cometric of the chart graph is `ginvOf` of its differential. -/
theorem Cf_cwOp_eq {f : M → ℝ}
    (hf : ∀ α : M, ContDiffOn ℝ ∞ (chartRep E f α) (chart E α).target) {α : M} {y : E}
    (hy : y ∈ graphDom E J F f α) :
    (cwOp (E := E) (M := M) J F).Cf α f y = ginvOf (fderiv ℝ (chartGraph E J F f α) y) := by
  rw [← LOf_jetOf_eq_fderiv_chartGraph hJi hJJ hF hf hy]
  show ginvOf (LOf _ _ _) = ginvOf (LOf _ _ _)
  congr 1
  exact LOf_congr rfl rfl

theorem isChartOp_cwOp : IsChartOp (cwOp (E := E) (M := M) J F) where
  isOpen_dom α := isOpen_chartDom hJi hJJ hF α
  zero_mem α y hy := ((weinstein_global hJi hJJ hF).1 α).2 y hy
  contDiffAt_C α p hp := by
    have hφ : ContDiff ℝ ∞ (fun p : E × Jet12 E => (p.1, (p.2.1, p.2.2, (0 : E [×3]→L[ℝ] ℝ),
        (0 : E [×4]→L[ℝ] ℝ)))) :=
      contDiff_fst.prodMk ((contDiff_snd.fst).prodMk ((contDiff_snd.snd).prodMk
        (contDiff_const.prodMk contDiff_const)))
    have hq : ((p.1, (p.2.1, p.2.2, (0 : E [×3]→L[ℝ] ℝ), (0 : E [×4]→L[ℝ] ℝ))).1,
        (p.1, (p.2.1, p.2.2, (0 : E [×3]→L[ℝ] ℝ), (0 : E [×4]→L[ℝ] ℝ))).2.1) ∈
        chartDom E J F α := hp
    have hinj := injective_LOf (chartPsi_symplectic hJi hJJ hF α) hq
    have hL := contDiffAt_LOf (isOpen_chartDom hJi hJJ hF α) (contDiffOn_chartPsi hJi hJJ hF α) hq
    have hc := hL.comp p hφ.contDiffAt
    have hg := (contDiffAt_ginvOf hinj).comp p hc
    exact hg
  contDiffAt_P α p hp :=
    contDiffAt_Pjet (isOpen_chartDom hJi hJJ hF α) (contDiffOn_chartPsi hJi hJJ hF α) hp
      (injective_LOf (chartPsi_symplectic hJi hJJ hF α) hp)
  C_symm α p hp ξ η :=
    cometric_symm (injective_LOf (chartPsi_symplectic hJi hJJ hF α)
      (z := (p.2.1, p.2.2, (0 : E [×3]→L[ℝ] ℝ), (0 : E [×4]→L[ℝ] ℝ))) hp) ξ η
  C_pos α p hp ξ hξ :=
    cometric_pos (injective_LOf (chartPsi_symplectic hJi hJJ hF α)
      (z := (p.2.1, p.2.2, (0 : E [×3]→L[ℝ] ℝ), (0 : E [×4]→L[ℝ] ℝ))) hp) hξ
  P_add_top α y z hq hsym ζ := by
    have hinj := injective_LOf (chartPsi_symplectic hJi hJJ hF α) hq
    have hL : LOf (chartPsi E J F α) y (z.1, z.2.1, (0 : E [×3]→L[ℝ] ℝ), (0 : E [×4]→L[ℝ] ℝ)) =
        LOf (chartPsi E J F α) y z := LOf_congr rfl rfl
    have h := Pjet_add_top (J := J) (chartPsi_symplectic hJi hJJ hF α) hq hsym hinj ζ
    show Pjet J (chartPsi E J F α) (y, addTop z ζ) = Pjet J (chartPsi E J F α) (y, z) -
      trC (ginvOf (LOf (chartPsi E J F α) y (z.1, z.2.1, (0 : E [×3]→L[ℝ] ℝ),
        (0 : E [×4]→L[ℝ] ℝ)))) fun a c =>
        trC (ginvOf (LOf (chartPsi E J F α) y (z.1, z.2.1, (0 : E [×3]→L[ℝ] ℝ),
          (0 : E [×4]→L[ℝ] ℝ)))) fun b d => ζ ![a, b, d, c]
    rw [hL]
    exact h
  P_transition f hf {α β x} hα hβ := by
    have hyα : chart E α x ∈ graphDom E J F f α := ⟨(chart E α).map_source hα.1, hα.2⟩
    have hyβ : chart E β x ∈ graphDom E J F f β := ⟨(chart E β).map_source hβ.1, hβ.2⟩
    have hy : chart E α x ∈ overlap E α β :=
      ⟨(chart E α).map_source hα.1, by
        show (chart E α).symm (chart E α x) ∈ (chart E β).source
        rw [(chart E α).left_inv hα.1]
        exact hβ.1⟩
    have hτ : transition E α β (chart E α x) = chart E β x := by
      simp only [transition, Function.comp_apply]
      rw [(chart E α).left_inv hα.1]
    have h := flowPot_chartGraph_transition hf hJi hJJ hF hy hyα (by rw [hτ]; exact hyβ)
    rw [hτ] at h
    show Pjet J (chartPsi E J F α) (chart E α x, jetOf (chartRep E f α) (chart E α x)) =
      Pjet J (chartPsi E J F β) (chart E β x, jetOf (chartRep E f β) (chart E β x))
    rw [← neg_flowPot_chartGraph hf hJi hJJ hF hyα, ← neg_flowPot_chartGraph hf hJi hJJ hF hyβ, h]
  C_transition f hf {α β x} hα hβ η := by
    have hyα : chart E α x ∈ graphDom E J F f α := ⟨(chart E α).map_source hα.1, hα.2⟩
    have hyβ : chart E β x ∈ graphDom E J F f β := ⟨(chart E β).map_source hβ.1, hβ.2⟩
    have hy : chart E α x ∈ overlap E α β :=
      ⟨(chart E α).map_source hα.1, by
        show (chart E α).symm (chart E α x) ∈ (chart E β).source
        rw [(chart E α).left_inv hα.1]
        exact hβ.1⟩
    have hτ : transition E α β (chart E α x) = chart E β x := by
      simp only [transition, Function.comp_apply]
      rw [(chart E α).left_inv hα.1]
    have hτc : ContinuousOn (transition E α β) (overlap E α β) :=
      (contDiffOn_transition (E := E) α β).continuousOn
    have hN : IsOpen ((overlap E α β ∩ graphDom E J F f α) ∩
        transition E α β ⁻¹' graphDom E J F f β) :=
      (hτc.mono inter_subset_left).isOpen_inter_preimage
        ((isOpen_overlap (E := E) α β).inter (isOpen_graphDom' hf hJi hJJ hF α))
        (isOpen_graphDom' hf hJi hJJ hF β)
    have heq : chartGraph E J F f α =ᶠ[𝓝 (chart E α x)]
        chartGraph E J F f β ∘ transition E α β := by
      filter_upwards [hN.mem_nhds ⟨⟨hy, hyα⟩, by rw [mem_preimage, hτ]; exact hyβ⟩] with w hw
      exact (chartGraph_transition hf hJi hJJ hF hw.1.1 hw.1.2 hw.2).symm
    have hτd : DifferentiableAt ℝ (transition E α β) (chart E α x) :=
      ((contDiffOn_transition (E := E) α β).contDiffAt
        ((isOpen_overlap (E := E) α β).mem_nhds hy)).differentiableAt (by simp)
    have hGd : DifferentiableAt ℝ (chartGraph E J F f β) (transition E α β (chart E α x)) := by
      rw [hτ]
      exact (contDiffAt_chartGraph hf hJi hJJ hF hyβ).differentiableAt (by simp)
    have hL : fderiv ℝ (chartGraph E J F f α) (chart E α x) =
        (fderiv ℝ (chartGraph E J F f β) (chart E β x)).comp
          (fderiv ℝ (transition E α β) (chart E α x)) := by
      rw [heq.fderiv_eq, fderiv_comp _ hGd hτd, hτ]
    obtain ⟨e, he⟩ := exists_equiv_fderiv_transition (E := E) hy
    have hinj := injective_fderiv_chartGraph hf hJi hJJ hF hyβ
    rw [Cf_cwOp_eq hJi hJJ hF hf hyα, Cf_cwOp_eq hJi hJJ hF hf hyβ, hL, ← he]
    have h := apply_ginvOf_comp hinj e (η.comp (e : E →L[ℝ] E))
    have hc : (η.comp (e : E →L[ℝ] E)).comp (e.symm : E →L[ℝ] E) = η := by
      ext v
      simp
    rw [hc] at h
    exact h

end Instance

/-! ### Comparison with `Bridge/Defs.lean` -/

section Compare

variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (J : V →L[ℝ] V) (F : M → V)

theorem Fi_cwOp (α x : M) (ζ : CovJetFiber 𝓘(ℝ, E) 0 0 (2 * 2) x) :
    Fi g (cwOp J F) α x ζ = Bridge.Fi g J F α x ζ := rfl

theorem good_cwOp (α x : M) (ζ : CovJetFiber 𝓘(ℝ, E) 0 0 (2 * 2) x) :
    OpBridge.good g (cwOp J F) α x ζ ↔ Bridge.good g J F α x ζ := Iff.rfl

theorem cometricAtC_Ci_cwOp (α x : M) (ζ : CovJetFiber 𝓘(ℝ, E) 0 0 (2 * 2) x) :
    cometricAtC α x (Ci g (cwOp J F) α x ζ) = Bridge.cometricAt α x (Bridge.Li g J F α x ζ) := by
  have h : Ci g (cwOp J F) α x ζ = ginvOf (Bridge.Li g J F α x ζ) := by
    show ginvOf (LOf _ _ _) = ginvOf (LOf _ _ _)
    congr 1
    exact LOf_congr rfl rfl
  rw [h, ← cometricAt_eq_cometricAtC]

end Compare

/-- info: 'CWFlow.OpBridge.isChartOp_cwOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isChartOp_cwOp

end CWFlow.OpBridge
