import CWFlow.Tier3.GraphChartAK
import CWFlow.Extension.ChartBounds

/-!
# Graph charts with the third-derivative bound (P14h2, part 2)

`graph_radiusAK3` is `graph_radiusAK` with the extra conclusion `‖D³φ‖ ≤ (1 + c₀²)^{3/2} cFlat n r K ε` on
`ball 0 6` (tier 1: `graphChart_jet3_le`), proved from the flat bound `|A^flat| ≤ cFlat` on the region `W`
(`region_hA`) and `aNormSq` of a graph; `graph_chart_at3` packages it with `IsGraphChartAK`.
-/

open Set Function Metric TopologicalSpace
open scoped ContDiff Matrix Topology Manifold RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

open CWFlow.Extension CWFlow.Interp

section Final

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  {F : M → N} {A : AKMfd ι N}

theorem graph_radiusAK3 [CompactSpace M] [T2Space M] [T2Space N]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
    (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F)
    {r ε δ K c₀ : ℝ} (hr : 0 < r) (D : DarbouxNet n A r) (hD : IsDarbouxNet D ε δ)
    (hε : 0 ≤ ε) (hsm : ((n : ℝ) + n) * ε ≤ 1 / 4) (hK0 : 0 ≤ K)
    (hK : ∀ α : M, ∀ q : N, ∀ y ∈ chartDomF (n := n) (ι := ι) F α q,
      aNormSqH (A.d q) (chartMap (n := n) F α q) y ≤ K ^ 2)
    (hc₀ : 0 < c₀) (hδ : 0 ≤ δ) (hb : δ + 6 * c₀ < 1)
    (hsmall : (n : ℝ) * δ + 6 * (cFlat n r K ε * (1 + c₀ ^ 2) ^ ((3 : ℝ) / 2)) < c₀) (p : M) :
    ∃ (k : Fin D.K) (z y₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (σ : EuclideanSpace ℝ (Fin n) → M)
      (φ : EuclideanSpace ℝ (Fin n) → ℝ),
      ‖z‖ < δ ∧ F p ∈ (chart (EuclideanSpace ℝ ι) (D.p k)).source ∧
      chart (EuclideanSpace ℝ ι) (D.p k) (F p) = D.Υ k z ∧
      ‖y₀‖ < δ ∧ (∀ a, y₀ (Sum.inr a) = 0) ∧ (∀ a, y₀ (Sum.inl a) = z (Sum.inl a)) ∧
      IsParam (ide n) (ball (0 : EuclideanSpace ℝ (Fin n)) 6) σ ∧ σ 0 = p ∧
      ContDiffOn ℝ ∞ φ (ball (0 : EuclideanSpace ℝ (Fin n)) 6) ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6,
        F (σ x) ∈ (chart (EuclideanSpace ℝ ι) (D.p k)).source ∧
        chart (EuclideanSpace ℝ ι) (D.p k) (F (σ x)) = D.Υ k (y₀ + graphH φ x) ∧
        y₀ + graphH φ x ∈ ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10 ∧
        Gmap F (D.p k) (D.Υ k) (σ x) = y₀ + graphH φ x ∧
        horC U0 y₀ (Gmap F (D.p k) (D.Υ k) (σ x)) = x ∧
        ‖CWFlow.Interp.jet 2 φ x‖ ≤ c₀ ∧ ‖gradE φ x‖ ≤ δ + 6 * c₀) ∧
      (∀ ρ, 0 < ρ → ρ ≤ 6 →
        σ '' ball (0 : EuclideanSpace ℝ (Fin n)) ρ = connectedComponentIn
          {q | q ∈ Wset F (D.p k) (D.Υ k) ∧
            ‖horC U0 y₀ (Gmap F (D.p k) (D.Υ k) q)‖ < ρ ∧
            ‖verC J0 U0 y₀ (Gmap F (D.p k) (D.Υ k) q)‖ < 1} p) ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6,
        ‖CWFlow.Interp.jet 3 φ x‖ ≤ (1 + c₀ ^ 2) ^ ((3 : ℝ) / 2) * cFlat n r K ε) := by
  classical
  obtain ⟨k, z, hz, hsrc, hch, hnet⟩ := net_at hF hD p
  have hOK : ChartOK (n := n) (D.p k) (D.Υ k) := NetProps.chartOK hD k
  have hdar := hD.darboux k
  have hδ1 : δ < 1 := by linarith
  have hzB : z ∈ ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10 := mem_ball_zero_iff.2 (by linarith)
  let W : Opens M := ⟨Wset F (D.p k) (D.Υ k), isOpen_Wset hF.continuous hOK⟩
  have hW : (W : Set M) = Wset F (D.p k) (D.Υ k) := rfl
  have hpW : p ∈ W := by
    show p ∈ Wset F (D.p k) (D.Υ k)
    exact ⟨hsrc, by rw [hch]; exact ⟨z, hzB, rfl⟩⟩
  set y₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n) := U0 (horCL U0 z) with hy₀
  have hy₀inl : ∀ a, y₀ (Sum.inl a) = z (Sum.inl a) := fun a => by
    rw [hy₀, U0_inl, horCL_U0]
  have hy₀inr : ∀ a, y₀ (Sum.inr a) = 0 := fun a => by rw [hy₀, U0_inr]
  have hsq := norm_sq_hor_ver (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) z
  have hhor0 : horC U0 0 z = horCL U0 z := by rw [horC_eq, sub_zero]
  have hy₀n : ‖y₀‖ ≤ ‖z‖ := by
    have h1 : ‖y₀‖ = ‖horCL U0 z‖ := by rw [hy₀, LinearIsometry.norm_map]
    rw [h1]
    rw [hhor0, sub_zero] at hsq
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    nlinarith [sq_nonneg ‖verC J0 U0 0 z‖]
  have hverz : ‖verC J0 U0 y₀ z‖ ≤ ‖z‖ := by
    have h1 : verC J0 U0 y₀ z = verC J0 U0 0 z := by
      ext a; rw [verC_J0, verC_J0, hy₀inr]; simp
    rw [h1]
    rw [sub_zero] at hsq
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    nlinarith [sq_nonneg ‖horC U0 0 z‖]
  have hhorz : horC U0 y₀ z = 0 := by
    ext a; rw [horC_U0, hy₀inl]; simp
  have Gp : Gmap F (D.p k) (D.Υ k) p = z := by
    unfold Gmap
    rw [hch]
    exact invFunOn_apply_image hOK.injOn hzB
  have hcard : (Fintype.card (Fin n ⊕ Fin n) : ℝ) = n + n := by simp
  have hA' := region_hA hdim hA hF hOK hr hdar hε hK0 (by rw [hcard]; exact hsm)
    (fun w hw a b => hD.h_close k w hw a b) (fun w hw a b => hD.dh_bound k w hw a b)
    (fun α y hy => hK α (D.p k) y hy) hW
  have hAW : ∀ z' : W, ∀ y ∈ chartDomE (ide n) z',
      aNormSq J0 ((fun q : W => Gmap F (D.p k) (D.Υ k) (q : M)) ∘ chartInv (ide n) z') y ≤
        cFlat n r K ε ^ 2 := by
    intro z' y hy
    refine (hA' z' y hy).trans ?_
    rw [hcard]
    simp only [cFlat]
    exact le_rfl
  have hprop := region_prop hF.continuous hOK hW (y₀ := y₀) (by linarith)
  obtain ⟨hpinj, hu0⟩ := slope_at hF hOK hW hpW hδ hch hzB hnet
  have hc₁ : 0 ≤ cFlat n r K ε := by unfold cFlat; positivity
  have hp0 : horC U0 y₀ (Gmap F (D.p k) (D.Υ k) p) = 0 := by rw [Gp]; exact hhorz
  have hw0 : ‖verC J0 U0 y₀ (Gmap F (D.p k) (D.Υ k) p)‖ ≤ δ := by
    rw [Gp]; exact hverz.trans hz.le
  obtain ⟨σ, φ, hσP, hσ0, hφ, hgr, hcomp⟩ := graph_radius_off (ide n) (J := J0) (U := U0) (y₀ := y₀)
    (F := fun q : W => Gmap F (D.p k) (D.Υ k) (q : M)) J0_inner J0_J0 isLagFrame_U0 finrank_W
    (isLagImm_G hF hOK hdar hW) hc₀ hc₁ (by positivity) hδ hb hsmall hAW hprop
    (p := ⟨p, hpW⟩) hp0 hpinj hu0 hw0
  refine ⟨k, z, y₀, fun x => (σ x : M), φ, hz, hsrc, hch, hy₀n.trans_lt hz, hy₀inr, hy₀inl,
    isParam_val W hσP, by show ((σ 0 : W) : M) = p; rw [hσ0], hφ, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hG, hhor, hjet, hgrad⟩ := hgr x hx
    have hG' : Gmap F (D.p k) (D.Υ k) (σ x : M) = y₀ + graphH φ x := by
      have : Gmap F (D.p k) (D.Υ k) (σ x : M) = graphX J0 U0 y₀ φ x := hG
      rw [this, graphX_J0]
    have hqW : (σ x : M) ∈ Wset F (D.p k) (D.Υ k) := by rw [← hW]; exact (σ x).2
    have hΥ : D.Υ k (Gmap F (D.p k) (D.Υ k) (σ x : M)) =
        chart (EuclideanSpace ℝ ι) (D.p k) (F (σ x : M)) := (invFunOn_pos hqW.2).2
    refine ⟨hqW.1, ?_, ?_, hG', hhor, hjet, hgrad⟩
    · rw [← hΥ, hG']
    · rw [← hG']; exact (invFunOn_pos hqW.2).1
  · intro ρ hρ hρ6
    set S' : Set W := {q | ‖horC U0 y₀ (Gmap F (D.p k) (D.Υ k) (q : M))‖ < ρ ∧
      ‖verC J0 U0 y₀ (Gmap F (D.p k) (D.Υ k) (q : M))‖ < 1} with hS'
    have hxS : (⟨p, hpW⟩ : W) ∈ S' := by
      show ‖horC U0 y₀ (Gmap F (D.p k) (D.Υ k) p)‖ < ρ ∧ ‖verC J0 U0 y₀ (Gmap F (D.p k) (D.Υ k) p)‖ < 1
      rw [Gp, hhorz]
      exact ⟨by simpa using hρ, (hverz.trans_lt hz).trans hδ1⟩
    have h1 := image_connectedComponentIn_val S' ⟨p, hpW⟩ hxS
    have h2 : Subtype.val '' S' = {q | q ∈ Wset F (D.p k) (D.Υ k) ∧
        ‖horC U0 y₀ (Gmap F (D.p k) (D.Υ k) q)‖ < ρ ∧
        ‖verC J0 U0 y₀ (Gmap F (D.p k) (D.Υ k) q)‖ < 1} := by
      ext q
      constructor
      · rintro ⟨⟨q', hq'⟩, h, rfl⟩
        refine ⟨?_, h⟩
        rw [← hW]; exact hq'
      · rintro ⟨hq, h⟩
        have hqW : q ∈ W := by rw [← SetLike.mem_coe, hW]; exact hq
        exact ⟨⟨q, hqW⟩, h, rfl⟩
    have h3 : (fun x => (σ x : M)) '' ball (0 : EuclideanSpace ℝ (Fin n)) ρ =
        Subtype.val '' (σ '' ball (0 : EuclideanSpace ℝ (Fin n)) ρ) := (Set.image_image _ _ _).symm
    rw [h3, hcomp ρ hρ hρ6]
    exact h1.trans (congrArg (fun T => connectedComponentIn T p) h2)

  · intro x hx
    have h1 := cb_aNormSq_param_le (ide n) (isLagImm_G hF hOK hdar hW) hAW hσP hx
    have hG3 : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6,
        (fun q : W => Gmap F (D.p k) (D.Υ k) (q : M)) (σ x) = graphX J0 U0 y₀ φ x :=
      fun x hx => (hgr x hx).1
    have h2 := cb_aNormSq_graph (F := fun q : W => Gmap F (D.p k) (D.Υ k) (q : M)) (σ := σ) J0_inner J0_J0
      isLagFrame_U0 isOpen_ball hφ hG3 hx
    rw [h2] at h1
    have h3 := norm_jet3_sq_le φ x
    have hj2 := (hgr x hx).2.2.1
    have hj0 := norm_nonneg (CWFlow.Interp.jet 2 φ x)
    have h4 : ‖CWFlow.Interp.jet 3 φ x‖ ^ 2 ≤
        ((1 + c₀ ^ 2) ^ ((3 : ℝ) / 2) * cFlat n r K ε) ^ 2 := by
      have hrp : ((1 + c₀ ^ 2) ^ ((3 : ℝ) / 2)) ^ 2 = (1 + c₀ ^ 2) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [mul_pow, hrp]
      calc ‖CWFlow.Interp.jet 3 φ x‖ ^ 2 ≤ (1 + ‖CWFlow.Interp.jet 2 φ x‖ ^ 2) ^ 3 *
            gNormSq (ginvFun (CWFlow.Interp.jet 2 φ x)) (CWFlow.Interp.jet 3 φ x) := h3
        _ ≤ (1 + ‖CWFlow.Interp.jet 2 φ x‖ ^ 2) ^ 3 * cFlat n r K ε ^ 2 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (1 + c₀ ^ 2) ^ 3 * cFlat n r K ε ^ 2 := by gcongr
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h4

/-- **`graph_radiusAK3` as a graph chart**: every point is the centre of a graph chart in some net chart, with the
third-derivative bound `‖D³φ‖ ≤ (1 + c₀²)^{3/2} cFlat`. -/
theorem graph_chart_at3 [CompactSpace M] [T2Space M] [T2Space N]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
    (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F)
    {r ε δ K c₀ : ℝ} (hr : 0 < r) (D : DarbouxNet n A r) (hD : IsDarbouxNet D ε δ)
    (hε : 0 ≤ ε) (hsm : ((n : ℝ) + n) * ε ≤ 1 / 4) (hK0 : 0 ≤ K)
    (hK : ∀ α : M, ∀ q : N, ∀ y ∈ chartDomF (n := n) (ι := ι) F α q,
      aNormSqH (A.d q) (chartMap (n := n) F α q) y ≤ K ^ 2)
    (hc₀ : 0 < c₀) (hδ : 0 ≤ δ) (hb : δ + 6 * c₀ < 1)
    (hsmall : (n : ℝ) * δ + 6 * (cFlat n r K ε * (1 + c₀ ^ 2) ^ ((3 : ℝ) / 2)) < c₀) (p : M) :
    ∃ (k : Fin D.K) (y₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (σ : EuclideanSpace ℝ (Fin n) → M)
      (φ : EuclideanSpace ℝ (Fin n) → ℝ), IsGraphChartAK D k F c₀ δ p y₀ σ φ ∧
        ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6,
          ‖CWFlow.Interp.jet 3 φ x‖ ≤ (1 + c₀ ^ 2) ^ ((3 : ℝ) / 2) * cFlat n r K ε := by
  obtain ⟨k, z, y₀, σ, φ, hz, hsrc, hch, hy₀, hy₀inr, hy₀inl, hσ, hσ0, hφ, hgr, hcomp, hj3⟩ :=
    graph_radiusAK3 hdim hA hF hr D hD hε hsm hK0 hK hc₀ hδ hb hsmall p
  exact ⟨k, y₀, σ, φ, ⟨hy₀, hy₀inr, hσ, hσ0, hφ, fun x hx => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hgr x hx
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩, hcomp⟩, hj3⟩

end Final

/-- info: 'CWFlow.AK.graph_chart_at3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms graph_chart_at3

end CWFlow.AK
