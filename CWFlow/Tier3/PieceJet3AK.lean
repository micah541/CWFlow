import CWFlow.Tier3.GraphJet3AK
import CWFlow.Tier3.PieceFlowAK

/-!
# The third-derivative bound for a graph piece (tier 3, P14l-c1)

`pcA_piece_jet3`: the argument of `graph_radiusAK3` (last conjunct) applied to a parametrization `σ'` of a piece of `M`
over `ball 0 5` (the pieces `σ ∘ ξ_t` of `exists_piece_flowAK`): if `σ'` lands in the region `W` of the net chart and
`Gmap F ∘ σ' = y₀ + graphH φ` with `‖jet 2 φ‖ ≤ c₀'`, then `‖jet 3 φ‖ ≤ (1 + c₀'²)^{3/2} cFlat n r K ε`.
`pcA_isParam_subtype` transports `IsParam` to the open subtype `W`.
-/

open Set Function Metric TopologicalSpace
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Matrix Topology Manifold RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

section Sub

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]

/-- A parametrization of `M` with values in an open subset `W` is a parametrization of the manifold `W`. -/
theorem pcA_isParam_subtype (W : Opens M) (w₀ : W) {B : Set (EuclideanSpace ℝ (Fin n))}
    {σ : EuclideanSpace ℝ (Fin n) → M} (hσ : IsParam (ide n) B σ) (hW : ∀ x ∈ B, σ x ∈ W) :
    ∃ τ : EuclideanSpace ℝ (Fin n) → W, IsParam (ide n) B τ ∧ ∀ x ∈ B, (τ x : M) = σ x := by
  classical
  set τ : EuclideanSpace ℝ (Fin n) → W := fun x => if h : σ x ∈ W then ⟨σ x, h⟩ else w₀ with hτ
  have hτv : ∀ x ∈ B, (τ x : M) = σ x := by
    intro x hx
    simp [hτ, hW x hx]
  refine ⟨τ, ?_, hτv⟩
  have hfwd : ∀ (z : W) (x : EuclideanSpace ℝ (Fin n)), x ∈ B →
      chartFwd (ide n) z (τ x) = chartFwd (ide n) (z : M) (σ x) := by
    intro z x hx
    have e : τ x = ⟨σ x, hW x hx⟩ := Subtype.ext (hτv x hx)
    rw [e]
    exact W_fwd W z ⟨σ x, hW x hx⟩
  have hset : ∀ z : W, B ∩ τ ⁻¹' (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) z).source =
      B ∩ σ ⁻¹' (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (z : M)).source := by
    intro z
    ext x
    constructor
    · rintro ⟨hx, hs⟩
      refine ⟨hx, ?_⟩
      have h1 : τ x ∈ (chart (EuclideanSpace ℝ (Fin n)) z).source := hs
      rw [W_source] at h1
      have h2 : ((τ x : W) : M) ∈ (chart (EuclideanSpace ℝ (Fin n)) (z : M)).source := h1
      rw [hτv x hx] at h2
      exact h2
    · rintro ⟨hx, hs⟩
      refine ⟨hx, ?_⟩
      show τ x ∈ (chart (EuclideanSpace ℝ (Fin n)) z).source
      rw [W_source]
      show ((τ x : W) : M) ∈ (chart (EuclideanSpace ℝ (Fin n)) (z : M)).source
      rw [hτv x hx]
      exact hs
  have hcongr : ∀ z : W, ∀ x ∈ B, chartFwd (ide n) z (τ x) = chartFwd (ide n) (z : M) (σ x) :=
    fun z x hx => hfwd z x hx
  refine
    { isOpen := hσ.isOpen
      injOn := fun a ha b hb h => hσ.injOn ha hb (by rw [← hτv a ha, ← hτv b hb, h])
      isOpen_image := ?_
      cont := ?_
      inv := ?_
      trans_smooth := fun z => ?_
      trans_det := fun z y hy => ?_ }
  · have : τ '' B = Subtype.val ⁻¹' (σ '' B) := by
      ext q
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, (hτv x hx).symm⟩
      · rintro ⟨x, hx, hxq⟩
        refine ⟨x, hx, Subtype.ext ?_⟩
        rw [hτv x hx]; exact hxq
    rw [this]
    exact hσ.isOpen_image.preimage continuous_subtype_val
  · rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact hσ.cont.congr fun x hx => hτv x hx
  · obtain ⟨κ, hκ, hκσ⟩ := hσ.inv
    refine ⟨fun q => κ (q : M), ?_, fun y hy => ?_⟩
    · refine hκ.comp continuous_subtype_val.continuousOn ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hτv x hx).symm⟩
    · show κ ((τ y : W) : M) = y
      rw [hτv y hy]; exact hκσ y hy
  · rw [hset z]
    refine (hσ.trans_smooth (z : M)).congr fun x hx => ?_
    exact hcongr z x hx.1
  · rw [hset z] at hy
    have hB' : IsOpen B := hσ.isOpen
    have hev : (chartFwd (ide n) z ∘ τ) =ᶠ[nhds y] (chartFwd (ide n) (z : M) ∘ σ) := by
      filter_upwards [hB'.mem_nhds hy.1] with x hx using hcongr z x hx
    have h1 := hσ.trans_det (z : M) y hy
    rw [← im_det_eq_jacM] at h1 ⊢
    rw [hev.fderiv_eq]
    exact h1

end Sub

section Jet3

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
  {A : AKMfd ι N} {r : ℝ} {F : M → N}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

/-- **The jet-3 bound of a graph piece** (the last conjunct of `graph_radiusAK3`, for a bare parametrization). -/
theorem pcA_piece_jet3 [T2Space N] (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A)
    (hF : IsLagImmAK (n := n) A F) (hr : 0 < r) (D : DarbouxNet n A r) {ε δ K c₀' : ℝ}
    (hD : IsDarbouxNet D ε δ) (hε : 0 ≤ ε) (hsm : ((n : ℝ) + n) * ε ≤ 1 / 4) (hK0 : 0 ≤ K)
    (hK : ∀ α : M, ∀ q : N, ∀ y ∈ chartDomF (n := n) (ι := ι) F α q,
      aNormSqH (A.d q) (chartMap (n := n) F α q) y ≤ K ^ 2)
    {k : Fin D.K} {y₀ : 𝕎} {σ : 𝔼 → M} {φ : 𝔼 → ℝ}
    (hσ : IsParam (ide n) (ball (0 : 𝔼) 5) σ)
    (hW : ∀ x ∈ ball (0 : 𝔼) 5, σ x ∈ Wset F (D.p k) (D.Υ k))
    (hφ : ContDiffOn ℝ ∞ φ (ball (0 : 𝔼) 5))
    (hG : ∀ x ∈ ball (0 : 𝔼) 5, Gmap F (D.p k) (D.Υ k) (σ x) = y₀ + graphH φ x)
    (hj2 : ∀ x ∈ ball (0 : 𝔼) 5, ‖jet 2 φ x‖ ≤ c₀') :
    ∀ x ∈ ball (0 : 𝔼) 5, ‖jet 3 φ x‖ ≤ (1 + c₀' ^ 2) ^ ((3 : ℝ) / 2) * cFlat n r K ε := by
  classical
  have hOK : ChartOK (n := n) (D.p k) (D.Υ k) := NetProps.chartOK hD k
  have hdar := hD.darboux k
  let W : Opens M := ⟨Wset F (D.p k) (D.Υ k), isOpen_Wset hF.continuous hOK⟩
  have hWe : (W : Set M) = Wset F (D.p k) (D.Υ k) := rfl
  have hcard : (Fintype.card (Fin n ⊕ Fin n) : ℝ) = n + n := by simp
  have hA' := region_hA hdim hA hF hOK hr hdar hε hK0 (by rw [hcard]; exact hsm)
    (fun w hw a b => hD.h_close k w hw a b) (fun w hw a b => hD.dh_bound k w hw a b)
    (fun α y hy => hK α (D.p k) y hy) hWe
  have hAW : ∀ z' : W, ∀ y ∈ chartDomE (ide n) z',
      aNormSq J0 ((fun q : W => Gmap F (D.p k) (D.Υ k) (q : M)) ∘ chartInv (ide n) z') y ≤
        cFlat n r K ε ^ 2 := by
    intro z' y hy
    refine (hA' z' y hy).trans ?_
    rw [hcard]
    simp only [cFlat]
    exact le_rfl
  intro x hx
  have hx0 : σ 0 ∈ W := hW 0 (mem_ball_self (by norm_num))
  obtain ⟨τ, hτ, hτv⟩ := pcA_isParam_subtype W ⟨σ 0, hx0⟩ hσ hW
  have h1 := cb_aNormSq_param_le (ide n) (isLagImm_G hF hOK hdar hWe) hAW hτ hx
  have hG3 : ∀ x ∈ ball (0 : 𝔼) 5,
      (fun q : W => Gmap F (D.p k) (D.Υ k) (q : M)) (τ x) = graphX J0 U0 y₀ φ x := by
    intro x hx
    show Gmap F (D.p k) (D.Υ k) ((τ x : W) : M) = _
    rw [hτv x hx, hG x hx, graphX_J0]
  have h2 := cb_aNormSq_graph (F := fun q : W => Gmap F (D.p k) (D.Υ k) (q : M)) (σ := τ) J0_inner J0_J0
    isLagFrame_U0 isOpen_ball hφ hG3 hx
  rw [h2] at h1
  have h3 := norm_jet3_sq_le φ x
  have hj2x := hj2 x hx
  have hj0 := norm_nonneg (CWFlow.Interp.jet 2 φ x)
  have hc₁ : 0 ≤ cFlat n r K ε := by unfold cFlat; positivity
  have h4 : ‖CWFlow.Interp.jet 3 φ x‖ ^ 2 ≤
      ((1 + c₀' ^ 2) ^ ((3 : ℝ) / 2) * cFlat n r K ε) ^ 2 := by
    have hrp : ((1 + c₀' ^ 2) ^ ((3 : ℝ) / 2)) ^ 2 = (1 + c₀' ^ 2) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [mul_pow, hrp]
    calc ‖CWFlow.Interp.jet 3 φ x‖ ^ 2 ≤ (1 + ‖CWFlow.Interp.jet 2 φ x‖ ^ 2) ^ 3 *
          gNormSq (ginvFun (CWFlow.Interp.jet 2 φ x)) (CWFlow.Interp.jet 3 φ x) := h3
      _ ≤ (1 + ‖CWFlow.Interp.jet 2 φ x‖ ^ 2) ^ 3 * cFlat n r K ε ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (1 + c₀' ^ 2) ^ 3 * cFlat n r K ε ^ 2 := by gcongr
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h4

end Jet3

/-- info: 'CWFlow.AK.pcA_piece_jet3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.pcA_piece_jet3

/-- info: 'CWFlow.AK.pcA_isParam_subtype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.pcA_isParam_subtype

end CWFlow.AK
