import CWFlow.AK.FibW
import DifferentialGeometry.Geometry.Metric.Construction.SmoothMetricFromCoefficients

/-!
# The metric induced by a Lagrangian immersion into an almost Kähler manifold (tier 2)

The AK analogue of `CWFlow/Flow/InducedMetric.lean`. A Lagrangian immersion `F : M → N` (`IsLagImmAK`) into an
almost Kähler manifold (`IsAKMfd`) induces a smooth Riemannian metric on `M` (`exists_inducedMetricAK`):
`g_x = gH (A.d (F x)) (chartMap F x (F x)) (chart x x)`, the induced metric of `F` read in the chart of `M` at `x` and
the chart of `N` at `F x`.

* `gForm G`: the bilinear form `(v, w) ↦ vᵀ G w` on `ℝⁿ` as a continuous bilinear map.
* `indFormAK A F x`: the first fundamental form of `F` at `x` (in the charts at `x` and `F x`).
* `indFormAK_symmL`: on a frame vector of the chart at `x₀`, it is `gH` of the chart expression of `F` in the
  charts at `x₀` and at *any* `q` with `F x ∈ source q` (`gH_comp` for the change of chart of `M`, `gH_target` for
  the change of chart of `N`, `IsAKMfd.compat`). This gives the smoothness of the coefficients.
-/

open Set Filter Bundle
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped ContDiff Matrix Topology Manifold

noncomputable section

set_option linter.unusedSectionVars false

namespace CWFlow.AK

/-! ### The bilinear form of a matrix -/

section gForm

variable {n : ℕ}

/-- The bilinear form `(v, w) ↦ vᵀ G w` on `ℝⁿ`. -/
def gForm (G : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).bilinearComp
    (ContinuousLinearMap.id ℝ _) (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) G)

theorem gForm_apply (G : Matrix (Fin n) (Fin n) ℝ) (v w : EuclideanSpace ℝ (Fin n)) :
    gForm G v w = v.ofLp ⬝ᵥ (G *ᵥ w.ofLp) :=
  Matrix.inner_toEuclideanCLM G v w

theorem gForm_eq_sum (G : Matrix (Fin n) (Fin n) ℝ) (v w : EuclideanSpace ℝ (Fin n)) :
    gForm G v w = ∑ c, ∑ d, v c * G c d * w d := by
  rw [gForm_apply]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

theorem gForm_symm {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.IsSymm) (v w : EuclideanSpace ℝ (Fin n)) :
    gForm G v w = gForm G w v := by
  rw [gForm_apply, gForm_apply, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hG.eq]

theorem gForm_jac {m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin n) (Fin m) ℝ)
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hL : ∀ (u : EuclideanSpace ℝ (Fin m)) (a : Fin n), L u a = ∑ c, J a c * u c)
    (e e' : EuclideanSpace ℝ (Fin m)) :
    gForm G (L e) (L e') = gForm (Jᵀ * G * J) e e' := by
  have h : ∀ u : EuclideanSpace ℝ (Fin m), (L u).ofLp = J *ᵥ u.ofLp := fun u => by
    ext a
    simp only [Matrix.mulVec, dotProduct]
    exact hL u a
  have key : ∀ (a : Fin m → ℝ) (c : Fin n → ℝ), (J *ᵥ a) ⬝ᵥ c = a ⬝ᵥ (Jᵀ *ᵥ c) := fun a c => by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [gForm_apply, gForm_apply, h, h, key]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

end gForm

/-! ### The induced form and its coefficients -/

section Main

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
variable {A : AKMfd ι N} {F : M → N}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι

/-- The first fundamental form of `F` at `x`: the induced metric `gH` of the chart expression of `F` in the chart at
`x` and the chart at `F x`, as a bilinear form on the tangent space. -/
def indFormAK (A : AKMfd ι N) (F : M → N) (x : M) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x →L[ℝ] TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x →L[ℝ] ℝ :=
  (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ from
    gForm (gH (A.d (F x)) (chartMap (n := n) F x (F x)) (chart (EuclideanSpace ℝ (Fin n)) x x)))

/-- A frame vector of the chart at `x₀` is the derivative of the change of chart. -/
theorem symmL_eq_fderiv_transition {x₀ x : M} (hx : x ∈ (chart 𝔼 x₀).source) (e : 𝔼) :
    (trivializationAt 𝔼 (TangentSpace 𝓘(ℝ, 𝔼)) x₀).symmL ℝ x e =
      fderiv ℝ (transition 𝔼 x₀ x) (chart 𝔼 x₀ x) e := by
  have hs : x ∈ (chartAt 𝔼 x₀).source := by rwa [extChartAt_source] at hx
  rw [TangentBundle.symmL_trivializationAt_eq_core hs, tangentBundleCore_coordChange_achart,
    ModelWithCorners.range_eq_univ, fderivWithin_univ]
  rfl

theorem ik_transition_chart {β α x : M} (hβ : x ∈ (chart 𝔼 β).source) :
    transition 𝔼 β α (chart 𝔼 β x) = chart 𝔼 α x := by
  simp only [transition, Function.comp_apply]
  rw [(chart 𝔼 β).left_inv hβ]

theorem ik_chart_mem_overlap {β α x : M} (hβ : x ∈ (chart 𝔼 β).source) (hα : x ∈ (chart 𝔼 α).source) :
    chart 𝔼 β x ∈ overlap 𝔼 β α := by
  refine ⟨(chart 𝔼 β).map_source hβ, ?_⟩
  rw [mem_preimage, (chart 𝔼 β).left_inv hβ]
  exact hα

theorem mem_chartDomF_chart {x₀ x : M} {r : N} (hx : x ∈ (chart 𝔼 x₀).source)
    (hr : F x ∈ (chart 𝕍 r).source) : chart 𝔼 x₀ x ∈ chartDomF (n := n) (ι := ι) F x₀ r := by
  refine ⟨(chart 𝔼 x₀).map_source hx, ?_⟩
  have h : F ((chart 𝔼 x₀).symm (chart 𝔼 x₀ x)) = F x := by rw [(chart 𝔼 x₀).left_inv hx]
  rw [mem_preimage, mem_preimage, h]
  exact hr

theorem chartMap_mem_overlap {x₀ : M} {q p : N} {w : 𝔼}
    (hq : w ∈ chartDomF (n := n) (ι := ι) F x₀ q) (hp : w ∈ chartDomF (n := n) (ι := ι) F x₀ p) :
    chartMap (n := n) F x₀ q w ∈ overlap 𝕍 q p := by
  have h1 : F ((chart 𝔼 x₀).symm w) ∈ (chart 𝕍 q).source := hq.2
  have h2 : F ((chart 𝔼 x₀).symm w) ∈ (chart 𝕍 p).source := hp.2
  refine ⟨(chart 𝕍 q).map_source h1, ?_⟩
  have h : (chart 𝕍 q).symm (chartMap (n := n) F x₀ q w) = F ((chart 𝔼 x₀).symm w) :=
    (chart 𝕍 q).left_inv h1
  rw [mem_preimage, h]
  exact h2

/-- **The coefficients of the induced form on a frame of the chart at `x₀`**, read in the chart at `F x₁`
of `N` instead of the chart at `F x`. -/
theorem indFormAK_symmL (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) {x₀ x₁ x : M}
    (hx₀ : x ∈ (chart 𝔼 x₀).source) (hx₁ : F x ∈ (chart 𝕍 (F x₁)).source) (e e' : 𝔼) :
    indFormAK (n := n) A F x ((trivializationAt 𝔼 (TangentSpace 𝓘(ℝ, 𝔼)) x₀).symmL ℝ x e)
        ((trivializationAt 𝔼 (TangentSpace 𝓘(ℝ, 𝔼)) x₀).symmL ℝ x e') =
      gForm (gH (A.d (F x₁)) (chartMap (n := n) F x₀ (F x₁)) (chart 𝔼 x₀ x)) e e' := by
  have hxx : x ∈ (chart 𝔼 x).source := mem_extChartAt_source (I := 𝓘(ℝ, 𝔼)) x
  have hxp : F x ∈ (chart 𝕍 (F x)).source := mem_extChartAt_source (I := 𝓘(ℝ, 𝕍)) (F x)
  have hz : chart 𝔼 x₀ x ∈ overlap 𝔼 x₀ x := ik_chart_mem_overlap hx₀ hxx
  have hτz : transition 𝔼 x₀ x (chart 𝔼 x₀ x) = chart 𝔼 x x := ik_transition_chart hx₀
  -- the open set on which the chart expressions can be compared
  let Nn : Set 𝔼 := overlap 𝔼 x₀ x ∩
    (fun w => F ((chart 𝔼 x₀).symm w)) ⁻¹' ((chart 𝕍 (F x₁)).source ∩ (chart 𝕍 (F x)).source)
  have hNo : IsOpen Nn := by
    have hc : ContinuousOn (fun w => F ((chart 𝔼 x₀).symm w)) (overlap 𝔼 x₀ x) :=
      hF.continuous.comp_continuousOn ((continuousOn_extChartAt_symm (I := 𝓘(ℝ, 𝔼)) x₀).mono
        (overlap_subset (E := 𝔼) x₀ x))
    exact hc.isOpen_inter_preimage (isOpen_overlap (E := 𝔼) x₀ x)
      ((isOpen_extChartAt_source (I := 𝓘(ℝ, 𝕍)) (F x₁)).inter
        (isOpen_extChartAt_source (I := 𝓘(ℝ, 𝕍)) (F x)))
  have hzN : chart 𝔼 x₀ x ∈ Nn := by
    refine ⟨hz, ?_⟩
    have h : F ((chart 𝔼 x₀).symm (chart 𝔼 x₀ x)) = F x := by rw [(chart 𝔼 x₀).left_inv hx₀]
    rw [mem_preimage, h]
    exact ⟨hx₁, hxp⟩
  have hmaps : ∀ w ∈ Nn, transition 𝔼 x₀ x w ∈ chartDomF (n := n) (ι := ι) F x (F x) := by
    intro w hw
    refine ⟨mapsTo_transition (E := 𝔼) x₀ x hw.1, ?_⟩
    have hs : (chart 𝔼 x₀).symm w ∈ (chart 𝔼 x).source := hw.1.2
    have h1 : (chart 𝔼 x).symm (transition 𝔼 x₀ x w) = (chart 𝔼 x₀).symm w := by
      simp only [transition, Function.comp_apply]
      exact (chart 𝔼 x).left_inv hs
    have h2 : F ((chart 𝔼 x₀).symm w) ∈ (chart 𝕍 (F x)).source := hw.2.2
    rw [mem_preimage, mem_preimage, h1]
    exact h2
  have hXp := hF.lag x (F x)
  have hXq := hF.lag x₀ (F x₁)
  have hXp' := hF.lag x₀ (F x)
  -- change of chart of `M`
  have h1 := gH_comp (A.d (F x)) hXp.isOpen hXp.smooth hNo
    ((contDiffOn_transition (E := 𝔼) x₀ x).mono inter_subset_left) hmaps hzN
  -- the two chart expressions agree near `chart x₀ x` up to the change of chart of `N`
  have hev : chartMap (n := n) F x (F x) ∘ transition 𝔼 x₀ x =ᶠ[𝓝 (chart 𝔼 x₀ x)]
      transition 𝕍 (F x₁) (F x) ∘ chartMap (n := n) F x₀ (F x₁) := by
    filter_upwards [hNo.mem_nhds hzN] with w hw
    have hs : (chart 𝔼 x₀).symm w ∈ (chart 𝔼 x).source := hw.1.2
    have hq : F ((chart 𝔼 x₀).symm w) ∈ (chart 𝕍 (F x₁)).source := hw.2.1
    simp only [Function.comp_apply, chartMap, transition]
    rw [(chart 𝔼 x).left_inv hs, (chart 𝕍 (F x₁)).left_inv hq]
  -- change of chart of `N`
  have hΩ : IsOpen (chartDomF (n := n) (ι := ι) F x₀ (F x₁) ∩ chartDomF (n := n) (ι := ι) F x₀ (F x)) :=
    hXq.isOpen.inter hXp'.isOpen
  have h3 := gH_target (isOpen_overlap (E := 𝕍) (F x₁) (F x)) (contDiffOn_transition (E := 𝕍) (F x₁) (F x))
    (hA.compat (F x₁) (F x)) hΩ (hXq.smooth.mono inter_subset_left)
    (fun w hw => chartMap_mem_overlap hw.1 hw.2)
    (x := chart 𝔼 x₀ x) ⟨mem_chartDomF_chart hx₀ hx₁, mem_chartDomF_chart hx₀ hxp⟩
  calc indFormAK (n := n) A F x ((trivializationAt 𝔼 (TangentSpace 𝓘(ℝ, 𝔼)) x₀).symmL ℝ x e)
        ((trivializationAt 𝔼 (TangentSpace 𝓘(ℝ, 𝔼)) x₀).symmL ℝ x e')
      = gForm (gH (A.d (F x)) (chartMap (n := n) F x (F x)) (chart 𝔼 x x))
          (fderiv ℝ (transition 𝔼 x₀ x) (chart 𝔼 x₀ x) e) (fderiv ℝ (transition 𝔼 x₀ x) (chart 𝔼 x₀ x) e') := by
        rw [symmL_eq_fderiv_transition hx₀, symmL_eq_fderiv_transition hx₀]; rfl
    _ = gForm ((jacW (transition 𝔼 x₀ x) (chart 𝔼 x₀ x))ᵀ *
          gH (A.d (F x)) (chartMap (n := n) F x (F x)) (transition 𝔼 x₀ x (chart 𝔼 x₀ x)) *
          jacW (transition 𝔼 x₀ x) (chart 𝔼 x₀ x)) e e' := by
        rw [hτz]
        exact gForm_jac _ _ _ (fun u a => iv_jac_apply _ _ _ _) e e'
    _ = gForm (gH (A.d (F x)) (chartMap (n := n) F x (F x) ∘ transition 𝔼 x₀ x) (chart 𝔼 x₀ x)) e e' := by
        rw [h1]
    _ = gForm (gH (A.d (F x)) (transition 𝕍 (F x₁) (F x) ∘ chartMap (n := n) F x₀ (F x₁)) (chart 𝔼 x₀ x)) e e' := by
        rw [gH_congr hev]
    _ = _ := by rw [h3]

theorem indFormAK_posDef (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) (x : M) :
    (gH (A.d (F x)) (chartMap (n := n) F x (F x)) (chart 𝔼 x x)).PosDef :=
  iv_gH_posdef (hA.isAK (F x)) (hF.lag x (F x))
    (fun w hw => (chart 𝕍 (F x)).map_source (hw.2 : F ((chart 𝔼 x).symm w) ∈ (chart 𝕍 (F x)).source))
    (mem_chartDomF_chart (mem_extChartAt_source (I := 𝓘(ℝ, 𝔼)) x)
      (mem_extChartAt_source (I := 𝓘(ℝ, 𝕍)) (F x)))

/-- The coefficients of the induced form in the frame of the chart at `x₀` are smooth. -/
theorem contMDiffAt_indFormAK_symmL (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) {x₀ x₁ : M}
    (hx₁ : x₁ ∈ (chart 𝔼 x₀).source) (e e' : 𝔼) :
    ContMDiffAt 𝓘(ℝ, 𝔼) 𝓘(ℝ) ∞
      (fun x => indFormAK (n := n) A F x ((trivializationAt 𝔼 (TangentSpace 𝓘(ℝ, 𝔼)) x₀).symmL ℝ x e)
        ((trivializationAt 𝔼 (TangentSpace 𝓘(ℝ, 𝔼)) x₀).symmL ℝ x e')) x₁ := by
  have hdq := hA.isAK (F x₁)
  have hXq := hF.lag x₀ (F x₁)
  have hx₁q : F x₁ ∈ (chart 𝕍 (F x₁)).source := mem_extChartAt_source (I := 𝓘(ℝ, 𝕍)) (F x₁)
  have hs : x₁ ∈ (chartAt 𝔼 x₀).source := by rwa [extChartAt_source] at hx₁
  have hΦ : ContDiffOn ℝ ∞
      (fun w => gForm (gH (A.d (F x₁)) (chartMap (n := n) F x₀ (F x₁)) w) e e')
      (chartDomF (n := n) (ι := ι) F x₀ (F x₁)) := by
    simp only [gForm_eq_sum]
    exact ContDiffOn.sum fun c _ => ContDiffOn.sum fun d _ =>
      (contDiffOn_const.mul (contDiffOn_gH_entry hdq hXq.isOpen hXq.smooth
        (fun w hw => (chart 𝕍 (F x₁)).map_source
          (hw.2 : F ((chart 𝔼 x₀).symm w) ∈ (chart 𝕍 (F x₁)).source)) c d)).mul contDiffOn_const
  have hat := hΦ.contDiffAt (hXq.isOpen.mem_nhds (mem_chartDomF_chart hx₁ hx₁q))
  have h1 := hat.contMDiffAt.comp x₁
    ((contMDiffOn_extChartAt (I := 𝓘(ℝ, 𝔼)) (n := ∞) (x := x₀)).contMDiffAt
      ((chartAt 𝔼 x₀).open_source.mem_nhds hs))
  refine h1.congr_of_eventuallyEq ?_
  have hUo : IsOpen ((chart 𝔼 x₀).source ∩ F ⁻¹' (chart 𝕍 (F x₁)).source) :=
    (isOpen_extChartAt_source (I := 𝓘(ℝ, 𝔼)) x₀).inter
      (hF.continuous.isOpen_preimage _ (isOpen_extChartAt_source (I := 𝓘(ℝ, 𝕍)) (F x₁)))
  filter_upwards [hUo.mem_nhds ⟨hx₁, hx₁q⟩] with x hx
  exact indFormAK_symmL hA hF hx.1 hx.2 e e'

/-- **The metric induced by a Lagrangian immersion into an almost Kähler manifold.** -/
theorem exists_inducedMetricAK (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) :
    ∃ g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M,
      ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x),
        g.inner x v w = indFormAK (n := n) A F x v w := by
  refine smoothMetric_of_localCoeff (I := 𝓘(ℝ, 𝔼)) (indFormAK (n := n) A F)
    (fun x v w => ?_) (fun x v hv => ?_) (fun x₀ i j => ?_)
  · have hP := indFormAK_posDef hA hF x
    exact gForm_symm (by simpa using hP.1) v w
  · have hP := indFormAK_posDef hA hF x
    let v' : 𝔼 := v
    have hne : v'.ofLp ≠ 0 := fun h => hv (by
      have h0 : v' = 0 := by ext i; simpa using congrFun h i
      exact h0)
    have h := hP.dotProduct_mulVec_pos hne
    change 0 < gForm _ v' v'
    rw [gForm_apply]
    simpa using h
  · have hbase : (trivializationAt 𝔼 (TangentSpace 𝓘(ℝ, 𝔼)) x₀).baseSet = (chartAt 𝔼 x₀).source :=
      TangentBundle.trivializationAt_baseSet x₀
    rw [hbase]
    intro x hx
    have hx' : x ∈ (chart 𝔼 x₀).source := by rwa [extChartAt_source]
    exact (contMDiffAt_indFormAK_symmL hA hF hx' _ _).contMDiffWithinAt

end Main

end CWFlow.AK

/-- info: 'CWFlow.AK.exists_inducedMetricAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.exists_inducedMetricAK
