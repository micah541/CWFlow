import CWFlow.Tier3.PartitionAK
import CWFlow.Tier3.GraphBridgeH
import CWFlow.Extension.ChartBounds

/-!
# The energy density of a graph chart in the net chart (P14h2, part 4b)

For a graph chart `IsGraphChartAK D k F c₀ δ p y₀ σ φ` of `F`, the energy density
`densAtAK A (eDensH · l) F σ x` (`x ∈ ball 0 6`) equals `r^n / r^(2l+2) · eSymH (D.data k) l (jp N φ̃ (x + h))`, where
`D.data k = scaledPull (A.d p_k) r Υ_k` is the (scaled, Darboux) data of the net chart, `h = hpart y₀` is the
horizontal offset and `φ̃ = φ(· − h)` is the graph function translated so that the graph passes through the
origin region: `y₀ + graphH φ x = graphH φ̃ (x + h)`.

* `eDensH_shift_graphH`: the translation step (via `eDensH_comp`);
* `scaleFacAK_eq`: the scaling constant of `eDensH_scaleAK` for `c = (r²)⁻¹` is `r^(2l+2) / r^n`;
* `densAtAK_graph_chart`: the identity.
-/

open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Matrix Topology Manifold RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

open CWFlow.Extension

section Shift

variable {n : ℕ}

theorem jacW_translate (h : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    jacW (fun x : EuclideanSpace ℝ (Fin n) => x + h) z = 1 := by
  ext j i
  have : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) => x + h) z = ContinuousLinearMap.id ℝ _ := by
    rw [fderiv_add_const]; exact fderiv_id
  simp [jacW, this, ebW, Matrix.one_apply, EuclideanSpace.single_apply]

/-- Translating a graph: `y₀ + graphH ψ x = graphH ψ̃ (x + h)` with `ψ̃ = ψ(· − h)`, `h = hpart y₀`. -/
theorem graphH_shift_ptAK (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (y₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (hy₀ : ∀ a, y₀ (Sum.inr a) = 0) (x : EuclideanSpace ℝ (Fin n)) :
    y₀ + graphH ψ x = graphH (fun x'' => ψ (x'' - hpart y₀)) (x + hpart y₀) := by
  ext (a | a)
  · simp [graphH, hpart]
    ring
  · simp [graphH, hy₀ a, fderiv_comp_sub]

theorem eDensH_shift_graphH {d : AKData (Fin n ⊕ Fin n)} {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}
    (hd : IsDarboux d O) {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (y₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (hy₀ : ∀ a, y₀ (Sum.inr a) = 0) {N : ℕ} (l : ℕ)
    (hN : l + 3 ≤ N) {x : EuclideanSpace ℝ (Fin n)} (hx : y₀ + graphH ψ x ∈ O) :
    eDensH d (fun x' => y₀ + graphH ψ x') l x =
      eSymH d l (jp N (fun x'' => ψ (x'' - hpart y₀)) (x + hpart y₀)) := by
  set h := hpart y₀ with hh
  set ψ' : EuclideanSpace ℝ (Fin n) → ℝ := fun x'' => ψ (x'' - h) with hψ'
  have hψ'c : ContDiff ℝ ∞ ψ' := hψ.comp (contDiff_id.sub contDiff_const)
  have hkey : ∀ x', y₀ + graphH ψ x' = graphH ψ' (x' + h) := fun x' => graphH_shift_ptAK ψ y₀ hy₀ x'
  have hfun : (fun x' => y₀ + graphH ψ x') = (graphH ψ') ∘ (fun x' => x' + h) :=
    funext fun x' => hkey x'
  have hΩ : IsOpen {y | graphH ψ' y ∈ O} := isOpen_graphH_preimage hd.isOpen hψ'c
  have hL : IsLagH d (graphH ψ') {y | graphH ψ' y ∈ O} :=
    isLagH_graphH hd hΩ hψ'c.contDiffOn (fun y hy => hy)
  have hNo : IsOpen {z | z + h ∈ {y | graphH ψ' y ∈ O}} :=
    hΩ.preimage (continuous_id.add continuous_const)
  have hxO : graphH ψ' (x + h) ∈ O := by rw [← hkey]; exact hx
  have hxN : x ∈ {z | z + h ∈ {y | graphH ψ' y ∈ O}} := hxO
  have hτ : ContDiff ℝ ∞ (fun x' : EuclideanSpace ℝ (Fin n) => x' + h) := contDiff_id.add contDiff_const
  rw [hfun, eDensH_comp hd.toIsAK hL (fun y hy => hy) hNo hτ.contDiffOn
    (fun z hz => hz) (fun z _ => by rw [jacW_translate]; simp) l hxN, jacW_translate]
  simp only [Matrix.det_one, abs_one, mul_one]
  exact eDensH_graphH hd.toIsAK hψ'c l hN hxO

end Shift

theorem scaleFacAK_eq {r : ℝ} (hr : 0 < r) (n l : ℕ) :
    ((r ^ 2)⁻¹)⁻¹ ^ (l + 3) * ((r ^ 2)⁻¹) ^ 2 * Real.sqrt ((r ^ 2)⁻¹) ^ n = r ^ (2 * l + 2) / r ^ n := by
  have hs : Real.sqrt ((r ^ 2)⁻¹) = r⁻¹ := by rw [Real.sqrt_inv, Real.sqrt_sq hr.le]
  rw [hs, inv_inv, inv_pow, inv_pow, ← pow_mul, ← pow_mul, div_eq_mul_inv]
  congr 1
  have h4 : r ^ (2 * (l + 3)) = r ^ (2 * l + 2) * r ^ (2 * 2) := by ring
  rw [h4]
  have : r ^ (2 * 2) ≠ 0 := by positivity
  field_simp

section Chart

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
  {A : AKMfd ι N} {r : ℝ} {F : M → N}

/-- **The energy density of a graph chart in the net chart.** -/
theorem densAtAK_graph_chart [T2Space M] [T2Space N] (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A)
    (hF : IsLagImmAK (n := n) A F) (hr : 0 < r) (D : DarbouxNet n A r) {ε δ : ℝ}
    (hD : IsDarbouxNet D ε δ) {k : Fin D.K} {c₀ : ℝ} {p : M} {y₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → M} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hch : IsGraphChartAK D k F c₀ δ p y₀ σ φ) {l N' : ℕ} (hN : l + 3 ≤ N')
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6) :
    densAtAK A (fun d X => eDensH d X l) F σ x =
      r ^ n / r ^ (2 * l + 2) * eSymH (D.data k) l
        (jp N' (fun x'' => φ (x'' - hpart y₀)) (x + hpart y₀)) := by
  have hOK : ChartOK (n := n) (D.p k) (D.Υ k) := NetProps.chartOK hD k
  have hd := hD.darboux k
  have hdAK := hd.toIsAK
  have hcpos : 0 < (r ^ 2)⁻¹ := by positivity
  have hAK := hA.isAK (D.p k)
  obtain ⟨hsrc, hchart, hb10, -, -, -, -⟩ := hch.graph x hx
  -- step A: read the density in the net chart
  rw [densAtAK_eq_chart (isNatDensAK_eDensH l) hA hF hch.param hx hsrc]
  set X' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι :=
    chart (EuclideanSpace ℝ ι) (D.p k) ∘ F ∘ σ with hX'
  -- Lagrangian immersion on `ball 0 6`
  have hpiece : pieceSet (ι := ι) (ball (0 : EuclideanSpace ℝ (Fin n)) 6) σ F (D.p k) =
      ball (0 : EuclideanSpace ℝ (Fin n)) 6 := by
    ext y
    constructor
    · exact fun hy => hy.1
    · intro hy
      exact ⟨hy, (hch.graph y hy).1⟩
  have hLag : IsLagH (A.d (D.p k)) X' (ball (0 : EuclideanSpace ℝ (Fin n)) 6) := by
    have := ia_isLagH_param hF hch.param (D.p k)
    rwa [hpiece] at this
  have hXO : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6, X' y ∈ (chart (EuclideanSpace ℝ ι) (D.p k)).target :=
    fun y hy => (chart (EuclideanSpace ℝ ι) (D.p k)).map_source (hch.graph y hy).1
  -- step C: scaling
  have hsc := eDensH_scaleAK hcpos hAK hLag hXO l hx
  -- step D: the graph form
  set Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n) := fun x' => y₀ + graphH φ x' with hY
  have hev : X' =ᶠ[𝓝 x] (D.Υ k ∘ Y) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact (hch.graph y hy).2.1
  -- step E: the pullback
  have hd' : IsAK (scaleAK ((r ^ 2)⁻¹) (A.d (D.p k))) (chart (EuclideanSpace ℝ ι) (D.p k)).target :=
    isAK_scaleAK hcpos hAK
  have hpb := (isAK_pullData hd' isOpen_ball hOK.smooth hOK.maps_target
    (fun w hw => hinv_scaledPull hdim hd hw)).2
  have hYsm : ContDiffOn ℝ ∞ Y (ball (0 : EuclideanSpace ℝ (Fin n)) 6) := by
    intro y hy
    have : ContDiffAt ℝ ∞ φ y := hch.smooth.contDiffAt (isOpen_ball.mem_nhds hy)
    exact (pcA_Z_smooth y₀ this).contDiffWithinAt
  have hYO : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6, Y y ∈ ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10 :=
    fun y hy => (hch.graph y hy).2.2.1
  have hE := eDensH_target hdAK hd' hOK.smooth hOK.maps_target hpb
    (fun w hw => hinv_scaledPull hdim hd hw) isOpen_ball hYsm hYO l hx
  rw [eDensH_congr (d := scaleAK ((r ^ 2)⁻¹) (A.d (D.p k))) hev l, hE] at hsc
  -- step F: the translation and the global extension
  obtain ⟨ψ, hψ, hφψ⟩ := cb_exists_global_eventually isOpen_ball hch.smooth hx
  have hgrad : ∀ᶠ y in 𝓝 x, fderiv ℝ φ y = fderiv ℝ ψ y := by
    exact hφψ.eventually_nhds.mono fun y (hy : φ =ᶠ[𝓝 y] ψ) => hy.fderiv_eq
  have hYψ : Y =ᶠ[𝓝 x] fun x' => y₀ + graphH ψ x' := by
    filter_upwards [hgrad] with y hy
    simp only [hY, graphH, hy]
  have hgx : graphH φ x = graphH ψ x := by
    simp only [graphH, hgrad.self_of_nhds]
  have hxO' : y₀ + graphH ψ x ∈ ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10 := by
    rw [← hgx]; exact hb10
  have hF1 := eDensH_shift_graphH hd hψ y₀ hch.hor l hN hxO'
  have hjp : jp N' (fun x'' => ψ (x'' - hpart y₀)) (x + hpart y₀) =
      jp N' (fun x'' => φ (x'' - hpart y₀)) (x + hpart y₀) := by
    refine cb_jp_congr N' ?_
    have ht : Tendsto (fun x'' : EuclideanSpace ℝ (Fin n) => x'' - hpart y₀) (𝓝 (x + hpart y₀)) (𝓝 x) := by
      have : Tendsto (fun x'' : EuclideanSpace ℝ (Fin n) => x'' - hpart y₀) (𝓝 (x + hpart y₀))
          (𝓝 (x + hpart y₀ - hpart y₀)) := (continuous_id.sub continuous_const).continuousAt.tendsto
      simpa using this
    exact (hφψ.comp_tendsto ht).symm
  rw [eDensH_congr hYψ l, hF1, hjp] at hsc
  rw [scaleFacAK_eq hr n l] at hsc
  have hsc' : eSymH (D.data k) l (jp N' (fun x'' => φ (x'' - hpart y₀)) (x + hpart y₀)) =
      r ^ (2 * l + 2) / r ^ n * eDensH (A.d (D.p k)) X' l x := hsc
  have hrn : 0 < r ^ n := by positivity
  have hr2 : 0 < r ^ (2 * l + 2) := by positivity
  rw [hsc']
  field_simp

end Chart

/-- info: 'CWFlow.AK.densAtAK_graph_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms densAtAK_graph_chart

end CWFlow.AK
