import CWFlow.Tier3.PieceFlowAK
import CWFlow.Tier3.ChartEnergyTransferAK
import CWFlow.Tier3.NetAdaptAK
import CWFlow.Tier3.GraphPieceAK

/-!
# Energy transfer for a graph piece over `ball 0 5` (tier 3, P14l-c1)

Versions of `cet_integral_densAtAK_le_energyAK`, `densAtAK_graph_chart`, `cet_chart_energy_transfer` and `gk_adm` for a
bare parametrization `σ'` over `ball 0 5` (the piece `σ ∘ ξ_t` of `exists_piece_flowAK`) instead of an `IsGraphChartAK`
over `ball 0 6`:

* `pcA_integral_densAtAK_le_energyAK`: radius `R₂` instead of `6`;
* `pcA_densAtAK_graph_piece`: `densAtAK (eDensH · l) F σ' x = r^n / r^(2l+2) · eSymH (D.data k) l (jp N (φ(· − h)) (x + h))`;
* `pcA_piece_energy`: `∫_{ball 0 (7/2)} eSymH ψ ≤ r^(2l+2)/r^n · energyAK l F` for a global `ψ` extending `φ(· − h)`
  on `ball 0 (9/2)`;
* `pcA_adm`: admissibility of the jets of such a `ψ` (normalized `φ 0 = 0`, `|∇φ| ≤ 1/2`, `|D²φ|, |D³φ| ≤ 1`).
-/

open Set Function Metric MeasureTheory Filter
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Matrix Topology Manifold

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

section Piece

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
  {A : AKMfd ι N} {r : ℝ} {F : M → N}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

/-- **A chart integral of the energy density over `ball 0 R` is bounded by the global energy** (radius `R₂`). -/
theorem pcA_integral_densAtAK_le_energyAK [T2Space M] [CompactSpace M]
    (atlas : IntAtlas (E := EuclideanSpace ℝ (Fin n)) M) (hA : IsAKMfd A)
    (hF : IsLagImmAK (n := n) A F) {σ : EuclideanSpace ℝ (Fin n) → M}
    {R₂ : ℝ} (hR2 : 1 < R₂) (hσ : IsParam (ide n) (ball (0 : EuclideanSpace ℝ (Fin n)) R₂) σ)
    {R : ℝ} (hR : R < R₂) (l : ℕ) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, densAtAK A (fun d X => eDensH d X l) F σ x ≤
      energyAK atlas A l F (fun _ => 1) := by
  classical
  have hnd := isNatDensAK_eDensH (n := n) (ι := ι) l
  set R₀ : ℝ := max R 1 with hR₀
  have hR₀R₂ : R₀ < R₂ := max_lt hR hR2
  have hR₀pos : 0 < R₀ := lt_max_of_lt_right one_pos
  set R₁ : ℝ := (R₀ + R₂) / 2 with hR₁
  have h1 : R₀ < R₁ := by rw [hR₁]; linarith
  have h2 : R₁ < R₂ := by rw [hR₁]; linarith
  let bump : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨R₀, R₁, hR₀pos, h1⟩
  set η : EuclideanSpace ℝ (Fin n) → ℝ := fun x => bump x with hηdef
  have hη : ContDiff ℝ ∞ η := bump.contDiff
  have hη0 : ∀ x, x ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) R₁ → η x = 0 := by
    intro x hx
    have : x ∉ Function.support η := by
      rw [hηdef, bump.support_eq]
      exact fun hm => hx (ball_subset_closedBall hm)
    simpa using this
  have hη1 : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀, η x = 1 :=
    fun x hx => bump.one_of_mem_closedBall hx
  have hηn : ∀ x, 0 ≤ η x := fun x => bump.nonneg
  have hηl : ∀ x, η x ≤ 1 := fun x => bump.le_one
  have hKB : closedBall (0 : EuclideanSpace ℝ (Fin n)) R₁ ⊆ ball 0 R₂ := closedBall_subset_ball h2
  obtain ⟨κ, hκc, hκ⟩ := hσ.inv
  set h : M → ℝ := ec_ext (ball 0 R₂) σ η κ with hh
  have hhs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ h :=
    ec_contMDiff_ext (ide n) hσ (isCompact_closedBall _ _) hKB hη hη0 hκc hκ
  have hσx : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R₂, h (σ x) = η x := by
    intro x hx
    rw [hh, ec_ext_of_mem ⟨x, hx, rfl⟩, hκ x hx]
  have hh0 : ∀ p, 0 ≤ h p := by
    intro p
    by_cases hp : p ∈ σ '' ball 0 R₂
    · rw [hh, ec_ext_of_mem hp]; exact hηn _
    · rw [hh, ec_ext_of_notMem hp]
  have hh1 : ∀ p, h p ≤ 1 := by
    intro p
    by_cases hp : p ∈ σ '' ball 0 R₂
    · rw [hh, ec_ext_of_mem hp]; exact hηl _
    · rw [hh, ec_ext_of_notMem hp]; exact zero_le_one
  have hsupp : tsupport h ⊆ σ '' ball 0 R₂ := by
    have hKc : IsClosed (σ '' closedBall (0 : EuclideanSpace ℝ (Fin n)) R₁) :=
      ((isCompact_closedBall _ _).image_of_continuousOn (hσ.cont.mono hKB)).isClosed
    have hsub : Function.support h ⊆ σ '' closedBall (0 : EuclideanSpace ℝ (Fin n)) R₁ := by
      intro p hp
      by_cases hpB : p ∈ σ '' ball 0 R₂
      · obtain ⟨x, hx, rfl⟩ := hpB
        refine ⟨x, ?_, rfl⟩
        by_contra hxK
        apply hp
        rw [hσx x hx]; exact hη0 x hxK
      · exact absurd (by rw [hh, ec_ext_of_notMem hpB]) (Function.mem_support.1 hp)
    exact (closure_minimal hsub hKc).trans (Set.image_mono hKB)
  have hcont : ContinuousOn (densAtAK A (fun d X => eDensH d X l) F σ) (ball 0 R₂) :=
    continuousOn_densAtAK hnd hA hF hσ
  have hfc : ContinuousOn (fun x => η x * densAtAK A (fun d X => eDensH d X l) F σ x) (ball 0 R₂) :=
    hη.continuous.continuousOn.mul hcont
  have hfi : IntegrableOn (fun x => η x * densAtAK A (fun d X => eDensH d X l) F σ x) (ball 0 R₂) :=
    im_integrableOn_of_vanish isOpen_ball hfc (isCompact_closedBall _ _) hKB
      (fun y _ hy => by rw [hη0 y hy, zero_mul])
  have hint : energyAK atlas A l F h =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R₂, η x * densAtAK A (fun d X => eDensH d X l) F σ x := by
    unfold energyAK
    rw [intAK_eq_param atlas hnd hA hF hhs hσ hsupp]
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    rw [hσx x hx]
  have hmono : energyAK atlas A l F h ≤ energyAK atlas A l F (fun _ => 1) := by
    let g : Bool → M → ℝ := fun b => match b with
      | true => h
      | false => fun p => 1 - h p
    have hg : ∀ b ∈ (Finset.univ : Finset Bool),
        ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ (g b) := by
      intro b _
      cases b
      · exact contMDiff_const.sub hhs
      · exact hhs
    have hsum := intAK_densOf_sum atlas hnd hA hF (Finset.univ : Finset Bool) g hg
    have hfun : (fun p => ∑ b ∈ (Finset.univ : Finset Bool), g b p) = fun _ => (1 : ℝ) := by
      funext p
      simp [g, Fintype.sum_bool]
    rw [hfun] at hsum
    have hnn : 0 ≤ energyAK atlas A l F (fun p => 1 - h p) :=
      energyAK_nonneg atlas hA hF l fun p => sub_nonneg.2 (hh1 p)
    have : energyAK atlas A l F (fun _ => 1) = energyAK atlas A l F h +
        energyAK atlas A l F (fun p => 1 - h p) := by
      unfold energyAK
      rw [hsum]
      simp [g, Fintype.sum_bool]
    linarith
  have hballR : ball (0 : EuclideanSpace ℝ (Fin n)) R ⊆ ball 0 R₂ := ball_subset_ball hR.le
  calc ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, densAtAK A (fun d X => eDensH d X l) F σ x
      = ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, η x * densAtAK A (fun d X => eDensH d X l) F σ x := by
        refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
        have hxR : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀ :=
          ball_subset_closedBall (ball_subset_ball (le_max_left R 1) hx)
        rw [hη1 x hxR, one_mul]
    _ ≤ ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R₂, η x * densAtAK A (fun d X => eDensH d X l) F σ x :=
        setIntegral_mono_set hfi
          ((ae_restrict_iff' measurableSet_ball).2 (Filter.Eventually.of_forall fun x hx =>
            mul_nonneg (hηn x) (cet_densAtAK_nonneg hA hF hσ hx l)))
          hballR.eventuallyLE
    _ = energyAK atlas A l F h := hint.symm
    _ ≤ energyAK atlas A l F (fun _ => 1) := hmono

/-- **The energy density of a graph piece in the net chart.** -/
theorem pcA_densAtAK_graph_piece [T2Space M] [T2Space N] (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A)
    (hF : IsLagImmAK (n := n) A F) (hr : 0 < r) (D : DarbouxNet n A r) {ε δ : ℝ}
    (hD : IsDarbouxNet D ε δ) {k : Fin D.K} {y₀ : 𝕎} {σ : 𝔼 → M} {φ : 𝔼 → ℝ}
    (hor : ∀ a, y₀ (Sum.inr a) = 0) (hσ : IsParam (ide n) (ball (0 : 𝔼) 5) σ)
    (hsm : ContDiffOn ℝ ∞ φ (ball (0 : 𝔼) 5))
    (hgraph : ∀ x ∈ ball (0 : 𝔼) 5, F (σ x) ∈ (chart (EuclideanSpace ℝ ι) (D.p k)).source ∧
      chart (EuclideanSpace ℝ ι) (D.p k) (F (σ x)) = D.Υ k (y₀ + graphH φ x) ∧
      y₀ + graphH φ x ∈ ball (0 : 𝕎) 10)
    {l N' : ℕ} (hN : l + 3 ≤ N') {x : 𝔼} (hx : x ∈ ball (0 : 𝔼) 5) :
    densAtAK A (fun d X => eDensH d X l) F σ x =
      r ^ n / r ^ (2 * l + 2) * eSymH (D.data k) l
        (jp N' (fun x'' => φ (x'' - hpart y₀)) (x + hpart y₀)) := by
  have hOK : ChartOK (n := n) (D.p k) (D.Υ k) := NetProps.chartOK hD k
  have hd := hD.darboux k
  have hdAK := hd.toIsAK
  have hcpos : 0 < (r ^ 2)⁻¹ := by positivity
  have hAK := hA.isAK (D.p k)
  obtain ⟨hsrc, hchart, hb10⟩ := hgraph x hx
  -- step A: read the density in the net chart
  rw [densAtAK_eq_chart (isNatDensAK_eDensH l) hA hF hσ hx hsrc]
  set X' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι :=
    chart (EuclideanSpace ℝ ι) (D.p k) ∘ F ∘ σ with hX'
  -- Lagrangian immersion on `ball 0 6`
  have hpiece : pieceSet (ι := ι) (ball (0 : EuclideanSpace ℝ (Fin n)) 5) σ F (D.p k) =
      ball (0 : EuclideanSpace ℝ (Fin n)) 5 := by
    ext y
    constructor
    · exact fun hy => hy.1
    · intro hy
      exact ⟨hy, (hgraph y hy).1⟩
  have hLag : IsLagH (A.d (D.p k)) X' (ball (0 : EuclideanSpace ℝ (Fin n)) 5) := by
    have := ia_isLagH_param hF hσ (D.p k)
    rwa [hpiece] at this
  have hXO : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 5, X' y ∈ (chart (EuclideanSpace ℝ ι) (D.p k)).target :=
    fun y hy => (chart (EuclideanSpace ℝ ι) (D.p k)).map_source (hgraph y hy).1
  -- step C: scaling
  have hsc := eDensH_scaleAK hcpos hAK hLag hXO l hx
  -- step D: the graph form
  set Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n) := fun x' => y₀ + graphH φ x' with hY
  have hev : X' =ᶠ[𝓝 x] (D.Υ k ∘ Y) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact (hgraph y hy).2.1
  -- step E: the pullback
  have hd' : IsAK (scaleAK ((r ^ 2)⁻¹) (A.d (D.p k))) (chart (EuclideanSpace ℝ ι) (D.p k)).target :=
    isAK_scaleAK hcpos hAK
  have hpb := (isAK_pullData hd' isOpen_ball hOK.smooth hOK.maps_target
    (fun w hw => hinv_scaledPull hdim hd hw)).2
  have hYsm : ContDiffOn ℝ ∞ Y (ball (0 : EuclideanSpace ℝ (Fin n)) 5) := by
    intro y hy
    have : ContDiffAt ℝ ∞ φ y := hsm.contDiffAt (isOpen_ball.mem_nhds hy)
    exact (pcA_Z_smooth y₀ this).contDiffWithinAt
  have hYO : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 5, Y y ∈ ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10 :=
    fun y hy => (hgraph y hy).2.2
  have hE := eDensH_target hdAK hd' hOK.smooth hOK.maps_target hpb
    (fun w hw => hinv_scaledPull hdim hd hw) isOpen_ball hYsm hYO l hx
  rw [eDensH_congr (d := scaleAK ((r ^ 2)⁻¹) (A.d (D.p k))) hev l, hE] at hsc
  -- step F: the translation and the global extension
  obtain ⟨ψ, hψ, hφψ⟩ := cb_exists_global_eventually isOpen_ball hsm hx
  have hgrad : ∀ᶠ y in 𝓝 x, fderiv ℝ φ y = fderiv ℝ ψ y := by
    exact hφψ.eventually_nhds.mono fun y (hy : φ =ᶠ[𝓝 y] ψ) => hy.fderiv_eq
  have hYψ : Y =ᶠ[𝓝 x] fun x' => y₀ + graphH ψ x' := by
    filter_upwards [hgrad] with y hy
    simp only [hY, graphH, hy]
  have hgx : graphH φ x = graphH ψ x := by
    simp only [graphH, hgrad.self_of_nhds]
  have hxO' : y₀ + graphH ψ x ∈ ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10 := by
    rw [← hgx]; exact hb10
  have hF1 := eDensH_shift_graphH hd hψ y₀ hor l hN hxO'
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



/-- **Transfer of the global energy to a graph piece over `ball 0 5`.** -/
theorem pcA_piece_energy [T2Space M] [CompactSpace M] [T2Space N]
    (atlas : IntAtlas (E := 𝔼) M) (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A)
    (hF : IsLagImmAK (n := n) A F) (hr : 0 < r) (D : DarbouxNet n A r) {ε δ : ℝ}
    (hD : IsDarbouxNet D ε δ) {k : Fin D.K} {y₀ : 𝕎} {σ : 𝔼 → M} {φ : 𝔼 → ℝ}
    (hh8 : ‖hpartS y₀‖ ≤ 1 / 8) (hor : ∀ a, y₀ (Sum.inr a) = 0)
    (hσ : IsParam (ide n) (ball (0 : 𝔼) 5) σ) (hsm0 : ContDiffOn ℝ ∞ φ (ball (0 : 𝔼) 5))
    (hgraph : ∀ x ∈ ball (0 : 𝔼) 5, F (σ x) ∈ (chart (EuclideanSpace ℝ ι) (D.p k)).source ∧
      chart (EuclideanSpace ℝ ι) (D.p k) (F (σ x)) = D.Υ k (y₀ + graphH φ x) ∧
      y₀ + graphH φ x ∈ ball (0 : 𝕎) 10) :
    ∃ ψ : 𝔼 → ℝ, ContDiff ℝ ∞ ψ ∧
      (∀ x ∈ ball (0 : 𝔼) (9 / 2), (fun w => φ (w - hpartS y₀)) =ᶠ[𝓝 x] ψ) ∧
      ∀ l N'' : ℕ, l + 3 ≤ N'' →
        ∫ x in ball (0 : 𝔼) (7 / 2), eSymH (D.data k) l (jp N'' ψ x) ≤
          r ^ (2 * l + 2) / r ^ n * energyAK atlas A l F (fun _ => 1) := by
  have hsm : ContDiffOn ℝ ∞ (fun w => φ (w - hpartS y₀)) (ball (hpartS y₀) 5) := by
    refine hsm0.comp (contDiff_id.sub contDiff_const).contDiffOn (fun w hw => ?_)
    rw [mem_ball, dist_eq_norm] at hw
    simpa using hw
  have hsub : closedBall (0 : 𝔼) (9 / 2) ⊆ ball (hpartS y₀) 5 := by
    intro w hw
    rw [mem_ball, dist_eq_norm]
    have : ‖w‖ ≤ 9 / 2 := by simpa using hw
    calc ‖w - hpartS y₀‖ ≤ ‖w‖ + ‖hpartS y₀‖ := norm_sub_le _ _
      _ < 5 := by linarith
  obtain ⟨R', hR', ψ, hψ, -, hψφ⟩ := exists_global_of_contDiffOn isOpen_ball (R := 9 / 2) (by norm_num) hsub hsm
  have hev : ∀ x ∈ ball (0 : 𝔼) (9 / 2), (fun w => φ (w - hpartS y₀)) =ᶠ[𝓝 x] ψ := by
    intro x hx
    filter_upwards [isOpen_ball.mem_nhds (ball_subset_ball hR'.le hx)] with y hy using (hψφ y hy).symm
  refine ⟨ψ, hψ, hev, fun l N'' hN => ?_⟩
  have hr0 : r ≠ 0 := hr.ne'
  have hc0 : 0 ≤ r ^ (2 * l + 2) / r ^ n := by positivity
  have key : ∀ X : ℝ, r ^ (2 * l + 2) / r ^ n * (r ^ n / r ^ (2 * l + 2) * X) = X := fun X => by
    field_simp
  have hcongr : ∫ x in ball (0 : 𝔼) (7 / 2), eSymH (D.data k) l (jp N'' ψ x) =
      ∫ x in ball (0 : 𝔼) (7 / 2), eSymH (D.data k) l (jp N'' (fun w => φ (w - hpartS y₀)) x) := by
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    rw [← cb_jp_congr N'' (hev x (ball_subset_ball (by norm_num) hx))]
  have htr : ∫ x in ball (0 : 𝔼) (7 / 2), eSymH (D.data k) l (jp N'' (fun w => φ (w - hpartS y₀)) x) =
      ∫ x in (fun x : 𝔼 => x + hpartS y₀) ⁻¹' ball (0 : 𝔼) (7 / 2),
        eSymH (D.data k) l (jp N'' (fun w => φ (w - hpartS y₀)) (x + hpartS y₀)) :=
    ((measurePreserving_add_right volume (hpartS y₀)).setIntegral_preimage_emb
      (MeasurableEquiv.addRight (hpartS y₀)).measurableEmbedding
      (fun y => eSymH (D.data k) l (jp N'' (fun w => φ (w - hpartS y₀)) y)) (ball (0 : 𝔼) (7 / 2))).symm
  have hS : (fun x : 𝔼 => x + hpartS y₀) ⁻¹' ball (0 : 𝔼) (7 / 2) ⊆ ball 0 4 := by
    intro x hx
    rw [mem_preimage, mem_ball_zero_iff] at hx
    rw [mem_ball_zero_iff]
    calc ‖x‖ = ‖x + hpartS y₀ - hpartS y₀‖ := by simp
      _ ≤ ‖x + hpartS y₀‖ + ‖hpartS y₀‖ := norm_sub_le _ _
      _ < 4 := by linarith
  have hpt : ∀ x ∈ ball (0 : 𝔼) 5, eSymH (D.data k) l
      (jp N'' (fun w => φ (w - hpartS y₀)) (x + hpartS y₀)) =
      r ^ (2 * l + 2) / r ^ n * densAtAK A (fun d X => eDensH d X l) F σ x := by
    intro x hx
    have := pcA_densAtAK_graph_piece hdim hA hF hr D hD hor hσ hsm0 hgraph hN hx
    rw [show hpartS y₀ = hpart y₀ from rfl, this]
    exact (key _).symm
  have hIn : IntegrableOn (densAtAK A (fun d X => eDensH d X l) F σ) (ball (0 : 𝔼) 4) :=
    (((continuousOn_densAtAK (isNatDensAK_eDensH l) hA hF hσ).mono
      (closedBall_subset_ball (by norm_num))).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  calc ∫ x in ball (0 : 𝔼) (7 / 2), eSymH (D.data k) l (jp N'' ψ x)
      = _ := hcongr
    _ = _ := htr
    _ = ∫ x in (fun x : 𝔼 => x + hpartS y₀) ⁻¹' ball (0 : 𝔼) (7 / 2),
          r ^ (2 * l + 2) / r ^ n * densAtAK A (fun d X => eDensH d X l) F σ x :=
        setIntegral_congr_fun (measurableSet_ball.preimage (measurable_id.add_const _)) fun x hx =>
          hpt x (ball_subset_ball (by norm_num) (hS hx))
    _ = r ^ (2 * l + 2) / r ^ n *
          ∫ x in (fun x : 𝔼 => x + hpartS y₀) ⁻¹' ball (0 : 𝔼) (7 / 2),
            densAtAK A (fun d X => eDensH d X l) F σ x := integral_const_mul _ _
    _ ≤ r ^ (2 * l + 2) / r ^ n *
          ∫ x in ball (0 : 𝔼) 4, densAtAK A (fun d X => eDensH d X l) F σ x := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hIn ?_ hS.eventuallyLE) hc0
        exact (ae_restrict_iff' measurableSet_ball).2 (Filter.Eventually.of_forall fun x hx =>
          cet_densAtAK_nonneg hA hF hσ (ball_subset_ball (by norm_num) hx) l)
    _ ≤ r ^ (2 * l + 2) / r ^ n * energyAK atlas A l F (fun _ => 1) :=
        mul_le_mul_of_nonneg_left (pcA_integral_densAtAK_le_energyAK atlas hA hF
          (by norm_num : (1 : ℝ) < 5) hσ (R := 4) (by norm_num) l) hc0

/-- Admissibility of the jets of the extension of a normalized graph piece over `ball 0 5` (copy of `gk_adm`). -/
theorem pcA_adm {φ : 𝔼 → ℝ} {h : 𝔼} (hh : ‖h‖ ≤ 1 / 8) (hφ : ContDiffOn ℝ ∞ φ (ball (0 : 𝔼) 5))
    (hφ0 : φ 0 = 0) (hg : ∀ x ∈ ball (0 : 𝔼) 5, ‖gradE φ x‖ ≤ 1 / 2)
    (hj2 : ∀ x ∈ ball (0 : 𝔼) 5, ‖jet 2 φ x‖ ≤ 1) (hj3 : ∀ x ∈ ball (0 : 𝔼) 5, ‖jet 3 φ x‖ ≤ 1)
    {ψ : 𝔼 → ℝ} (hev : ∀ x ∈ ball (0 : 𝔼) (9 / 2), (fun w => φ (w - h)) =ᶠ[𝓝 x] ψ) {N' : ℕ}
    (hN : 3 ≤ N') : ∀ x ∈ ball (0 : 𝔼) (9 / 2), jp N' ψ x ∈ admSetH n N' (KcetH n) 4 := by
  intro x hx
  rw [← cb_jp_congr N' (hev x hx)]
  have hx5 : ‖x‖ < 9 / 2 := by simpa using hx
  have hz6 : x - h ∈ ball (0 : 𝔼) 5 := by
    rw [mem_ball_zero_iff]
    calc ‖x - h‖ ≤ ‖x‖ + ‖h‖ := norm_sub_le _ _
      _ < 5 := by linarith
  have hj : ∀ m', jet m' (fun w => φ (w - h)) x = jet m' φ (x - h) := fun m' => by
    have := cet_jet_shift_sub φ h m' (x - h)
    rwa [sub_add_cancel] at this
  have hg1 : ‖jet 1 φ (x - h)‖ ≤ 1 := by
    rw [cb_norm_jet_one]; linarith [hg _ hz6]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [lowH_jp_fst]; linarith
  · show ‖(lowH (jp N' (fun w => φ (w - h)) x) : QH n).2.1‖ ≤ 1
    rw [lowH_jp_one hN, hj]; exact hg1
  · show ‖(lowH (jp N' (fun w => φ (w - h)) x) : QH n).2.2.1‖ ≤ 1
    rw [lowH_jp_two hN, hj]; exact hj2 _ hz6
  · show ‖(lowH (jp N' (fun w => φ (w - h)) x) : QH n).2.2.2‖ ≤ 1
    rw [lowH_jp_three hN, hj]; exact hj3 _ hz6
  · show ‖jet 0 (fun w => φ (w - h)) x‖ ≤ 4
    rw [hj, norm_jet_zero, Real.norm_eq_abs]
    have hb : ∀ y ∈ ball (0 : 𝔼) 5, ‖fderiv ℝ φ y‖ ≤ 1 / 2 := fun y hy =>
      (cb_norm_fderiv_le _ _).trans (hg y hy)
    have hd' : ∀ y ∈ ball (0 : 𝔼) 5, DifferentiableAt ℝ φ y := fun y hy =>
      ((hφ.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp))
    have := (convex_ball (0 : 𝔼) 5).norm_image_sub_le_of_norm_fderiv_le hd' hb
      (mem_ball_self (by norm_num)) hz6
    rw [hφ0, sub_zero, sub_zero, Real.norm_eq_abs] at this
    have hzn : ‖x - h‖ < 5 := by simpa using hz6
    nlinarith [norm_nonneg (x - h)]

end Piece

/-- info: 'CWFlow.AK.pcA_piece_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.pcA_piece_energy

/-- info: 'CWFlow.AK.pcA_adm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.pcA_adm

end CWFlow.AK
