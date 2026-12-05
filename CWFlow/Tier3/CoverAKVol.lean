import CWFlow.Tier3.GraphChartAK
import CWFlow.Tier3.GraphBridgeH
import CWFlow.Extension.ChartBounds

/-!
# Volume density of a graph chart is bounded below (P14h, part 2)

`exists_vol_lowerAK`: for a net chart `k` and slope `c₀`, there is `c > 0` such that for every immersion `F`
and every graph chart `(σ, φ)` of `F` in the net chart `Υ_k`, `densAtAK A volH F σ x ≥ c` on `ball 0 6`.
The proof reads `volH` in `Υ_k` (`densAtAK_eq_chart`, `gH_target`), replaces `φ` by a global
smooth function agreeing near `x` and applies the compactness bound `exists_volQ_bounds` to the jet point
`(x + y₀ʰ, jet 1, jet 2, 0)`.

Note: `CWFlow.Tier3.EllipticH` and `CWFlow.Tier3.ImmTensorsAKScale` both declare `CWFlow.AK.gNormSq_smul`, so they cannot be
imported together; the short compactness lemma `exists_volQ_bounds` is therefore reproved here (`exists_volQ_bounds'`).
-/

open Set Function Metric Filter
open scoped ContDiff Matrix Topology Manifold RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

open CWFlow.Extension

section Vol

variable {n : ℕ}

theorem graphH_sq_norm (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖graphH φ x‖ ^ 2 = ‖x‖ ^ 2 + ‖gradE φ x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_sum_type]
  simp [graphH, gradE, ebn, eb]

/-- The horizontal part of a point of `ℝ^{2n}`. -/
def hpart (y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun a => y (Sum.inl a))

theorem norm_hpart_le (y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : ‖hpart y‖ ≤ ‖y‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  simp only [hpart, PiLp.toLp_apply]
  have : 0 ≤ ∑ a : Fin n, ‖y (Sum.inr a)‖ ^ 2 := Finset.sum_nonneg fun a _ => by positivity
  linarith

theorem norm_wPt_sq (q : QH n) : ‖wPt q‖ ^ 2 = ‖q.1‖ ^ 2 + ‖q.2.1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  congr 1
  simp only [wPt, PiLp.toLp_apply, Sum.elim_inl, Sum.elim_inr, Real.norm_eq_abs, sq_abs]
  rw [PiLp.norm_sq_eq_of_L2]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)).symm _ _ fun a => ?_
  have : (Equiv.funUnique (Fin 1) (Fin n)).symm a = ![a] := by
    funext i; fin_cases i; rfl
  rw [this]
  simp

theorem wPt_shift (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (y₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (hy₀ : ∀ a, y₀ (Sum.inr a) = 0) (x : EuclideanSpace ℝ (Fin n)) :
    wPt ((x + hpart y₀, (CWFlow.Interp.jet 1 ψ x, (CWFlow.Interp.jet 2 ψ x, 0))) : QH n) =
      y₀ + graphH ψ x := by
  ext (a | a)
  · simp [wPt, hpart, graphH]; ring
  · simp [wPt, graphH, hy₀ a, jet_one_apply']

theorem volH_shift_graphH (d : AKData (Fin n ⊕ Fin n)) {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (y₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (hy₀ : ∀ a, y₀ (Sum.inr a) = 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    volH d (fun x' => y₀ + graphH ψ x') x =
      volQ d ((x + hpart y₀, (CWFlow.Interp.jet 1 ψ x, (CWFlow.Interp.jet 2 ψ x, 0))) : QH n) := by
  have hg : gH d (fun x' => y₀ + graphH ψ x') x =
      gQ d ((x + hpart y₀, (CWFlow.Interp.jet 1 ψ x, (CWFlow.Interp.jet 2 ψ x, 0))) : QH n) := by
    ext a b
    simp only [gH, gQ, wPt_shift ψ y₀ hy₀ x]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hd : ∀ a i, dXi (fun x' => y₀ + graphH ψ x') x a i =
        dXq ((x + hpart y₀, (CWFlow.Interp.jet 1 ψ x, (CWFlow.Interp.jet 2 ψ x, 0))) : QH n) a i := by
      intro a i
      have h1 : dXi (fun x' => y₀ + graphH ψ x') x a = dXi (graphH ψ) x a := by
        funext i
        unfold dXi
        rw [fderiv_const_add]
      have h2 := dXq_lowH_jp (N := 3) le_rfl hψ x a
      rw [h1, congrFun h2 i]
      unfold dXq
      rw [lowH_jp_two le_rfl]
    rw [hd a i, hd b j]
  unfold volH volQ
  rw [hg]

theorem exists_volQ_bounds' {d : AKData (Fin n ⊕ Fin n)} {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}
    (hd : IsAK d O) {K : Set (QH n)} (hK : IsCompact K) (hKU : K ⊆ UH n O) :
    ∃ c : ℝ, 0 < c ∧ ∀ q ∈ K, c⁻¹ ≤ volQ d q ∧ volQ d q ≤ c := by
  have hc0 : ContinuousOn (fun q : QH n => volQ d q) (UH n O) :=
    fun _ hq => (cdAt_vol hd hq).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun q : QH n => volQ d q) K := hc0.mono hKU
  have hp : ∀ q ∈ K, (0 : ℝ) < volQ d q := fun q hq =>
    Real.sqrt_pos.2 (gQ_posDef hd (hKU hq)).det_pos
  obtain ⟨a, ha0, ha⟩ := hK.exists_forall_le' hc hp
  obtain ⟨b, hb⟩ := (hK.image_of_continuousOn hc).bddAbove
  have hcpos : 0 < max a⁻¹ (max b 1) := lt_of_lt_of_le (inv_pos.2 ha0) (le_max_left _ _)
  refine ⟨max a⁻¹ (max b 1), hcpos, fun q hq => ⟨?_, ?_⟩⟩
  · have h1 : (max a⁻¹ (max b 1))⁻¹ ≤ a := by
      rw [inv_le_comm₀ hcpos ha0]
      exact le_max_left _ _
    exact h1.trans (ha q hq)
  · exact (hb ⟨q, hq, rfl⟩).trans ((le_max_left b 1).trans (le_max_right _ _))

end Vol

section Main

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
  {A : AKMfd ι N} {r : ℝ}

theorem contDiff_graphH {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (graphH ψ) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  exact gr_contDiff_graph (m := ∞) (by simpa using hψ.contDiffAt)

/-- **The volume density of a graph chart is bounded below**, uniformly in the immersion and the chart. -/
theorem exists_vol_lowerAK (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) (D : DarbouxNet n A r)
    {ε δ : ℝ} (hD : IsDarbouxNet D ε δ) (k : Fin D.K) {c₀ : ℝ} (hc₀ : 0 < c₀) (hδ : 0 ≤ δ)
    (hb : δ + 6 * c₀ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {F : M → N}, IsLagImmAK (n := n) A F →
      ∀ {p : M} {y₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)} {σ : EuclideanSpace ℝ (Fin n) → M}
        {φ : EuclideanSpace ℝ (Fin n) → ℝ}, IsGraphChartAK D k F c₀ δ p y₀ σ φ →
        ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6,
          c ≤ densAtAK A (fun d X => volH d X) F σ x := by
  classical
  have hdar := hD.darboux k
  have hOK := NetProps.chartOK hD k
  have hinv : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10,
      ∃ B : Matrix (Fin n ⊕ Fin n) ι ℝ, B * jacW (D.Υ k) w = 1 ∧ jacW (D.Υ k) w * B = 1 :=
    fun w hw => hinv_scaledPull (n := n) hdim hdar hw
  obtain ⟨hd1, hpb⟩ := isAK_pullData (hA.isAK (D.p k)) (isOpen_ball) hOK.smooth hOK.maps_target hinv
  let K : Set (QH n) := {q | ‖q.1‖ ≤ 8 ∧ ‖q.2.1‖ ≤ 1 ∧ ‖q.2.2.1‖ ≤ c₀ ∧ q.2.2.2 = 0}
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · refine IsClosed.inter (isClosed_le (continuous_norm.comp continuous_fst) continuous_const)
        (IsClosed.inter (isClosed_le (continuous_norm.comp (continuous_fst.comp continuous_snd))
          continuous_const) (IsClosed.inter (isClosed_le (continuous_norm.comp
          (continuous_fst.comp (continuous_snd.comp continuous_snd))) continuous_const)
          (isClosed_eq (continuous_snd.comp (continuous_snd.comp continuous_snd)) continuous_const)))
    · refine (Metric.isBounded_closedBall (x := (0 : QH n)) (r := max 8 (max 1 c₀))).subset ?_
      rintro q ⟨h1, h2, h3, h4⟩
      simp only [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact h1.trans (le_max_left _ _)
      · exact h2.trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact h3.trans ((le_max_right _ _).trans (le_max_right _ _))
      · rw [h4, norm_zero]; exact (by norm_num : (0:ℝ) ≤ 8).trans (le_max_left _ _)
  have hKU : K ⊆ UH n (ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10) := by
    rintro q ⟨h1, h2, -, -⟩
    show wPt q ∈ ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10
    rw [mem_ball_zero_iff]
    have := norm_wPt_sq q
    nlinarith [norm_nonneg (wPt q), norm_nonneg q.1, norm_nonneg q.2.1]
  obtain ⟨c, hc, hcb⟩ := exists_volQ_bounds' hd1 hKc hKU
  refine ⟨c⁻¹, inv_pos.2 hc, ?_⟩
  intro F hF p y₀ σ φ hch x hx
  have hδ1 : δ < 1 := by linarith
  obtain ⟨hsrc, hchart, hball, hG, hhor, hjet, hgrad⟩ := hch.graph x hx
  obtain ⟨ψ, hψ, hev⟩ := cb_exists_global_eventually (isOpen_ball) hch.smooth hx
  have hevn := hev.eventuallyEq_nhds
  have hev6 : ∀ᶠ x' in 𝓝 x, x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 6 := isOpen_ball.mem_nhds hx
  have hgψ : graphH ψ x = graphH φ x := by
    unfold graphH; rw [hev.symm.fderiv_eq]
  have hgψ' : ∀ᶠ x' in 𝓝 x, graphH φ x' = graphH ψ x' := by
    filter_upwards [hevn] with x' h
    unfold graphH; rw [h.fderiv_eq]
  have e1 := densAtAK_eq_chart isNatDensAK_volH hA hF hch.param hx hsrc
  have hX1 : (chart (EuclideanSpace ℝ ι) (D.p k) ∘ F ∘ σ) =ᶠ[𝓝 x]
      (D.Υ k ∘ fun x' => y₀ + graphH ψ x') := by
    filter_upwards [hev6, hgψ'] with x' h6 hg
    simp only [Function.comp]
    rw [(hch.graph x' h6).2.1, hg]
  have hYc : Continuous fun x' : EuclideanSpace ℝ (Fin n) => y₀ + graphH ψ x' :=
    continuous_const.add (contDiff_graphH hψ).continuous
  have hΩo : IsOpen {x' | y₀ + graphH ψ x' ∈ ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10} :=
    isOpen_ball.preimage hYc
  have hxΩ : x ∈ {x' | y₀ + graphH ψ x' ∈ ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10} := by
    change y₀ + graphH ψ x ∈ ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10
    rw [hgψ]; exact hball
  have e4 : volH (A.d (D.p k)) (D.Υ k ∘ fun x' => y₀ + graphH ψ x') x =
      volH (pullData (A.d (D.p k)) (D.Υ k)) (fun x' => y₀ + graphH ψ x') x := by
    unfold volH
    rw [gH_target isOpen_ball hOK.smooth hpb hΩo
      ((contDiff_const.add (contDiff_graphH hψ)).contDiffOn) (fun x' hx' => hx') hxΩ]
  rw [e1, volH_congr hX1, e4, volH_shift_graphH _ hψ y₀ hch.hor x]
  refine (hcb _ ?_).1
  · -- the jet point lies in `K`
    have hy₀h : ‖hpart y₀‖ ≤ ‖y₀‖ := norm_hpart_le y₀
    have hx6 : ‖x‖ < 6 := by simpa using hx
    have hj1 : ‖CWFlow.Interp.jet 1 ψ x‖ ≤ 1 := by
      rw [cb_norm_jet_one]
      have : gradE ψ x = gradE φ x := by unfold gradE; rw [hev.symm.fderiv_eq]
      rw [this]; linarith
    have hj2 : ‖CWFlow.Interp.jet 2 ψ x‖ ≤ c₀ := by
      have : CWFlow.Interp.jet 2 ψ x = CWFlow.Interp.jet 2 φ x :=
        (CWFlow.Interp.jet_congr_of_eventuallyEq hev 2).symm
      rw [this]; exact hjet
    refine ⟨?_, hj1, hj2, rfl⟩
    show ‖x + hpart y₀‖ ≤ 8
    calc ‖x + hpart y₀‖ ≤ ‖x‖ + ‖hpart y₀‖ := norm_add_le _ _
      _ ≤ 8 := by linarith [hch.norm_lt]

end Main

/-- info: 'CWFlow.AK.exists_vol_lowerAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_vol_lowerAK

end CWFlow.AK
