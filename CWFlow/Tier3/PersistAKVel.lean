import CWFlow.Tier3.EnergyBoundAK
import CWFlow.Tier3.SeamCheckAK
import CWFlow.Tier3.GraphJet3AK
import CWFlow.Tier3.NetTransitionAK8
import CWFlow.Tier3.PersistAKAbs

/-!
# The velocity of a flow in a net chart is uniformly bounded (P14l-a, part 1)

Almost Kähler version of `exists_const_vel_bound`.  Let `Φ` be a flow (`IsFlowAKM`) with `|A| ≤ K` and
energies `≤ B`, `σ` a parametrization of `ball 0 6`, `Y_k = Yfam Φ σ (D.p k) (D.Υ k)` its lift to the net chart `k`
(defined on `GoodSet`).  If `(s, y) ∈ GoodSet` and `‖Y_k (s, y)‖ ≤ 8` then
`‖∂ₜ Y_k (s, y)‖ ≤ C` and `‖D_y ∂ₜ Y_k (s, y) v‖ ≤ C ‖D_y Y_k (s, y) v‖` with `C` depending only on the net,
the constants and `B` (`psA_vel_bound`).

The bound is proved in the net chart `k'` of a graph chart of `Φ s` centred at `σ y` (`graph_chart_at3`,
`exists_const_vel_boundAK`) and transported to the chart `k` by the transition `netT` (`net_transition_bound8`).
-/

open Set Function Metric TopologicalSpace
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Matrix Topology Manifold RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

section Aux

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
  {A : AKMfd ι N} {Φ : ℝ → M → N} {I : Set ℝ}
  {B : Set (EuclideanSpace ℝ (Fin n))} {σ : EuclideanSpace ℝ (Fin n) → M}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

theorem psA_Y_spec {p : N} {Υ : 𝕎 → 𝕍} {s : ℝ} {y : 𝔼} (h : (s, y) ∈ GoodSet I B Φ σ p Υ) :
    Φ s (σ y) ∈ (chart (EuclideanSpace ℝ ι) p).source ∧ Yfam Φ σ p Υ (s, y) ∈ ball (0 : 𝕎) 10 ∧
    Υ (Yfam Φ σ p Υ (s, y)) = chart (EuclideanSpace ℝ ι) p (Φ s (σ y)) ∧
    (chart (EuclideanSpace ℝ ι) p).symm (Υ (Yfam Φ σ p Υ (s, y))) = Φ s (σ y) := by
  have hsrc : Φ s (σ y) ∈ (chart (EuclideanSpace ℝ ι) p).source := h.1.2
  have himg : chart (EuclideanSpace ℝ ι) p (Φ s (σ y)) ∈ Υ '' ball (0 : 𝕎) 10 := h.2
  have h1 := Function.invFunOn_pos himg
  have e : Yfam Φ σ p Υ (s, y) = invFunOn Υ (ball (0 : 𝕎) 10) (chart (EuclideanSpace ℝ ι) p (Φ s (σ y))) := rfl
  rw [e]
  refine ⟨hsrc, h1.1, h1.2, ?_⟩
  rw [h1.2]
  exact (chart (EuclideanSpace ℝ ι) p).left_inv hsrc

theorem psA_norm_lt {p : N} {Υ : 𝕎 → 𝕍} {s : ℝ} {y : 𝔼} (h : (s, y) ∈ GoodSet I B Φ σ p Υ) :
    ‖Yfam Φ σ p Υ (s, y)‖ < 10 := mem_ball_zero_iff.1 (psA_Y_spec h).2.1

theorem psA_Y_eq_netT {r : ℝ} (D : DarbouxNet n A r) {k k' : Fin D.K} {s : ℝ} {y : 𝔼}
    (h : (s, y) ∈ GoodSet I B Φ σ (D.p k') (D.Υ k')) :
    Yfam Φ σ (D.p k) (D.Υ k) (s, y) = netT D k' k (Yfam Φ σ (D.p k') (D.Υ k') (s, y)) := by
  have h3 := (psA_Y_spec h).2.2.2
  unfold netT
  rw [h3]
  rfl

theorem psA_hasDerivAt_W {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : ℝ × 𝔼 → V}
    {S : Set (ℝ × 𝔼)} (hS : IsOpen S) (hY : ContDiffOn ℝ ∞ Y S) {s : ℝ} {y : 𝔼} (hp : (s, y) ∈ S) :
    HasDerivAt (fun s' => Y (s', y)) (fderiv ℝ Y (s, y) ((1 : ℝ), (0 : 𝔼))) s := by
  have hl : HasDerivAt (fun s' : ℝ => ((s', y) : ℝ × 𝔼)) (((1 : ℝ), (0 : 𝔼)) : ℝ × 𝔼) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s y)
  have hat : ContDiffAt ℝ ∞ Y (s, y) := hY.contDiffAt (hS.mem_nhds hp)
  exact (hat.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hl

theorem psA_differentiableAt_W {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : ℝ × 𝔼 → V}
    {S : Set (ℝ × 𝔼)} (hS : IsOpen S) (hY : ContDiffOn ℝ ∞ Y S) {s : ℝ} {y : 𝔼} (hp : (s, y) ∈ S) :
    DifferentiableAt ℝ (fun y' => fderiv ℝ Y (s, y') ((1 : ℝ), (0 : 𝔼))) y := by
  have hg : ContDiffAt ℝ ∞ (fderiv ℝ Y) (s, y) :=
    (hY.contDiffAt (hS.mem_nhds hp)).fderiv_right (m := ∞) (by simp)
  have hgd : HasFDerivAt (fderiv ℝ Y) (fderiv ℝ (fderiv ℝ Y) (s, y)) (s, y) :=
    (hg.differentiableAt (by simp)).hasFDerivAt
  have hk : HasFDerivAt (fun y' => fderiv ℝ Y (s, y'))
      ((fderiv ℝ (fderiv ℝ Y) (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ 𝔼)) y :=
    hgd.comp y (hasFDerivAt_prodMk_right s y)
  exact ((ContinuousLinearMap.apply ℝ V ((1 : ℝ), (0 : 𝔼))).hasFDerivAt.comp y hk).differentiableAt

end Aux

section Main

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
  {A : AKMfd ι N} {r : ℝ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

/-- **Uniform bound for the velocity of a flow in a net chart.** -/
theorem psA_vel_bound [T2Space M] [CompactSpace M] [T2Space N]
    (atlas : IntAtlas (E := 𝔼) M) (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) (hr : 0 < r)
    (D : DarbouxNet n A r) {ε δ K c₀ : ℝ} (hD : IsDarbouxNet D ε δ) (hε : 0 ≤ ε)
    (hsm : ((n : ℝ) + n) * ε ≤ 1 / 4) (hK0 : 0 ≤ K) (hc₀ : 0 < c₀) (hδ : 0 ≤ δ) (hδ4 : δ ≤ 1 / 4)
    (hδ8 : δ ≤ 1 / 8) (hc₀1 : c₀ ≤ 1 / 100)
    (hcF : (1 + c₀ ^ 2) ^ ((3 : ℝ) / 2) * cFlat n r K ε ≤ 1) (hb : δ + 6 * c₀ < 1)
    (hsmall : (n : ℝ) * δ + 6 * (cFlat n r K ε * (1 + c₀ ^ 2) ^ ((3 : ℝ) / 2)) < c₀)
    (B : ℕ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a T : ℝ} {Φ : ℝ → M → N}, IsFlowAKM (n := n) A (Ioo a T) Φ →
      (∀ t ∈ Ioo a T, ∀ α : M, ∀ q : N, ∀ y ∈ chartDomF (n := n) (ι := ι) (Φ t) α q,
        aNormSqH (A.d q) (chartMap (n := n) (Φ t) α q) y ≤ K ^ 2) →
      (∀ t ∈ Ioo a T, ∀ l, energyAK atlas A l (Φ t) (fun _ => 1) ≤ B l) →
      ∀ {σ : 𝔼 → M}, IsParam (ide n) (ball (0 : 𝔼) 6) σ → ∀ (k : Fin D.K) {s : ℝ}, s ∈ Ioo a T →
      ∀ {y : 𝔼}, y ∈ ball (0 : 𝔼) 6 →
      (s, y) ∈ GoodSet (Ioo a T) (ball (0 : 𝔼) 6) Φ σ (D.p k) (D.Υ k) →
      ‖Yfam Φ σ (D.p k) (D.Υ k) (s, y)‖ ≤ 8 →
      ‖fderiv ℝ (Yfam Φ σ (D.p k) (D.Υ k)) (s, y) ((1 : ℝ), (0 : 𝔼))‖ ≤ C ∧
      ∀ v, ‖fderiv ℝ (fun y' => fderiv ℝ (Yfam Φ σ (D.p k) (D.Υ k)) (s, y') ((1 : ℝ), (0 : 𝔼))) y v‖ ≤
        C * ‖fderiv ℝ (fun y' => Yfam Φ σ (D.p k) (D.Υ k) (s, y')) y v‖ := by
  classical
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = ((r ^ 2)⁻¹) ^ 2 := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκdef]; positivity
  choose R hR0 hR using fun k' : Fin D.K =>
    exists_const_chart_jet_bound_normAK atlas hdim hA hr D hD hc₀1 hδ8 k' B
  choose Cv hCv0 hCv using fun k' : Fin D.K =>
    exists_const_vel_boundAK (M := M) hdim hA hr (netChartOKS_of_isDarbouxNet D hD k')
      (c₀ := c₀) (K₃ := 1) (δ := δ) hc₀1 hδ8 le_rfl (R k')
  choose C₁ C₂ hC12 using fun k k' : Fin D.K => net_transition_bound8 D hD k k'
  obtain ⟨Tm, hTm⟩ : ∃ Tm : Fin D.K → Fin D.K → ℝ, ∀ k k', Tm k k' =
      |C₁ k' k| * (κ * Cv k') + (|C₁ k' k| + |C₂ k' k|) * (κ * Cv k') * (|C₁ k k'| + 1) :=
    ⟨_, fun _ _ => rfl⟩
  have hTm0 : ∀ k k', 0 ≤ Tm k k' := by
    intro k k'
    rw [hTm]
    have : 0 ≤ κ * Cv k' := mul_nonneg hκ.le (hCv0 k')
    positivity
  refine ⟨∑ k : Fin D.K, ∑ k' : Fin D.K, Tm k k', Finset.sum_nonneg fun k _ =>
    Finset.sum_nonneg fun k' _ => hTm0 k k', ?_⟩
  intro a T Φ hΦ hK hE σ hσ k s hs y hy hGood h8
  -- the graph chart of `Φ s` at `σ y`
  obtain ⟨k', y₀', σ', φ', hch', hj3⟩ := graph_chart_at3 hdim hA (hΦ.imm s hs) hr D hD hε hsm hK0
    (hK s hs) hc₀ hδ hb hsmall (σ y)
  have hTle : Tm k k' ≤ ∑ k : Fin D.K, ∑ k' : Fin D.K, Tm k k' :=
    (Finset.single_le_sum (f := fun k' => Tm k k') (fun k' _ => hTm0 k k') (Finset.mem_univ k')).trans
      (Finset.single_le_sum (f := fun k => ∑ k' : Fin D.K, Tm k k')
        (fun k _ => Finset.sum_nonneg fun k' _ => hTm0 k k') (Finset.mem_univ k))
  obtain ⟨hch'', hj3'', hjets⟩ := hR k' (hΦ.imm s hs) (fun l _ => hE s hs l) hch'
    (fun x hx => (hj3 x hx).trans hcF)
  obtain ⟨hvel1, hvel2⟩ := hCv k' (hΦ.imm s hs) hσ hy (graphChartDataS_of_isGraphChartAK hch'')
    hch''.center hj3'' hjets
  have hOK := netChartOKS_of_isDarbouxNet D hD k
  have hOK' := netChartOKS_of_isDarbouxNet D hD k'
  -- the point lies in the chart `k'`
  obtain ⟨hsrc0, hchart0, hball0, -, -, -, hgr0⟩ := hch''.graph 0 (mem_ball_self (by norm_num))
  have hc0 : σ' 0 = σ y := hch''.center
  rw [hc0] at hsrc0 hchart0
  have hGood' : (s, y) ∈ GoodSet (Ioo a T) (ball (0 : 𝔼) 6) Φ σ (D.p k') (D.Υ k') :=
    ⟨⟨⟨hs, hy⟩, hsrc0⟩, ⟨_, hball0, hchart0.symm⟩⟩
  have hY'0 : Yfam Φ σ (D.p k') (D.Υ k') (s, y) = y₀' + graphH (fun x => φ' x - φ' 0) 0 := by
    show invFunOn (D.Υ k') (ball (0 : 𝕎) 10) (chart (EuclideanSpace ℝ ι) (D.p k') (Φ s (σ y))) = _
    rw [hchart0]
    exact invFunOn_apply_image (hD.injOn k') hball0
  have hn4 : ‖Yfam Φ σ (D.p k') (D.Υ k') (s, y)‖ ≤ 8 := by
    rw [hY'0]
    have h1 := pcA_norm_graphH (fun x => φ' x - φ' 0) 0
    have h2 := hch''.norm_lt
    simp only [norm_zero, zero_add] at h1
    calc ‖y₀' + graphH (fun x => φ' x - φ' 0) 0‖ ≤ ‖y₀'‖ + ‖graphH (fun x => φ' x - φ' 0) 0‖ :=
          norm_add_le _ _
      _ ≤ 8 := by linarith
  -- the two charts describe the same point
  have hpt : (chart (EuclideanSpace ℝ ι) (D.p k)).symm (D.Υ k (Yfam Φ σ (D.p k) (D.Υ k) (s, y))) =
      (chart (EuclideanSpace ℝ ι) (D.p k')).symm (D.Υ k' (Yfam Φ σ (D.p k') (D.Υ k') (s, y))) :=
    (psA_Y_spec hGood).2.2.2.trans (psA_Y_spec hGood').2.2.2.symm
  obtain ⟨hTz, hTsm, hDT, hD2T⟩ := hC12 k k' _ _ h8 hn4 hpt
  obtain ⟨hTz', hTsm', hDT', hD2T'⟩ := hC12 k' k _ _ hn4 h8 hpt.symm
  -- notation
  set Yk := Yfam Φ σ (D.p k) (D.Υ k) with hYk
  set Yk' := Yfam Φ σ (D.p k') (D.Υ k') with hYk'
  set S := GoodSet (Ioo a T) (ball (0 : 𝔼) 6) Φ σ (D.p k) (D.Υ k) with hSdef
  set S' := GoodSet (Ioo a T) (ball (0 : 𝔼) 6) Φ σ (D.p k') (D.Υ k') with hS'def
  have hS : IsOpen S := isOpen_GoodSet hΦ hσ hOK
  have hS' : IsOpen S' := isOpen_GoodSet hΦ hσ hOK'
  have hYc : ContDiffOn ℝ ∞ Yk S := cgf_contDiffOn_Y hΦ hσ hOK
  have hYc' : ContDiffOn ℝ ∞ Yk' S' := cgf_contDiffOn_Y hΦ hσ hOK'
  have hnear : ∀ᶠ y' in nhds y, (s, y') ∈ S ∧ (s, y') ∈ S' := by
    have hO : IsOpen {y' : 𝔼 | (s, y') ∈ S ∩ S'} :=
      (hS.inter hS').preimage (continuous_const.prodMk continuous_id)
    exact hO.mem_nhds ⟨hGood, hGood'⟩
  set T := netT D k k' with hTdef
  set T' := netT D k' k with hT'def
  have hsm_near : ∀ y', (s, y') ∈ S → (s, y') ∈ S' → ContDiffAt ℝ ∞ T' (Yk' (s, y')) ∧
      ContDiffAt ℝ ∞ T (Yk (s, y')) := by
    intro y' h1 h2
    have heq : (chart (EuclideanSpace ℝ ι) (D.p k)).symm (D.Υ k (Yk (s, y'))) =
        (chart (EuclideanSpace ℝ ι) (D.p k')).symm (D.Υ k' (Yk' (s, y'))) :=
      (psA_Y_spec h1).2.2.2.trans (psA_Y_spec h2).2.2.2.symm
    exact ⟨(netT_spec D hD k' k (psA_norm_lt h2) (psA_norm_lt h1) heq.symm).2,
      (netT_spec D hD k k' (psA_norm_lt h1) (psA_norm_lt h2) heq).2⟩
  -- slices
  have hXd : HasFDerivAt (fun y' => Yk (s, y')) (fderiv ℝ (fun y' => Yk (s, y')) y) y :=
    (psA_hasFDerivAt_slice hS hYc hGood).differentiableAt.hasFDerivAt
  have hX'd : HasFDerivAt (fun y' => Yk' (s, y')) (fderiv ℝ (fun y' => Yk' (s, y')) y) y :=
    (psA_hasFDerivAt_slice hS' hYc' hGood').differentiableAt.hasFDerivAt
  -- `Yk' = T ∘ Yk` near `(s, y)`; hence the derivatives
  have hXX' : (fun y' => Yk' (s, y')) =ᶠ[nhds y] T ∘ fun y' => Yk (s, y') := by
    have hO : IsOpen {y' : 𝔼 | (s, y') ∈ S} := hS.preimage (continuous_const.prodMk continuous_id)
    filter_upwards [hO.mem_nhds hGood] with y' hy'
    exact psA_Y_eq_netT D (k := k') (k' := k) hy'
  have hTd : HasFDerivAt T (fderiv ℝ T (Yk (s, y))) (Yk (s, y)) :=
    (hTsm.differentiableAt (by simp)).hasFDerivAt
  have hDX' : fderiv ℝ (fun y' => Yk' (s, y')) y =
      (fderiv ℝ T (Yk (s, y))).comp (fderiv ℝ (fun y' => Yk (s, y')) y) :=
    ((hTd.comp y hXd).congr_of_eventuallyEq hXX').fderiv
  have hDXn : ∀ v, ‖fderiv ℝ (fun y' => Yk' (s, y')) y v‖ ≤
      C₁ k k' * ‖fderiv ℝ (fun y' => Yk (s, y')) y v‖ := by
    intro v
    rw [hDX']
    exact ((fderiv ℝ T (Yk (s, y))).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hDT (norm_nonneg _))
  -- the time derivatives
  have hWid : ∀ y', (s, y') ∈ S → (s, y') ∈ S' →
      fderiv ℝ Yk (s, y') ((1 : ℝ), (0 : 𝔼)) =
        fderiv ℝ T' (Yk' (s, y')) (fderiv ℝ Yk' (s, y') ((1 : ℝ), (0 : 𝔼))) := by
    intro y' h1 h2
    have h0 := psA_hasDerivAt_W hS hYc h1
    have h1' := psA_hasDerivAt_W hS' hYc' h2
    have hT'd : HasFDerivAt T' (fderiv ℝ T' (Yk' (s, y'))) (Yk' (s, y')) :=
      ((hsm_near y' h1 h2).1.differentiableAt (by simp)).hasFDerivAt
    have h3 := hT'd.comp_hasDerivAt s h1'
    have hOt : IsOpen {r' : ℝ | (r', y') ∈ S'} := hS'.preimage (continuous_id.prodMk continuous_const)
    have ev : (fun r' => Yk (r', y')) =ᶠ[nhds s] T' ∘ fun r' => Yk' (r', y') := by
      filter_upwards [hOt.mem_nhds h2] with r' hr'
      exact psA_Y_eq_netT D (k := k) (k' := k') hr'
    exact h0.unique (h3.congr_of_eventuallyEq ev)
  have hevW : (fun y' => fderiv ℝ Yk (s, y') ((1 : ℝ), (0 : 𝔼))) =ᶠ[nhds y]
      fun y' => fderiv ℝ T' (Yk' (s, y')) (fderiv ℝ Yk' (s, y') ((1 : ℝ), (0 : 𝔼))) := by
    filter_upwards [hnear] with y' hy'
    exact hWid y' hy'.1 hy'.2
  have hT'2 : HasFDerivAt (fderiv ℝ T') (fderiv ℝ (fderiv ℝ T') (Yk' (s, y))) (Yk' (s, y)) :=
    ((hTsm'.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hc : HasFDerivAt (fun y' => fderiv ℝ T' (Yk' (s, y')))
      ((fderiv ℝ (fderiv ℝ T') (Yk' (s, y))).comp (fderiv ℝ (fun y' => Yk' (s, y')) y)) y :=
    hT'2.comp y hX'd
  have hu : HasFDerivAt (fun y' => fderiv ℝ Yk' (s, y') ((1 : ℝ), (0 : 𝔼)))
      (fderiv ℝ (fun y' => fderiv ℝ Yk' (s, y') ((1 : ℝ), (0 : 𝔼))) y) y :=
    (psA_differentiableAt_W hS' hYc' hGood').hasFDerivAt
  have hcu := hc.clm_apply hu
  have hWd : ∀ v, fderiv ℝ (fun y' => fderiv ℝ Yk (s, y') ((1 : ℝ), (0 : 𝔼))) y v =
      fderiv ℝ T' (Yk' (s, y)) (fderiv ℝ (fun y' => fderiv ℝ Yk' (s, y') ((1 : ℝ), (0 : 𝔼))) y v) +
        fderiv ℝ (fderiv ℝ T') (Yk' (s, y)) (fderiv ℝ (fun y' => Yk' (s, y')) y v)
          (fderiv ℝ Yk' (s, y) ((1 : ℝ), (0 : 𝔼))) := by
    intro v
    rw [hevW.fderiv_eq, hcu.fderiv]
    simp
  -- the bound in the chart `k'`
  have hvelid : ∀ y', (s, y') ∈ S' → fderiv ℝ Yk' (s, y') ((1 : ℝ), (0 : 𝔼)) =
      κ • velH (scPull (n := n) (A.d (D.p k')) r (D.Υ k')) (fun y'' => Yk' (s, y'')) y' := by
    intro y' hy'
    have := (psA_hasDerivAt_W hS' hYc' hy').unique
      (cgf_hasDerivAt_Y hdim hA hΦ hσ hr hOK' hs hy')
    rw [this, hκdef]
  have hW'0 : ‖fderiv ℝ Yk' (s, y) ((1 : ℝ), (0 : 𝔼))‖ ≤ κ * Cv k' := by
    rw [hvelid y hGood', norm_smul, Real.norm_eq_abs, abs_of_pos hκ]
    exact mul_le_mul_of_nonneg_left hvel1 hκ.le
  have hevV : (fun y' => velH (scPull (n := n) (A.d (D.p k')) r (D.Υ k')) (fun y'' => Yk' (s, y'')) y')
      =ᶠ[nhds y] fun y' => κ⁻¹ • fderiv ℝ Yk' (s, y') ((1 : ℝ), (0 : 𝔼)) := by
    have hO : IsOpen {y' : 𝔼 | (s, y') ∈ S'} := hS'.preimage (continuous_const.prodMk continuous_id)
    filter_upwards [hO.mem_nhds hGood'] with y' hy'
    rw [hvelid y' hy', inv_smul_smul₀ hκ.ne']
  have hVd : HasFDerivAt (fun y' => velH (scPull (n := n) (A.d (D.p k')) r (D.Υ k'))
      (fun y'' => Yk' (s, y'')) y')
      (κ⁻¹ • fderiv ℝ (fun y' => fderiv ℝ Yk' (s, y') ((1 : ℝ), (0 : 𝔼))) y) y :=
    (hu.const_smul κ⁻¹).congr_of_eventuallyEq hevV
  have hW'1 : ∀ v, ‖fderiv ℝ (fun y' => fderiv ℝ Yk' (s, y') ((1 : ℝ), (0 : 𝔼))) y v‖ ≤
      κ * Cv k' * ‖fderiv ℝ (fun y' => Yk' (s, y')) y v‖ := by
    intro v
    have h1 : ‖fderiv ℝ (fun y' => velH (scPull (n := n) (A.d (D.p k')) r (D.Υ k')) (fun y'' => Yk' (s, y'')) y') y v‖ ≤ Cv k' * ‖fderiv ℝ (fun y' => Yk' (s, y')) y v‖ := hvel2 v
    rw [hVd.fderiv] at h1
    have h2 : fderiv ℝ (fun y' => fderiv ℝ Yk' (s, y') ((1 : ℝ), (0 : 𝔼))) y v =
        κ • (κ⁻¹ • fderiv ℝ (fun y' => fderiv ℝ Yk' (s, y') ((1 : ℝ), (0 : 𝔼))) y) v := by
      simp [smul_smul, hκ.ne']
    rw [h2, ContinuousLinearMap.smul_apply] at *
    calc ‖κ • κ⁻¹ • fderiv ℝ (fun y' => fderiv ℝ Yk' (s, y') ((1 : ℝ), (0 : 𝔼))) y v‖
        = κ * ‖κ⁻¹ • fderiv ℝ (fun y' => fderiv ℝ Yk' (s, y') ((1 : ℝ), (0 : 𝔼))) y v‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ]
      _ ≤ κ * (Cv k' * ‖fderiv ℝ (fun y' => Yk' (s, y')) y v‖) :=
          mul_le_mul_of_nonneg_left h1 hκ.le
      _ = κ * Cv k' * ‖fderiv ℝ (fun y' => Yk' (s, y')) y v‖ := by ring
  -- conclusion
  have hw1 : 0 ≤ κ * Cv k' := mul_nonneg hκ.le (hCv0 k')
  have hC1' : 0 ≤ C₁ k' k := (norm_nonneg _).trans hDT'
  have hC1 : 0 ≤ C₁ k k' := (norm_nonneg _).trans hDT
  have hC2' : 0 ≤ C₂ k' k := le_trans (ContinuousLinearMap.opNorm_nonneg _) hD2T'
  constructor
  · rw [hWid y hGood hGood']
    have : ‖fderiv ℝ T' (Yk' (s, y)) (fderiv ℝ Yk' (s, y) ((1 : ℝ), (0 : 𝔼)))‖ ≤
        C₁ k' k * (κ * Cv k') :=
      ((fderiv ℝ T' (Yk' (s, y))).le_opNorm _).trans
        (mul_le_mul hDT' hW'0 (norm_nonneg _) hC1')
    refine this.trans (le_trans ?_ hTle)
    rw [hTm k k']
    have h5 : C₁ k' k ≤ |C₁ k' k| := le_abs_self _
    have h6 : 0 ≤ (|C₁ k' k| + |C₂ k' k|) * (κ * Cv k') * (|C₁ k k'| + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h5 hw1]
  · intro v
    rw [hWd v]
    set a := ‖fderiv ℝ (fun y' => Yk (s, y')) y v‖ with ha
    have hDX'v := hDXn v
    have t1 : ‖fderiv ℝ T' (Yk' (s, y)) (fderiv ℝ (fun y' => fderiv ℝ Yk' (s, y') ((1 : ℝ), (0 : 𝔼))) y v)‖
        ≤ C₁ k' k * (κ * Cv k' * ‖fderiv ℝ (fun y' => Yk' (s, y')) y v‖) :=
      ((fderiv ℝ T' (Yk' (s, y))).le_opNorm _).trans
        (mul_le_mul hDT' (hW'1 v) (norm_nonneg _) hC1')
    have t2 : ‖fderiv ℝ (fderiv ℝ T') (Yk' (s, y)) (fderiv ℝ (fun y' => Yk' (s, y')) y v)
        (fderiv ℝ Yk' (s, y) ((1 : ℝ), (0 : 𝔼)))‖ ≤
        C₂ k' k * ‖fderiv ℝ (fun y' => Yk' (s, y')) y v‖ * (κ * Cv k') := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      refine mul_le_mul ?_ hW'0 (norm_nonneg _) (mul_nonneg hC2' (norm_nonneg _))
      exact ((fderiv ℝ (fderiv ℝ T') (Yk' (s, y))).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hD2T' (norm_nonneg _))
    set b := ‖fderiv ℝ (fun y' => Yk' (s, y')) y v‖ with hb'
    have ha0 : 0 ≤ a := norm_nonneg _
    have e1 : ‖fderiv ℝ T' (Yk' (s, y)) (fderiv ℝ (fun y' => fderiv ℝ Yk' (s, y') ((1 : ℝ), (0 : 𝔼))) y v) +
        fderiv ℝ (fderiv ℝ T') (Yk' (s, y)) (fderiv ℝ (fun y' => Yk' (s, y')) y v)
          (fderiv ℝ Yk' (s, y) ((1 : ℝ), (0 : 𝔼)))‖ ≤ (C₁ k' k + C₂ k' k) * (κ * Cv k') * b := by
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add t1 t2).trans (le_of_eq ?_)
      ring
    have hp : 0 ≤ C₁ k' k + C₂ k' k := add_nonneg hC1' hC2'
    have e2 : (C₁ k' k + C₂ k' k) * (κ * Cv k') * b ≤
        (C₁ k' k + C₂ k' k) * (κ * Cv k') * (C₁ k k' * a) :=
      mul_le_mul_of_nonneg_left hDX'v (mul_nonneg hp hw1)
    have hq : (C₁ k' k + C₂ k' k) * (κ * Cv k') * C₁ k k' ≤ Tm k k' := by
      rw [hTm]
      have h5 : C₁ k' k + C₂ k' k ≤ |C₁ k' k| + |C₂ k' k| := add_le_add (le_abs_self _) (le_abs_self _)
      have h6 : C₁ k k' ≤ |C₁ k k'| + 1 := by linarith [le_abs_self (C₁ k k')]
      have h7 : (C₁ k' k + C₂ k' k) * (κ * Cv k') * C₁ k k' ≤
          (|C₁ k' k| + |C₂ k' k|) * (κ * Cv k') * (|C₁ k k'| + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h5 hw1) h6 hC1 (by positivity)
      have h8' : 0 ≤ |C₁ k' k| * (κ * Cv k') := by positivity
      linarith
    have e3 : (C₁ k' k + C₂ k' k) * (κ * Cv k') * (C₁ k k' * a) ≤ Tm k k' * a := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hq ha0
    exact e1.trans (e2.trans (e3.trans (mul_le_mul_of_nonneg_right hTle ha0)))

end Main

end CWFlow.AK

/-- info: 'CWFlow.AK.psA_vel_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.psA_vel_bound
