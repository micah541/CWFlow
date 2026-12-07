import CWFlow.Tier3.PersistAKBoot

/-!
# Uniform persistence of graph charts along a flow in a net chart (tier 3, P14l part a)

Almost Kähler version of `Extension/Persist.lean` (`exists_persist`).  A graph chart `(k, y₀, σ, φ₀)` of `Φ t₀`
(`IsGraphChartAK`) persists for `t ∈ [t₀, t₀ + τ₀) ∩ [t₀, T)` with `τ₀` independent of the flow, the chart and
`t₀`: `Y_t = Gmap (Φ t) (D.p k) (D.Υ k) ∘ σ` is defined on `ball 0 6` (`(t, y) ∈ GoodSet`, norm `≤ 15/2`), its
horizontal map `horC U0 y₀ ∘ Y_t` stays `C¹`-close to the identity on `ball 0 (11/2)`, and the slope stays `≤ 2 c₀`.
The proof is a Gronwall argument with the velocity bound `psA_vel_bound`, after the continuous induction
`psA_bootstrap` (the family is only defined where the flow lies in the net chart).
-/

open Set Function Metric TopologicalSpace
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Matrix Topology Manifold RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

theorem psA_slope_alg {A Q H v D c e : ℝ} (hc : 0 < c) (he : 0 < e) (he1 : e ≤ 1 / 8) (hec : 4 * e ≤ c)
    (hv : 0 ≤ v) (hH : 0 ≤ H) (h3 : A ≤ Q + e * v) (h7 : v ≤ H + D) (h6 : D ≤ e * v) (h8 : Q ≤ c * v) :
    A ≤ 2 * c * H := by
  have h9 : v ≤ 8 / 7 * H := by nlinarith
  have h10 : A ≤ (c + e) * v := by nlinarith
  have h11 : (c + e) * v ≤ 5 / 4 * c * v := mul_le_mul_of_nonneg_right (by linarith) hv
  have h12 : 5 / 4 * c * v ≤ 5 / 4 * c * (8 / 7 * H) :=
    mul_le_mul_of_nonneg_left h9 (by positivity)
  have h13 : 0 ≤ c * H := mul_nonneg hc.le hH
  nlinarith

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

set_option maxHeartbeats 1000000 in
/-- **Persistence of graph charts** (almost Kähler version of `exists_persist`). -/
theorem exists_persistAK [T2Space M] [CompactSpace M] [T2Space N]
    (atlas : IntAtlas (E := 𝔼) M) (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) (hr : 0 < r)
    (D : DarbouxNet n A r) {ε δ K c₀ : ℝ} (hD : IsDarbouxNet D ε δ) (hε : 0 ≤ ε)
    (hsm : ((n : ℝ) + n) * ε ≤ 1 / 4) (hK0 : 0 ≤ K) (hc₀ : 0 < c₀) (hδ : 0 ≤ δ) (hδ4 : δ ≤ 1 / 4)
    (hδ8 : δ ≤ 1 / 8) (hc₀1 : c₀ ≤ 1 / 100)
    (hcF : (1 + c₀ ^ 2) ^ ((3 : ℝ) / 2) * cFlat n r K ε ≤ 1) (hb : δ + 6 * c₀ < 1)
    (hsmall : (n : ℝ) * δ + 6 * (cFlat n r K ε * (1 + c₀ ^ 2) ^ ((3 : ℝ) / 2)) < c₀)
    (B : ℕ → ℝ) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ {a T : ℝ} {Φ : ℝ → M → N}, IsFlowAKM (n := n) A (Ioo a T) Φ →
      (∀ t ∈ Ioo a T, ∀ α : M, ∀ q : N, ∀ y ∈ chartDomF (n := n) (ι := ι) (Φ t) α q,
        aNormSqH (A.d q) (chartMap (n := n) (Φ t) α q) y ≤ K ^ 2) →
      (∀ t ∈ Ioo a T, ∀ l, energyAK atlas A l (Φ t) (fun _ => 1) ≤ B l) →
      ∀ {t₀ : ℝ}, t₀ ∈ Ioo a T → ∀ {k : Fin D.K} {p : M} {y₀ : 𝕎} {σ : 𝔼 → M} {φ₀ : 𝔼 → ℝ},
      IsGraphChartAK D k (Φ t₀) c₀ δ p y₀ σ φ₀ →
      ∀ t ∈ Ico t₀ (t₀ + τ₀), t < T →
        (∀ y ∈ ball (0 : 𝔼) 6, (t, y) ∈ GoodSet (Ioo a T) (ball (0 : 𝔼) 6) Φ σ (D.p k) (D.Υ k) ∧
          ‖Gmap (Φ t) (D.p k) (D.Υ k) (σ y)‖ ≤ 15 / 2) ∧
        ∀ y ∈ ball (0 : 𝔼) (11 / 2),
          ‖fderiv ℝ (fun y' => horC U0 y₀ (Gmap (Φ t) (D.p k) (D.Υ k) (σ y'))) y -
            ContinuousLinearMap.id ℝ _‖ ≤ 1 / 8 ∧
          ‖horC U0 y₀ (Gmap (Φ t) (D.p k) (D.Υ k) (σ y)) - y‖ ≤ 1 / 8 ∧
          ‖verC J0 U0 y₀ (Gmap (Φ t) (D.p k) (D.Υ k) (σ y))‖ ≤ 1 / 2 ∧
          slopeLE J0 U0 (2 * c₀) (fderiv ℝ (fun y' => Gmap (Φ t) (D.p k) (D.Υ k) (σ y')) y) ∧
          ‖slopeZ J0 U0 (fderiv ℝ (fun y' => Gmap (Φ t) (D.p k) (D.Υ k) (σ y')) y)‖ ≤ 2 * c₀ := by
  classical
  obtain ⟨C₀, hC₀0, hC₀⟩ := psA_vel_bound atlas hdim hA hr D hD hε hsm hK0 hc₀ hδ hδ4 hδ8 hc₀1 hcF hb hsmall B
  set C : ℝ := max C₀ 1 with hCdef
  have hC1 : 1 ≤ C := le_max_right _ _
  have hCpos : 0 < C := by linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set ε₀ : ℝ := min (1 / 8) (c₀ / (4 * ((n : ℝ) + 1))) with hε
  have hε0 : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  have hε1 : ε₀ ≤ 1 / 8 := min_le_left _ _
  have hε2 : ε₀ * (4 * ((n : ℝ) + 1)) ≤ c₀ := by
    have h := min_le_right (1 / 8 : ℝ) (c₀ / (4 * ((n : ℝ) + 1)))
    have hp : 0 < 4 * ((n : ℝ) + 1) := by positivity
    calc ε₀ * (4 * ((n : ℝ) + 1)) ≤ c₀ / (4 * ((n : ℝ) + 1)) * (4 * ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right h hp.le
      _ = c₀ := by field_simp
  obtain ⟨τ₀, hτ₀, hτ1, hτ2⟩ : ∃ τ₀ : ℝ, 0 < τ₀ ∧ C * τ₀ ≤ 1 / 8 ∧
      Real.exp (C * τ₀) - 1 ≤ ε₀ / 2 := by
    refine ⟨min (1 / (8 * C)) (Real.log (1 + ε₀ / 2) / C), ?_, ?_, ?_⟩
    · exact lt_min (by positivity) (div_pos (Real.log_pos (by linarith)) hCpos)
    · calc C * min (1 / (8 * C)) (Real.log (1 + ε₀ / 2) / C) ≤ C * (1 / (8 * C)) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hCpos.le
        _ = 1 / 8 := by field_simp
    · have h1 : C * min (1 / (8 * C)) (Real.log (1 + ε₀ / 2) / C) ≤ Real.log (1 + ε₀ / 2) :=
        calc C * min (1 / (8 * C)) (Real.log (1 + ε₀ / 2) / C)
            ≤ C * (Real.log (1 + ε₀ / 2) / C) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hCpos.le
          _ = Real.log (1 + ε₀ / 2) := by field_simp
      have h2 := Real.exp_le_exp.2 h1
      rw [Real.exp_log (by linarith)] at h2
      linarith
  refine ⟨τ₀, hτ₀, ?_⟩
  intro a T Φ hΦ hK hE t₀ ht₀ k p y₀ σ φ₀ hch t ht htT
  have htm : t ∈ Ioo a T := ⟨ht₀.1.trans_le ht.1, htT⟩
  have hs0 : 0 ≤ t - t₀ := by linarith [ht.1]
  have hsτ : t - t₀ < τ₀ := by linarith [ht.2]
  have hCs : C * (t - t₀) ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left hsτ.le hCpos.le
    linarith
  have hexp : Real.exp (C * (t - t₀)) - 1 ≤ ε₀ / 2 := by
    have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsτ.le hCpos.le)
    linarith
  have hOK := netChartOKS_of_isDarbouxNet D hD k
  set S := GoodSet (Ioo a T) (ball (0 : 𝔼) 6) Φ σ (D.p k) (D.Υ k) with hSdef
  have hS : IsOpen S := isOpen_GoodSet hΦ hch.param hOK
  have hYc : ContDiffOn ℝ ∞ (Yfam Φ σ (D.p k) (D.Υ k)) S := cgf_contDiffOn_Y hΦ hch.param hOK
  have hW1 : ∀ q ∈ S, HasDerivAt (fun s => Yfam Φ σ (D.p k) (D.Υ k) (s, q.2))
      ((fun (s : ℝ) (y' : 𝔼) => fderiv ℝ (Yfam Φ σ (D.p k) (D.Υ k)) (s, y') ((1 : ℝ), (0 : 𝔼))) q.1 q.2)
      q.1 := fun q hq => by
    obtain ⟨s, y'⟩ := q
    exact psA_hasDerivAt_W hS hYc hq
  have hvel : ∀ s ∈ Ioo a T, ∀ y ∈ ball (0 : 𝔼) 6, (s, y) ∈ S →
      ‖Yfam Φ σ (D.p k) (D.Υ k) (s, y)‖ ≤ 8 →
      ‖fderiv ℝ (Yfam Φ σ (D.p k) (D.Υ k)) (s, y) ((1 : ℝ), (0 : 𝔼))‖ ≤ C ∧
      ∀ v, ‖fderiv ℝ (fun y' => fderiv ℝ (Yfam Φ σ (D.p k) (D.Υ k)) (s, y') ((1 : ℝ), (0 : 𝔼))) y v‖ ≤
        C * ‖fderiv ℝ (fun y' => Yfam Φ σ (D.p k) (D.Υ k) (s, y')) y v‖ := by
    intro s hs y hy hm hn
    obtain ⟨h1, h2⟩ := hC₀ hΦ hK hE hch.param k hs hy hm hn
    exact ⟨h1.trans (le_max_left _ _), fun v =>
      (h2 v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  -- the data at time `t₀`
  have hinit : ∀ y ∈ ball (0 : 𝔼) 6, (t₀, y) ∈ S ∧ ‖Yfam Φ σ (D.p k) (D.Υ k) (t₀, y)‖ ≤ 57 / 8 ∧
      Yfam Φ σ (D.p k) (D.Υ k) (t₀, y) = y₀ + graphH φ₀ y := by
    intro y hy
    obtain ⟨hsrc, hchart, hball, hG, -, -, hgr⟩ := hch.graph y hy
    have hG' : Yfam Φ σ (D.p k) (D.Υ k) (t₀, y) = y₀ + graphH φ₀ y := hG
    refine ⟨⟨⟨⟨ht₀, hy⟩, hsrc⟩, ⟨_, hball, hchart.symm⟩⟩, ?_, hG'⟩
    rw [hG']
    have h1 := pcA_norm_graphH φ₀ y
    have h2 := hch.norm_lt
    have h3 : ‖y‖ < 6 := by simpa using hy
    calc ‖y₀ + graphH φ₀ y‖ ≤ ‖y₀‖ + ‖graphH φ₀ y‖ := norm_add_le _ _
      _ ≤ 57 / 8 := by linarith
  have hgood : ∀ y ∈ ball (0 : 𝔼) 6, ∀ s ∈ Icc t₀ t, (s, y) ∈ S ∧
      ‖Yfam Φ σ (D.p k) (D.Υ k) (s, y)‖ ≤ 15 / 2 := fun y hy =>
    psA_bootstrap hΦ hch.param hOK hCpos hτ1 hvel ht₀ hy (hinit y hy).1 (hinit y hy).2.1 ht.1 htT hsτ
  have htI : t ∈ Icc t₀ t := ⟨ht.1, le_rfl⟩
  refine ⟨fun y hy => ⟨(hgood y hy t htI).1, (hgood y hy t htI).2⟩, fun y hy => ?_⟩
  have hy6 : y ∈ ball (0 : 𝔼) 6 := ball_subset_ball (by norm_num) hy
  have hyn : ‖y‖ < 11 / 2 := by simpa using hy
  have hmem : ∀ s ∈ Icc t₀ t, (s, y) ∈ S := fun s hs => (hgood y hy6 s hs).1
  have hsm' : ∀ s ∈ Icc t₀ t, s ∈ Ioo a T := fun s hs => ⟨ht₀.1.trans_le hs.1, lt_of_le_of_lt hs.2 htT⟩
  have hv : ∀ s ∈ Icc t₀ t, ‖fderiv ℝ (Yfam Φ σ (D.p k) (D.Υ k)) (s, y) ((1 : ℝ), (0 : 𝔼))‖ ≤ C ∧
      ∀ v, ‖fderiv ℝ (fun y' => fderiv ℝ (Yfam Φ σ (D.p k) (D.Υ k)) (s, y') ((1 : ℝ), (0 : 𝔼))) y v‖ ≤
        C * ‖fderiv ℝ (fun y' => Yfam Φ σ (D.p k) (D.Υ k) (s, y')) y v‖ := fun s hs =>
    hvel s (hsm' s hs) y hy6 (hmem s hs) (le_trans (hgood y hy6 s hs).2 (by norm_num : (15 / 2 : ℝ) ≤ 8))
  obtain ⟨h1, h2⟩ := psA_flow_estimates (Y := Yfam Φ σ (D.p k) (D.Υ k)) (W := fun (s : ℝ) (y' : 𝔼) => fderiv ℝ (Yfam Φ σ (D.p k) (D.Υ k)) (s, y') ((1 : ℝ), (0 : 𝔼))) hCpos hS hYc hW1 ht.1 hmem (fun s hs => (hv s hs).1)
    (fun s hs => (hv s hs).2)
  -- graph data at `t₀`
  have hev : (fun y' => Yfam Φ σ (D.p k) (D.Υ k) (t₀, y')) =ᶠ[nhds y] graphX J0 U0 y₀ φ₀ := by
    filter_upwards [isOpen_ball.mem_nhds hy6] with x hx
    rw [(hinit x hx).2.2, graphX_J0]
  obtain ⟨hP₀', hQ₀', hN₀', hS₀⟩ := ps_graph_data J0_inner J0_J0 isLagFrame_U0 hch.smooth hy6 y₀
  set L : 𝔼 →L[ℝ] 𝕎 := fderiv ℝ (fun y' => Yfam Φ σ (D.p k) (D.Υ k) (t, y')) y with hL
  set L₀ : 𝔼 →L[ℝ] 𝕎 := fderiv ℝ (fun y' => Yfam Φ σ (D.p k) (D.Υ k) (t₀, y')) y with hL₀
  have hL₀g : L₀ = fderiv ℝ (graphX J0 U0 y₀ φ₀) y := hev.fderiv_eq
  rw [← hL₀g] at hP₀' hQ₀' hN₀' hS₀
  obtain ⟨-, -, -, -, -, hjet, hgrad⟩ := hch.graph y hy6
  have hQ₀ : ∀ v, ‖verCL J0 U0 (L₀ v)‖ ≤ c₀ * ‖v‖ := fun v =>
    (hQ₀' v).trans (mul_le_mul_of_nonneg_right hjet (norm_nonneg _))
  have hN₀ : ∀ v, ‖L₀ v‖ ≤ 2 * ‖v‖ := fun v =>
    (hN₀' v).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hd : ∀ v, ‖L v - L₀ v‖ ≤ ε₀ * ‖v‖ := by
    intro v
    have h := h2 v
    have h3 : (Real.exp (C * (t - t₀)) - 1) * ‖L₀ v‖ ≤ ε₀ / 2 * (2 * ‖v‖) :=
      mul_le_mul hexp (hN₀ v) (norm_nonneg _) (by linarith)
    change ‖L v - L₀ v‖ ≤ (Real.exp (C * (t - t₀)) - 1) * ‖L₀ v‖ at h
    linarith
  have hLd : HasFDerivAt (fun y' => Yfam Φ σ (D.p k) (D.Υ k) (t, y')) L y :=
    (psA_hasFDerivAt_slice hS hYc (hmem t htI)).differentiableAt.hasFDerivAt
  have hY0 : Yfam Φ σ (D.p k) (D.Υ k) (t₀, y) = graphX J0 U0 y₀ φ₀ y := by
    rw [(hinit y hy6).2.2, graphX_J0]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hc := (hasFDerivAt_horC (U := U0) (y₀ := y₀) (Yfam Φ σ (D.p k) (D.Υ k) (t, y))).comp y hLd
    have hfd : fderiv ℝ (fun y' => horC U0 y₀ (Yfam Φ σ (D.p k) (D.Υ k) (t, y'))) y =
        (horCL U0).comp L := hc.fderiv
    show ‖fderiv ℝ (fun y' => horC U0 y₀ (Yfam Φ σ (D.p k) (D.Υ k) (t, y'))) y - _‖ ≤ 1 / 8
    rw [hfd]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    have := ps_hor_diff hP₀' hd v
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply]
    nlinarith [norm_nonneg v]
  · have hhor : horC U0 y₀ (Yfam Φ σ (D.p k) (D.Υ k) (t₀, y)) = y := by
      rw [(hinit y hy6).2.2]; exact horC_graphH y₀ φ₀ y
    show ‖horC U0 y₀ (Yfam Φ σ (D.p k) (D.Υ k) (t, y)) - y‖ ≤ 1 / 8
    calc ‖horC U0 y₀ (Yfam Φ σ (D.p k) (D.Υ k) (t, y)) - y‖
        = ‖horC U0 y₀ (Yfam Φ σ (D.p k) (D.Υ k) (t, y)) -
            horC U0 y₀ (Yfam Φ σ (D.p k) (D.Υ k) (t₀, y))‖ := by rw [hhor]
      _ ≤ ‖Yfam Φ σ (D.p k) (D.Υ k) (t, y) - Yfam Φ σ (D.p k) (D.Υ k) (t₀, y)‖ := cv_horC_lip U0 _ _ _
      _ ≤ 1 / 8 := h1.trans hCs
  · have hv0 : verC J0 U0 y₀ (Yfam Φ σ (D.p k) (D.Υ k) (t₀, y)) = gradE φ₀ y := by
      rw [hY0]; exact verC_graphX J0_inner J0_J0 isLagFrame_U0 φ₀ y
    show ‖verC J0 U0 y₀ (Yfam Φ σ (D.p k) (D.Υ k) (t, y))‖ ≤ 1 / 2
    have h3 := cv_verC_lip J0_inner U0 y₀ (Yfam Φ σ (D.p k) (D.Υ k) (t, y))
      (Yfam Φ σ (D.p k) (D.Υ k) (t₀, y))
    have h4 := norm_le_norm_add_norm_sub' (verC J0 U0 y₀ (Yfam Φ σ (D.p k) (D.Υ k) (t, y)))
      (verC J0 U0 y₀ (Yfam Φ σ (D.p k) (D.Υ k) (t₀, y)))
    rw [hv0] at h4 h3
    have h5 : ‖gradE φ₀ y‖ ≤ 3 / 8 := hgrad.trans (by linarith [hch.norm_lt])
    have h6 : ‖Yfam Φ σ (D.p k) (D.Υ k) (t, y) - Yfam Φ σ (D.p k) (D.Υ k) (t₀, y)‖ ≤ 1 / 8 :=
      h1.trans hCs
    linarith
  · show slopeLE J0 U0 (2 * c₀) L
    intro v
    have h3 : ‖verCL J0 U0 (L v)‖ ≤ ‖verCL J0 U0 (L₀ v)‖ + ε₀ * ‖v‖ := by
      have h4 := norm_le_norm_add_norm_sub' (verCL J0 U0 (L v)) (verCL J0 U0 (L₀ v))
      have h5 : ‖verCL J0 U0 (L v) - verCL J0 U0 (L₀ v)‖ ≤ ε₀ * ‖v‖ := by
        rw [← map_sub]; exact (ps_verCL_le J0_inner _).trans (hd v)
      linarith
    have h6 := ps_hor_diff hP₀' hd v
    have h7 := norm_le_norm_add_norm_sub' v (horCL U0 (L v))
    rw [norm_sub_rev] at h7
    have h8 := hQ₀ v
    have hnv := norm_nonneg v
    have hn' : 0 ≤ ‖horCL U0 (L v)‖ := norm_nonneg _
    have hε4 : 4 * ε₀ ≤ c₀ := by
      have e1 : ε₀ * (4 * ((n : ℝ) + 1)) = 4 * ε₀ + 4 * (ε₀ * n) := by ring
      linarith only [hε2, e1, mul_nonneg hε0.le hn0]
    exact psA_slope_alg hc₀ hε0 hε1 hε4 hnv hn' h3 h7 h6 h8
  · show ‖slopeZ J0 U0 L‖ ≤ 2 * c₀
    have hfr := ps_slope_frob J0_inner hε0.le hε1 hc₀.le (by linarith) hP₀' hQ₀ hd
    rw [hS₀] at hfr
    have h4 := norm_le_norm_add_norm_sub' (slopeZ J0 U0 L) (jet 2 φ₀ y)
    have h5 : ((n : ℝ) + 1) * (3 * ε₀) ≤ 3 / 4 * c₀ := by
      have e1 : ((n : ℝ) + 1) * (3 * ε₀) = 3 / 4 * (ε₀ * (4 * ((n : ℝ) + 1))) := by ring
      rw [e1]; linarith only [hε2]
    linarith

end Main

end CWFlow.AK

/-- info: 'CWFlow.AK.exists_persistAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.exists_persistAK
