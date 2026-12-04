import CWFlow.Tier3.UnifInj
import CWFlow.Tier3.ScaleBounds
import CWFlow.Tier3.ScaledGeom

/-!
# Uniformly scaled Darboux charts adapted to Lagrangian subspaces (tier 3, blueprint P13c, chart level)

**Main theorem `exists_scaledCharts`.**  `d : AKData ι` almost Kähler on `O ⊆ 𝕍`, `#ι = n + n`, `K₀ ⊆ O` compact.
There are `r₀ > 0`, `c > 0`, `Λ : ℕ → ℝ` such that for all `y ∈ K₀`, every Lagrangian subspace `L` of `𝕍` for `ω(y)`
and every `r ∈ (0, r₀]` there is `Υ : 𝕎 → 𝕍` with `Υ 0 = y`, `DΥ(0)` mapping the horizontal subspace
`{w | w|_{inr} = 0}` onto `L`, `Υ` smooth, injective and `O`-valued on `ball 0 10`, such that the pulled-back data
rescaled by `r⁻²` (`scaledPull d r Υ`) are Darboux on `ball 0 10` and (U1) hold: `|h^Υ − 1| ≤ c r`,
`|D h^Υ| ≤ c r`, `|D^j h^Υ| ≤ Λ_j` (entrywise).

Proof: `FrameSet` (compact) of adapted frames, the family `Υ π` of P13b, `H π w = Υ π (T₀ w)` on `𝕎`, uniform
injectivity (`UnifInj`), and the scaling law for derivative bounds (`ScaleBounds`); `Υ_{π,r} w = H π (r w)`.
-/

open Set Filter Function
open scoped ContDiff Matrix Topology

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

section Main

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)
local notation "𝒬" => (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
local notation "𝒫" => (EuclideanSpace ℝ ι × ((EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) →L[ℝ]
  EuclideanSpace ℝ ι))

set_option maxHeartbeats 4000000 in
/-- Generic core of `exists_scaledCharts` (the parameter space `P` is abstract so that the topology of the concrete
`𝒫 = 𝕍 × (𝒬 →L 𝕍)` is only unified once, at the instantiation). -/
theorem scaledCharts_aux {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {d : AKData ι} {O : Set 𝕍}
    (hd : IsAK d O) (hdim : Fintype.card ι = n + n) {K : Set P} (hPi : IsCompact K)
    {U : Set (P × 𝒬)} (hUo : IsOpen U) {ρ : ℝ} (hρ : 0 < ρ) (F : P → 𝒬 → 𝕍)
    (hFs : ContDiffOn ℝ ∞ (fun z : P × 𝒬 => F z.1 z.2) U)
    (hKU : ∀ π ∈ K, ∀ q ∈ Metric.ball (0 : 𝒬) ρ, (π, q) ∈ U)
    (hFO : ∀ π ∈ K, ∀ q ∈ Metric.ball (0 : 𝒬) ρ, F π q ∈ O)
    (hFpb : ∀ π ∈ K, ∀ q ∈ Metric.ball (0 : 𝒬) ρ,
      pullback2 (omForm d) (F π) q = omCanForm (E := 𝔼))
    {c₁ : ℝ} (hc₁ : 0 < c₁) (hlow : ∀ π ∈ K, ∀ u : 𝕎, c₁ * ‖u‖ ≤ ‖fderiv ℝ (F π) 0 (T0 u)‖)
    (horth : ∀ π ∈ K, ∀ k l : Fin n ⊕ Fin n,
      bilW (d.h (F π 0)) (fderiv ℝ (F π) 0 (T0 (ebW k))) (fderiv ℝ (F π) 0 (T0 (ebW l))) =
        (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) k l) :
    ∃ r₀ > 0, ∃ c > 0, ∃ Λ : ℕ → ℝ, ∀ π ∈ K, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (∀ u : 𝕎, fderiv ℝ (fun w : 𝕎 => F π (T0 (r • w))) 0 u = r • fderiv ℝ (F π) 0 (T0 u)) ∧
      (∀ w ∈ Metric.ball (0 : 𝕎) 10, F π (T0 (r • w)) ∈ O) ∧
      Set.InjOn (fun w : 𝕎 => F π (T0 (r • w))) (Metric.ball (0 : 𝕎) 10) ∧
      ContDiffOn ℝ ∞ (fun w : 𝕎 => F π (T0 (r • w))) (Metric.ball (0 : 𝕎) 10) ∧
      IsDarboux (scaledPull d r (fun w : 𝕎 => F π (T0 (r • w)))) (Metric.ball (0 : 𝕎) 10) ∧
      (∀ w ∈ Metric.ball (0 : 𝕎) 10, ∀ k l,
        |(scaledPull d r (fun w : 𝕎 => F π (T0 (r • w)))).h w k l -
          (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) k l| ≤ c * r) ∧
      (∀ w ∈ Metric.ball (0 : 𝕎) 10, ∀ k l,
        ‖fderiv ℝ (fun w' => (scaledPull d r (fun w : 𝕎 => F π (T0 (r • w)))).h w' k l) w‖ ≤ c * r) ∧
      ∀ j : ℕ, ∀ w ∈ Metric.ball (0 : 𝕎) 10, ∀ k l,
        ‖iteratedFDeriv ℝ j (fun w' => (scaledPull d r (fun w : 𝕎 => F π (T0 (r • w)))).h w' k l) w‖ ≤ Λ j := by
  classical
  -- the family on `𝕎`
  set H : P → 𝕎 → 𝕍 := fun π w => F π (T0 w) with hHdef
  set U₂ : Set (P × 𝕎) := {z | (z.1, T0 z.2) ∈ U} with hU₂
  have hU₂o : IsOpen U₂ := hUo.preimage (continuous_fst.prodMk (T0.continuous.comp continuous_snd))
  have hHs : ContDiffOn ℝ ∞ (fun z : P × 𝕎 => H z.1 z.2) U₂ :=
    hFs.comp (contDiff_fst.prodMk (T0.contDiff.comp contDiff_snd)).contDiffOn (fun z hz => hz)
  set C₀ : ℝ := ‖(T0 : 𝕎 →L[ℝ] 𝒬)‖ with hC₀
  have hC₀0 : 0 ≤ C₀ := norm_nonneg (T0 (n := n) : 𝕎 →L[ℝ] 𝒬)
  set s₁ : ℝ := ρ / (2 * (C₀ + 1)) with hs₁
  have hs₁pos : 0 < s₁ := by positivity
  have hT0ball : ∀ w : 𝕎, ‖w‖ ≤ s₁ → T0 w ∈ Metric.ball (0 : 𝒬) ρ := by
    intro w hw
    rw [mem_ball_zero_iff]
    have h1 : ‖T0 w‖ ≤ C₀ * ‖w‖ := (T0 : 𝕎 →L[ℝ] 𝒬).le_opNorm w
    have h2 : C₀ * ‖w‖ ≤ C₀ * s₁ := mul_le_mul_of_nonneg_left hw hC₀0
    have h3 : C₀ * s₁ < ρ := by
      rw [hs₁, mul_div_assoc']
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hU₂mem : ∀ π ∈ K, ∀ w : 𝕎, ‖w‖ ≤ s₁ → (π, w) ∈ U₂ := fun π hπ w hw =>
    hKU π hπ (T0 w) (hT0ball w hw)
  -- derivative of `H π` in terms of `F π`
  have hdiffF : ∀ π ∈ K, ∀ q : 𝒬, (π, q) ∈ U → DifferentiableAt ℝ (F π) q := fun π _ q hq =>
    (hasFDerivAt_slice hUo hFs hq).differentiableAt
  have hfderivH : ∀ π ∈ K, ∀ x : 𝕎, (π, x) ∈ U₂ → ∀ u : 𝕎,
      fderiv ℝ (H π) x u = fderiv ℝ (F π) (T0 x) (T0 u) := by
    intro π hπ x hx u
    have h := (hdiffF π hπ (T0 x) hx).hasFDerivAt.comp x (T0 : 𝕎 →L[ℝ] 𝒬).hasFDerivAt
    have h2 : fderiv ℝ (H π) x = (fderiv ℝ (F π) (T0 x)).comp (T0 : 𝕎 →L[ℝ] 𝒬) := h.fderiv
    rw [h2]; rfl
  have hdH : ∀ π ∈ K, ∀ u : 𝕎, fderiv ℝ (H π) 0 u = fderiv ℝ (F π) 0 (T0 u) := by
    intro π hπ u
    have h0 : ((π, (0 : 𝕎)) ∈ U₂) := hU₂mem π hπ 0 (by simp [hs₁pos.le])
    rw [hfderivH π hπ 0 h0, map_zero]
  -- Step 3: uniform injectivity
  obtain ⟨s₂, hs₂, hinj⟩ := exists_unif_inj hPi hU₂o H hHs
    (fun π hπ => hU₂mem π hπ 0 (by simp [hs₁pos.le])) hc₁
    (fun π hπ u => by rw [hdH π hπ u]; exact hlow π hπ u)
  set s : ℝ := min s₁ (s₂ / 2) with hs
  have hspos : 0 < s := lt_min hs₁pos (by positivity)
  have hss₁ : s ≤ s₁ := min_le_left _ _
  have hss₂ : s ≤ s₂ / 2 := min_le_right _ _
  -- Step 4: the metric entries and their bounds
  set Hj : P × 𝕎 → 𝕍 := fun z => H z.1 z.2 with hHj
  set U₃ : Set (P × 𝕎) := U₂ ∩ Hj ⁻¹' O with hU₃
  have hU₃o : IsOpen U₃ := hHs.continuousOn.isOpen_inter_preimage hU₂o hd.isOpen
  have hDs : ∀ u : 𝕎, ContDiffOn ℝ ∞ (fun z : P × 𝕎 => fderiv ℝ Hj z (0, u)) U₂ := fun u =>
    (hHs.fderiv_of_isOpen hU₂o (m := ∞) (by simp)).clm_apply contDiffOn_const
  set G : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → P × 𝕎 → ℝ := fun k l z =>
    bilW (d.h (Hj z)) (fderiv ℝ Hj z (0, ebW k)) (fderiv ℝ Hj z (0, ebW l)) with hG
  have hGs : ∀ k l, ContDiffOn ℝ ∞ (G k l) U₃ := by
    intro k l
    show ContDiffOn ℝ ∞ (fun z => ∑ a, ∑ b, d.h (Hj z) a b * (fderiv ℝ Hj z (0, ebW k)) a *
      (fderiv ℝ Hj z (0, ebW l)) b) U₃
    refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ?_
    have h1 : ContDiffOn ℝ ∞ (fun z => d.h (Hj z) a b) U₃ :=
      (hd.smooth_h a b).comp (hHs.mono inter_subset_left) (fun z hz => hz.2)
    have h2 : ∀ m : Fin n ⊕ Fin n, ContDiffOn ℝ ∞ (fun z => (fderiv ℝ Hj z (0, ebW m)) a) U₃ := fun m =>
      (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp_contDiffOn ((hDs _).mono inter_subset_left)
    have h3 : ∀ m : Fin n ⊕ Fin n, ContDiffOn ℝ ∞ (fun z => (fderiv ℝ Hj z (0, ebW m)) b) U₃ := fun m =>
      (EuclideanSpace.proj (𝕜 := ℝ) b).contDiff.comp_contDiffOn ((hDs _).mono inter_subset_left)
    exact (h1.mul (h2 k)).mul (h3 l)
  have hKs3 : ∀ π ∈ K, ∀ w ∈ Metric.closedBall (0 : 𝕎) s, (π, w) ∈ U₃ := by
    intro π hπ w hw
    have hw' : ‖w‖ ≤ s := mem_closedBall_zero_iff.1 hw
    exact ⟨hU₂mem π hπ w (hw'.trans hss₁), hFO π hπ (T0 w) (hT0ball w (hw'.trans hss₁))⟩
  choose B hB0 hB using fun (j : ℕ) (k l : Fin n ⊕ Fin n) =>
    exists_scale_bound hPi hU₃o (G k l) (hGs k l) hKs3 j
  set Λ : ℕ → ℝ := fun j => ∑ k, ∑ l, B j k l with hΛ
  have hBle : ∀ j k l, B j k l ≤ Λ j := by
    intro j k l
    calc B j k l ≤ ∑ l', B j k l' :=
          Finset.single_le_sum (f := fun l' => B j k l') (fun l' _ => hB0 j k l') (Finset.mem_univ l)
      _ ≤ ∑ k', ∑ l', B j k' l' :=
          Finset.single_le_sum (f := fun k' => ∑ l', B j k' l')
            (fun k' _ => Finset.sum_nonneg fun l' _ => hB0 j k' l') (Finset.mem_univ k)
  have hΛ0 : ∀ j, 0 ≤ Λ j := fun j => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => hB0 j k l
  set c : ℝ := 10 * Λ 1 + 1 with hc
  have hcpos' : 0 < c := by have := hΛ0 1; positivity
  refine ⟨min 1 (s / 10), lt_min one_pos (by positivity), c, hcpos', Λ, ?_⟩
  intro π hπ r hr hrr
  have hr1 : r ≤ 1 := hrr.trans (min_le_left _ _)
  have hr10 : 10 * r ≤ s := by
    have := hrr.trans (min_le_right _ _); linarith
  have hrs : ∀ w ∈ Metric.ball (0 : 𝕎) 10, ‖r • w‖ ≤ s := by
    intro w hw
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have := mem_ball_zero_iff.1 hw
    nlinarith
  have hz : ∀ w ∈ Metric.ball (0 : 𝕎) 10, (π, r • w) ∈ U₃ := fun w hw =>
    hKs3 π hπ _ (mem_closedBall_zero_iff.2 (hrs w hw))
  have hdiffH : ∀ w ∈ Metric.ball (0 : 𝕎) 10, DifferentiableAt ℝ (H π) (r • w) := fun w hw =>
    (hasFDerivAt_slice hU₂o hHs (hz w hw).1).differentiableAt
  have h00 : (π, (0 : 𝕎)) ∈ U₂ := hU₂mem π hπ 0 (by simp [hs₁pos.le])
  have hHj0 : Hj (π, (0 : 𝕎)) = F π 0 := by
    show F π (T0 0) = F π 0
    rw [map_zero]
  have hh : ∀ w ∈ Metric.ball (0 : 𝕎) 10, ∀ k l,
      (scaledPull d r (fun w' => H π (r • w'))).h w k l = G k l (π, r • w) := by
    intro w hw k l
    rw [scaledPull_h_apply d hr (hdiffH w hw)]
    show _ = bilW (d.h (Hj (π, r • w))) (fderiv ℝ Hj (π, r • w) (0, ebW k)) (fderiv ℝ Hj (π, r • w) (0, ebW l))
    rw [← fderiv_slice_apply hU₂o hHs (hz w hw).1, ← fderiv_slice_apply hU₂o hHs (hz w hw).1]
  have hdg : ∀ k l, ∀ x ∈ Metric.ball (0 : 𝕎) 10,
      DifferentiableAt ℝ (fun w' : 𝕎 => G k l (π, r • w')) x := by
    intro k l x hx
    exact (iv_diff hU₃o (hGs k l) (hz x hx)).comp x
      (f := fun w' : 𝕎 => ((π : P), r • w')) ((differentiableAt_const π).prodMk (differentiableAt_id.const_smul r))
  have hgder : ∀ k l, ∀ x ∈ Metric.ball (0 : 𝕎) 10,
      ‖fderiv ℝ (fun w' : 𝕎 => G k l (π, r • w')) x‖ ≤ B 1 k l * r := by
    intro k l x hx
    have := hB 1 k l π hπ r hr hr10 x hx
    rwa [norm_iteratedFDeriv_one, pow_one] at this
  have heq : ∀ k l, ∀ w ∈ Metric.ball (0 : 𝕎) 10,
      (fun w' => (scaledPull d r (fun w'' => H π (r • w''))).h w' k l) =ᶠ[𝓝 w]
        fun w' : 𝕎 => G k l (π, r • w') := fun k l w hw =>
    Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hw) (fun w' hw' => hh w' hw' k l)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- derivative at 0
    have hdf0 : DifferentiableAt ℝ (H π) (r • (0 : 𝕎)) := by
      rw [smul_zero]; exact (hasFDerivAt_slice hU₂o hHs h00).differentiableAt
    intro u
    rw [fderiv_scaled_apply hdf0, smul_zero, hdH π hπ u]
  · intro w hw
    exact hFO π hπ (T0 (r • w)) (hT0ball _ ((hrs w hw).trans hss₁))
  · intro w hw w' hw' hww
    have e1 : r • w = r • w' := by
      refine hinj π hπ |>.2 ?_ ?_ hww
      · exact mem_ball_zero_iff.2 (lt_of_le_of_lt ((hrs w hw).trans hss₂) (by linarith))
      · exact mem_ball_zero_iff.2 (lt_of_le_of_lt ((hrs w' hw').trans hss₂) (by linarith))
    exact smul_right_injective 𝕎 hr.ne' e1
  · intro w hw
    refine ContDiffAt.contDiffWithinAt ?_
    have hc1 : ContDiffOn ℝ ∞ (fun w : 𝕎 => Hj (π, r • w)) (Metric.ball (0 : 𝕎) 10) :=
      hHs.comp (contDiff_const.prodMk (contDiff_const_smul r)).contDiffOn (fun w hw => (hz w hw).1)
    exact hc1.contDiffAt (Metric.isOpen_ball.mem_nhds hw)
  · -- Darboux
    have hΥs : ContDiffOn ℝ ∞ (fun w : 𝕎 => H π (r • w)) (Metric.ball (0 : 𝕎) 10) := by
      have hc1 : ContDiffOn ℝ ∞ (fun w : 𝕎 => Hj (π, r • w)) (Metric.ball (0 : 𝕎) 10) :=
        hHs.comp (contDiff_const.prodMk (contDiff_const_smul r)).contDiffOn (fun w hw => (hz w hw).1)
      exact hc1
    have hΥO : ∀ w ∈ Metric.ball (0 : 𝕎) 10, H π (r • w) ∈ O := fun w hw =>
      hFO π hπ (T0 (r • w)) (hT0ball _ ((hrs w hw).trans hss₁))
    have hd' := isAK_scaleAK (c := (r ^ 2)⁻¹) (by positivity) hd
    have hcan : ∀ w ∈ Metric.ball (0 : 𝕎) 10,
        (scaledPull d r (fun w' => H π (r • w'))).om w = omegaCan n := by
      intro w hw
      ext k l
      rw [scaledPull_om_apply d hr (hdiffH w hw), hfderivH π hπ (r • w) (hz w hw).1 (ebW k),
        hfderivH π hπ (r • w) (hz w hw).1 (ebW l)]
      exact om_identity hd (hΥO w hw) (hFpb π hπ (T0 (r • w)) (hT0ball _ ((hrs w hw).trans hss₁))) k l
    show IsDarboux (pullData (scaleAK ((r ^ 2)⁻¹) d) (fun w' => H π (r • w'))) (Metric.ball (0 : 𝕎) 10)
    refine isDarboux_pullData hd' Metric.isOpen_ball hΥs hΥO (fun w hw => ?_) hcan
    exact inv_of_symp hdim (A := jacW (fun w' => H π (r • w')) w)
      (Ω := (scaleAK ((r ^ 2)⁻¹) d).om (H π (r • w))) (hcan w hw)
  · intro w hw k l
    rw [hh w hw k l]
    have hE : G k l (π, 0) = (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) k l := by
      show bilW (d.h (Hj (π, 0))) (fderiv ℝ Hj (π, 0) (0, ebW k)) (fderiv ℝ Hj (π, 0) (0, ebW l)) = _
      rw [← fderiv_slice_apply hU₂o hHs h00, ← fderiv_slice_apply hU₂o hHs h00, hdH π hπ, hdH π hπ, hHj0]
      exact horth π hπ k l
    have hmv := (convex_ball (0 : 𝕎) 10).norm_image_sub_le_of_norm_fderiv_le
      (f := fun w' : 𝕎 => G k l (π, r • w')) (C := B 1 k l * r) (hdg k l) (hgder k l)
      (x := 0) (y := w) (Metric.mem_ball_self (by norm_num)) hw
    have h0 : G k l (π, r • (0 : 𝕎)) = (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) k l := by
      rw [smul_zero]; exact hE
    rw [h0, sub_zero, Real.norm_eq_abs] at hmv
    have hw10 : ‖w‖ < 10 := mem_ball_zero_iff.1 hw
    have hB1 := hBle 1 k l
    calc |G k l (π, r • w) - (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) k l|
        ≤ B 1 k l * r * ‖w‖ := hmv
      _ ≤ c * r := by
        have := mul_le_mul_of_nonneg_left hw10.le (mul_nonneg (hB0 1 k l) hr.le)
        nlinarith [hΛ0 1]
  · intro w hw k l
    rw [(heq k l w hw).fderiv_eq]
    refine (hgder k l w hw).trans ?_
    have hB1 := hBle 1 k l
    nlinarith [hΛ0 1]
  · intro j w hw k l
    rw [((heq k l w hw).iteratedFDeriv ℝ j).eq_of_nhds]
    refine (hB j k l π hπ r hr hr10 w hw).trans ?_
    calc B j k l * r ^ j ≤ B j k l * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hr.le hr1) (hB0 j k l)
      _ ≤ Λ j := by rw [mul_one]; exact hBle j k l

set_option maxHeartbeats 4000000 in
/-- **Uniformly scaled Darboux charts adapted to Lagrangian subspaces** (P13c, chart level). -/
theorem exists_scaledCharts {d : AKData ι} {O : Set 𝕍} (hd : IsAK d O) (hdim : Fintype.card ι = n + n)
    {K₀ : Set 𝕍} (hK₀ : IsCompact K₀) (hK₀O : K₀ ⊆ O) :
    ∃ r₀ > 0, ∃ c > 0, ∃ Λ : ℕ → ℝ, ∀ y ∈ K₀, ∀ L : Submodule ℝ 𝕍, Module.finrank ℝ L = n →
      (∀ u ∈ L, ∀ w ∈ L, bilW (d.om y) u w = 0) → ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∃ Υ : 𝕎 → 𝕍, Υ 0 = y ∧ (fderiv ℝ Υ 0) '' {w : 𝕎 | ∀ a, w (Sum.inr a) = 0} = (L : Set 𝕍) ∧
        (∀ w ∈ Metric.ball (0 : 𝕎) 10, Υ w ∈ O) ∧ Set.InjOn Υ (Metric.ball (0 : 𝕎) 10) ∧
        ContDiffOn ℝ ∞ Υ (Metric.ball (0 : 𝕎) 10) ∧
        IsDarboux (scaledPull d r Υ) (Metric.ball (0 : 𝕎) 10) ∧
        (∀ w ∈ Metric.ball (0 : 𝕎) 10, ∀ k l,
          |(scaledPull d r Υ).h w k l - (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) k l| ≤ c * r) ∧
        (∀ w ∈ Metric.ball (0 : 𝕎) 10, ∀ k l,
          ‖fderiv ℝ (fun w' => (scaledPull d r Υ).h w' k l) w‖ ≤ c * r) ∧
        ∀ j : ℕ, ∀ w ∈ Metric.ball (0 : 𝕎) 10, ∀ k l,
          ‖iteratedFDeriv ℝ j (fun w' => (scaledPull d r Υ).h w' k l) w‖ ≤ Λ j := by
  classical
  have hPi : IsCompact (FrameSet n d K₀) := isCompact_frameSet hd hK₀ hK₀O
  obtain ⟨ρ, hρ, U, hUo, hKU, F, hFs, hF0, hFO, hFpb⟩ :=
    exists_darbouxFamily hd hPi (fun π hπ => hK₀O hπ.1) (fun π hπ => hπ.2.1)
  obtain ⟨Lam, hLam, hLamb⟩ := exists_h_upper hd hK₀ hK₀O
  have hcpos : 0 < (Real.sqrt Lam)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hLam)
  obtain ⟨r₀, hr₀, c, hc, Λ, haux⟩ := scaledCharts_aux (P := 𝒫) hd hdim hPi hUo hρ F hFs
    (fun π hπ q hq => hKU (mk_mem_prod hπ hq)) hFO hFpb hcpos
    (fun π hπ u => by rw [(hF0 π hπ).2]; exact frame_lower hLam hLamb hπ u)
    (fun π hπ k l => by
      rw [(hF0 π hπ).2, (hF0 π hπ).1]
      rw [frame_orth_T0 hπ]
      simp [ebW_apply, Matrix.one_apply, eq_comm])
  refine ⟨r₀, hr₀, c, hc, Λ, ?_⟩
  intro y hy L hL hlag r hr hrr
  obtain ⟨v, hv1, hv2, hv3, hv4⟩ := exists_lagFrame (hd.h_pos y (hK₀O hy)) (hd.h_symm y (hK₀O hy))
    (hd.J_sq y (hK₀O hy)) (hd.h_J y (hK₀O hy)) (hd.om_eq y (hK₀O hy)) L hL hlag
  have hπ : ((y, v) : 𝒫) ∈ FrameSet n d K₀ := ⟨hy, hv1, hv2⟩
  obtain ⟨hder, hO, hinj, hsm, hdar, h1, h2, h3⟩ := haux (y, v) hπ r hr hrr
  refine ⟨fun w : 𝕎 => F (y, v) (T0 (r • w)), ?_, ?_, hO, hinj, hsm, hdar, h1, h2, h3⟩
  · show F (y, v) (T0 (r • (0 : 𝕎))) = y
    rw [smul_zero, map_zero]
    exact (hF0 _ hπ).1
  · have hder' : ∀ u : 𝕎, fderiv ℝ (fun w : 𝕎 => F (y, v) (T0 (r • w))) 0 u = r • v (T0 u) := by
      intro u
      rw [hder u, (hF0 _ hπ).2]
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [hder']
      have h2 : (T0 u).2 = 0 := T0_of_inr_zero u hu
      have h3 : T0 u = ((T0 u).1, 0) := Prod.ext rfl h2
      rw [h3]
      exact L.smul_mem _ (hv3 _)
    · intro hx
      obtain ⟨x', hx'⟩ := hv4 (r⁻¹ • x) (L.smul_mem _ hx)
      obtain ⟨u, hu, hTu⟩ := exists_T0_eq x'
      refine ⟨u, hu, ?_⟩
      rw [hder', hTu, hx', smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

end Main

end CWFlow.AK

/-- info: 'CWFlow.AK.exists_scaledCharts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.exists_scaledCharts
