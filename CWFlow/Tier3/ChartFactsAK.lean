import CWFlow.Tier3.ShiftAK

/-!
# Chart facts for the global energy inequality (P14k)

For a graph chart `(k, p, y₀, σ, φ)` of `F` with the jet-3 bound `‖jet 3 φ‖ ≤ 1` on `ball 0 6`, `gk_chart_all` produces the
global smooth function `ψ` extending `φ̃(· − h)` (`φ̃ = φ − φ 0`, `h = hpart y₀`) with all the comparisons needed to
transfer the chart estimates (stated for `ψ`, on balls around `0`) to the energies of `φ` (balls of radius `7/2`):

* admissibility `jp N' ψ x ∈ admSetH n N' (KcetH n) 4` on `ball 0 5` (`gk_adm`);
* `∫_{ball 0 4} eSymH (D.data k) l (jp ψ) ≤ r^(2l+2)/r^n · energyAK l F` (`cet_chart_energy_transfer`);
* `energy3 m (7/2 + 1/8) ψ ≥ energy3 m (7/2) φ` and `energy3 m 3 ψ ≤ energy3 m (7/2) φ`;
* single orders: `∫_{ball 0 R} |jet j φ|² ≤ energy3 m (7/2) φ` for `3 ≤ j ≤ m + 3`, `R ≤ 7/2`;
* `∫ ρ(w − h)² |jet j ψ|² = ∫ ρ² |jet j φ|²` and the cut-off density integral in terms of `ψ`.
-/

open Set Function Metric MeasureTheory Filter
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Matrix Topology Manifold

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

section Facts

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
  {A : AKMfd ι N} {r : ℝ} {F : M → N}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

/-- Admissibility of the jets of the extension of a normalized graph chart (copy of the argument of
`exists_const_chart_jet_boundAK`, for an arbitrary jet order `N' ≥ 3`). -/
theorem gk_adm {D : DarbouxNet n A r} {k : Fin D.K} {c₀ δ : ℝ} {p : M} {y₀ : 𝕎} {σ : 𝔼 → M}
    {φ : 𝔼 → ℝ} (hch : IsGraphChartAK D k F c₀ δ p y₀ σ φ) (hφ0 : φ 0 = 0)
    (hK3 : ∀ x ∈ ball (0 : 𝔼) 6, ‖jet 3 φ x‖ ≤ 1) (hc₀1 : c₀ ≤ 1 / 100) (hδ8 : δ ≤ 1 / 8)
    {ψ : 𝔼 → ℝ} (hev : ∀ x ∈ ball (0 : 𝔼) 5, (fun w => φ (w - hpart y₀)) =ᶠ[𝓝 x] ψ) {N' : ℕ}
    (hN : 3 ≤ N') : ∀ x ∈ ball (0 : 𝔼) 5, jp N' ψ x ∈ admSetH n N' (KcetH n) 4 := by
  intro x hx
  have hh8 : ‖hpart y₀‖ ≤ 1 / 8 := (norm_hpart_le y₀).trans (hch.norm_lt.le.trans hδ8)
  rw [← cb_jp_congr N' (hev x hx)]
  have hx5 : ‖x‖ < 5 := by simpa using hx
  have hz6 : x - hpart y₀ ∈ ball (0 : 𝔼) 6 := by
    rw [mem_ball_zero_iff]
    calc ‖x - hpart y₀‖ ≤ ‖x‖ + ‖hpart y₀‖ := norm_sub_le _ _
      _ < 6 := by linarith
  have hj : ∀ m', jet m' (fun w => φ (w - hpart y₀)) x = jet m' φ (x - hpart y₀) := fun m' => by
    have := cet_jet_shift_sub φ (hpart y₀) m' (x - hpart y₀)
    rwa [sub_add_cancel] at this
  obtain ⟨-, -, -, -, -, h2, h3⟩ := hch.graph _ hz6
  have hg1 : ‖jet 1 φ (x - hpart y₀)‖ ≤ 1 := by
    rw [cb_norm_jet_one]; linarith [hch.norm_lt, h3]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [lowH_jp_fst]; exact hx5.le
  · show ‖(lowH (jp N' (fun w => φ (w - hpart y₀)) x) : QH n).2.1‖ ≤ 1
    rw [lowH_jp_one hN, hj]; exact hg1
  · show ‖(lowH (jp N' (fun w => φ (w - hpart y₀)) x) : QH n).2.2.1‖ ≤ 1
    rw [lowH_jp_two hN, hj]; linarith
  · show ‖(lowH (jp N' (fun w => φ (w - hpart y₀)) x) : QH n).2.2.2‖ ≤ 1
    rw [lowH_jp_three hN, hj]; exact hK3 _ hz6
  · show ‖jet 0 (fun w => φ (w - hpart y₀)) x‖ ≤ 4
    rw [hj, norm_jet_zero, Real.norm_eq_abs]
    have hb : ∀ y ∈ closedBall (0 : 𝔼) (11 / 2), ‖fderiv ℝ φ y‖ ≤ 1 / 2 := by
      intro y hy
      have hy6 : y ∈ ball (0 : 𝔼) 6 := closedBall_subset_ball (by norm_num) hy
      obtain ⟨-, -, -, -, -, -, hy3⟩ := hch.graph y hy6
      calc ‖fderiv ℝ φ y‖ ≤ ‖gradE φ y‖ := cb_norm_fderiv_le _ _
        _ ≤ δ + 6 * c₀ := hy3
        _ ≤ 1 / 2 := by linarith [hch.norm_lt]
    have hd' : ∀ y ∈ closedBall (0 : 𝔼) (11 / 2), DifferentiableAt ℝ φ y := fun y hy =>
      ((hch.smooth.contDiffAt (isOpen_ball.mem_nhds
        (closedBall_subset_ball (by norm_num) hy))).differentiableAt (by simp))
    have hzc : x - hpart y₀ ∈ closedBall (0 : 𝔼) (11 / 2) := by
      rw [mem_closedBall_zero_iff]
      have := mem_ball_zero_iff.1 hz6
      calc ‖x - hpart y₀‖ ≤ ‖x‖ + ‖hpart y₀‖ := norm_sub_le _ _
        _ ≤ 11 / 2 := by linarith
    have := (convex_closedBall (0 : 𝔼) (11 / 2)).norm_image_sub_le_of_norm_fderiv_le hd' hb
      (mem_closedBall_self (by norm_num)) hzc
    rw [hφ0, sub_zero, sub_zero, Real.norm_eq_abs] at this
    have hzn : ‖x - hpart y₀‖ ≤ 11 / 2 := by simpa using hzc
    nlinarith [norm_nonneg (x - hpart y₀)]

theorem gk_jet_norm_eq {φ : 𝔼 → ℝ} (hφ : ContDiffOn ℝ ∞ φ (ball (0 : 𝔼) 6)) {x : 𝔼}
    (hx : x ∈ ball (0 : 𝔼) 6) {m : ℕ} (hm : 1 ≤ m) :
    jet m (fun v => φ v - φ 0) x = jet m φ x :=
  cet_jet_sub_const_at (hφ.contDiffAt (isOpen_ball.mem_nhds hx)) _ m hm

theorem gk_energy3_norm {φ : 𝔼 → ℝ} (hφ : ContDiffOn ℝ ∞ φ (ball (0 : 𝔼) 6)) {R : ℝ} (hR : R ≤ 6)
    (m : ℕ) : energy3 m R (fun v => φ v - φ 0) = energy3 m R φ := by
  unfold energy3
  refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun measurableSet_ball fun x hx => ?_
  show ‖jet (3 + i) (fun v => φ v - φ 0) x‖ ^ 2 = ‖jet (3 + i) φ x‖ ^ 2
  rw [gk_jet_norm_eq hφ (ball_subset_ball hR hx) (by omega)]

theorem gk_ball_norm {φ : 𝔼 → ℝ} (hφ : ContDiffOn ℝ ∞ φ (ball (0 : 𝔼) 6)) {R : ℝ} (hR : R ≤ 6)
    {m : ℕ} (hm : 1 ≤ m) :
    ∫ x in ball (0 : 𝔼) R, ‖jet m (fun v => φ v - φ 0) x‖ ^ 2 = ∫ x in ball (0 : 𝔼) R, ‖jet m φ x‖ ^ 2 := by
  refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
  show ‖jet m (fun v => φ v - φ 0) x‖ ^ 2 = ‖jet m φ x‖ ^ 2
  rw [gk_jet_norm_eq hφ (ball_subset_ball hR hx) hm]

theorem gk_cut_norm {φ : 𝔼 → ℝ} (hφ : ContDiffOn ℝ ∞ φ (ball (0 : 𝔼) 6)) {ρ : 𝔼 → ℝ} {Λ : ℝ}
    (hρ : IsCutoff ρ Λ) {m : ℕ} (hm : 1 ≤ m) :
    ∫ x, ρ x ^ 2 * ‖jet m (fun v => φ v - φ 0) x‖ ^ 2 = ∫ x, ρ x ^ 2 * ‖jet m φ x‖ ^ 2 := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show ρ x ^ 2 * ‖jet m (fun v => φ v - φ 0) x‖ ^ 2 = ρ x ^ 2 * ‖jet m φ x‖ ^ 2
  by_cases h2 : x ∈ ball (0 : 𝔼) 2
  · rw [gk_jet_norm_eq hφ (ball_subset_ball (by norm_num) h2) hm]
  · rw [ca_rho_zero hρ h2]; ring

theorem gk_K3_norm {φ : 𝔼 → ℝ} (hφ : ContDiffOn ℝ ∞ φ (ball (0 : 𝔼) 6))
    (hK3 : ∀ x ∈ ball (0 : 𝔼) 6, ‖jet 3 φ x‖ ≤ 1) :
    ∀ x ∈ ball (0 : 𝔼) 6, ‖jet 3 (fun v => φ v - φ 0) x‖ ≤ 1 := by
  intro x hx
  rw [gk_jet_norm_eq hφ hx (by norm_num)]
  exact hK3 x hx

/-- **All the comparisons for one graph chart.** -/
theorem gk_chart_all [T2Space M] [CompactSpace M] [T2Space N]
    (atlas : IntAtlas (E := 𝔼) M) (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A)
    (hF : IsLagImmAK (n := n) A F) (hr : 0 < r) (D : DarbouxNet n A r) {ε δ : ℝ}
    (hD : IsDarbouxNet D ε δ) {k : Fin D.K} {c₀ : ℝ} {p : M} {y₀ : 𝕎} {σ : 𝔼 → M} {φ : 𝔼 → ℝ}
    (hch : IsGraphChartAK D k F c₀ δ p y₀ σ φ) (hK3 : ∀ x ∈ ball (0 : 𝔼) 6, ‖jet 3 φ x‖ ≤ 1)
    (hc₀1 : c₀ ≤ 1 / 100) (hδ8 : δ ≤ 1 / 8) :
    ∃ ψ : 𝔼 → ℝ, ContDiff ℝ ∞ ψ ∧
      (∀ N', 3 ≤ N' → ∀ x ∈ ball (0 : 𝔼) 5, jp N' ψ x ∈ admSetH n N' (KcetH n) 4) ∧
      (∀ l N'' : ℕ, l + 3 ≤ N'' →
        ∫ x in ball (0 : 𝔼) 4, eSymH (D.data k) l (jp N'' ψ x) ≤
          r ^ (2 * l + 2) / r ^ n * energyAK atlas A l F (fun _ => 1)) ∧
      (∀ m : ℕ, energy3 m (7 / 2) φ ≤ energy3 m (7 / 2 + 1 / 8) ψ) ∧
      (∀ m : ℕ, energy3 m 3 ψ ≤ energy3 m (7 / 2) φ) ∧
      (∀ (m j : ℕ) (R : ℝ), 3 ≤ j → j ≤ m + 3 → R ≤ 7 / 2 →
        ∫ x in ball (0 : 𝔼) R, ‖jet j φ x‖ ^ 2 ≤ energy3 m (7 / 2) φ) ∧
      (∀ {ρ : 𝔼 → ℝ} {Λ : ℝ}, IsCutoff ρ Λ → ∀ m : ℕ, 1 ≤ m →
        ∫ w, ρ (w - hpart y₀) ^ 2 * ‖jet m ψ w‖ ^ 2 = ∫ x, ρ x ^ 2 * ‖jet m φ x‖ ^ 2) ∧
      (∀ {ρ : 𝔼 → ℝ} {Λ : ℝ}, IsCutoff ρ Λ → ∀ l N'' : ℕ, l + 3 ≤ N'' →
        ∫ x in ball (0 : 𝔼) 6, ρ x ^ 2 * densAtAK A (fun d X => eDensH d X l) F σ x =
          r ^ n / r ^ (2 * l + 2) *
            ∫ w, ρ (w - hpart y₀) ^ 2 * eSymH (D.data k) l (jp N'' ψ w)) := by
  have hh : ‖hpart y₀‖ ≤ 1 / 8 := (norm_hpart_le y₀).trans (hch.norm_lt.le.trans hδ8)
  have hch' := cet_isGraphChartAK_sub_const hch
  have hK3' := gk_K3_norm hch.smooth hK3
  obtain ⟨ψ, hψ, hev, hint⟩ := cet_chart_energy_transfer atlas hdim hA hF hr D hD hch' hδ8
  refine ⟨ψ, hψ, fun N' hN' => gk_adm hch' (by simp) hK3' hc₀1 hδ8 hev hN', hint, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    rw [← gk_energy3_norm hch.smooth (R := 7 / 2) (by norm_num) m]
    exact gk_energy3_up hψ hev hh m (by norm_num)
  · intro m
    calc energy3 m 3 ψ ≤ energy3 m (3 + 1 / 8) (fun v => φ v - φ 0) :=
          gk_energy3_down hψ hev hh m (by norm_num)
      _ ≤ energy3 m (7 / 2) (fun v => φ v - φ 0) := gk_energy3_mono hψ hev hh m (by norm_num) (by norm_num)
      _ = energy3 m (7 / 2) φ := gk_energy3_norm hch.smooth (by norm_num) m
  · intro m j R hj3 hjm hR
    obtain ⟨i, rfl⟩ : ∃ i, j = 3 + i := ⟨j - 3, by omega⟩
    rw [← gk_energy3_norm hch.smooth (R := 7 / 2) (by norm_num) m,
      ← gk_ball_norm (m := 3 + i) hch.smooth (R := R) (by linarith) (by omega)]
    calc ∫ x in ball (0 : 𝔼) R, ‖jet (3 + i) (fun v => φ v - φ 0) x‖ ^ 2
        ≤ ∫ x in ball (0 : 𝔼) (7 / 2), ‖jet (3 + i) (fun v => φ v - φ 0) x‖ ^ 2 :=
          gk_int_mono hψ hev hh (3 + i) hR (by norm_num)
      _ ≤ energy3 m (7 / 2) (fun v => φ v - φ 0) := gk_single_le_energy3 _ _ (by omega)
  · intro ρ Λ hρ m hm
    rw [gk_cut_jet (ϕ := fun v => φ v - φ 0) hρ hev hh m, gk_cut_norm hch.smooth hρ hm]
  · intro ρ Λ hρ l N'' hN''
    have hDn : ∀ x ∈ ball (0 : 𝔼) 6, densAtAK A (fun d X => eDensH d X l) F σ x =
        r ^ n / r ^ (2 * l + 2) * eSymH (D.data k) l
          (jp N'' (fun v => (fun x => φ x - φ 0) (v - hpart y₀)) (x + hpart y₀)) := fun x hx =>
      densAtAK_graph_chart hdim hA hF hr D hD hch' hN'' hx
    exact gk_cut_dens (ϕ := fun v => φ v - φ 0) hρ hev hh (eSymH (D.data k) l) _ _ hDn

end Facts

end CWFlow.AK

/-- info: 'CWFlow.AK.gk_chart_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.gk_chart_all
