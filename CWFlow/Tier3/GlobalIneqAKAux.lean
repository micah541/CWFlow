import CWFlow.Tier3.Energy3AK
import CWFlow.Tier3.ChartAbsorbH

/-!
# The chart inequalities (G2), (G3) for the energy of an immersion into an almost Kähler manifold (P14k)

Almost Kähler analogues of `gi_chart_top`, `gi_chart_next` (`Extension/GlobalIneq.lean`), uniform over the finitely
many charts `k : Fin D.K` of the Darboux net.  For a graph chart `(k, p, y₀, σ, φ)` of `F` with `‖jet 3 φ‖ ≤ 1`
and a cut-off `ρ` with `tsupport ρ ⊆ ball 0 (7/4)`:

* `exists_const_chart_topAK`:
  `∫_{ball 0 6} ρ² densAtAK (eDensH · (k+2)) F σ ≤ A₂ ∫ ρ² |jet (k+5) φ|² + A₂ (1 + energy3 (k+1) (7/2) φ)`;
* `exists_const_chart_nextAK`: for `ε > 0`,
  `∫_{ball 0 6} ρ² densAtAK (eDensH · (k+1)) F σ ≤ ε energy3 (k+2) (7/2) φ + c (1 + energy3 k (7/2) φ)`.
-/

open Set Function Metric MeasureTheory Filter
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Matrix Topology Manifold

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
  {A : AKMfd ι N} {r : ℝ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

theorem exists_const_chart_topAK [T2Space M] [CompactSpace M] [T2Space N]
    (atlas : IntAtlas (E := 𝔼) M) (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) (hr : 0 < r)
    (D : DarbouxNet n A r) {ε δ c₀ : ℝ} (hD : IsDarbouxNet D ε δ) (hc₀1 : c₀ ≤ 1 / 100)
    (hδ8 : δ ≤ 1 / 8) (k : ℕ) (Λ : ℝ) :
    ∃ A₂ : ℝ, 0 ≤ A₂ ∧ ∀ {F : M → N}, IsLagImmAK (n := n) A F →
      ∀ {kj : Fin D.K} {p : M} {y₀ : 𝕎} {σ : 𝔼 → M} {φ : 𝔼 → ℝ},
      IsGraphChartAK D kj F c₀ δ p y₀ σ φ → (∀ x ∈ ball (0 : 𝔼) 6, ‖jet 3 φ x‖ ≤ 1) →
      ∀ {ρ : 𝔼 → ℝ}, IsCutoff ρ Λ → tsupport ρ ⊆ ball (0 : 𝔼) (7 / 4) →
      ∫ x in ball (0 : 𝔼) 6, ρ x ^ 2 * densAtAK A (fun d X => eDensH d X (k + 2)) F σ x ≤
        A₂ * (∫ x, ρ x ^ 2 * ‖jet (k + 5) φ x‖ ^ 2) + A₂ * (1 + energy3 (k + 1) (7 / 2) φ) := by
  classical
  have hex : ∀ kj : Fin D.K, ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : 𝔼 → ℝ, IsCutoff ρ Λ → ∀ φ : 𝔼 → ℝ,
      ContDiff ℝ ∞ φ → (∀ x ∈ ball (0 : 𝔼) 3, jp (k + 7) φ x ∈ admSetH n (k + 7) (KcetH n) 4) →
      ∫ x, ρ x ^ 2 * eSymH (D.data kj) (k + 2) (jp (k + 7) φ x) ≤
        C * (∫ x, ρ x ^ 2 * ‖jet (k + 5) φ x‖ ^ 2) + C * (1 + energy3 (k + 1) 3 φ) := fun kj =>
    exists_const_eSymH_top_le (hD.darboux kj) isCompact_KcetH KcetH_subset_UH 4
      (N := k + 7) (k := k) le_rfl Λ
  choose C hC0 hC using hex
  obtain ⟨C0, hC0def⟩ : ∃ C0 : ℝ, C0 = ∑ kj, C kj := ⟨_, rfl⟩
  have hC00 : 0 ≤ C0 := by rw [hC0def]; exact Finset.sum_nonneg fun kj _ => hC0 kj
  have hc : 0 ≤ r ^ n / r ^ (2 * (k + 2) + 2) := by positivity
  refine ⟨r ^ n / r ^ (2 * (k + 2) + 2) * C0, mul_nonneg hc hC00, ?_⟩
  intro F hF kj p y₀ σ φ hch hK3 ρ hρ hρs
  obtain ⟨ψ, hψ, hadm, -, -, hdown, -, hcut, hdens⟩ :=
    gk_chart_all atlas hdim hA hF hr D hD hch hK3 hc₀1 hδ8
  have hh : ‖hpart y₀‖ ≤ 1 / 8 := (norm_hpart_le y₀).trans (hch.norm_lt.le.trans hδ8)
  have hρ' : IsCutoff (fun w => ρ (w - hpart y₀)) Λ := isCutoff_shift hρ hρs hh
  have h1 : ∫ w, ρ (w - hpart y₀) ^ 2 * eSymH (D.data kj) (k + 2) (jp (k + 7) ψ w) ≤
      C kj * (∫ w, ρ (w - hpart y₀) ^ 2 * ‖jet (k + 5) ψ w‖ ^ 2) +
        C kj * (1 + energy3 (k + 1) 3 ψ) :=
    hC kj _ hρ' ψ hψ (fun x hx => hadm (k + 7) (by omega) x (ball_subset_ball (by norm_num) hx))
  rw [hdens hρ (k + 2) (k + 7) (by omega)]
  rw [hcut hρ (k + 5) (by omega)] at h1
  have h3 := hdown (k + 1)
  have hI : 0 ≤ ∫ x, ρ x ^ 2 * ‖jet (k + 5) φ x‖ ^ 2 :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have he : 0 ≤ energy3 (k + 1) (7 / 2) φ := energy3_nonneg' _ _ _
  have hCk : C kj ≤ C0 := by
    rw [hC0def]; exact Finset.single_le_sum (f := C) (fun kj _ => hC0 kj) (Finset.mem_univ kj)
  have h4 : ∫ w, ρ (w - hpart y₀) ^ 2 * eSymH (D.data kj) (k + 2) (jp (k + 7) ψ w) ≤
      C0 * (∫ x, ρ x ^ 2 * ‖jet (k + 5) φ x‖ ^ 2) + C0 * (1 + energy3 (k + 1) (7 / 2) φ) := by
    have e1 : C kj * (1 + energy3 (k + 1) 3 ψ) ≤ C kj * (1 + energy3 (k + 1) (7 / 2) φ) :=
      mul_le_mul_of_nonneg_left (by linarith) (hC0 kj)
    have e2 : C kj * (∫ x, ρ x ^ 2 * ‖jet (k + 5) φ x‖ ^ 2) ≤ C0 * (∫ x, ρ x ^ 2 * ‖jet (k + 5) φ x‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hCk hI
    have e3 : C kj * (1 + energy3 (k + 1) (7 / 2) φ) ≤ C0 * (1 + energy3 (k + 1) (7 / 2) φ) :=
      mul_le_mul_of_nonneg_right hCk (by linarith)
    linarith
  calc r ^ n / r ^ (2 * (k + 2) + 2) *
        ∫ w, ρ (w - hpart y₀) ^ 2 * eSymH (D.data kj) (k + 2) (jp (k + 7) ψ w)
      ≤ r ^ n / r ^ (2 * (k + 2) + 2) *
        (C0 * (∫ x, ρ x ^ 2 * ‖jet (k + 5) φ x‖ ^ 2) + C0 * (1 + energy3 (k + 1) (7 / 2) φ)) :=
        mul_le_mul_of_nonneg_left h4 hc
    _ = _ := by ring

theorem exists_const_chart_nextAK [T2Space M] [CompactSpace M] [T2Space N]
    (atlas : IntAtlas (E := 𝔼) M) (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) (hr : 0 < r)
    (D : DarbouxNet n A r) {ε₀ δ c₀ : ℝ} (hD : IsDarbouxNet D ε₀ δ) (hc₀1 : c₀ ≤ 1 / 100)
    (hδ8 : δ ≤ 1 / 8) (k : ℕ) (Λ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {F : M → N}, IsLagImmAK (n := n) A F →
      ∀ {kj : Fin D.K} {p : M} {y₀ : 𝕎} {σ : 𝔼 → M} {φ : 𝔼 → ℝ},
      IsGraphChartAK D kj F c₀ δ p y₀ σ φ → (∀ x ∈ ball (0 : 𝔼) 6, ‖jet 3 φ x‖ ≤ 1) →
      ∀ {ρ : 𝔼 → ℝ}, IsCutoff ρ Λ → tsupport ρ ⊆ ball (0 : 𝔼) (7 / 4) →
      ∫ x in ball (0 : 𝔼) 6, ρ x ^ 2 * densAtAK A (fun d X => eDensH d X (k + 1)) F σ x ≤
        ε * energy3 (k + 2) (7 / 2) φ + c * (1 + energy3 k (7 / 2) φ) := by
  classical
  have hcc : 0 < r ^ n / r ^ (2 * (k + 1) + 2) := by positivity
  obtain ⟨cc, hccdef⟩ : ∃ cc : ℝ, cc = r ^ n / r ^ (2 * (k + 1) + 2) := ⟨_, rfl⟩
  rw [← hccdef] at hcc
  have hε₁ : 0 < ε / cc := div_pos hε hcc
  have hex : ∀ kj : Fin D.K, ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : 𝔼 → ℝ, IsCutoff ρ Λ → ∀ φ : 𝔼 → ℝ,
      ContDiff ℝ ∞ φ → (∀ x ∈ ball (0 : 𝔼) 3, jp (k + 7) φ x ∈ admSetH n (k + 7) (KcetH n) 4) →
      ∫ x, ρ x ^ 2 * eSymH (D.data kj) (k + 1) (jp (k + 7) φ x) ≤
        ε / cc * (∫ x in ball (0 : 𝔼) 3, ‖jet (k + 5) φ x‖ ^ 2) + C * (1 + energy3 k 3 φ) := fun kj =>
    exists_const_eSymH_next_le (hD.darboux kj) isCompact_KcetH KcetH_subset_UH 4
      (N := k + 7) (k := k) le_rfl Λ hε₁
  choose C hC0 hC using hex
  obtain ⟨C0, hC0def⟩ : ∃ C0 : ℝ, C0 = ∑ kj, C kj := ⟨_, rfl⟩
  have hC00 : 0 ≤ C0 := by rw [hC0def]; exact Finset.sum_nonneg fun kj _ => hC0 kj
  refine ⟨cc * C0, mul_nonneg hcc.le hC00, ?_⟩
  intro F hF kj p y₀ σ φ hch hK3 ρ hρ hρs
  obtain ⟨ψ, hψ, hadm, -, -, hdown, -, -, hdens⟩ :=
    gk_chart_all atlas hdim hA hF hr D hD hch hK3 hc₀1 hδ8
  have hh : ‖hpart y₀‖ ≤ 1 / 8 := (norm_hpart_le y₀).trans (hch.norm_lt.le.trans hδ8)
  have hρ' : IsCutoff (fun w => ρ (w - hpart y₀)) Λ := isCutoff_shift hρ hρs hh
  have h1 : ∫ w, ρ (w - hpart y₀) ^ 2 * eSymH (D.data kj) (k + 1) (jp (k + 7) ψ w) ≤
      ε / cc * (∫ x in ball (0 : 𝔼) 3, ‖jet (k + 5) ψ x‖ ^ 2) + C kj * (1 + energy3 k 3 ψ) :=
    hC kj _ hρ' ψ hψ (fun x hx => hadm (k + 7) (by omega) x (ball_subset_ball (by norm_num) hx))
  rw [hdens hρ (k + 1) (k + 7) (by omega), ← hccdef]
  have hX : ∫ x in ball (0 : 𝔼) 3, ‖jet (k + 5) ψ x‖ ^ 2 ≤ energy3 (k + 2) (7 / 2) φ := by
    refine le_trans ?_ (hdown (k + 2))
    rw [show k + 5 = 3 + (k + 2) by omega]
    exact gk_single_le_energy3 ψ 3 le_rfl
  have h3 := hdown k
  have he : 0 ≤ energy3 k (7 / 2) φ := energy3_nonneg' _ _ _
  have hCk : C kj ≤ C0 := by
    rw [hC0def]; exact Finset.single_le_sum (f := C) (fun kj _ => hC0 kj) (Finset.mem_univ kj)
  have h4 : ∫ w, ρ (w - hpart y₀) ^ 2 * eSymH (D.data kj) (k + 1) (jp (k + 7) ψ w) ≤
      ε / cc * energy3 (k + 2) (7 / 2) φ + C0 * (1 + energy3 k (7 / 2) φ) := by
    have e1 : ε / cc * (∫ x in ball (0 : 𝔼) 3, ‖jet (k + 5) ψ x‖ ^ 2) ≤
        ε / cc * energy3 (k + 2) (7 / 2) φ := mul_le_mul_of_nonneg_left hX hε₁.le
    have e2 : C kj * (1 + energy3 k 3 ψ) ≤ C kj * (1 + energy3 k (7 / 2) φ) :=
      mul_le_mul_of_nonneg_left (by linarith) (hC0 kj)
    have e3 : C kj * (1 + energy3 k (7 / 2) φ) ≤ C0 * (1 + energy3 k (7 / 2) φ) :=
      mul_le_mul_of_nonneg_right hCk (by linarith)
    linarith
  calc cc * ∫ w, ρ (w - hpart y₀) ^ 2 * eSymH (D.data kj) (k + 1) (jp (k + 7) ψ w)
      ≤ cc * (ε / cc * energy3 (k + 2) (7 / 2) φ + C0 * (1 + energy3 k (7 / 2) φ)) :=
        mul_le_mul_of_nonneg_left h4 hcc.le
    _ = ε * energy3 (k + 2) (7 / 2) φ + cc * C0 * (1 + energy3 k (7 / 2) φ) := by
        field_simp

end Aux

end CWFlow.AK

/-- info: 'CWFlow.AK.exists_const_chart_topAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.exists_const_chart_topAK

/-- info: 'CWFlow.AK.exists_const_chart_nextAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.exists_const_chart_nextAK
