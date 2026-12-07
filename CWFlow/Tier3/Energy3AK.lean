import CWFlow.Tier3.ChartFactsAK
import CWFlow.Tier3.ChartEnergyH

/-!
# Chen–Warren Lemma 4.13 on an almost Kähler target (P14k)

Almost Kähler analogue of `exists_const_energy3_le_energyM`: for every graph chart of the net with the jet-3 bound
`‖jet 3 φ‖ ≤ 1`, the `L²` norms on `ball 0 (7/2)` of `D³φ, …, D^{m+3}φ` are bounded by
`C (1 + Σ_{l ≤ m} E_l(F))`, `E_l = energyAK l F 1`, with `C` independent of `F` and of the chart.
It combines `exists_const_energy3_le_eSymH` (uniformly over the finitely many net charts) with
`cet_chart_energy_transfer` (through `gk_chart_all`).
-/

open Set Function Metric MeasureTheory Filter
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Matrix Topology Manifold

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

section E3

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
  {A : AKMfd ι N} {r : ℝ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

theorem exists_const_energy3_le_energyAK [T2Space M] [CompactSpace M] [T2Space N]
    (atlas : IntAtlas (E := 𝔼) M) (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) (hr : 0 < r)
    (D : DarbouxNet n A r) {ε δ c₀ : ℝ} (hD : IsDarbouxNet D ε δ) (hc₀1 : c₀ ≤ 1 / 100)
    (hδ8 : δ ≤ 1 / 8) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : M → N}, IsLagImmAK (n := n) A F →
      ∀ {k : Fin D.K} {p : M} {y₀ : 𝕎} {σ : 𝔼 → M} {φ : 𝔼 → ℝ},
      IsGraphChartAK D k F c₀ δ p y₀ σ φ → (∀ x ∈ ball (0 : 𝔼) 6, ‖jet 3 φ x‖ ≤ 1) →
      energy3 m (7 / 2) φ ≤
        C * (1 + ∑ l ∈ Finset.range (m + 1), energyAK atlas A l F (fun _ => 1)) := by
  classical
  have hex : ∀ k : Fin D.K, ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : 𝔼 → ℝ, ContDiff ℝ ∞ φ →
      (∀ x ∈ ball (0 : 𝔼) (4 + 1), jp (m + 3) φ x ∈ admSetH n (m + 3) (KcetH n) 4) →
      energy3 m (7 / 2 + 1 / 8) φ ≤ C * (1 + ∑ l ∈ Finset.range (m + 1),
        ∫ x in ball (0 : 𝔼) 4, eSymH (D.data k) l (jp (m + 3) φ x)) := fun k =>
    exists_const_energy3_le_eSymH (hD.darboux k) isCompact_KcetH KcetH_subset_UH 4 m le_rfl
      (by norm_num) (by norm_num)
  choose C hC0 hC using hex
  obtain ⟨C0, hC0def⟩ : ∃ C0 : ℝ, C0 = ∑ k, C k := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = ∑ l ∈ Finset.range (m + 1), r ^ (2 * l + 2) / r ^ n := ⟨_, rfl⟩
  have hC00 : 0 ≤ C0 := by rw [hC0def]; exact Finset.sum_nonneg fun k _ => hC0 k
  have hB0 : 0 ≤ B := by
    rw [hBdef]; exact Finset.sum_nonneg fun l _ => by positivity
  refine ⟨C0 * (1 + B), mul_nonneg hC00 (by linarith), ?_⟩
  intro F hF k p y₀ σ φ hch hK3
  obtain ⟨ψ, hψ, hadm, hint, hup, -, -, -, -⟩ :=
    gk_chart_all atlas hdim hA hF hr D hD hch hK3 hc₀1 hδ8
  have hE : ∀ l, 0 ≤ energyAK atlas A l F (fun _ => 1) := fun l =>
    energyAK_nonneg atlas hA hF l (fun _ => zero_le_one)
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = ∑ l ∈ Finset.range (m + 1), energyAK atlas A l F (fun _ => 1) :=
    ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hSdef]; exact Finset.sum_nonneg fun l _ => hE l
  rw [← hSdef]
  have h1 := hC k ψ hψ (fun x hx => hadm (m + 3) (by omega) x (ball_subset_ball (by norm_num) hx))
  have h2 : ∑ l ∈ Finset.range (m + 1), ∫ x in ball (0 : 𝔼) 4, eSymH (D.data k) l (jp (m + 3) ψ x) ≤
      B * S := by
    calc ∑ l ∈ Finset.range (m + 1), ∫ x in ball (0 : 𝔼) 4, eSymH (D.data k) l (jp (m + 3) ψ x)
        ≤ ∑ l ∈ Finset.range (m + 1), r ^ (2 * l + 2) / r ^ n * energyAK atlas A l F (fun _ => 1) :=
          Finset.sum_le_sum fun l hl => hint l (m + 3) (by have := Finset.mem_range.1 hl; omega)
      _ ≤ ∑ l ∈ Finset.range (m + 1), B * energyAK atlas A l F (fun _ => 1) :=
          Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_right
            (by rw [hBdef]
                exact Finset.single_le_sum (f := fun l => r ^ (2 * l + 2) / r ^ n)
                  (fun l _ => by positivity) hl) (hE l)
      _ = B * S := by rw [hSdef, Finset.mul_sum]
  have hCk : C k ≤ C0 := by
    rw [hC0def]; exact Finset.single_le_sum (f := C) (fun k _ => hC0 k) (Finset.mem_univ k)
  calc energy3 m (7 / 2) φ ≤ energy3 m (7 / 2 + 1 / 8) ψ := hup m
    _ ≤ C k * (1 + ∑ l ∈ Finset.range (m + 1), ∫ x in ball (0 : 𝔼) 4, eSymH (D.data k) l (jp (m + 3) ψ x)) := h1
    _ ≤ C k * (1 + B * S) := mul_le_mul_of_nonneg_left (by linarith) (hC0 k)
    _ ≤ C0 * (1 + B * S) := mul_le_mul_of_nonneg_right hCk (by nlinarith [mul_nonneg hB0 hS0])
    _ ≤ C0 * (1 + B) * (1 + S) := by
        have : C0 * (1 + B) * (1 + S) - C0 * (1 + B * S) = C0 * (B + S) := by ring
        nlinarith [mul_nonneg hC00 (add_nonneg hB0 hS0)]

end E3

end CWFlow.AK

/-- info: 'CWFlow.AK.exists_const_energy3_le_energyAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.exists_const_energy3_le_energyAK
