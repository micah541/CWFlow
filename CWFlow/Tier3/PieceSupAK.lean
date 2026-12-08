import CWFlow.Tier3.PieceEnergyAK

/-!
# Uniform jet bounds for a graph piece from the energies (tier 3, P14l-c1)

`exists_const_piece_supAK`: for a graph piece over `ball 0 5` (a parametrization `σ'` with `Gmap ∘ σ' = y₀ + graphH φ`,
`|∇φ| ≤ 1/2`, `|D²φ|, |D³φ| ≤ 1`) of a Lagrangian immersion `F` with `energyAK l F ≤ E l` (`l ≤ m + n`), all jets of order
`m ≥ 1` of the shifted function `w ↦ φ(w − h)`, `h = hpartS y₀`, are bounded on `ball 0 2` by a constant depending only on
`D, r, m, E`.  (The value `φ` is not controlled by the energies.)
-/

open Set Function Metric MeasureTheory Filter
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Matrix Topology Manifold

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

section Sup

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
  {A : AKMfd ι N} {r : ℝ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

/-- **Jet bounds of a graph piece from the energies** (AK analogue of tier-1 `exists_const_piece_sup`). -/
theorem exists_const_piece_supAK [T2Space M] [CompactSpace M] [T2Space N]
    (atlas : IntAtlas (E := 𝔼) M) (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) (hr : 0 < r)
    (D : DarbouxNet n A r) {ε δ : ℝ} (hD : IsDarbouxNet D ε δ) (hδ8 : δ ≤ 1 / 8) (k : Fin D.K)
    (E : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : ℝ, ∀ {F : M → N}, IsLagImmAK (n := n) A F →
      (∀ l ≤ m + n, energyAK atlas A l F (fun _ => 1) ≤ E l) →
      ∀ {y₀ : 𝕎} {σ : 𝔼 → M} {φ : 𝔼 → ℝ}, ‖y₀‖ < δ → (∀ a, y₀ (Sum.inr a) = 0) →
      IsParam (ide n) (ball (0 : 𝔼) 5) σ → ContDiffOn ℝ ∞ φ (ball (0 : 𝔼) 5) →
      (∀ x ∈ ball (0 : 𝔼) 5, F (σ x) ∈ (chart (EuclideanSpace ℝ ι) (D.p k)).source ∧
        chart (EuclideanSpace ℝ ι) (D.p k) (F (σ x)) = D.Υ k (y₀ + graphH φ x) ∧
        y₀ + graphH φ x ∈ ball (0 : 𝕎) 10) →
      (∀ x ∈ ball (0 : 𝔼) 5, ‖gradE φ x‖ ≤ 1 / 2) →
      (∀ x ∈ ball (0 : 𝔼) 5, ‖jet 2 φ x‖ ≤ 1) → (∀ x ∈ ball (0 : 𝔼) 5, ‖jet 3 φ x‖ ≤ 1) →
      ∀ w ∈ ball (0 : 𝔼) 2, ‖jet m (fun w' => φ (w' - hpartS y₀)) w‖ ≤ C := by
  have hd : IsDarboux (D.data k) (ball (0 : 𝕎) 10) := hD.darboux k
  set Bn : ℕ → ℝ := fun l => r ^ (2 * l + 2) / r ^ n * E l with hBn
  obtain ⟨C, hC⟩ := gpA_exists_const_chart_supH (N := m + n + 3) hd isCompact_KcetH KcetH_subset_UH 4 m Bn
    (by omega) (by omega)
  refine ⟨C, fun {F} hF hE {y₀ σ φ} hy₀ hor hσ hsm hgraph hg hj2 hj3 w hw => ?_⟩
  have hh8 : ‖hpartS y₀‖ ≤ 1 / 8 := (norm_hpartS_le y₀).trans (hy₀.le.trans hδ8)
  set φ' : 𝔼 → ℝ := fun x => φ x - φ 0 with hφ'
  have hsm' : ContDiffOn ℝ ∞ φ' (ball (0 : 𝔼) 5) := hsm.sub contDiffOn_const
  have hgraph' : ∀ x ∈ ball (0 : 𝔼) 5, F (σ x) ∈ (chart (EuclideanSpace ℝ ι) (D.p k)).source ∧
      chart (EuclideanSpace ℝ ι) (D.p k) (F (σ x)) = D.Υ k (y₀ + graphH φ' x) ∧
      y₀ + graphH φ' x ∈ ball (0 : 𝕎) 10 := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hgraph x hx
    have e : graphH φ' x = graphH φ x := cet_graphH_sub_const φ _ x
    rw [e]
    exact ⟨h1, h2, h3⟩
  have hjet : ∀ j, 1 ≤ j → ∀ x ∈ ball (0 : 𝔼) 5, jet j φ' x = jet j φ x := fun j hj x hx =>
    cet_jet_sub_const_at (hsm.contDiffAt (isOpen_ball.mem_nhds hx)) _ j hj
  obtain ⟨ψ, hψ, hev, hint⟩ := pcA_piece_energy atlas hdim hA hF hr D hD hh8 hor hσ hsm' hgraph'
  have hg' : ∀ x ∈ ball (0 : 𝔼) 5, ‖gradE φ' x‖ ≤ 1 / 2 := by
    intro x hx
    have : gradE φ' x = gradE φ x := by
      unfold gradE
      simp only [hφ', fderiv_sub_const]
    rw [this]; exact hg x hx
  have hadm := pcA_adm hh8 hsm' (by simp [hφ']) hg'
    (fun x hx => by rw [hjet 2 (by norm_num) x hx]; exact hj2 x hx)
    (fun x hx => by rw [hjet 3 (by norm_num) x hx]; exact hj3 x hx) hev (N' := m + n + 3) (by omega)
  have hbd := hC ψ hψ hadm (fun l hl => by
    refine (hint l (m + n + 3) (by omega)).trans ?_
    exact mul_le_mul_of_nonneg_left (hE l hl) (by positivity)) w hw
  have hw92 : w ∈ ball (0 : 𝔼) (9 / 2) := ball_subset_ball (by norm_num) hw
  have hww : w - hpartS y₀ ∈ ball (0 : 𝔼) 5 := by
    rw [mem_ball_zero_iff] at hw ⊢
    calc ‖w - hpartS y₀‖ ≤ ‖w‖ + ‖hpartS y₀‖ := norm_sub_le _ _
      _ < 5 := by linarith
  have e1 : jet m ψ w = jet m (fun w' => φ' (w' - hpartS y₀)) w :=
    (jet_congr_of_eventuallyEq (hev w hw92) m).symm
  have e2 : jet m (fun w' => φ' (w' - hpartS y₀)) w = jet m (fun w' => φ (w' - hpartS y₀)) w := by
    have hc : ContDiffAt ℝ ∞ (fun w' => φ (w' - hpartS y₀)) w :=
      ContDiffAt.comp (g := φ) (f := fun w' : 𝔼 => w' - hpartS y₀) w
        (hsm.contDiffAt (isOpen_ball.mem_nhds hww)) (contDiff_id.sub contDiff_const).contDiffAt
    exact cet_jet_sub_const_at hc (φ 0) m hm
  rw [← e2, ← e1]
  exact hbd

end Sup

/-- info: 'CWFlow.AK.exists_const_piece_supAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_const_piece_supAK

end CWFlow.AK
