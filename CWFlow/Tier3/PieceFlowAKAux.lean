import CWFlow.Tier3.PersistAK
import CWFlow.Tier3.TimeGraphUnifH
import CWFlow.Tier3.PotReparamH
import CWFlow.Extension.PieceFlow

/-!
# The flow in a graph chart, on the whole persistence interval (tier 3, P14l part a)

Almost Kähler version of `Extension/PieceFlow.lean` (`exists_piece_flow`).  A flow `Φ` (`IsFlowAKM`) with a graph chart
`(k, y₀, σ, φ₀)` of `Φ t₀` whose lift `Y_t = Gmap (Φ t) (D.p k) (D.Υ k) ∘ σ` stays in the net chart
(`GoodSet`) with `horC U0 y₀ ∘ Y_t` `C¹`-close to the identity and small slope on `(t₀, T)` (the conclusion of
`exists_persistAK`) is described on all of `(t₀, T)` by one graph function `φ(t, ·)` over `ball 0 5`:

* `Y_t ∘ ξ_t = y₀ + graphH φ_t`, `σ ∘ ξ_t` is a parametrization of the piece of `M` over `ball 0 5`;
* `∂ₜφ = κ · potSymH (D.data k) (jp 4 (φ_t(· − h)) (· + h))`, `h = hpartS y₀`, `κ = ((r²)⁻¹)²`;
* `|∇φ| ≤ 1/2`, `|D²φ| ≤ 2c₀`;
* the horizontal coordinate obeys `∂ₜ χ = horCL U0 (κ • velH (D.data k) Y_t)`.
-/

open Set Function Metric TopologicalSpace
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Matrix Topology Manifold RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

section Param

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The piece over `ball 0 5` of a parametrization `σ` of `ball 0 6` reparametrized by the inverse `ξ` of the horizontal
map `τ` (abstract version of `pf_isParam`). -/
theorem pfA_isParam {σ : 𝔼 → M} (hσ : IsParam (ide n) (ball (0 : 𝔼) 6) σ) {τ : 𝔼 → 𝔼} {κ : M → 𝔼}
    {ξ : 𝔼 → 𝔼} (hτc : ContinuousOn τ (ball (0 : 𝔼) 6))
    (hτd : ∀ y ∈ ball (0 : 𝔼) 6, DifferentiableAt ℝ τ y)
    (hκc : ContinuousOn κ (σ '' ball (0 : 𝔼) 6)) (hκ : ∀ y ∈ ball (0 : 𝔼) 6, κ (σ y) = τ y)
    (hξ : ContDiffOn ℝ ∞ ξ (ball (0 : 𝔼) 5))
    (hpos : ∀ x ∈ ball (0 : 𝔼) 5, ξ x ∈ ball (0 : 𝔼) (11 / 2) ∧ τ (ξ x) = x)
    (hleft : ∀ y ∈ ball (0 : 𝔼) (11 / 2), τ y ∈ ball (0 : 𝔼) 5 → ξ (τ y) = y) :
    IsParam (ide n) (ball (0 : 𝔼) 5) (fun x => σ (ξ x)) := by
  have h56 : ball (0 : 𝔼) (11 / 2) ⊆ ball (0 : 𝔼) 6 := ball_subset_ball (by norm_num)
  have hmaps : ∀ x ∈ ball (0 : 𝔼) 5, ξ x ∈ ball (0 : 𝔼) 6 := fun x hx => h56 (hpos x hx).1
  have hξc : ContinuousOn ξ (ball (0 : 𝔼) 5) := hξ.continuousOn
  have hcont : ContinuousOn (fun x => σ (ξ x)) (ball (0 : 𝔼) 5) := hσ.cont.comp hξc hmaps
  have hts : ∀ z : M, ∀ x ∈ ball (0 : 𝔼) 5 ∩ (fun x => σ (ξ x)) ⁻¹' (extChartAt 𝓘(ℝ, 𝔼) z).source,
      ContDiffAt ℝ ∞ (chartFwd (ide n) z ∘ fun x => σ (ξ x)) x := by
    intro z x hx
    obtain ⟨hxB, hxS⟩ := hx
    have hW := im_isOpen_W (ide n) hσ z
    have hmem : ξ x ∈ ball (0 : 𝔼) 6 ∩ σ ⁻¹' (extChartAt 𝓘(ℝ, 𝔼) z).source := ⟨hmaps x hxB, hxS⟩
    have h1 : ContDiffAt ℝ ∞ (chartFwd (ide n) z ∘ σ) (ξ x) :=
      (hσ.trans_smooth z).contDiffAt (hW.mem_nhds hmem)
    have h2 : ContDiffAt ℝ ∞ ξ x := hξ.contDiffAt (isOpen_ball.mem_nhds hxB)
    exact h1.comp x h2
  have hdetξ : ∀ x ∈ ball (0 : 𝔼) 5, (fderiv ℝ ξ x).det ≠ 0 := by
    intro x hx
    have hτd' : DifferentiableAt ℝ ξ x := (hξ.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
    have hmem := (hpos x hx).1
    have h := im_det_ne_zero_of_left_inv hτd' (hτd _ (h56 hmem)) ?_
    · rw [im_det_eq_jacM]; exact h
    · filter_upwards [isOpen_ball.mem_nhds hx] with w hw
      exact (hpos w hw).2
  refine
  { isOpen := isOpen_ball
    injOn := ?_
    isOpen_image := ?_
    cont := hcont
    inv := ⟨κ, hκc.mono ?_, fun x hx => by rw [hκ (ξ x) (hmaps x hx)]; exact (hpos x hx).2⟩
    trans_smooth := fun z x hx => (hts z x hx).contDiffWithinAt
    trans_det := ?_ }
  · intro a ha b hb hab
    have h1 : ξ a = ξ b := hσ.injOn (hmaps a ha) (hmaps b hb) hab
    calc a = τ (ξ a) := (hpos a ha).2.symm
      _ = τ (ξ b) := by rw [h1]
      _ = b := (hpos b hb).2
  · obtain ⟨κ', hκc', hκ'⟩ := hσ.inv
    have hSo : IsOpen (ball (0 : 𝔼) (11 / 2) ∩ τ ⁻¹' ball (0 : 𝔼) 5) :=
      (hτc.mono h56).isOpen_inter_preimage isOpen_ball isOpen_ball
    have hopen := hκc'.isOpen_inter_preimage hσ.isOpen_image hSo
    have himg : (fun x => σ (ξ x)) '' ball (0 : 𝔼) 5 = σ '' ball (0 : 𝔼) 6 ∩
        κ' ⁻¹' (ball (0 : 𝔼) (11 / 2) ∩ τ ⁻¹' ball (0 : 𝔼) 5) := by
      ext q
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨⟨ξ x, hmaps x hx, rfl⟩, ?_⟩
        show κ' (σ (ξ x)) ∈ ball (0 : 𝔼) (11 / 2) ∩ τ ⁻¹' ball (0 : 𝔼) 5
        rw [hκ' _ (hmaps x hx)]
        exact ⟨(hpos x hx).1, by
          show τ (ξ x) ∈ ball (0 : 𝔼) 5
          rw [(hpos x hx).2]; exact hx⟩
      · rintro ⟨⟨y, hy, rfl⟩, hS⟩
        have hS' : κ' (σ y) ∈ ball (0 : 𝔼) (11 / 2) ∩ τ ⁻¹' ball (0 : 𝔼) 5 := hS
        rw [hκ' y hy] at hS'
        obtain ⟨hy', hy5⟩ := hS'
        refine ⟨τ y, hy5, ?_⟩
        show σ (ξ (τ y)) = σ y
        rw [hleft y hy' hy5]
    rw [himg]
    exact hopen
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨ξ x, hmaps x hx, rfl⟩
  · intro z x hx
    obtain ⟨hxB, hxS⟩ := hx
    rw [← im_det_eq_jacM]
    have hW := im_isOpen_W (ide n) hσ z
    have hmem : ξ x ∈ ball (0 : 𝔼) 6 ∩ σ ⁻¹' (extChartAt 𝓘(ℝ, 𝔼) z).source := ⟨hmaps x hxB, hxS⟩
    have h1 : ContDiffAt ℝ ∞ (chartFwd (ide n) z ∘ σ) (ξ x) :=
      (hσ.trans_smooth z).contDiffAt (hW.mem_nhds hmem)
    have hg : DifferentiableAt ℝ (chartFwd (ide n) z ∘ σ) (ξ x) := h1.differentiableAt (by simp)
    have hξd : DifferentiableAt ℝ ξ x :=
      (hξ.contDiffAt (isOpen_ball.mem_nhds hxB)).differentiableAt (by simp)
    have hd1 := hσ.trans_det z (ξ x) hmem
    rw [← im_det_eq_jacM] at hd1
    have e : fderiv ℝ (chartFwd (ide n) z ∘ fun x => σ (ξ x)) x =
        (fderiv ℝ (chartFwd (ide n) z ∘ σ) (ξ x)).comp (fderiv ℝ ξ x) :=
      fderiv_comp (g := chartFwd (ide n) z ∘ σ) x hg hξd
    rw [e]
    have : ((fderiv ℝ (chartFwd (ide n) z ∘ σ) (ξ x)).comp (fderiv ℝ ξ x)).det =
        (fderiv ℝ (chartFwd (ide n) z ∘ σ) (ξ x)).det * (fderiv ℝ ξ x).det := by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp]
      rfl
    rw [this]
    exact mul_ne_zero hd1 (hdetξ x hxB)

end Param

end CWFlow.AK
