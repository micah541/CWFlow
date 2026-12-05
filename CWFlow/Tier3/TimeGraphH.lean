import CWFlow.Extension.TimeGraph
import CWFlow.Tier3.GraphRadiusHJ0

/-!
# A smooth family of Lagrangian immersions is a family of graphs, in Darboux coordinates (tier 3, P14j)

The Lagrangian condition `ω_can(∂_a Y, ∂_b Y) = 0` of `Y_t` in Darboux data does not depend on `h`, and in terms
of the standard structure `J0` of `𝕎 = ℝⁿ × ℝⁿ` it reads `⟪J0 DY u, DY w⟫ = 0` (`inner_J0`). Hence tier 1's
`exists_time_graph` applies verbatim with `(V, J, U) = (𝕎, J0, U0)`, and `graphX J0 U0 y₀ φ = y₀ + graphH φ`.

* `graphX_J0_U0`: `graphX J0 U0 y₀ φ x = y₀ + graphH φ x`.
* `lag_J0_of_isLagH`: `IsLagH d X Ω` in Darboux data gives the flat form `⟪J0 DX u, DX w⟫ = 0`.
* `exists_time_graphH`: `exists_time_graph` for `(𝕎, J0, U0)` with graphs `y₀ + graphH`.
-/

open Set Metric
open CWFlow.Extension
open scoped ContDiff Topology RealInnerProductSpace

namespace CWFlow.AK

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

theorem graphX_J0_U0 (y₀ : 𝕎) (φ : 𝔼 → ℝ) (x : 𝔼) :
    graphX (J0 (n := n)) U0 y₀ φ x = y₀ + graphH φ x := by
  ext (a | a) <;> simp [graphX, gradE, graphH]

theorem finrank_W : Module.finrank ℝ (EuclideanSpace ℝ (Fin n ⊕ Fin n)) = 2 * n := by
  simp [two_mul]

/-- The flat form of the Lagrangian condition. -/
theorem lag_J0_of_isLagH {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} (hd : IsDarboux d O) {X : 𝔼 → 𝕎}
    {Ω : Set 𝔼} (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) {x : 𝔼} (hx : x ∈ Ω) (u w : 𝔼) :
    ⟪J0 (fderiv ℝ X x u), fderiv ℝ X x w⟫ = 0 := by
  have hb : ∀ a b : Fin n, ⟪J0 (fderiv ℝ X x (ebn a)), fderiv ℝ X x (ebn b)⟫ = 0 := by
    intro a b
    rw [inner_J0]
    have := hX.lag x hx a b
    rw [hd.om_can _ (hXO x hx)] at this
    simpa [dXi] using this
  have hu : u = ∑ a, u a • ebn a := cd_expand u
  have hw : w = ∑ b, w b • ebn b := cd_expand w
  rw [hu, hw]
  simp only [map_sum, map_smul, inner_sum, sum_inner, inner_smul_left, inner_smul_right]
  simp [hb]

theorem exists_time_graphH [FiniteDimensional ℝ 𝕎] (y₀ : 𝕎)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) {R : ℝ} {Y : ℝ × 𝔼 → 𝕎}
    (hY : ContDiffOn ℝ ∞ Y (Ioo a b ×ˢ ball (0 : 𝔼) R))
    (hlag : ∀ t ∈ Ioo a b, ∀ y ∈ ball (0 : 𝔼) R, ∀ u w,
      ⟪J0 (fderiv ℝ (fun y' => Y (t, y')) y u), fderiv ℝ (fun y' => Y (t, y')) y w⟫ = 0)
    (hgraph : ∀ y ∈ ball (0 : 𝔼) R, horC U0 y₀ (Y (t₀, y)) = y)
    {r R' : ℝ} (hr : 0 < r) (hrR' : r < R') (hR'R : R' < R) :
    ∃ δ > 0, Ioo (t₀ - δ) (t₀ + δ) ⊆ Ioo a b ∧
      ∃ (ξ : ℝ × 𝔼 → 𝔼) (φ : ℝ × 𝔼 → ℝ),
        ContDiffOn ℝ ∞ ξ (Ioo (t₀ - δ) (t₀ + δ) ×ˢ ball (0 : 𝔼) r) ∧
        ContDiffOn ℝ ∞ φ (Ioo (t₀ - δ) (t₀ + δ) ×ˢ ball (0 : 𝔼) r) ∧
        ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
          InjOn (fun y => horC U0 y₀ (Y (t, y))) (ball (0 : 𝔼) R') ∧
          (∀ y ∈ ball (0 : 𝔼) R',
            Function.Injective (fderiv ℝ (fun y' => horC U0 y₀ (Y (t, y'))) y) ∧
            ‖fderiv ℝ (fun y' => horC U0 y₀ (Y (t, y'))) y - ContinuousLinearMap.id ℝ _‖ ≤ 1 / 4) ∧
          (∀ x ∈ ball (0 : 𝔼) r,
            ξ (t, x) ∈ ball (0 : 𝔼) R' ∧ horC U0 y₀ (Y (t, ξ (t, x))) = x ∧
            Y (t, ξ (t, x)) = y₀ + graphH (fun x' => φ (t, x')) x) ∧
          (∀ y ∈ ball (0 : 𝔼) R',
            horC U0 y₀ (Y (t, y)) ∈ ball (0 : 𝔼) r → ξ (t, horC U0 y₀ (Y (t, y))) = y) ∧
          φ (t, 0) = 0 := by
  obtain ⟨δ, hδ, hsub, ξ, φ, hξ, hφ, hper⟩ := exists_time_graph (J := J0) J0_inner J0_J0 isLagFrame_U0
    finrank_W y₀ ht₀ hY hlag hgraph hr hrR' hR'R
  refine ⟨δ, hδ, hsub, ξ, φ, hξ, hφ, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hper t ht
  refine ⟨h1, h2, fun x hx => ?_, h4, h5⟩
  obtain ⟨e1, e2, e3⟩ := h3 x hx
  exact ⟨e1, e2, by rw [e3, graphX_J0_U0]⟩

/-- info: 'CWFlow.AK.exists_time_graphH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_time_graphH

end CWFlow.AK
