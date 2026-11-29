import CWFlow.Hairclip.U1P.RayFamilyV

/-!
# WP-19e: statement of U-1 (d), regularity part, on the moving far region (review R_WP19d O-1)

Records `writeup/lean_wp/WP19e/`. Text: `v44/U1_regularity_v44.tex:173` (U-1 (d): `z^A_k` continuous in `(τ, s)`,
`C^∞` in `s`; last sentence: the same for every energy compactly supported "in the region where (G) holds (the window
energies of Lemma U and the zone-III energies)"), `:194` (proof: `f = ∂_y𝓗(P(τ); y)` is `C^∞` in `y` with
`∂_τ∂_y^k f` continuous); `continuation_v44.tex:38` (the region of (G): `14 ≤ y ≤ Ymax(τ) = 700λ₁/λ(τ)`).

WP-19d's `U1d_statement` has the fixed top `Y₁` (`≤ min Ymax = 700`). Here the top is a function `Yt` continuous
on `[τ₁, τ′]` with `Yt > 184` (in the application `Yt = Ymax`, `U1DV.lean`), and the conclusion covers the region
`regionV τ₁ τ′ 14 Yt = {(τ, y) : τ ∈ [τ₁, τ′], 14 ≤ y ≤ Yt(τ)}`. Hypotheses: as `U1d_statement`, with the (G)
witnesses on `[14, Yt(τ)]` at every `τ`. Conclusion `U1dVConcl`: one `(Θr, H)`, `C^∞` on an open `W ⊇ regionV`,
the graph identity on `regionV`, and every (G)-witness at every `τ` (on `[14, Yt(τ)]`) equals `(H, Θr)(τ, ·)`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.U1P

open CWFlow.Curve CWFlow.Hairclip Step3 U1

/-- **Conclusion of U-1 (d), regularity part, moving top.** -/
structure U1dVConcl (S : Shrinker) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (t lam xi α : ℝ → ℝ) (τ₁ τ' : ℝ) (Yt : ℝ → ℝ)
    (W : Set (ℝ × ℝ)) (Θr H : ℝ × ℝ → ℝ) : Prop where
  W_open : IsOpen W
  region_sub : regionV τ₁ τ' yG0 Yt ⊆ W
  Θ_smooth : ContDiffOn ℝ ∞ Θr W
  H_smooth : ContDiffOn ℝ ∞ H W
  /-- `Γ_{P(τ)}(Θr(τ, y)) = e^{iθ_∞}(y + i H(τ, y))` for `14 ≤ y ≤ Yt(τ)` -/
  graph : ∀ p ∈ regionV τ₁ τ' yG0 Yt,
    FramePt.curve ⟨t p.1, lam p.1, xi p.1, α p.1⟩ γ (Θr p) = S.rayPt p.2 (H p)
  /-- every (G)-witness on `[14, Yt(τ)]` at `P(τ)` is `(H, Θr)(τ, ·)` -/
  unique : ∀ τ ∈ Icc τ₁ τ', ∀ u θ h ϑ : ℝ → ℝ,
    GRayAt S (FramePt.curve ⟨t τ, lam τ, xi τ, α τ⟩ γ) θtip (Yt τ) u θ h ϑ →
      ∀ y ∈ Icc yG0 (Yt τ), h y = H (τ, y) ∧ ϑ y = Θr (τ, y)

/-- **Theorem U-1 (d), regularity part, on the moving region `14 ≤ y ≤ Yt(τ)`** (U1:173, :194). -/
def U1dV_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ),
    IsCDF I γ → 3 / 2 ≤ S.k 0 → ‖S.Γ 0‖ ≤ 3 →
  ∀ (𝒪 : Set P4) (Aa Ab Aβ : P4 → ℝ), IsOpen 𝒪 →
    ContDiffOn ℝ ∞ Aa 𝒪 → ContDiffOn ℝ ∞ Ab 𝒪 → ContDiffOn ℝ ∞ Aβ 𝒪 →
  ∀ (t lam xi α : ℝ → ℝ) (τ₁ τ' : ℝ) (Yt : ℝ → ℝ), τ₁ < τ' →
    ContinuousOn Yt (Icc τ₁ τ') → (∀ τ ∈ Icc τ₁ τ', 184 < Yt τ) →
    (∀ τ ∈ Icc τ₁ τ', K5.framePt4 t lam xi α τ ∈ 𝒪 ∧ t τ ∈ I ∧ 0 < lam τ ∧
      HasDerivWithinAt t (lam τ ^ 4) (Icc τ₁ τ') τ ∧
      HasDerivWithinAt lam (-(1 / 4 - Aa (K5.framePt4 t lam xi α τ)) * lam τ) (Icc τ₁ τ') τ ∧
      HasDerivWithinAt xi (-(lam τ * Ab (K5.framePt4 t lam xi α τ))) (Icc τ₁ τ') τ ∧
      HasDerivWithinAt α (D.lamt * α τ + Aβ (K5.framePt4 t lam xi α τ)) (Icc τ₁ τ') τ) →
    (∀ τ ∈ Icc τ₁ τ', ∃ u θ h ϑ : ℝ → ℝ,
      GRayAt S (FramePt.curve ⟨t τ, lam τ, xi τ, α τ⟩ γ) θtip (Yt τ) u θ h ϑ) →
      ∃ (W : Set (ℝ × ℝ)) (Θr H : ℝ × ℝ → ℝ), U1dVConcl S γ θtip t lam xi α τ₁ τ' Yt W Θr H

set_option pp.parens true in
#print regionV
set_option pp.parens true in
#print U1dVConcl
set_option pp.parens true in
#print U1dV_statement

end CWFlow.Hairclip.U1P
