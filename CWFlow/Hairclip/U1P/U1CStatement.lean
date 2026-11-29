import CWFlow.Hairclip.U1P.U1Main
import CWFlow.Hairclip.EIS.Defs

/-!
# WP-19e: statement of Theorem U-1 (c) (the flux-lemma regularity)

Records `writeup/lean_wp/WP19e/`. Text: `v44/U1_regularity_v44.tex:171` (U-1 (c)), proof `:186`;
`v44/flux2_lemma_v44.tex:68` (`M_l² = ∫_OR (∂ˡg)²`, `N_l² = ∫_OR W(∂ˡg)²`, `s₂ = sup_OR |g″|`), `:80` (Agmon),
`:107–110` (`𝔇_int = N₄ + 𝔞₃N₃`, `𝔛_int = x₃N₃ + d₁₁₀N̄₂s₂`, `φ₂ = (1/(2λ₁) + ½)𝔛_int² + (1/(2λ₂) + ½)𝔇_int²`);
`v44/ei_lemma_v4c_v44.tex:79–80` (`K₀^OR`, `K₂^OR`, Lean `EIS.K0OR`, `EIS.K2OR`).

Objects at one time, for a function `w` (in the application the slice `w(τ, ·)` of the U-1 chart, `wSl`), with
`g = w′`, `∂ˡg = EIS.gj w l = w^{(l+1)}`, `OR = [57, 60]`:
`MOR w l = M_l`, `NOR w l = N_l`, `s2OR w = s₂`, `phi2 C w = φ₂` with the constants of `φ₂` as parameters
(`Phi2C`: `λ₁, λ₂, x₃, d₁₁₀, N̄₂, 𝔞₃`; the statement is for every choice, so in particular for the certified one).

`U1cConcl` (for one U-1 chart `uC`, i.e. under `U1ConclX`): (i) `w(τ, ·) ∈ C^∞(OR)` (so `g` too, and
`g⁗ ∈ L²(OR)`); (ii) `M_l`, `N_l` (every `l`; the text needs `l ≤ 4`), `s₂`, `φ₂` continuous on `[τ₁, τ′]`;
`φ₂ ≥ 0` (for `λ₁, λ₂ > 0`) and integrable on `[τ₁, τ′]` (hence on every window); (iii) Agmon
`s₂² ≤ ⅓M₂² + 2M₂M₃` at every `τ`. `U1cKConcl`: `K₀^OR`, `K₂^OR` at `(α, a, b_graph) = (α, Aa, −Ab)(P(τ))` (the
reading of `Join.rhsV0_eq_pair0`) continuous on `[τ₁, τ′]`. Not stated: "(F:eq:star) at every `τ`" (in Lean the
`E_I` lemma `EI2.ei_lemma` is already a statement at one time) and "Λ absolutely continuous" (U-1 (b): `Λ ∈ C¹`).
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.U1P

open CWFlow.Curve CWFlow.Hairclip Step3 U1

/-- The slice `w(τ, ·)` of `w = u − αψ̂₃ − α²ĥ₂` built from a chart `uC` (`U1/U1Statement.lean`, `wFun`). -/
def wSl (D : Step3.SlowData) (α : ℝ → ℝ) (uC : ℝ × ℝ → ℝ) (τ : ℝ) : ℝ → ℝ := fun y => wFun D α uC (τ, y)

/-- `M_l = ‖∂ˡg‖_{L²(OR)}`, `g = w′` (`flux2_lemma_v44.tex:68`). -/
def MOR (w : ℝ → ℝ) (l : ℕ) : ℝ := √(∫ x in xOR0..xOR1, EIS.gj w l x ^ 2)

/-- `N_l = ‖∂ˡg‖_{L²(OR, W)}` (`flux2_lemma_v44.tex:68`). -/
def NOR (w : ℝ → ℝ) (l : ℕ) : ℝ := √(∫ x in xOR0..xOR1, wW x * EIS.gj w l x ^ 2)

/-- `s₂ = sup_OR |g″|` (`flux2_lemma_v44.tex:68`). -/
def s2OR (w : ℝ → ℝ) : ℝ := sSup ((fun x => |EIS.gj w 2 x|) '' Icc xOR0 xOR1)

/-- The fixed constants of `φ₂` (`flux2_lemma_v44.tex:107–110`): `λ₁, λ₂` of the split, `x₃`, `d₁₁₀`, `N̄₂`, `𝔞₃`. -/
structure Phi2C where
  lam1 : ℝ
  lam2 : ℝ
  x3 : ℝ
  d110 : ℝ
  N2bar : ℝ
  a3 : ℝ

/-- `φ₂ = (1/(2λ₁) + ½)(x₃N₃ + d₁₁₀N̄₂s₂)² + (1/(2λ₂) + ½)(N₄ + 𝔞₃N₃)²` (`flux2_lemma_v44.tex:107–110`). -/
def phi2 (C : Phi2C) (w : ℝ → ℝ) : ℝ :=
  (1 / (2 * C.lam1) + 1 / 2) * (C.x3 * NOR w 3 + C.d110 * C.N2bar * s2OR w) ^ 2 +
    (1 / (2 * C.lam2) + 1 / 2) * (NOR w 4 + C.a3 * NOR w 3) ^ 2

/-- **Conclusion of U-1 (c)** without the `K^OR` part, for one U-1 chart. -/
structure U1cConcl (D : Step3.SlowData) (α : ℝ → ℝ) (τ₁ τ' : ℝ) (uC : ℝ × ℝ → ℝ) : Prop where
  /-- `w(τ, ·)` (hence `g`) is `C^∞` on `OR` -/
  smooth_OR : ∀ τ ∈ Icc τ₁ τ', ContDiffOn ℝ ∞ (wSl D α uC τ) (Icc xOR0 xOR1)
  M_cont : ∀ l : ℕ, ContinuousOn (fun τ => MOR (wSl D α uC τ) l) (Icc τ₁ τ')
  N_cont : ∀ l : ℕ, ContinuousOn (fun τ => NOR (wSl D α uC τ) l) (Icc τ₁ τ')
  s2_cont : ContinuousOn (fun τ => s2OR (wSl D α uC τ)) (Icc τ₁ τ')
  phi2_cont : ∀ C : Phi2C, ContinuousOn (fun τ => phi2 C (wSl D α uC τ)) (Icc τ₁ τ')
  phi2_nonneg : ∀ C : Phi2C, 0 < C.lam1 → 0 < C.lam2 → ∀ τ, 0 ≤ phi2 C (wSl D α uC τ)
  phi2_ii : ∀ C : Phi2C, IntervalIntegrable (fun τ => phi2 C (wSl D α uC τ)) volume τ₁ τ'
  /-- Agmon on an interval of length 3, at every `τ` -/
  agmon : ∀ τ ∈ Icc τ₁ τ', s2OR (wSl D α uC τ) ^ 2 ≤
    MOR (wSl D α uC τ) 2 ^ 2 / 3 + 2 * MOR (wSl D α uC τ) 2 * MOR (wSl D α uC τ) 3

/-- **Conclusion of U-1 (c), `K^OR` part**: `K₀^OR`, `K₂^OR` continuous on `[τ₁, τ′]`. -/
structure U1cKConcl (S : Shrinker) (D : Step3.SlowData) (Aa Ab : P4 → ℝ) (t lam xi α : ℝ → ℝ) (τ₁ τ' : ℝ)
    (uC : ℝ × ℝ → ℝ) : Prop where
  K0_cont : ContinuousOn (fun τ => EIS.K0OR S D (α τ) (Aa (K5.framePt4 t lam xi α τ))
    (-(Ab (K5.framePt4 t lam xi α τ))) (wSl D α uC τ)) (Icc τ₁ τ')
  K2_cont : ContinuousOn (fun τ => EIS.K2OR S D (α τ) (Aa (K5.framePt4 t lam xi α τ))
    (-(Ab (K5.framePt4 t lam xi α τ))) (wSl D α uC τ)) (Icc τ₁ τ')

/-- **Theorem U-1 (c), regularity part without `K^OR`** (U1:171, :186): for every U-1 chart. -/
def U1c_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData5) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (Aa Ab Aβ : P4 → ℝ) (t lam xi α : ℝ → ℝ)
    (τ₁ τ' : ℝ) (W : Set (ℝ × ℝ)) (uC : ℝ × ℝ → ℝ), τ₁ < τ' →
    U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC → U1cConcl D.toSlowData α τ₁ τ' uC

/-- **Theorem U-1 (c), `K^OR` part** (U1:171, :186). -/
def U1cK_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData5) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (Aa Ab Aβ : P4 → ℝ) (t lam xi α : ℝ → ℝ)
    (τ₁ τ' : ℝ) (W : Set (ℝ × ℝ)) (uC : ℝ × ℝ → ℝ), τ₁ < τ' →
    U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC → U1cKConcl S D.toSlowData Aa Ab t lam xi α τ₁ τ' uC

set_option pp.parens true in
#print MOR
set_option pp.parens true in
#print NOR
set_option pp.parens true in
#print s2OR
set_option pp.parens true in
#print phi2
set_option pp.parens true in
#print U1cConcl
set_option pp.parens true in
#print U1cKConcl
set_option pp.parens true in
#print U1c_statement
set_option pp.parens true in
#print U1cK_statement

end CWFlow.Hairclip.U1P
