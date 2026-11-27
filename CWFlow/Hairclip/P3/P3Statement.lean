import CWFlow.Hairclip.Prelude

/-!
# WP-27: statement of (P3′), interior regularity (Proposition 1 and Corollary 2 (A) of the author-items note)

Source: `writeup/author_items/author_items.tex` l.44–113 (Proposition `P`, Corollary `Pcor`), approved by Micah
(24 Nov 2026). Notation of the note (l.46–49): for a graph `y = h(t, x)`, `v = √(1 + h_x²)`, `∂_s = v⁻¹ ∂_x`,
`κ = h_xx v⁻³`, `φ_j = ∂_s^j κ`; CDF in graph form (G) is `h_t = −∂_x(v⁻¹ ∂_x κ)`.

* `dxk a b h k t x` is `∂_x^k h(t, x)`, the `k`-th derivative of the slice `h(t, ·)` within the closed interval
  `[a, b]` (`h` is smooth up to `x = a, b`).
* `phi a b h j t x` is `φ_j = ∂_s^j κ`, defined recursively `φ_0 = κ`, `φ_{j+1} = v⁻¹ ∂_x φ_j`.
* `dth t0 T h t x` is `∂_t h(t, x)`, the derivative of `h(·, x)` within `[t0, T)`.

**Proposition 1** (l.52–57). `a < b`, `t0 < T` (`T` real, i.e. `T < ∞`), `h ∈ C^∞([t0, T) × [a, b])` solves (G), and
for all `t ∈ [t0, T)`: (i) `sup_{[a,b]} |h_x| ≤ Σ`, (ii) `sup_{[a,b]} |κ| ≤ K`, (iii) `∫_a^b κ_s² dx ≤ E`.
Then for every compact `J ⊂ (a, b)` (here `J = [c, d]`, `a < c ≤ d < b`; every compact subset of `(a, b)` lies in
such an interval) and every `m`, `sup_{[t0,T)×J} |∂_s^m κ| < ∞`; consequently `∂_x^j h` (`j ≥ 1`) and `∂_x^j h_t`
(`j ≥ 0`) are bounded on `[t0, T) × J`, and `h(t, ·)` converges in `C^∞(J)` as `t ↑ T` (each `∂_x^j h(t, ·)`
converges uniformly on `J`).

The dependence clause ("a bound depending only on `m, J, a, b, Σ, K, E, T − t0` and `h(t0, ·)`") is
`P3_uniform_statement`: one constant serves every solution with the same data and the same initial slice on
`[a, b]` (with `t0`, `T` fixed rather than only `T − t0`; see the WP-27 fidelity table).

**Corollary 2 (A)** (l.98–101), its analytic content: a graph over `[−X, X]` with `|h_x| ≤ ¼`, `|h_xx| ≤ K₂`,
`‖h_xxx‖_{L²(−X,X)} ≤ K₃` satisfies (i)–(iii) with `Σ = ¼`, `K = K₂`, `E = 2K₃² + (9/4) X K₂⁴`. (The bootstrap
inputs B4, B3U and part (B), the ray window, are step-3 objects not formalised here.)
-/

open Set Real Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.P3

/-- `∂_x^k h(t, x)`: the `k`-th derivative of `h(t, ·)` within `[a, b]`. -/
def dxk (a b : ℝ) (h : ℝ × ℝ → ℝ) (k : ℕ) (t x : ℝ) : ℝ :=
  iteratedDerivWithin k (fun y => h (t, y)) (Icc a b) x

/-- `v = √(1 + h_x²)` (l.48). -/
def gv (a b : ℝ) (h : ℝ × ℝ → ℝ) (t x : ℝ) : ℝ := √(1 + dxk a b h 1 t x ^ 2)

/-- `κ = h_xx v⁻³` (l.48). -/
def kap (a b : ℝ) (h : ℝ × ℝ → ℝ) (t x : ℝ) : ℝ := dxk a b h 2 t x * (gv a b h t x ^ 3)⁻¹

/-- `φ_j = ∂_s^j κ`, `∂_s = v⁻¹ ∂_x` (l.48). -/
def phi (a b : ℝ) (h : ℝ × ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, t, x => kap a b h t x
  | j + 1, t, x => (gv a b h t x)⁻¹ * derivWithin (fun y => phi a b h j t y) (Icc a b) x

/-- `∂_t h(t, x)`: the derivative of `h(·, x)` within `[t0, T)`. -/
def dth (t0 T : ℝ) (h : ℝ × ℝ → ℝ) (t x : ℝ) : ℝ := derivWithin (fun s => h (s, x)) (Ico t0 T) t

/-- The hypotheses of Proposition 1 (l.53–55). `Sg` is `Σ`. -/
structure P3Hyp (a b t0 T Sg K E : ℝ) (h : ℝ × ℝ → ℝ) : Prop where
  hab : a < b
  hT : t0 < T
  smooth : ContDiffOn ℝ ∞ h (Ico t0 T ×ˢ Icc a b)
  /-- (G) `h_t = −∂_x(v⁻¹ ∂_x κ)` (l.49). -/
  eqn : ∀ t ∈ Ico t0 T, ∀ x ∈ Icc a b,
    dth t0 T h t x = -derivWithin (fun y => (gv a b h t y)⁻¹ * derivWithin (fun z => kap a b h t z) (Icc a b) y)
      (Icc a b) x
  /-- (i) `sup |h_x| ≤ Σ`. -/
  slope : ∀ t ∈ Ico t0 T, ∀ x ∈ Icc a b, |dxk a b h 1 t x| ≤ Sg
  /-- (ii) `sup |κ| ≤ K`. -/
  curv : ∀ t ∈ Ico t0 T, ∀ x ∈ Icc a b, |kap a b h t x| ≤ K
  /-- (iii) `∫_a^b κ_s² dx ≤ E`. -/
  energy : ∀ t ∈ Ico t0 T, ∫ x in a..b, phi a b h 1 t x ^ 2 ≤ E

/-- **Proposition 1** (l.52–57): bounds for every `∂_s^m κ`, `∂_x^j h` (`j ≥ 1`), `∂_x^j h_t` on `[t0, T) × [c, d]`,
and `C^∞` convergence of `h(t, ·)` on `[c, d]` as `t ↑ T`. -/
def P3_statement : Prop :=
  ∀ (a b t0 T Sg K E : ℝ) (h : ℝ × ℝ → ℝ), P3Hyp a b t0 T Sg K E h →
    ∀ c d : ℝ, a < c → c ≤ d → d < b →
      (∀ m : ℕ, ∃ C : ℝ, ∀ t ∈ Ico t0 T, ∀ x ∈ Icc c d, |phi a b h m t x| ≤ C) ∧
      (∀ j : ℕ, 1 ≤ j → ∃ C : ℝ, ∀ t ∈ Ico t0 T, ∀ x ∈ Icc c d, |dxk a b h j t x| ≤ C) ∧
      (∀ j : ℕ, ∃ C : ℝ, ∀ t ∈ Ico t0 T, ∀ x ∈ Icc c d,
        |iteratedDerivWithin j (fun y => dth t0 T h t y) (Icc a b) x| ≤ C) ∧
      (∀ j : ℕ, ∃ g : ℝ → ℝ, TendstoUniformlyOn (fun t x => dxk a b h j t x) g (𝓝[<] T) (Icc c d))

/-- **Proposition 1, dependence clause** (l.56): the bound on `∂_s^m κ` is uniform over all solutions with the same
data `a, b, t0, T, Σ, K, E` and the same initial slice `h(t0, ·) = h₀` on `[a, b]`. -/
def P3_uniform_statement : Prop :=
  ∀ (a b t0 T Sg K E : ℝ) (h₀ : ℝ → ℝ) (c d : ℝ), a < c → c ≤ d → d < b → ∀ m : ℕ, ∃ C : ℝ,
    ∀ h : ℝ × ℝ → ℝ, P3Hyp a b t0 T Sg K E h → (∀ x ∈ Icc a b, h (t0, x) = h₀ x) →
      ∀ t ∈ Ico t0 T, ∀ x ∈ Icc c d, |phi a b h m t x| ≤ C

/-- **Corollary 2 (A)**, analytic content (l.99–100): on `[−X, X]`, `|h_x| ≤ ¼`, `|h_xx| ≤ K₂`, `∫ h_xxx² ≤ K₃²`
give (i)–(iii) of Proposition 1 with `Σ = ¼`, `K = K₂`, `E = 2K₃² + (9/4) X K₂⁴`. -/
def P3_corA_statement : Prop :=
  ∀ (X t0 T K₂ K₃ : ℝ) (h : ℝ × ℝ → ℝ), 0 < X → t0 < T →
    ContDiffOn ℝ ∞ h (Ico t0 T ×ˢ Icc (-X) X) →
    (∀ t ∈ Ico t0 T, ∀ x ∈ Icc (-X) X,
      dth t0 T h t x = -derivWithin (fun y => (gv (-X) X h t y)⁻¹ *
        derivWithin (fun z => kap (-X) X h t z) (Icc (-X) X) y) (Icc (-X) X) x) →
    (∀ t ∈ Ico t0 T, ∀ x ∈ Icc (-X) X, |dxk (-X) X h 1 t x| ≤ 1 / 4) →
    (∀ t ∈ Ico t0 T, ∀ x ∈ Icc (-X) X, |dxk (-X) X h 2 t x| ≤ K₂) →
    (∀ t ∈ Ico t0 T, ∫ x in (-X)..X, dxk (-X) X h 3 t x ^ 2 ≤ K₃ ^ 2) →
    P3Hyp (-X) X t0 T (1 / 4) K₂ (2 * K₃ ^ 2 + 9 / 4 * X * K₂ ^ 4) h

set_option pp.parens true in
#print P3Hyp

set_option pp.parens true in
#print P3_statement

set_option pp.parens true in
#print P3_uniform_statement

set_option pp.parens true in
#print P3_corA_statement

end CWFlow.Hairclip.P3
