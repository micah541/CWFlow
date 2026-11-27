import CWFlow.Hairclip.DefsEnergy

/-!
# WP-19-S: definitions for the statements of (P2′) and Theorem U-1

`writeup/lean_plan/PLAN_CORE_v2.md`, WP-19-S. Design and text ↔ Lean table: `writeup/lean_wp/WP19S/WP19S_DESIGN.md`.
`v44/` = `writeup/lemmaU/bulk/fix27_texts_v44/`; `U1` = `v44/U1_regularity_v44.tex`; `GS` = `v44/GS_lemma_v44.tex`.

* `slowBreaksPos`, `slowPieces`, `SlowData5`: the slow-manifold functions `ψ̂₃, ĥ₂` as the `C⁴`, even functions of
  WP-8's `SlowData`, piecewise `C^∞` on the pieces of `step3nl_v4c/agent_int/v3/c4fun.py` (U1:162, U1:188, U1:203).
* `BU1`: the finite set `B` of U1:162 (jumps of `ψ̂₃⁽⁵⁾, ĥ₂⁽⁵⁾, χ⁗, ζ⁗`).
* `SymAbout`: the symmetry of the flow (U:lem:sym; Lean `Curve/N1` `cdf_symmetric`).
* `OGS`, `gsU`: the set `𝒪_GS` of frame points where (GS°) holds (U1:131) and the (GS°) graph function.
* `dxk`: `x`-derivatives of a function of `(τ, x)`.
-/

open Set Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.U1

open CWFlow.Curve Step3

/-! ### The pieces of `c4fun` -/

/-- The breakpoints `x ≥ 0` of `ψ̂₃, ĥ₂` (`c4fun.py`): the endpoints of the 20 Chebyshev pieces of `psi3fun.py` and
`h2fun.py` (identical for both) and the extension point `X_C = 28`; checked against the Python modules by
`writeup/lean_wp/WP19S/tools/check_breaks.py`. -/
def slowBreaksPos : List ℝ :=
  [0, 1/2, 1, 3/2, 2, 5/2, 3, 7/2, 4, 5, 6, 7, 8, 10, 12, 14, 17, 20, 23, 26, 28]

/-- The closed pieces on `x ≥ 0`: `[b_i, b_{i+1}]` for consecutive breakpoints, and the far-field extension
`[28, ∞)` (`c4fun.py`, `jets_any`: `ext_jets` for `x ≥ X_C`). On `x ≤ 0` the functions are the even reflections. -/
def slowPieces : List (Set ℝ) :=
  (slowBreaksPos.zip slowBreaksPos.tail).map (fun p => Icc p.1 p.2) ++ [Ici 28]

/-- **Slow-manifold data with the piecewise regularity of U-1** (U1:188: "`ψ̂₃, ĥ₂ ∈ C⁴`, piecewise `C^∞` with bounded
fifth derivative off `B₀`"; `c4fun.py:1–6`). On each closed piece `J` the function agrees with a function that is
`C^∞` on an open neighbourhood of `J` (a polynomial on the bounded pieces; the far-field extension, smooth for
`x > −σ_tip ≈ 2.249`, on `[28, ∞)`). So every derivative has one-sided limits at the breakpoints and `ψ̂₃⁽⁵⁾`,
`ĥ₂⁽⁵⁾` are bounded on every compact set off `±slowBreaksPos`. -/
structure SlowData5 extends Step3.SlowData where
  psi3_piece : ∀ J ∈ slowPieces, ∃ (O : Set ℝ) (g : ℝ → ℝ), IsOpen O ∧ J ⊆ O ∧ ContDiffOn ℝ ∞ g O ∧ EqOn psi3 g J
  h2_piece : ∀ J ∈ slowPieces, ∃ (O : Set ℝ) (g : ℝ → ℝ), IsOpen O ∧ J ⊆ O ∧ ContDiffOn ℝ ∞ g O ∧ EqOn h2 g J

/-! ### The breakpoint set `B` of Theorem U-1 -/

/-- The points `x ≥ 0` of `B` (U1:162): `slowBreaksPos` (`ψ̂₃⁽⁵⁾, ĥ₂⁽⁵⁾`), the corners `10.25, 16.25, 57, 60` of
`ζ = smooth7((x − 10.25)/6)·smooth7((60 − x)/3)` (`DefsCutoff.lean:185`) and the corners `29 − σ_tip`,
`32 − σ_tip` of `χ = χ₃₂(x + σ_tip)` (`DefsCutoff.lean:135, 152`). -/
def BU1pos (S : Shrinker) : List ℝ := slowBreaksPos ++ [xIR0, xIR1, xOR0, xOR1, S.xChi0, S.xChi1]

/-- **The set `B` of Theorem U-1** (U1:162): "the finite set of `x` where one of `ψ̂₃⁽⁵⁾, ĥ₂⁽⁵⁾, χ⁗, ζ⁗` jumps
(`B ⊂ [−34.25, 34.25] ∪ {±57, ±60}`, even)". -/
def BU1 (S : Shrinker) : Finset ℝ := by
  classical exact (BU1pos S ++ (BU1pos S).map Neg.neg).toFinset

/-! ### Symmetry, frame points, `𝒪_GS` -/

/-- The flow is symmetric about the parameter `θtip`: `γ(s, θtip − θ) = conj γ(s, θtip + θ)` (U:lem:sym; for
`θtip = 0` this is the light form `γ(t, −θ) = conj γ(t, θ)` of `cdf_symmetric`, `lean_plan/PLAN.md` R1). Only on the flow
interval `I` (RC3 F-1: `cdf_symmetric` holds only there). Needed for
the tip condition `θ(0) = θtip` at nearby frame points (`WP19S_DESIGN.md`, finding N-1). -/
def SymAbout (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) : Prop :=
  ∀ s ∈ I, ∀ θ : ℝ, γ (s, θtip - θ) = conj (γ (s, θtip + θ))

/-- The arclength position of the tip of `S₁` is confined (`σ_tip ≈ −2.2490776511`, `step3_proof_v32.tex:48`); it
puts the support `[0, 32 − σ_tip]` of `χ` inside `[0, 34.25] ⊂ [−60, 60]`. -/
def SigmaTipBox (S : Shrinker) : Prop := -2.25 ≤ S.sigmaTip ∧ S.sigmaTip ≤ -2.249

/-- A frame point as a vector `(t, λ, ξ, α) ∈ ℝ⁴`. -/
abbrev P4 : Type := ℝ × ℝ × ℝ × ℝ

/-- The `FramePt` of a vector of `ℝ⁴`. -/
def toFP (P : P4) : FramePt := ⟨P.1, P.2.1, P.2.2.1, P.2.2.2⟩

/-- `(t, λ, ξ)` of a vector of `ℝ⁴`. -/
def tlx (P : P4) : ℝ × ℝ × ℝ := (P.1, P.2.1, P.2.2.1)

/-- **`𝒪_GS`** (U1:131): the `(t, λ, ξ)` with `t ∈ I`, `λ > 0` at which (GS°) holds (U1:125, GS:40). The amplitude `α`
does not enter `Γ_P = (γ(t) − ξ)/λ`. -/
def OGS (S : Shrinker) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | q.1 ∈ I ∧ 0 < q.2.1 ∧ GSoAt S γ θtip ⟨q.1, q.2.1, q.2.2, 0⟩}

/-- **The (GS°) graph function** `𝒰(P; ·)` of the text (U1:131), chosen when (GS°) holds at `P` (and `0` otherwise).
By WP-8 `tipChart_unique` it is unique on `[−60, 60]`, which is all that is used. -/
def gsU (S : Shrinker) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (P : FramePt) : ℝ → ℝ := by
  classical exact if h : GSoAt S γ θtip P then Classical.choose h else fun _ => 0

/-- `∂ₓᵏ f(τ, x)` for a function of `(τ, x)` (two-sided `iteratedDeriv` in `x`). -/
def dxk (k : ℕ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := iteratedDeriv k (fun y => f (p.1, y)) p.2

end CWFlow.Hairclip.U1
