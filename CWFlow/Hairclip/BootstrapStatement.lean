import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Order.Filter.Finite

/-!
# WP-10, statement: abstract closure of the step-3 bootstrap

`writeup/lean_plan/PLAN.md`, WP-10. Source: `writeup/lemmaU/bulk/fix27_texts_v44/bootstrap_v44.tex`,
Proposition `BS:prop:close` and its proof (lines 86–104: Nonempty, Implication step, Closed, Open Step 1,
Open Step 2), with Definition `BS:def` (lines 33–46) for the split of the members.

This file states the *abstract* closure argument: no analysis, no curves. The members of `BS` are split into four
kinds, exactly as the proof treats them.

* `Reg τ` — the members **GS and G** at time `τ`. They are closed and opened by their own lemmas
  (Lemma GS-4 / GS-3 of `GS_lemma_v44.tex`, Lemma `C:lem:G` of `continuation_v44.tex`), and Theorem U-1 needs only
  them (and `τ < τ_mod`) to give continuity of everything else.
* `Q i τ ≤ c i` (`i : ι`, `ι` finite) — the **scalar members with a uniform gap**: the box part B1(c), (F2), B2′,
  the scalar parts of B3U and B4. "Each other member … is an inequality `Q(τ) ≤ c` for a function `Q` that is defined
  and continuous wherever GS and G hold" (proof, Closed). The implication step improves them to `Q i ≤ c' i` with a
  fixed `c' i < c i` (independent of the bootstrap time: a uniform gap).
* `Late τ` — the **non-scalar members with a gap**, whose closedness/openness needs U-1 on the interval itself:
  (F1) (window integrals, continuous in the window end, U-1(d); the extra piece beyond `τ*` tends to `0` uniformly)
  and B3U(a) (joint continuity in `(τ, ρ)`).
* `NoGap τ` — **B1(a,b)**: no uniform gap; never extended by continuity, but re-derived on a whole interval
  `[τ₁, σ]` by the first-touch argument (Proposition `F:prop:abs`, `TAIL_LEMMA.tex`) from the *other* members on
  `[τ₁, σ]` only ("B1(a,b) themselves are not assumed beyond `τ*`: the first touch starts at `τ₁`").

The bootstrap time runs over `[τ₁, τ_mod)` with `τ_mod ∈ (τ₁, ∞]` (`WithTop ℝ`). Each hypothesis of
`BootstrapHyp` is one sentence of the proof; its docstring cites it. The conclusion is `BS(τ')` for every
`τ' < τ_mod` (first sentence of the Proposition). The "End of the interval" paragraph ((P2′)(c), Proposition
`C:prop:global`) is not part of WP-10.
-/

namespace CWFlow.Hairclip

open Set Filter Topology

universe u

/-- The data of an abstract bootstrap (see the module docstring for the meaning of each field). -/
structure BootstrapData (ι : Type u) where
  /-- hand-off time `τ₁` -/
  τ₁ : ℝ
  /-- end `τ_mod` of the maximal interval of the modulation path ((P2′)); may be `⊤` -/
  τmod : WithTop ℝ
  /-- GS and G at time `τ` -/
  Reg : ℝ → Prop
  /-- the scalar gap members: member `i` at time `τ` is `Q i τ ≤ c i` -/
  Q : ι → ℝ → ℝ
  /-- the bound of scalar member `i` in `BS` -/
  c : ι → ℝ
  /-- the improved bound of scalar member `i` (implication step) -/
  c' : ι → ℝ
  /-- the non-scalar gap members ((F1), B3U(a)) at time `τ` -/
  Late : ℝ → Prop
  /-- B1(a,b) at time `τ` -/
  NoGap : ℝ → Prop

namespace BootstrapData

variable {ι : Type u} (D : BootstrapData ι)

/-- All members except B1(a,b) at time `τ`. -/
def Others (τ : ℝ) : Prop :=
  D.Reg τ ∧ (∀ i, D.Q i τ ≤ D.c i) ∧ D.Late τ

/-- All members of `BS` at time `τ`. -/
def Mem (τ : ℝ) : Prop :=
  D.Others τ ∧ D.NoGap τ

/-- `BS(σ)`: every member holds at every `τ ∈ [τ₁, σ]` (Definition `BS:def`). -/
def BS (σ : ℝ) : Prop :=
  ∀ τ ∈ Icc D.τ₁ σ, D.Mem τ

end BootstrapData

/-- The hypotheses of the abstract closure: one field per step of the proof of Proposition `BS:prop:close`. -/
structure BootstrapHyp {ι : Type u} (D : BootstrapData ι) : Prop where
  /-- `τ₁ < τ_mod` ((P2′): the modulation path exists on a right neighbourhood of `τ₁`). -/
  start : (D.τ₁ : WithTop ℝ) < D.τmod
  /-- The improved constants are strictly smaller (strict-improvement table, `bootstrap_v44.tex:50–64`). -/
  gap : ∀ i, D.c' i < D.c i
  /-- Nonempty: GS at `τ₁` (GS-1). -/
  init_reg : D.Reg D.τ₁
  /-- Nonempty: the scalar members at `τ₁` ((H1)–(H5), (K6), first cell). -/
  init_gap : ∀ i, D.Q i D.τ₁ ≤ D.c i
  /-- Nonempty: (F1) for windows of length `0`, B3U(a) at `τ₁` by (K6). -/
  init_late : D.Late D.τ₁
  /-- Implication step: under `BS(σ)` every scalar member holds on `[τ₁, σ]` with the fixed smaller constant
  `c' i` ("each improved constant is a fixed number (independent of `τ'`), so the gaps are uniform"). -/
  improve : ∀ σ : ℝ, (σ : WithTop ℝ) < D.τmod → D.BS σ → ∀ i, ∀ τ ∈ Icc D.τ₁ σ, D.Q i τ ≤ D.c' i
  /-- Closed, first part: GS and G at `σ` from the members on `[τ₁, σ)` (Lemma GS-4, Lemma `C:lem:G`; "they use
  only the members on `[τ₁, τ*)`, the continuity of `P` and the smoothness of the flow"). -/
  reg_closed : ∀ σ : ℝ, D.τ₁ < σ → (σ : WithTop ℝ) < D.τmod →
    (∀ τ ∈ Ico D.τ₁ σ, D.Mem τ) → D.Reg σ
  /-- Open, Step 1, first part: GS and G on a right neighbourhood `[σ, σ + δ]` (Lemma GS-3, Lemma `C:lem:G`
  "Open"), given all members on `[τ₁, σ]`. -/
  reg_open : ∀ σ : ℝ, (σ : WithTop ℝ) < D.τmod → D.BS σ →
    ∃ δ > 0, ∀ τ ∈ Icc σ (σ + δ), D.Reg τ
  /-- Theorem U-1: wherever GS and G hold on `[τ₁, σ]` (and `σ < τ_mod`), every scalar member function is
  continuous on `[τ₁, σ]`. -/
  cont : ∀ σ : ℝ, (σ : WithTop ℝ) < D.τmod → (∀ τ ∈ Icc D.τ₁ σ, D.Reg τ) →
    ∀ i, ContinuousOn (D.Q i) (Icc D.τ₁ σ)
  /-- Closed, (F1) and B3U(a): from the members on `[τ₁, σ)` and GS, G on `[τ₁, σ]` (U-1(d); joint continuity
  of `(τ, ρ) ↦ E^ρ_j(τ)`). -/
  late_closed : ∀ σ : ℝ, D.τ₁ < σ → (σ : WithTop ℝ) < D.τmod →
    (∀ τ ∈ Ico D.τ₁ σ, D.Mem τ) → (∀ τ ∈ Icc D.τ₁ σ, D.Reg τ) → D.Late σ
  /-- Open, Step 1, (F1) and B3U(a): given all members on `[τ₁, σ]` and GS, G on `[τ₁, ρ]` for some `ρ > σ`
  (so U-1 applies there), they hold on a right neighbourhood of `σ` ("the extra piece of a window beyond `τ*`
  tends to `0` uniformly in the window start … so the gap of `×2` persists for `δ` small"). -/
  late_open : ∀ σ ρ : ℝ, σ < ρ → (ρ : WithTop ℝ) < D.τmod → D.BS σ →
    (∀ τ ∈ Icc D.τ₁ ρ, D.Reg τ) → ∀ᶠ τ in 𝓝[≥] σ, D.Late τ
  /-- Open, Step 2 (first touch): if all members except B1(a,b) hold on `[τ₁, σ]`, `σ < τ_mod`, then B1(a,b) hold
  on `[τ₁, σ]` (Proposition `F:prop:abs`, `TAIL_LEMMA.tex` "Tail contraction (first touch)"; B1(a,b) are not
  assumed: the first touch starts at `τ₁`). -/
  first_touch : ∀ σ : ℝ, (σ : WithTop ℝ) < D.τmod → (∀ τ ∈ Icc D.τ₁ σ, D.Others τ) →
    ∀ τ ∈ Icc D.τ₁ σ, D.NoGap τ

/-- **WP-10 statement** (Proposition `BS:prop:close`, first sentence, in abstract form): under the hypotheses of the
closure proof, `BS(τ')` holds for every `τ' ∈ [τ₁, τ_mod)`. Finitely many scalar members. -/
def bootstrap_closure_statement : Prop :=
  ∀ (ι : Type u) [Finite ι] (D : BootstrapData ι), BootstrapHyp D →
    ∀ τ' : ℝ, D.τ₁ ≤ τ' → (τ' : WithTop ℝ) < D.τmod → D.BS τ'

end CWFlow.Hairclip
