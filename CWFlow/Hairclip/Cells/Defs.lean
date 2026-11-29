import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import CWFlow.Hairclip.Cells.ExpQ

/-!
# WP-22-S, definitions: the verifier's cell table as data, its rational checks, and the B1 barriers

`writeup/lean_plan/PLAN_CORE_v2.md`, row WP-22. Design record: `writeup/lean_wp/WP22S/WP22S_REPORT.md` (DESIGN).
Sources (`V/` = `s1spec/step3nl_v4c/verifier/`, `v44/` = `writeup/lemmaU/bulk/fix27_texts_v44/`):

* `V/TAIL_LEMMA.tex` (§1 the state `x = (A, B, D₄, V₀, V₂, V₄)` and `Λ = Lyap(x)`; §4 tail contraction, first touch);
* `V/closure.py:19–22` (`β`), `:102–146` (march: the barriers of one step, cell ends, the `α` fixed point),
  `:157–196` (tail anchor, `ρ`, `κ`, `L_F`, the whole-tail `α`-condition);
* `v44/flux2_lemma_v44.tex:158–195` (reflected integral, conditions (C0)–(C7), first touch with `Y = Λ − Z`).

**Data.** A `Table` is finitely many rational numbers: the certificate values of the march cells and of the tail anchor
(rounded to the safe side, certificate tags in `Cells/Table.lean`), and the barrier values chosen by the Lean side
(`writeup/lean_wp/WP22S/tools/gen_cells.py`). `tableCheck T = true` is a `Bool` computation in `ℚ` (no `exp`, no `√`:
`exp` enters through the bounds `expLoQ`, `expUpQ` of `ExpQ.lean`, `√` through rational `s` with `s² ≥ ·` or `≤ ·`);
it is decided by the kernel (`Cells/TableCheck.lean`).

**Barriers.** `Lbar T τ₁` and `abar T τ₁` are the B1 barrier functions of time (march: one exponential per step; one
no extension step, review R_WP22S R-1; tail: `ℓ = max(L_F, N e^{−ρ(τ−τ_t)})` and `κ√ℓ`). They are the
`BSConsts.Lbar`, `BSConsts.alphaBar` of `BSMembers.lean` (bridge: `Cells/BSBridge.lean`).
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Cells

/-! ### The verifier's state and `Λ` -/

/-- The verifier's state `x = (A, B, D₄, V₀, V₂, V₄)` (`TAIL_LEMMA.tex` §1; `rhs_iv.rhs_pn(al, A, B, D4, V0, V2, V4)`).
The interpolated quantities `W₁, W₃, V₁, V₃` are functions of these inside the verifier's right-hand side. -/
structure VState where
  A : ℝ
  B : ℝ
  D4 : ℝ
  V0 : ℝ
  V2 : ℝ
  V4 : ℝ

namespace VState

/-- `x ∈ [0, ∞)⁶`. -/
def Nonneg (x : VState) : Prop :=
  0 ≤ x.A ∧ 0 ≤ x.B ∧ 0 ≤ x.D4 ∧ 0 ≤ x.V0 ∧ 0 ≤ x.V2 ∧ 0 ≤ x.V4

/-- `λx` (all six components scaled: the "joint" mode of `tail_cert.py`). -/
def smul (l : ℝ) (x : VState) : VState := ⟨l * x.A, l * x.B, l * x.D4, l * x.V0, l * x.V2, l * x.V4⟩

end VState

/-- `ε = 10⁻⁵` (`constants.py` PARAMS `EPS`; `DefsEnergy.epsE`). -/
def epsQ : ℚ := 1 / 100000
/-- `μ = 0.08` (`PARAMS["MU"]`; `DefsEnergy.muL`). -/
def muQ : ℚ := 2 / 25
/-- `ε_I = 3·10⁻⁵` (`PARAMS["EPSI"]`; `DefsEnergy.epsI`). -/
def epsIQ : ℚ := 3 / 100000

/-- `Lyap(x) = A² + εB² + μ(V₀² + ε_I V₂²)` (`TAIL_LEMMA.tex` §1: the shape parametrisation has `Lyap = s²`). -/
def lyap (x : VState) : ℝ :=
  x.A ^ 2 + (epsQ : ℝ) * x.B ^ 2 + (muQ : ℝ) * (x.V0 ^ 2 + (epsIQ : ℝ) * x.V2 ^ 2)

/-- A right-hand side of the comparison system as a function of `(|α|, x)`: the verifier's `rhs_pn` total
`H + L − NEG` (`TAIL_LEMMA.tex` §1). -/
abbrev Rhs := ℝ → VState → ℝ

/-! ### The `α`-equation -/

/-- Constants of the `α`-comparison inequality `|α|′ ≤ λ̃|α| + β(|α|, Λ)`, `λ̃ = −lamtAbs` (`TAIL_LEMMA.tex` §4;
`closure.py:19–22`). -/
structure AlphaEq where
  lamtAbs : ℚ
  beta0 : ℚ
  beta1 : ℚ
  betaF : ℚ
  fn0 : ℚ
  fn1 : ℚ
  fn2 : ℚ
  /-- `QBL = q_β · sup (A + W₁ + B)²/Lyap` (`closure.py:21`) -/
  qbl : ℚ
  /-- `STRIP_BETA` (`closure.py:22`, R-2 form) -/
  strip : ℚ

namespace AlphaEq

/-- `F_n(α) = fn₀ α + fn₁ α² + fn₂ α³` (`closure.py:20`). -/
def Fn (c : AlphaEq) (a : ℝ) : ℝ := (c.fn0 : ℝ) * a + (c.fn1 : ℝ) * a ^ 2 + (c.fn2 : ℝ) * a ^ 3

/-- `β(α, Λ) = (β₀ + β₁α)√Λ + β_F F_n(α) + QBL·Λ + STRIP_BETA` (`closure.py:22`). -/
def beta (c : AlphaEq) (a L : ℝ) : ℝ :=
  ((c.beta0 : ℝ) + (c.beta1 : ℝ) * a) * Real.sqrt L + (c.betaF : ℝ) * c.Fn a + (c.qbl : ℝ) * L + (c.strip : ℝ)

/-- `β` in `ℚ` with `√Λ` replaced by a rational `sq` (an upper bound of `√Λ` in every use). -/
def betaQ (c : AlphaEq) (a sq L : ℚ) : ℚ :=
  (c.beta0 + c.beta1 * a) * sq + c.betaF * (c.fn0 * a + c.fn1 * a ^ 2 + c.fn2 * a ^ 3) + c.qbl * L + c.strip

/-- All constants `≥ 0` and `λ̃ < 0` (so `β` is nondecreasing in both arguments). -/
def nonnegB (c : AlphaEq) : Bool :=
  decide (0 < c.lamtAbs) && decide (0 ≤ c.beta0) && decide (0 ≤ c.beta1) && decide (0 ≤ c.betaF) &&
    decide (0 ≤ c.fn0) && decide (0 ≤ c.fn1) && decide (0 ≤ c.fn2) && decide (0 ≤ c.qbl) && decide (0 ≤ c.strip)

end AlphaEq

/-! ### The table -/

/-- One certified cell: `bb.bound_cell(0, aup, lo, hi)` returned `U` (`closure.py:131`), i.e. `U ≥ sup tot/Λ` over all
shapes, `|α| ≤ aup`, `Λ ∈ [lo, hi]` (`TAIL_LEMMA.tex` §6, "leaf certificate"). -/
structure Cell where
  aup : ℚ
  lo : ℚ
  hi : ℚ
  U : ℚ

/-- One step of the march barrier (`closure.py:102–146`): the cell, the length `D`, the rate `r′ > U` (the verifier's
double `rr`, `closure.py:132`), the level `au` of the `α` fixed point (`max(a₀, c) ≤ au ≤ aup`, `closure.py:119–124`),
the `α`-forcing bound `bb > β(au, hi)`, the fixed point `c ≥ bb/|λ̃|`, a rational `sqhi ≥ √hi`, and the barrier values
`L₀`, `a₀`
at the start of the step. On the step: `L(τ) = L₀ e^{2r′(τ−τ_k)}`, `a(τ) = c + (a₀ − c) e^{λ̃(τ−τ_k)}`. -/
structure Step where
  cell : Cell
  D : ℚ
  rp : ℚ
  au : ℚ
  bb : ℚ
  c : ℚ
  sqhi : ℚ
  L0 : ℚ
  a0 : ℚ

/-- The tail (`closure.py:159–196`): the anchor certificate (`astar, lo, hi, Us`: `bound_cell(0, a*, L*, L*(1+η),
floors=False)` returned `Us`), and the Lean data `N` (= `ℓ` at the tail start, the normaliser of the joint scaling),
`aN` (the `α`-barrier at the tail start), `ρ ≤ −Us`, `L_F ≥ 2F₀/ρ`, rational `sqN ≥ √N`, `sqLF ≤ √L_F`, and
`κ ≤ a*/√N`. -/
structure Tail where
  astar : ℚ
  lo : ℚ
  hi : ℚ
  Us : ℚ
  N : ℚ
  aN : ℚ
  rho : ℚ
  LF : ℚ
  sqN : ℚ
  sqLF : ℚ
  kappa : ℚ

/-- A production table (one `α₁`): hand-off values `α₁`, `Ly₁ = (5·10⁻⁸)²`, the march steps, the tail, the
`α`-equation constants, `2C′` (upper bound), the degree-0 forcing `F₀`, and the Taylor order `nexp` of `ExpQ`. -/
structure Table where
  alpha1 : ℚ
  Ly1 : ℚ
  steps : List Step
  tail : Tail
  ac : AlphaEq
  twoC : ℚ
  F0 : ℚ
  nexp : ℕ

/-! ### The rational checks -/

namespace Table

variable (T : Table)

/-- `L₀` and `a₀` of the next step, or `(N, aN)` after the last one. -/
def nextLA : List Step → ℚ × ℚ
  | [] => (T.tail.N, T.tail.aN)
  | s :: _ => (s.L0, s.a0)

/-- The checks of one march step `s` followed by barrier values `(Ln, an)` (`closure.py:112–146` and conditions (C2),
(C3) of `flux2_lemma_v44.tex:165–166`), with `x = 2r′D`, `y = λ̃D`:

* `|x|, |y| ≤ 1` (domain of `ExpQ`), `D > 0`, `lo > 0`;
* `lo ≤ L₀ min(1, e̲^x)` (the barrier stays `≥ lo`); `max(L₀, L₀ ē^x) + 2C′ < hi` ((C2));
* `U < r′` and `max(U, 0)·2C′ < (r′ − U)·lo` ((C3): the pad absorbs `2C′`);
* `0 < L₀`; `max(a₀, c) ≤ au ≤ aup` (the `α`-barrier stays in the cell); `β(au, hi) < bb ≤ |λ̃| c` with `sqhi² ≥ hi`,
  `sqhi ≥ 0`;
* the junction: `L₀ ē^x ≤ Ln`, `c + max((a₀ − c)ē^y, (a₀ − c)e̲^y) ≤ an`; `0 ≤ a₀`. -/
def stepCheck (s : Step) (Ln an : ℚ) : Bool :=
  let x := 2 * s.rp * s.D
  let y := -T.ac.lamtAbs * s.D
  let n := T.nexp
  decide (0 < s.D) && decide (|x| ≤ 1) && decide (|y| ≤ 1) && decide (0 < s.cell.lo) &&
  decide (s.cell.lo ≤ s.L0 * min 1 (expLoQ n x)) &&
  decide (max s.L0 (s.L0 * expUpQ n x) + T.twoC < s.cell.hi) &&
  decide (s.cell.U < s.rp) &&
  decide (max s.cell.U 0 * T.twoC < (s.rp - s.cell.U) * s.cell.lo) &&
  decide (0 < s.L0) && decide (0 ≤ s.a0) && decide (max s.a0 s.c ≤ s.au) && decide (s.au ≤ s.cell.aup) &&
  decide (0 ≤ s.sqhi) && decide (s.cell.hi ≤ s.sqhi * s.sqhi) &&
  decide (T.ac.betaQ s.au s.sqhi s.cell.hi < s.bb) && decide (s.bb ≤ T.ac.lamtAbs * s.c) &&
  decide (s.L0 * expUpQ n x ≤ Ln) &&
  decide (s.c + max ((s.a0 - s.c) * expUpQ n y) ((s.a0 - s.c) * expLoQ n y) ≤ an)

/-- The march: every step against its successor. -/
def marchCheck : List Step → Bool
  | [] => true
  | s :: rest => T.stepCheck s (T.nextLA rest).1 (T.nextLA rest).2 && marchCheck rest

/-- The tail checks (`closure.py:159–196`, `TAIL_LEMMA.tex` Lemma `tail` and the floor paragraph, (C4), (C5)),
`e = 2C′/L_F`:

* `0 < ρ ≤ −Us`, `ρ < 2|λ̃|`; `2F₀ ≤ ρL_F`, `0 < L_F ≤ N` (floor); `lo ≤ N`, `N(L_F + 2C′) < hi·L_F` (the scaled
  state `Λ/λ² ∈ [N, N(1 + e)]` lies in the anchor cell: (C4));
* `κ > 0`, `a* ≥ 0`, `κ²N ≤ a*²` (scaled `α ≤ a*`; `a* ≥ 0` added after review R_WP22S, coordinator approval); `aN ≥ 0`, `aN² ≤ κ²N` (start below `κ√N`);
* `sqN ≥ 0`, `N ≤ sqN²`; `sqLF > 0`, `sqLF² ≤ L_F`;
* the whole-tail `α`-condition with the factor `1 + e` ((C5), `closure.py:187`): `(|λ̃| − ρ/2)κ >
  (β₀ + β₁κ sqN)(1 + e) + β_F(fn₀κ + fn₁κ² sqN + fn₂κ³N) + QBL(1 + e) sqN + STRIP/sqLF`;
* `F₀ ≥ 0`, `2C′ ≥ 0`. -/
def tailCheck : Bool :=
  let t := T.tail
  let c := T.ac
  let e := T.twoC / t.LF
  decide (0 < t.rho) && decide (t.rho ≤ -t.Us) && decide (t.rho < 2 * c.lamtAbs) &&
  decide (2 * T.F0 ≤ t.rho * t.LF) && decide (0 < t.LF) && decide (t.LF ≤ t.N) &&
  decide (t.lo ≤ t.N) && decide (t.N * (t.LF + T.twoC) < t.hi * t.LF) &&
  decide (0 < t.kappa) && decide (0 ≤ t.astar) && decide (t.kappa ^ 2 * t.N ≤ t.astar ^ 2) &&
  decide (0 ≤ t.aN) && decide (t.aN ^ 2 ≤ t.kappa ^ 2 * t.N) &&
  decide (0 ≤ t.sqN) && decide (t.N ≤ t.sqN ^ 2) && decide (0 < t.sqLF) && decide (t.sqLF ^ 2 ≤ t.LF) &&
  decide ((c.beta0 + c.beta1 * t.kappa * t.sqN) * (1 + e) +
      c.betaF * (c.fn0 * t.kappa + c.fn1 * t.kappa ^ 2 * t.sqN + c.fn2 * t.kappa ^ 3 * t.N) +
      c.qbl * (1 + e) * t.sqN + c.strip / t.sqLF < (c.lamtAbs - t.rho / 2) * t.kappa) &&
  decide (0 ≤ T.F0) && decide (0 ≤ T.twoC)

/-- The start: the first barrier values are above the hand-off values `Ly₁`, `α₁` ((H1)). -/
def startCheck : Bool :=
  decide (0 < T.nexp) && decide (T.Ly1 ≤ (T.nextLA T.steps).1) && decide (T.alpha1 ≤ (T.nextLA T.steps).2) &&
    decide (0 ≤ T.alpha1) && decide (0 ≤ T.Ly1)

/-- **The cell table is consistent**: one `Bool`, decided by the kernel for each production table. -/
def tableCheck : Bool := T.ac.nonnegB && T.startCheck && T.marchCheck T.steps && T.tailCheck

/-! ### The barrier functions -/

/-- `Λ`-barrier on a list of steps starting at time `t₀` (`τ ↦ ·`); after the last step the tail barrier
`ℓ(τ) = max(L_F, N e^{−ρ(τ − τ_t)})`. Steps are half-open `[t₀, t₀ + D)`: the barrier is right-continuous with
upward jumps at the junctions (`L₀ ē^x ≤ Ln`). -/
def LbarL : List Step → ℝ → ℝ → ℝ
  | [], t0, τ => max (T.tail.LF : ℝ) ((T.tail.N : ℝ) * Real.exp (-(T.tail.rho : ℝ) * (τ - t0)))
  | s :: rest, t0, τ =>
      if τ < t0 + (s.D : ℝ) then (s.L0 : ℝ) * Real.exp (2 * (s.rp : ℝ) * (τ - t0))
      else LbarL rest (t0 + (s.D : ℝ)) τ

/-- `α`-barrier, same layout: `c + (a₀ − c)e^{λ̃(τ−t₀)}` on a step, `κ√ℓ(τ)` in the tail. -/
def abarL : List Step → ℝ → ℝ → ℝ
  | [], t0, τ => (T.tail.kappa : ℝ) *
      Real.sqrt (max (T.tail.LF : ℝ) ((T.tail.N : ℝ) * Real.exp (-(T.tail.rho : ℝ) * (τ - t0))))
  | s :: rest, t0, τ =>
      if τ < t0 + (s.D : ℝ) then (s.c : ℝ) + ((s.a0 : ℝ) - s.c) * Real.exp (-(T.ac.lamtAbs : ℝ) * (τ - t0))
      else abarL rest (t0 + (s.D : ℝ)) τ

/-- **B1(b) barrier** `L̄(τ)`: `L(τ)` on the march, `ℓ(τ)` in the tail; march starts at `τ₁`. -/
def Lbar (τ₁ : ℝ) : ℝ → ℝ := T.LbarL T.steps τ₁

/-- **B1(a) barrier** `ᾱ(τ)`: the `α`-barrier of the march, `κ√ℓ` in the tail (`≤ a*λ`-form, design D-4). -/
def abar (τ₁ : ℝ) : ℝ → ℝ := T.abarL T.steps τ₁

/-- Start of the tail, `τ_t = τ₁ + Σ D_k` (the verifier's `τ_t`: no extension step). -/
def tailStart (τ₁ : ℝ) : ℝ := τ₁ + ((T.steps.map fun s => (s.D : ℝ)).sum)

end Table

end CWFlow.Hairclip.Cells
