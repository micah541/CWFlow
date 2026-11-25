import CWFlow.Hairclip.Defs2Families
import CWFlow.Hairclip.LemmaO.OCoreStatement
import CWFlow.Hairclip.Gauge.GaugeStatement

/-!
# WP-7: the H6 closure (D5b) and the arc-by-arc reading of Lemma O: definitions and statements

`writeup/lean_plan/PLAN.md`, WP-7, **with the correction of review R1 item 2.2**
(`writeup/lean_wp/R1/REVIEW_R1.md`): step 3 consumes the v44 fixed-`L` families with U-fine
(`v44/bootstrap_v44.tex:41`, `:62`, `:80`; `v44/step3_v44_main.tex:49`, `:79`; `v44/lemmaU_v44.tex:475`), not
`lemmaO_v32.tex` Theorem H6 as written (the v3.2 family `L_m = r_m/4` with Proposition B′). The *argument* is that
of `lemmaO_v32.tex:63–111` (steps 1–7), on the v44 families: cone members with centres `[300, 380]λ₁`,
`L = 50λ₁`, `X = 3`, `(M, K) = (0.12, 0.18)`; far members with centres `≥ 490λ₁`, `L = 113λ₁`, `X = 2`,
`(0.15, 0.3)`; the strip `[150, 253)λ₁` handled by U-fine. The numbers are those of
`lemmaU/bulk/fix13_v37chain/t5_zone3/zone3.py:161–207` (function `H6`), key `cone_family.H6.at_Bhat_ref` of
`zone3_interface.json` (minimum margin `×1.860`, far `K₃`).

Text paths are relative to `/home/claude/s1spec/writeup/`; `v44/` = `lemmaU/bulk/fix27_texts_v44/`,
`AI` = `author_items/author_items.tex`.

Contents.

* `MemberDev`: Lemma O's conclusions in a member (deviations `d₁, d₂, d₃` on the conclusion region `|x| ≤ 1`),
  for the arc of member B4. Proved from B4, (H5) and the horizon in `H6/Arc.lean` (step 1 of the H6 proof).
* `OBounds`: a-priori bounds with explicit constants `(σ, κ₂, κ₃)` on the whole base, for every member.
* `UFineStrip`: **the U-fine input**, a `Prop` hypothesis (strip part of each cone cylinder).
* `H6Geom`: **the geometric part of the H6 proof** (steps 2–6: frames, covering, the pieces of `K₃`), stated
  generically in the deviations, as a `Prop` hypothesis. See its docstring for what it contains and why it is
  not proved here.
* `Horizon`: `t − t₁ ≤ λ₁⁴/(1 − 4ā)`, `ā ≤ 2.14039·10⁻⁷` (from the frame law, `M1FrameLaw.scale_tau`).
* the statements `lemmaOArc_statement` (AI Proposition O3), `h6Closure_statement` (the closure).
-/

open Set Real MeasureTheory

noncomputable section

namespace CWFlow.Hairclip.H6

open Gauge (Cyl GraphArc graphFn)
open LemmaO (dx HypA HypI)
open Step3

/-! ### Lemma O in a member: deviations -/

/-- Deviation bounds `|g_x| ≤ d₁`, `|g_xx| ≤ d₂` on `[−1, 1]`, `∫_{−1}^{1} g_xxx² ≤ d₃²`, `g = h − h₀`. -/
structure Dev where
  d1 : ℝ
  d2 : ℝ
  d3 : ℝ

/-- **Lemma O in every member of the family `F`** (step 1 of the H6 proof, `lemmaO_v32.tex:79`), for the arcs of
member B4: every member has a graph arc on `[t₁, t]` through its centre which satisfies (A) of Lemma O
(`|h_x| ≤ ¼`, `|h_xx| ≤ K`, `∫h_xxx² ≤ K²` on the base) and the deviation bounds `d` on its conclusion region,
for every cylinder time `τ ∈ [0, (t − t₁)/L⁴]`. -/
def MemberDev (F : OFamily) (γ : ℝ × ℝ → ℂ) (t₁ lam1 : ℝ) (Θ : Set ℝ) (t : ℝ) (d : Dev) : Prop :=
  ∀ θc ∈ Θ, ∀ C : Cyl, IsMemberCyl (fun θ => γ (t₁, θ)) θc (F.Lrel * lam1) F.X C →
    ∃ um up : ℝ → ℝ, GraphArc γ C t₁ t um up ∧ θc ∈ Icc (um t₁) (up t₁) ∧
      HypA C.X ((t - t₁) / C.L ^ 4) F.K F.K (graphFn γ C t₁ um up) ∧
      ∀ τ ∈ Icc 0 ((t - t₁) / C.L ^ 4),
        (∀ x ∈ Icc (-1 : ℝ) 1,
          |dx C.X (graphFn γ C t₁ um up) 1 τ x - dx C.X (graphFn γ C t₁ um up) 1 0 x| ≤ d.d1 ∧
          |dx C.X (graphFn γ C t₁ um up) 2 τ x - dx C.X (graphFn γ C t₁ um up) 2 0 x| ≤ d.d2) ∧
        ∫ x in (-1 : ℝ)..1,
          (dx C.X (graphFn γ C t₁ um up) 3 τ x - dx C.X (graphFn γ C t₁ um up) 3 0 x) ^ 2 ≤ d.d3 ^ 2

/-- **A-priori bounds with explicit constants** `(σ, κ₂, κ₃)` for every member of `F` on `[t₁, t]`, on the whole
base `[−X, X]`: `|h_x| ≤ σ`, `|h_xx| ≤ κ₂`, `∫ h_xxx² ≤ κ₃²` (the bounds of the statement of Theorem H6,
`lemmaO_v32.tex:76`, in the v44 numbers). -/
def OBounds (F : OFamily) (γ : ℝ × ℝ → ℂ) (t₁ lam1 : ℝ) (Θ : Set ℝ) (t σ κ2 κ3 : ℝ) : Prop :=
  ∀ θc ∈ Θ, ∀ C : Cyl, IsMemberCyl (fun θ => γ (t₁, θ)) θc (F.Lrel * lam1) F.X C →
    ∃ um up : ℝ → ℝ, GraphArc γ C t₁ t um up ∧ θc ∈ Icc (um t₁) (up t₁) ∧
      ∀ τ ∈ Icc 0 ((t - t₁) / C.L ^ 4),
        (∀ x ∈ Icc (-C.X) C.X,
          |dx C.X (graphFn γ C t₁ um up) 1 τ x| ≤ σ ∧ |dx C.X (graphFn γ C t₁ um up) 2 τ x| ≤ κ2) ∧
        ∫ x in (-C.X)..C.X, dx C.X (graphFn γ C t₁ um up) 3 τ x ^ 2 ≤ κ3 ^ 2

/-! ### The strip and U-fine -/

/-- The point of the plane with cylinder coordinates `(x, y)` (cylinder units): `z₀ + e L (x + i y)`. On a graph
arc, `cylPt C x (h(τ, x))` is the curve point over `x` (`Gauge.graphFn_spec`: `h = η/L`, `x = ξ/L`). -/
def cylPt (C : Cyl) (x y : ℝ) : ℂ := C.z0 + C.e * ((C.L : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))

/-- The strip part of the base of `C` at cylinder time `τ` for the graph function `h`: the `x ∈ [−X, X]` whose curve
point lies in the set `strip` of the plane. -/
def stripPart (strip : Set ℂ) (C : Cyl) (h : ℝ × ℝ → ℝ) (τ : ℝ) : Set ℝ :=
  {x | x ∈ Icc (-C.X) C.X ∧ cylPt C x (h (τ, x)) ∈ strip}

/-- The intended strip of v44: the points at ray coordinate `r ∈ [150, 253)λ₁` in the hand-off frame `(ξ₁, λ₁)`
(`v44/lemmaU_v44.tex:475`: "the windows `[ρ, 1.5ρ]` with `ρ = 150λ₁` and `ρ = r_χλ₁/1.5` cover `[150, r_χ)λ₁`",
`r_χ = 253`; `zone3.py:150–152`). `rayY` is the ray coordinate of the profile (`Shrinker.rayY`). -/
def stripSet (rayY : ℂ → ℝ) (xi1 lam1 : ℝ) : Set ℂ :=
  {z | 150 ≤ rayY ((z - (xi1 : ℂ)) / (lam1 : ℂ)) ∧ rayY ((z - (xi1 : ℂ)) / (lam1 : ℂ)) < 253}

/-- **The U-fine input** (a `Prop` hypothesis; WP-7 brief). On the strip part of every cone cylinder, for every
graph arc of the member on `[t₁, t]` through its centre and every cylinder time: slope `≤ sS`, `|h_xx| ≤ kS`, and
`∫_{strip part} h_xxx² ≤ nS²`, in cylinder units `L_c = 50λ₁`.

Source: `v44/lemmaU_v44.tex:475` (Proposition U-fine: `𝔈^ρ_j ≤ B̂^fine_j` for present centres
`ρ ∈ [150, 168.67]λ₁`; with Lemma W, in cylinder units `K₂ ≤ 0.046957`, strip `K₃ ≤ 0.054146`);
`zone3.py:153–184` (`ufine`, `s_str = tan(atan s₀ + 2S₀)`, `K2_str = (1 + s_str²)^{3/2} k_str`, `strip_part`).
Certified at `B̂_ref` (`zone3_interface.json` `cone_family.H6.at_Bhat_ref`): `cone.slope.ufine = 0.1015028`,
`cone.K2.ufine = 0.0476842`, `cone.K3.parts.ufine = 0.0541452`. This hypothesis is U-fine **after** its conversion
to cylinder quantities (Lemma W of `lemmaU_v44.tex` and the ray-chart → cylinder frame change of
`lemmaO_v32.tex:79`, step 2); the energy form is `BSMembers.UFine`. The conversion is not formalised. -/
def UFineStrip (γ : ℝ × ℝ → ℂ) (t₁ lam1 : ℝ) (ϑ₁ : ℝ → ℝ) (t : ℝ) (strip : Set ℂ) (sS kS nS : ℝ) : Prop :=
  ∀ θc ∈ coneCentres ϑ₁, ∀ C : Cyl, IsMemberCyl (fun θ => γ (t₁, θ)) θc (coneFam.Lrel * lam1) coneFam.X C →
    ∀ um up : ℝ → ℝ, GraphArc γ C t₁ t um up → θc ∈ Icc (um t₁) (up t₁) →
      ∀ τ ∈ Icc 0 ((t - t₁) / C.L ^ 4),
        (∀ x ∈ stripPart strip C (graphFn γ C t₁ um up) τ,
          |dx C.X (graphFn γ C t₁ um up) 1 τ x| ≤ sS ∧ |dx C.X (graphFn γ C t₁ um up) 2 τ x| ≤ kS) ∧
        ∫ x in (-C.X)..C.X, (stripPart strip C (graphFn γ C t₁ um up) τ).indicator
          (fun x => dx C.X (graphFn γ C t₁ um up) 3 τ x ^ 2) x ≤ nS ^ 2

/-! ### The closure formulas (`zone3.py:161–207`; `lemmaO_v32.tex:79–86`) -/

/-- `tan(arctan s + d)`: the slope after a tangent-angle change `d` (step 4). -/
def tanAdd (s d : ℝ) : ℝ := Real.tan (Real.arctan s + d)

/-- `1 + s²`. -/
def sq1 (s : ℝ) : ℝ := 1 + s ^ 2

/-- `x^{3/2} = x √x`. -/
def p32 (x : ℝ) : ℝ := x * √x

/-- The contribution of one member piece `P` (length `len` in units `λ₁`) to `‖h^c_xxx‖_{L²}` (step 6,
`lemmaO_v32.tex:84`; `zone3.py:178–179` `piece`):
`(1 + s_c²)² [ (1 + s_m²)^{1/4} (L_c/L_m)^{3/2} (n₃ + √(C₃t)) + 3(s_c + s_m)(L_c k)² (|P|/L_c)^{1/2} ]`. -/
def piece (Lx sx kx Lm n3m g3m sm len : ℝ) : ℝ :=
  sq1 sx ^ 2 * (√(√(sq1 sm)) * p32 (Lx / Lm) * (n3m + g3m) + 3 * (sx + sm) * kx ^ 2 * √(len / Lx))

/-- Slope bound at a covered point (step 4; `zone3.py:164`): `tan(arctan s₀ + max(C₁√t^c, C₁√t^f))`. -/
def sCov (dc df : Dev) : ℝ := tanAdd coneFam.s0 (max dc.d1 df.d1)

/-- `L_c |k|` at a covered point of a cone cylinder (step 5; `zone3.py:170`):
`(1 + s₀²)^{3/2} m₂ + max(C₂√t^c, (L_c/L_f) C₂√t^f)`. -/
def kCovC (dc df : Dev) : ℝ :=
  p32 (sq1 coneFam.s0) * coneFam.m2 + max dc.d2 (coneFam.Lrel / farFam.Lrel * df.d2)

/-- The same for a far cylinder (`zone3.py:189`). -/
def kCovF (dc df : Dev) : ℝ :=
  p32 (sq1 farFam.s0) * farFam.m2 + max df.d2 (farFam.Lrel / coneFam.Lrel * dc.d2)

/-- Cone slope: covered points and the strip (`zone3.py:197`). -/
def coneSlope (dc df : Dev) (sS : ℝ) : ℝ := max (sCov dc df) sS

/-- Cone `K₂` (`zone3.py:170–171, 185`). -/
def coneK2 (dc df : Dev) (kS : ℝ) : ℝ := max (p32 (sq1 (sCov dc df)) * kCovC dc df) kS

/-- Cone `K₃`: the strip (U-fine), the fixed-`L` pieces `[253, 350]`, `[350, 428]` (members `301.5`, `380`), the far
piece `[428, 530]` (`zone3.py:183–185`). -/
def coneK3 (dc df : Dev) (nS : ℝ) : ℝ :=
  √(nS ^ 2
    + piece 50 (sCov dc df) (kCovC dc df) 50 coneFam.n3 dc.d3 (tanAdd coneFam.s0 dc.d1) 97 ^ 2
    + piece 50 (sCov dc df) (kCovC dc df) 50 coneFam.n3 dc.d3 (tanAdd coneFam.s0 dc.d1) 79 ^ 2
    + piece 50 (sCov dc df) (kCovC dc df) 113 farFam.n3 df.d3 (tanAdd farFam.s0 df.d1) 102 ^ 2)

/-- Far slope (`zone3.py:187`; far bases do not meet the strip, `zone3.py:191`). -/
def farSlope (dc df : Dev) : ℝ := sCov dc df

/-- Far `K₂` (`zone3.py:189–190`). -/
def farK2 (dc df : Dev) : ℝ := p32 (sq1 (sCov dc df)) * kCovF dc df

/-- Far `K₃`: pieces `[253, 350]`, `[350, 428]` (cone members) and two far pieces of length `226`
(`zone3.py:192–195`). -/
def farK3 (dc df : Dev) : ℝ :=
  √(piece 113 (sCov dc df) (kCovF dc df) 50 coneFam.n3 dc.d3 (tanAdd coneFam.s0 dc.d1) 97 ^ 2
    + piece 113 (sCov dc df) (kCovF dc df) 50 coneFam.n3 dc.d3 (tanAdd coneFam.s0 dc.d1) 79 ^ 2
    + 2 * piece 113 (sCov dc df) (kCovF dc df) 113 farFam.n3 df.d3 (tanAdd farFam.s0 df.d1) 226 ^ 2)

/-! ### The geometric part (open hypothesis) -/

/-- **Steps 2–6 of the H6 proof** (`lemmaO_v32.tex:79–86`, on the v44 families as in `zone3.py:161–207`), a
`Prop` hypothesis, stated for all deviations: if every member satisfies (A), the data (H5) and the deviation bounds
`dc` (cone) / `df` (far) on its conclusion region (with `d₁ ≤ 1/10`, so that `arctan s₀ + d₁ < π/2` and
`tan(arctan s₀ + d₁)` is the slope after an angle change `≤ d₁`; without this range the formula wraps around and the
hypothesis would be false), and the strip parts satisfy the U-fine bounds `(sS, kS, nS)`, then
every member satisfies, on its whole base, the bounds `coneSlope, coneK2, coneK3` (cone) and
`farSlope, farK2, farK3` (far).

What it contains (not formalised in WP-7):
* step 2, frames: `h_xx = sec³φ k`, `h_xxx = sec⁴φ (k_σ + 3 tanφ k²)`, `dx_c ≤ (1 + s_m²)^{1/2} dx_m`;
* step 3, covering: each point of the base of a cone cylinder lies in the strip or on the graph arc of a member,
  within its conclusion region (cone members `[300, 380]`, far members `≥ 490`, whose conclusion regions start at
  `379.25λ₁`, `zone3.py:45–51`); far bases start at `264λ₁ ≥ 253λ₁`, so they do not meet the strip. "On the
  graph arc" is `AI` Lemma O4 (`H6/TwoArcs.lean`), which needs the **end-face condition** of `AI` Remark Ogap:
  for far members beyond `700λ₁` it is **not recorded** (flagged; `AI:173–175`);
* steps 4–6: the slope, `K₂` and `K₃` bounds with the pieces of `zone3.py:183–195`.
Review note (WP-7 report, F-1): step 4 compares the tangent angle at a point `p` (time `t`) with the angle at the
time-`t₁` point `p′` of the same member coordinate `x_m`, and uses the data slope `s₀` of the frame `c` at `p′`;
(H5) gives it only for `p′` in the base of `c`. Near the end faces of `c` this needs a small extra term (or (H5) on
a slightly larger base). -/
def H6Geom (γ : ℝ × ℝ → ℂ) (t₁ lam1 : ℝ) (ϑ₁ : ℝ → ℝ) (θend t : ℝ) (strip : Set ℂ) : Prop :=
  ∀ (dc df : Dev) (sS kS nS : ℝ),
    0 ≤ dc.d1 → 0 ≤ dc.d2 → 0 ≤ dc.d3 → 0 ≤ df.d1 → 0 ≤ df.d2 → 0 ≤ df.d3 → 0 ≤ sS → 0 ≤ kS → 0 ≤ nS →
    dc.d1 ≤ 1 / 10 → df.d1 ≤ 1 / 10 →
    H5 γ t₁ lam1 ϑ₁ θend →
    MemberDev coneFam γ t₁ lam1 (coneCentres ϑ₁) t dc → MemberDev farFam γ t₁ lam1 (farCentres ϑ₁ θend) t df →
    UFineStrip γ t₁ lam1 ϑ₁ t strip sS kS nS →
    OBounds coneFam γ t₁ lam1 (coneCentres ϑ₁) t (coneSlope dc df sS) (coneK2 dc df kS) (coneK3 dc df nS) ∧
      OBounds farFam γ t₁ lam1 (farCentres ϑ₁ θend) t (farSlope dc df) (farK2 dc df) (farK3 dc df)

/-! ### The horizon -/

/-- **The horizon** (D5a, `lemmaO_v32.tex:57`; `v44/step3_v44_main.tex:79` "`t*` margin `×2.30`"): the physical
time elapsed since the hand-off is at most `λ₁⁴/(1 − 4ā)`, with `ā ≤ 2.14039·10⁻⁷` (`modsups_fin13v4c`,
`Defs2Families.timeRatio_cone`). It follows from the frame law, `M1FrameLaw.scale_tau`:
`(1 − 4ā)(t(τ) − t(τ₁)) ≤ λ(τ₁)⁴ − λ(τ)⁴ ≤ λ₁⁴`. -/
def Horizon (lam1 abar t₁ t : ℝ) : Prop :=
  0 < lam1 ∧ 0 ≤ abar ∧ abar ≤ 2.14039e-7 ∧ t - t₁ ≤ lam1 ^ 4 / (1 - 4 * abar)

/-! ### Statements -/

/-- **`AI` Proposition O3, Lemma O for an arc**: let `J` be a graph arc over the cylinder `C` on `[ta, tb]` of a CDF
flow, and `h` its graph function in cylinder units. If `h` satisfies (A) and (I) of Lemma O (data `P` with
`P.X = C.X`, admissible), then it satisfies the conclusions of Lemma O (core part), with the same constants.
(`AI:143–145`.) -/
def lemmaOArc_statement : Prop :=
  ∀ (P : LemmaO.Params) (Cs : ℝ) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (C : Cyl) (ta tb : ℝ) (um up : ℝ → ℝ),
    P.CsBound Cs → P.Admissible → C.X = P.X → Curve.IsCDF I γ → Icc ta tb ⊆ I → ta < tb →
    GraphArc γ C ta tb um up →
    HypA P.X ((tb - ta) / C.L ^ 4) P.K2 P.K3 (graphFn γ C ta um up) → HypI P.X P.M (graphFn γ C ta um up) →
    ∀ τ ∈ Icc 0 ((tb - ta) / C.L ^ 4),
      (∀ x ∈ Icc (-1 : ℝ) 1,
          |dx P.X (graphFn γ C ta um up) 1 τ x - dx P.X (graphFn γ C ta um up) 1 0 x| ≤ P.C1 Cs * √τ ∧
          |dx P.X (graphFn γ C ta um up) 2 τ x - dx P.X (graphFn γ C ta um up) 2 0 x| ≤ P.C2 Cs * √τ) ∧
        ∫ x in (-1 : ℝ)..1,
          (dx P.X (graphFn γ C ta um up) 3 τ x - dx P.X (graphFn γ C ta um up) 3 0 x) ^ 2 ≤ P.C3 Cs * τ

/-- **The H6 closure (D5b), v44** (`v44/bootstrap_v44.tex:62, 80`: "D5b/H6 with U-fine: B4 strictly";
`lemmaU_v44.tex:475`; the argument of `lemmaO_v32.tex:78–87`). For a CDF flow on an open time set containing
`[t₁, t]`: if B4 (the a-priori bounds of Lemma O on both v44 families) holds on `[t₁, t]`, (H5) holds at `t₁`, the
horizon holds, U-fine holds on the strip (`UFineStrip` with the certified values) and the geometric steps hold
(`H6Geom`), then every member satisfies, on its whole base and on `[t₁, t]`,
cone: slope `≤ 0.1016`, `|h_xx| ≤ 0.0707`, `‖h_xxx‖_{L²} ≤ 0.0718`; far: `0.0876`, `0.1313`, `0.1614`;
these are strictly below `(¼, K, K)` with `K = 0.18` (cone), `0.3` (far), with constants independent of `t`
(the uniform gap of the bootstrap). -/
def h6Closure_statement : Prop :=
  ∀ (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (t₁ lam1 abar : ℝ) (ϑ₁ : ℝ → ℝ) (θend t : ℝ) (strip : Set ℂ),
    Curve.IsCDF I γ → Icc t₁ t ⊆ I → t₁ ≤ t → Horizon lam1 abar t₁ t →
    H5 γ t₁ lam1 ϑ₁ θend → B4 γ t₁ lam1 ϑ₁ θend t →
    UFineStrip γ t₁ lam1 ϑ₁ t strip 0.10151 0.047685 0.054146 →
    H6Geom γ t₁ lam1 ϑ₁ θend t strip →
    OBounds coneFam γ t₁ lam1 (coneCentres ϑ₁) t 0.1016 0.0707 0.0718 ∧
      OBounds farFam γ t₁ lam1 (farCentres ϑ₁ θend) t 0.0876 0.1313 0.1614

end CWFlow.Hairclip.H6
