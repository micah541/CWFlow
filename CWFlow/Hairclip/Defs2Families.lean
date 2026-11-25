import CWFlow.Hairclip.DefsChart
import CWFlow.Hairclip.Gauge.Defs

/-!
# WP-9 (Definitions II): the Lemma O families of step 3 (fixed-`L` cone family, far family)

`writeup/lean_plan/PLAN.md`, WP-9; review `writeup/lean_wp/R1/REVIEW_R1.md` item 2.2 (step 3 consumes the v44
families, not `lemmaO_v32.tex` Theorem H6). Design record: `writeup/lean_wp/WP9/DEFS2_DESIGN.md`.
Text paths are relative to `/home/claude/s1spec/writeup/`; `v44/` abbreviates `lemmaU/bulk/fix27_texts_v44/`.

Sources.

* `v44/step3_v44_main.tex:35` (regions), `:49` ((H5): the fixed-`L` cone family `L = 50λ₁`, `X = 3`, centres
  `[300, 380]λ₁`, `(M, K) = (0.12, 0.18)`; the far family, centres `≥ 490λ₁`, `(M, K) = (0.15, 0.3)`), `:79`.
* `v44/bootstrap_v44.tex:41` (member B4), `:42` (member G, Lemma O clause); `v44/lemmaU_v44.tex:409`
  (`X = 3`, `X = 2`, `L = 113λ₁`).
* `lemmaO_v32/lemmaO_v32.tex:49–60` (H1–H9, per cylinder, in cylinder units), `:62` (far data of v3.2),
  `:65–70` (data thresholds `s₀, m₂, n₃`).
* `author_items/author_items.tex:127–145` (Definition "graph arc", Lemmas O1, O2, Proposition O3), `:163`
  (H1 read as "there is a graph arc over the cylinder at `t₁`").
* `step4_proof_v3/step4_proof_v3.tex:733–737` (the cylinder of a member: centre on the arc, axis the tangent at the
  centre; the far family runs "from the first far centre to the far end"), `:677` (`K_j = L^{j−1} sup|h^{(j)}|`).
* `lemmaU/bulk/t5_zone3/Z5_REPORT.md:52–57` (far family restricted to centres `≥ 490`).

Lean form. A member is a cylinder `Gauge.Cyl` (WP-6) fixed in physical space: centre `γ(t₁, θc)`, axis the unit
tangent of `γ(t₁, ·)` at `θc`, unit `L`, half-width `X`. Graph arcs and graph functions are `Gauge.GraphArc`,
`Gauge.graphFn` (cylinder units `x = ξ/L`, time `(t − t₁)/L⁴`); (A) and (I) are `LemmaO.HypA`, `LemmaO.HypI` (WP-1).
The flow is `γ : ℝ × ℝ → ℂ` (physical, lift parameter). Only the arm of the tip chart (`x > 0`) carries members,
as in `DefsChart.GRayWith`; the mirror arm is the image under the symmetry.
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip

namespace Step3

open Gauge (Cyl GraphArc graphFn)
open LemmaO (dx HypA HypI)

/-! ### Family data -/

/-- The data of one Lemma O family: unit `Lrel = L/λ₁`, half-width `X` (cylinder units), `(M, K)` with
`K₂ = K₃ = K` (`bootstrap_v44.tex:41`; `lemmaO_v32.tex:16` "`K₂ = K₃ = (1 + f)M`"), and the data thresholds
`s₀, m₂, n₃` of `lemmaO_v32.tex:65–70`. -/
structure OFamily where
  Lrel : ℝ
  X : ℝ
  M : ℝ
  K : ℝ
  s0 : ℝ
  m2 : ℝ
  n3 : ℝ

/-- **The fixed-`L` cone family**: `L = 50λ₁`, `X = 3`, `(M, K) = (0.12, 0.18)`; data thresholds slope `≤ 0.08`,
`|h₀″| ≤ 0.03`, `‖h₀‴‖_{L²} ≤ 0.004` (`step3_v44_main.tex:49`; `bootstrap_v44.tex:41`; `lemmaU_v44.tex:409`). -/
def coneFam : OFamily := ⟨50, 3, 12 / 100, 18 / 100, 8 / 100, 3 / 100, 4 / 1000⟩

/-- **The far family**: `L = 113λ₁`, `X = 2`, `(M, K) = (0.15, 0.3)`; data "as v3.2": slope `≤ 0.08`,
`|h₀″| ≤ 0.04`, `‖h₀‴‖_{L²} ≤ 0.004` (`step3_v44_main.tex:49`; `bootstrap_v44.tex:41`; `lemmaU_v44.tex:409`;
`step3_proof_v32.tex:97`; `lemmaO_v32.tex:69`). -/
def farFam : OFamily := ⟨113, 2, 15 / 100, 3 / 10, 8 / 100, 4 / 100, 4 / 1000⟩

/-- The cone centres are `r/λ₁ ∈ [300, 380]` (`step3_v44_main.tex:35, 49`). -/
def coneR0 : ℝ := 300
/-- See `coneR0`. -/
def coneR1 : ℝ := 380
/-- The far centres are `r/λ₁ ≥ 490` (`step3_v44_main.tex:35, 49`; `Z5_REPORT.md:52`). -/
def farR0 : ℝ := 490

/-- The cylinder of a cone member is `[r − 150λ₁, r + 150λ₁]` along its axis, of a far member
`[r − 226λ₁, r + 226λ₁]`; the conclusion regions (`|x| ≤ 1`) are `r ± 50λ₁` and `r ± 113λ₁`
(`lemmaO_v32.tex:64`; `Z5_REPORT.md:35–37, 55`). -/
theorem coneFam_halfwidth : coneFam.X * coneFam.Lrel = 150 := by norm_num [coneFam]
/-- See `coneFam_halfwidth`. -/
theorem farFam_halfwidth : farFam.X * farFam.Lrel = 226 := by norm_num [farFam]

/-- `K = (1 + ½) M` in both families (`lemmaO_v32.tex:16`, slack `f = ½`), for the cone; the far family has
`K = 2M` (`lemmaO_v32.tex:62`). -/
theorem coneFam_K : coneFam.K = (1 + 1 / 2) * coneFam.M := by norm_num [coneFam]
/-- See `coneFam_K`. -/
theorem farFam_K : farFam.K = 2 * farFam.M := by norm_num [farFam]

/-! ### Members -/

/-- `C` is **the cylinder of the member with centre parameter `θc`** of a family with unit `L` and half-width `X`,
for the curve `c = γ(t₁, ·)`: origin `c(θc)`, axis the unit tangent `c′(θc)/|c′(θc)|`
(`lemmaO_v32.tex:51` "translating to the center and rotating so the tangent is horizontal";
`step4_proof_v3.tex:733, 737` "the arc through the centre is a graph … in its own tangent frame"). The cylinder is
fixed in space for all later times. -/
def IsMemberCyl (c : ℝ → ℂ) (θc L X : ℝ) (C : Cyl) : Prop :=
  C.z0 = c θc ∧ C.e = deriv c θc / (‖deriv c θc‖ : ℂ) ∧ C.L = L ∧ C.X = X

/-- A graph arc over the cylinder `C` at the single time `t`, with parameter interval `[a, b]` **through the centre
parameter** `θc` (`author_items.tex:127–129`, Definition "graph arc"; `:163`, reading (N1) of Lemma O H1). The
single-time form of `Gauge.GraphArc` is the one of `Gauge.arcPersist_statement`. -/
def ArcAt (γ : ℝ × ℝ → ℂ) (C : Cyl) (t θc a b : ℝ) : Prop :=
  GraphArc γ C t t (fun _ => a) (fun _ => b) ∧ θc ∈ Icc a b

/-- The graph function at time `t₁` of the arc `[a, b]`, in cylinder units, as a function of `(τ, x)`; only its
slice `τ = 0` is used (`author_items.tex:128, 144`). -/
def h0Fn (γ : ℝ × ℝ → ℂ) (C : Cyl) (t₁ a b : ℝ) : ℝ × ℝ → ℝ := graphFn γ C t₁ (fun _ => a) (fun _ => b)

/-- **The Lemma O data of one member at `t₁`** (in the member's cylinder units, on the whole cylinder `[−X, X]`):

* hypothesis (I): `|h₀^{(j)}| ≤ M`, `1 ≤ j ≤ 4`, and `∫ (h₀^{(5)})² ≤ M²` (`lemmaO_v32.tex:53–54`, H3, H4;
  `step3_v44_main.tex:49` "jets `≤ 0.12`, `∫(h₀^{(5)})² ≤ 0.0144`");
* the data thresholds: slope `≤ s₀`, `sup|h₀″| ≤ m₂`, `‖h₀‴‖_{L²(−X,X)} ≤ n₃` (`lemmaO_v32.tex:52, 55`, H2, H5;
  `step3_v44_main.tex:49`). -/
structure OData (F : OFamily) (γ : ℝ × ℝ → ℂ) (C : Cyl) (t₁ a b : ℝ) : Prop where
  hI : HypI C.X F.M (h0Fn γ C t₁ a b)
  slope : ∀ x ∈ Icc (-C.X) C.X, |dx C.X (h0Fn γ C t₁ a b) 1 0 x| ≤ F.s0
  curv : ∀ x ∈ Icc (-C.X) C.X, |dx C.X (h0Fn γ C t₁ a b) 2 0 x| ≤ F.m2
  l2 : ∫ x in (-C.X)..C.X, dx C.X (h0Fn γ C t₁ a b) 3 0 x ^ 2 ≤ F.n3 ^ 2

/-- **(H5) for a set of centres** `Θ` (lift parameters) of the family `F`: every member has a graph arc through its
centre at `t₁` (Lemma O H1, read arc by arc) with the data `OData` (`step3_v44_main.tex:49`: "hypotheses H1–H7, H9
of Lemma O …, arc by arc"; H7 is `timeRatio_cone/far` below and H9 is the regularity of the flow, both internal to
step 3, `step4_handoff_v44.tex:47`). `lam1` is the hand-off scale. -/
def OHandOff (F : OFamily) (γ : ℝ × ℝ → ℂ) (t₁ lam1 : ℝ) (Θ : Set ℝ) : Prop :=
  ∀ θc ∈ Θ, ∀ C : Cyl, IsMemberCyl (fun θ => γ (t₁, θ)) θc (F.Lrel * lam1) F.X C →
    ∃ a b : ℝ, ArcAt γ C t₁ θc a b ∧ OData F γ C t₁ a b

/-- **The Lemma O clause of (G)** at the physical time `t` (`continuation_v44.tex:38`; `bootstrap_v44.tex:42`:
"a graph over every member of B4"): every member's arc through the centre at `t₁` continues as a graph arc on
`[t₁, t]` (`author_items.tex:137–138`, Lemma O2; `:164`). -/
def OGraph (F : OFamily) (γ : ℝ × ℝ → ℂ) (t₁ lam1 : ℝ) (Θ : Set ℝ) (t : ℝ) : Prop :=
  ∀ θc ∈ Θ, ∀ C : Cyl, IsMemberCyl (fun θ => γ (t₁, θ)) θc (F.Lrel * lam1) F.X C →
    ∃ um up : ℝ → ℝ, GraphArc γ C t₁ t um up ∧ θc ∈ Icc (um t₁) (up t₁)

/-- **Member B4 for one family** at the physical time `t` (`bootstrap_v44.tex:41`: "the a-priori bounds of Lemma O"):
on `[t₁, t]` every member's graph function satisfies hypothesis (A) of Lemma O, `|h_x| ≤ ¼`, `|h_xx| ≤ K`,
`∫ h_xxx² ≤ K²` on the whole cylinder, in cylinder units and cylinder time `(t − t₁)/L⁴`
(`lemmaO.tex:25`; `lemmaO_v32.tex:110` "B4 reads: `K₂ = K₃ = 0.18` (cone), `0.3` (far)"). -/
def OApriori (F : OFamily) (γ : ℝ × ℝ → ℂ) (t₁ lam1 : ℝ) (Θ : Set ℝ) (t : ℝ) : Prop :=
  ∀ θc ∈ Θ, ∀ C : Cyl, IsMemberCyl (fun θ => γ (t₁, θ)) θc (F.Lrel * lam1) F.X C →
    ∃ um up : ℝ → ℝ, GraphArc γ C t₁ t um up ∧ θc ∈ Icc (um t₁) (up t₁) ∧
      HypA C.X ((t - t₁) / C.L ^ 4) F.K F.K (graphFn γ C t₁ um up)

theorem OApriori.oGraph {F : OFamily} {γ : ℝ × ℝ → ℂ} {t₁ lam1 t : ℝ} {Θ : Set ℝ}
    (h : OApriori F γ t₁ lam1 Θ t) : OGraph F γ t₁ lam1 Θ t := fun θc hθ C hC => by
  obtain ⟨um, up, h1, h2, -⟩ := h θc hθ C hC
  exact ⟨um, up, h1, h2⟩

theorem OHandOff.mono {F : OFamily} {γ : ℝ × ℝ → ℂ} {t₁ lam1 : ℝ} {Θ Θ' : Set ℝ}
    (h : OHandOff F γ t₁ lam1 Θ) (hΘ : Θ' ⊆ Θ) : OHandOff F γ t₁ lam1 Θ' := fun θc hθ => h θc (hΘ hθ)

theorem OApriori.mono {F : OFamily} {γ : ℝ × ℝ → ℂ} {t₁ lam1 t : ℝ} {Θ Θ' : Set ℝ}
    (h : OApriori F γ t₁ lam1 Θ t) (hΘ : Θ' ⊆ Θ) : OApriori F γ t₁ lam1 Θ' t := fun θc hθ => h θc (hΘ hθ)

/-! ### The centre sets -/

/-- The centre parameters of the cone family: the points of the arm at ray coordinate `y ∈ [300, 380]` in the
hand-off frame (radius `r = λ₁ y`), where `ϑ₁` is the ray-chart parametrisation of the hand-off curve
(`step3_v44_main.tex:35, 49`: "centres `[300, 380]λ₁`"). -/
def coneCentres (ϑ₁ : ℝ → ℝ) : Set ℝ := ϑ₁ '' Icc coneR0 coneR1

/-- The centre parameters of the far family: every point of the arm from the point at ray coordinate `490` in the
hand-off frame to the far end `θend` of the arm (`step3_v44_main.tex:35, 49`: "centres `≥ 490λ₁`";
`step4_proof_v3.tex:737`: "for every centre on the arm (and its mirror) from the first far centre to the far end").
Beyond `y = 700` the arm is not a graph over the ray, so the family is described by the lift parameter. -/
def farCentres (ϑ₁ : ℝ → ℝ) (θend : ℝ) : Set ℝ := uIcc (ϑ₁ farR0) θend

/-- (H5), both families (`step3_v44_main.tex:49`). -/
def H5 (γ : ℝ × ℝ → ℂ) (t₁ lam1 : ℝ) (ϑ₁ : ℝ → ℝ) (θend : ℝ) : Prop :=
  OHandOff coneFam γ t₁ lam1 (coneCentres ϑ₁) ∧ OHandOff farFam γ t₁ lam1 (farCentres ϑ₁ θend)

/-- **Member B4** at the physical time `t` (`bootstrap_v44.tex:41`; `lemmaU_v44.tex:409`). -/
def B4 (γ : ℝ × ℝ → ℂ) (t₁ lam1 : ℝ) (ϑ₁ : ℝ → ℝ) (θend : ℝ) (t : ℝ) : Prop :=
  OApriori coneFam γ t₁ lam1 (coneCentres ϑ₁) t ∧ OApriori farFam γ t₁ lam1 (farCentres ϑ₁ θend) t

/-- **The Lemma O clause of (G)** at the physical time `t`, both families: the `OMembers` parameter of
`DefsChart.G` (`continuation_v44.tex:38`; WP-8 `DEFS_DESIGN.md` A5). -/
def OMembersAt (γ : ℝ × ℝ → ℂ) (t₁ lam1 : ℝ) (ϑ₁ : ℝ → ℝ) (θend : ℝ) (t : ℝ) : Prop :=
  OGraph coneFam γ t₁ lam1 (coneCentres ϑ₁) t ∧ OGraph farFam γ t₁ lam1 (farCentres ϑ₁ θend) t

/-- B4 contains the Lemma O clause of (G). -/
theorem B4.oMembersAt {γ : ℝ × ℝ → ℂ} {t₁ lam1 θend t : ℝ} {ϑ₁ : ℝ → ℝ} (h : B4 γ t₁ lam1 ϑ₁ θend t) :
    OMembersAt γ t₁ lam1 ϑ₁ θend t := ⟨h.1.oGraph, h.2.oGraph⟩

/-! ### (H3): the fourth jet `K₄` -/

/-- **`K₄ ≤ 0.06`** (`step3_v44_main.tex:47`: "`K₄ ≤ 0.06` on the cone cylinders at `τ₁` (as v3.2)";
`step3_proof_v32.tex:95`: "the fourth jet of the full curve at `τ₁` on `y ∈ [50, 350]` satisfies `K₄ ≤ 0.06`";
`step4_proof_v3.tex:677`: "on the cylinder `r_c = 200` (`y ∈ [50, 350]`)", `K_j = L^{j−1} sup|h^{(j)}|`, the graph
taken over the centre tangent, `L = 50`, `X = 3`).

Formalised for the cylinder with centre parameter `θc`, unit `50λ₁`, `X = 3`: there is a graph arc through the
centre whose graph function in cylinder units has `|h₀⁗| ≤ 0.06` on `[−3, 3]`. Which cylinders are meant is ambiguity
B5 of `DEFS2_DESIGN.md`; `HandOff` uses the certified one, `θc = ϑ₁(200)`. -/
def K4At (γ : ℝ × ℝ → ℂ) (t₁ lam1 θc : ℝ) : Prop :=
  ∀ C : Cyl, IsMemberCyl (fun θ => γ (t₁, θ)) θc (50 * lam1) 3 C →
    ∃ a b : ℝ, ArcAt γ C t₁ θc a b ∧ ∀ x ∈ Icc (-C.X) C.X, |dx C.X (h0Fn γ C t₁ a b) 4 0 x| ≤ 6 / 100

/-! ### H7: the time ratio (closed arithmetic) -/

/-- The time ratio of a family: the remaining physical time `T − t₁ ≤ λ₁⁴/(1 − 4ā)` in the member's time unit
`L⁴ = (Lrel λ₁)⁴` (`lemmaO_v32.tex:57, 62`: "the ratio is `t₁/L⁴`, `t₁ = 1` (`λ₁⁴`)", "needed, incl. `(1 − 4ā)⁻¹`"). -/
def timeRatio (F : OFamily) (abar : ℝ) : ℝ := (1 / F.Lrel) ^ 4 / (1 - 4 * abar)

/-- H7, cone family: at the certified `ā ≤ 2.14039·10⁻⁷` the ratio is `≤ 1.6001·10⁻⁷`
(`step4_handoff_v44.tex:41`: "ratio `≤ 1.6000014·10⁻⁷ ≤ 1.6001·10⁻⁷`"; `lemmaO_v32.tex:29`). The comparison with
`t* ≥ 3.683·10⁻⁷` is WP-5's. -/
theorem timeRatio_cone {abar : ℝ} (_h0 : 0 ≤ abar) (h : abar ≤ 2.14039e-7) :
    timeRatio coneFam abar ≤ 1.6001e-7 := by
  unfold timeRatio coneFam
  rw [div_le_iff₀ (by linarith)]
  norm_num
  nlinarith

/-- H7, far family: the ratio is `≤ 6.134·10⁻⁹` (`lemmaO_v32.tex:57`: "far: `L = 113λ₁`, ratio `6.134·10⁻⁹`"). -/
theorem timeRatio_far {abar : ℝ} (_h0 : 0 ≤ abar) (h : abar ≤ 2.14039e-7) :
    timeRatio farFam abar ≤ 6.134e-9 := by
  unfold timeRatio farFam
  rw [div_le_iff₀ (by linarith)]
  norm_num
  nlinarith

end Step3

end CWFlow.Hairclip
