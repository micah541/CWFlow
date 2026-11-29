import CWFlow.Hairclip.Cells.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# WP-22-S, statements: cells ⇒ B1, the tail lemma, the reflected integral

`writeup/lean_plan/PLAN_CORE_v2.md`, row WP-22. Design: `writeup/lean_wp/WP22S/WP22S_REPORT.md` (DESIGN D-1 … D-9).
Sources (`V/` = `s1spec/step3nl_v4c/verifier/`, `v44/` = `writeup/lemmaU/bulk/fix27_texts_v44/`):

* `V/TAIL_LEMMA.tex`: Lemma `joint` (scaling), Lemma `tail` and the floor paragraph (§4), the leaf certificate (§6);
  `V/tail_cert.py` (structural facts), `V/closure.py:102–196` (march and tail);
* `v44/flux2_lemma_v44.tex:158–195`: (F:eq:star), Lemma `F:lem:Z` (reflected integral), Proposition `F:prop:abs`
  (first touch with `Y = Λ − Z`, conditions (C0)–(C5));
* `v44/ei_lemma_v4c_v44.tex:120–124`: Corollary `EI:cor` (the verifier form `½Λ′ ≤ tot − s + φ`);
* `v44/bootstrap_v44.tex:37, 46, 100–102`: B1(a,b) are no-gap members, re-derived on `[τ₁, σ]` by first touch from
  the other members only (review fix18 F-1).

**Form of every time statement (design D-5).** No a.e. derivatives: `Λ` is continuous and satisfies the *integrated*
inequality `Λ(t) − Λ(t₀) ≤ 2∫_{t₀}^t (G − s + φ)` for all `τ₁ ≤ t₀ ≤ t ≤ σ` (U-1 gives `Λ ∈ C¹`, so this follows from
`½Λ′ ≤ G − s + φ` by the fundamental theorem of calculus); `|α|` has a right derivative where `α ≠ 0`.

**The verifier's right-hand side is a parameter** `totS : Rhs` (`rhs_pn(floors=False)` at coefficient level
`2.5·10⁻⁴`; design D-1). The certificates (`CellsCert`, `JointScaling`) are hypotheses about it; the energy
inequality (`TrajHyp.energy`) is the obligation of WP-20/21/24 for the same function plus `F₀`.

Statements only; the proofs are WP-22 proper. Nothing here says B1 or step 3 is closed.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Cells

/-! ### The certificates -/

/-- **One march cell** (`closure.py:131`: `bb.bound_cell(0, aup, lo, hi, floors=True)` returned `U`;
`TAIL_LEMMA.tex` §6 "Claim"): for every `|α| ≤ aup` and every state with `Λ = Lyap(x) ∈ [lo, hi]`, the verifier's
total `tot = totS + F₀^code` is `≤ U·Λ`. Stated for `totS + F₀` with `F₀ ≤ F₀^code` (design D-6). -/
def MarchCellBound (totS : Rhs) (F0 : ℝ) (c : Cell) : Prop :=
  ∀ (a : ℝ) (x : VState), 0 ≤ a → a ≤ (c.aup : ℝ) → x.Nonneg → (c.lo : ℝ) ≤ lyap x → lyap x ≤ (c.hi : ℝ) →
    totS a x + F0 ≤ (c.U : ℝ) * lyap x

/-- **The tail anchor** (`closure.py:167`: `bound_cell(0, a*, L*, L*(1+η), floors=False)` returned `U_s`): the
homogeneous part `totS` is `≤ U_s Λ` on the anchor cell. -/
def AnchorBound (totS : Rhs) (t : Tail) : Prop :=
  ∀ (a : ℝ) (x : VState), 0 ≤ a → a ≤ (t.astar : ℝ) → x.Nonneg → (t.lo : ℝ) ≤ lyap x → lyap x ≤ (t.hi : ℝ) →
    totS a x ≤ (t.Us : ℝ) * lyap x

/-- **The verifier's cell certificates as one hypothesis family** (design D-2): every march cell of the table and the tail
anchor. The numbers are the tagged literals of
`Cells/Table.lean`; the claim is the branch-and-bound result of `bb.bound_cell` (kind `b`). -/
structure CellsCert (totS : Rhs) (T : Table) : Prop where
  march : ∀ s ∈ T.steps, MarchCellBound totS (T.F0 : ℝ) s.cell
  anchor : AnchorBound totS T.tail

/-- **Joint scaling** (`TAIL_LEMMA.tex` Lemma `joint`; `tail_cert.py` row "joint, floors=False": `lo(H), lo(L) ≥ 2`,
`NEG` of degree `(2,2)`; `tail_cert_log.txt` "TAIL_CERT PASS"): `totS(λα, λx) ≤ λ² totS(α, x)` for `λ ∈ (0, 1]`.
A structural fact about the code of `rhs_pn`, certified by running it on degree objects (no number). -/
def JointScaling (totS : Rhs) : Prop :=
  ∀ (l a : ℝ) (x : VState), 0 < l → l ≤ 1 → 0 ≤ a → x.Nonneg → totS (l * a) (x.smul l) ≤ l ^ 2 * totS a x

/-! ### The reflected integral (`flux2_lemma_v44.tex`, Lemma `F:lem:Z`) -/

/-- `Z(τ) = 2 sup_{σ ∈ [τ₁, τ]} ∫_σ^τ (φ − s)` (`flux2_lemma_v44.tex:162`). -/
def reflZ (φ : ℝ → ℝ) (s τ₁ τ : ℝ) : ℝ :=
  2 * sSup ((fun σ => ∫ u in σ..τ, (φ u - s)) '' Icc τ₁ τ)

/-- **Reflected integral, statement** (Lemma `F:lem:Z`, in integrated form, design D-5): if `φ ≥ 0` is integrable and
`∫_σ^τ φ ≤ C′ + S′(τ − σ)` with `S′ ≤ s`, then `Z(τ₁) = 0`, `0 ≤ Z ≤ 2C′`, `Z` is continuous, and
`Z(t) − Z(t₀) ≥ 2∫_{t₀}^t (φ − s)` (the integrated form of `Z′ ≥ 2(φ − s)` a.e.). -/
def reflected_integral_statement : Prop :=
  ∀ (φ : ℝ → ℝ) (s Cp Sp τ₁ τ' : ℝ), τ₁ ≤ τ' → Sp ≤ s →
    (∀ τ ∈ Icc τ₁ τ', 0 ≤ φ τ) → IntervalIntegrable φ volume τ₁ τ' →
    (∀ σ τ : ℝ, τ₁ ≤ σ → σ ≤ τ → τ ≤ τ' → (∫ u in σ..τ, φ u) ≤ Cp + Sp * (τ - σ)) →
    reflZ φ s τ₁ τ₁ = 0 ∧
    (∀ τ ∈ Icc τ₁ τ', 0 ≤ reflZ φ s τ₁ τ ∧ reflZ φ s τ₁ τ ≤ 2 * Cp) ∧
    ContinuousOn (reflZ φ s τ₁) (Icc τ₁ τ') ∧
    ∀ t₀ t : ℝ, τ₁ ≤ t₀ → t₀ ≤ t → t ≤ τ' →
      2 * (∫ u in t₀..t, (φ u - s)) ≤ reflZ φ s τ₁ t - reflZ φ s τ₁ t₀

/-- **`Y = Λ − Z`, statement** (the conclusion of Lemma `F:lem:Z`): under the hypotheses above and the integrated
(F:eq:star) `Λ(t) − Λ(t₀) ≤ 2∫_{t₀}^t (G − s + φ)`, the function `Y = Λ − Z` is continuous, `Y ≤ Λ ≤ Y + 2C′`, and
`Y(t) − Y(t₀) ≤ 2∫_{t₀}^t G` ("`½Y′ ≤ tot`"). `G(τ)` is `tot(α(τ), x(τ))`. -/
def reflected_Y_statement : Prop :=
  ∀ (Λ G φ : ℝ → ℝ) (s Cp Sp τ₁ τ' : ℝ), τ₁ ≤ τ' → Sp ≤ s →
    (∀ τ ∈ Icc τ₁ τ', 0 ≤ φ τ) → IntervalIntegrable φ volume τ₁ τ' →
    (∀ σ τ : ℝ, τ₁ ≤ σ → σ ≤ τ → τ ≤ τ' → (∫ u in σ..τ, φ u) ≤ Cp + Sp * (τ - σ)) →
    ContinuousOn Λ (Icc τ₁ τ') → IntervalIntegrable G volume τ₁ τ' →
    (∀ t₀ t : ℝ, τ₁ ≤ t₀ → t₀ ≤ t → t ≤ τ' → Λ t - Λ t₀ ≤ 2 * ∫ u in t₀..t, (G u - s + φ u)) →
    ContinuousOn (fun τ => Λ τ - reflZ φ s τ₁ τ) (Icc τ₁ τ') ∧
    (∀ τ ∈ Icc τ₁ τ', Λ τ - reflZ φ s τ₁ τ ≤ Λ τ ∧ Λ τ ≤ (Λ τ - reflZ φ s τ₁ τ) + 2 * Cp) ∧
    ∀ t₀ t : ℝ, τ₁ ≤ t₀ → t₀ ≤ t → t ≤ τ' →
      (Λ t - reflZ φ s τ₁ t) - (Λ t₀ - reflZ φ s τ₁ t₀) ≤ 2 * ∫ u in t₀..t, G u

/-! ### The trajectory hypotheses (what U-1, the E_I lemma, E0/E2, the flux lemma and the modulation lemma deliver
on `[τ₁, σ]` under the members other than B1(a,b)) -/

/-- A trajectory of the comparison system: `Λ(τ)`, `α(τ)`, the state `x(τ)` and the flux remainder `φ(τ)`. -/
structure Traj where
  Λ : ℝ → ℝ
  al : ℝ → ℝ
  x : ℝ → VState
  φ : ℝ → ℝ

/-- **The trajectory hypotheses on `[τ₁, σ]`** (design D-7). Each field names its source; none is B1(a,b).

* `lyap_eq`, `x_nonneg`: `x(τ)` are the norms of `w(τ)` and `Λ = Lyap(x)` (`Cells/BSBridge.lean` `lyap_stateOf`);
* `Λ_cont`, `al_cont`, `G_int`: U-1 (continuity in `τ`);
* `φ_nonneg`, `φ_int`, `flux_win`, `s_pos`, `Sp_le`, `Cp_nonneg`, `Cp_le`: the flux lemma v2 (Lemma `F:lem:flux`(d);
  conditions (C0), (C1); `2C′ ≤ 5.304·10⁻²⁶`);
* `energy`: (F:eq:star) `½Λ′ ≤ tot(α, x) − s + φ` integrated, `tot = totS + F₀` (Corollary `EI:cor`; the E, E2, E_I,
  E0/E2-addition blocks and the `L` list; WP-20, WP-21, WP-24);
* `alpha_ode`: `|α|′ ≤ λ̃|α| + β(|α|, Λ)` where `α ≠ 0` (the `α`-equation of the modulation lemma; WP-19/20);
* `init_L`, `init_al`: (H1) at `τ₁`: `Λ(τ₁) ≤ Ly₁ = (5·10⁻⁸)²`, `|α(τ₁)| ≤ α₁`. -/
structure TrajHyp (T : Table) (totS : Rhs) (τ₁ σ s Cp Sp : ℝ) (tr : Traj) : Prop where
  le : τ₁ ≤ σ
  lyap_eq : ∀ τ ∈ Icc τ₁ σ, lyap (tr.x τ) = tr.Λ τ
  x_nonneg : ∀ τ ∈ Icc τ₁ σ, (tr.x τ).Nonneg
  Λ_cont : ContinuousOn tr.Λ (Icc τ₁ σ)
  al_cont : ContinuousOn tr.al (Icc τ₁ σ)
  G_int : IntervalIntegrable (fun τ => totS |tr.al τ| (tr.x τ)) volume τ₁ σ
  φ_nonneg : ∀ τ ∈ Icc τ₁ σ, 0 ≤ tr.φ τ
  φ_int : IntervalIntegrable tr.φ volume τ₁ σ
  flux_win : ∀ σ' τ : ℝ, τ₁ ≤ σ' → σ' ≤ τ → τ ≤ σ → (∫ u in σ'..τ, tr.φ u) ≤ Cp + Sp * (τ - σ')
  s_pos : 0 < s
  Sp_le : Sp ≤ s
  Cp_nonneg : 0 ≤ Cp
  Cp_le : 2 * Cp ≤ (T.twoC : ℝ)
  energy : ∀ t₀ t : ℝ, τ₁ ≤ t₀ → t₀ ≤ t → t ≤ σ →
    tr.Λ t - tr.Λ t₀ ≤ 2 * ∫ u in t₀..t, (totS |tr.al u| (tr.x u) + (T.F0 : ℝ) - s + tr.φ u)
  alpha_ode : ∀ τ ∈ Ico τ₁ σ, tr.al τ ≠ 0 → ∃ d : ℝ,
    HasDerivWithinAt (fun t => |tr.al t|) d (Ici τ) τ ∧
      d ≤ -(T.ac.lamtAbs : ℝ) * |tr.al τ| + T.ac.beta |tr.al τ| (tr.Λ τ)
  init_L : tr.Λ τ₁ ≤ (T.Ly1 : ℝ)
  init_al : |tr.al τ₁| ≤ (T.alpha1 : ℝ)

/-! ### One march step and the tail (generic first-touch statements) -/

/-- **One march step, statement** (`closure.py:102–146`; Proposition `F:prop:abs`, "March (first touch with `Y`)"):
on `[t₀, t₀ + D]`, a continuous `Y ≤ Λ ≤ Y + 2C′` with `Y(t) − Y(t′) ≤ 2∫(totS(g, x) + F₀)`, `g = |α|` with the
`α`-inequality, the cell certificate, and the step conditions in real form (as `stepCheck` gives them) imply
`Y ≤ L₀e^{2r′(t−t₀)}` and `g ≤ c + (a₀ − c)e^{λ̃(t−t₀)}` on the step, if both hold at `t₀`. -/
def march_step_statement : Prop :=
  ∀ (totS : Rhs) (F0 twoC : ℝ) (ac : AlphaEq) (c : Cell) (t₀ D rp au bb cc L0 a0 : ℝ) (Λ Y g : ℝ → ℝ)
    (x : ℝ → VState),
    ac.nonnegB = true → MarchCellBound totS F0 c → 0 < D → 0 ≤ twoC →
    (∀ t ∈ Icc t₀ (t₀ + D), (c.lo : ℝ) ≤ L0 * Real.exp (2 * rp * (t - t₀)) ∧
      L0 * Real.exp (2 * rp * (t - t₀)) + twoC < (c.hi : ℝ)) →
    (c.U : ℝ) < rp → max (c.U : ℝ) 0 * twoC < (rp - c.U) * c.lo →
    0 ≤ a0 → max a0 cc ≤ au → au ≤ (c.aup : ℝ) → ac.beta au (c.hi : ℝ) < bb → bb ≤ (ac.lamtAbs : ℝ) * cc →
    ContinuousOn Λ (Icc t₀ (t₀ + D)) → ContinuousOn Y (Icc t₀ (t₀ + D)) → ContinuousOn g (Icc t₀ (t₀ + D)) →
    (∀ t ∈ Icc t₀ (t₀ + D), Y t ≤ Λ t ∧ Λ t ≤ Y t + twoC ∧ lyap (x t) = Λ t ∧ (x t).Nonneg ∧ 0 ≤ g t) →
    IntervalIntegrable (fun u => totS (g u) (x u)) volume t₀ (t₀ + D) →
    (∀ t' t : ℝ, t₀ ≤ t' → t' ≤ t → t ≤ t₀ + D → Y t - Y t' ≤ 2 * ∫ u in t'..t, (totS (g u) (x u) + F0)) →
    (∀ t ∈ Ico t₀ (t₀ + D), 0 < g t → ∃ d : ℝ, HasDerivWithinAt g d (Ici t) t ∧
      d ≤ -(ac.lamtAbs : ℝ) * g t + ac.beta (g t) (Λ t)) →
    Y t₀ ≤ L0 → g t₀ ≤ a0 →
    ∀ t ∈ Icc t₀ (t₀ + D), Y t ≤ L0 * Real.exp (2 * rp * (t - t₀)) ∧
      g t ≤ cc + (a0 - cc) * Real.exp (-(ac.lamtAbs : ℝ) * (t - t₀))

/-- The tail barrier `ℓ(τ) = max(L_F, N e^{−ρ(τ − τ_t)})` (`TAIL_LEMMA.tex` floor paragraph; `closure.py:159–196`). -/
def ellTail (LF N rho τt τ : ℝ) : ℝ := max LF (N * Real.exp (-rho * (τ - τt)))

/-- **The tail lemma, statement** (`TAIL_LEMMA.tex` Lemma `tail` + floor paragraph; Proposition `F:prop:abs`,
"Tail" and "`α`-equation"): with the anchor certificate, joint scaling, the floor `ρL_F ≥ 2F₀`, the anchor cell
containing `[N, N(1 + 2C′/L_F)]`, `a* ≥ 0`, `κ²N ≤ a*²` (`a* ≥ 0` added after the WP-22-S review: without it
the anchor hypothesis can be vacuous and the statement is false), and the whole-tail `α`-condition (real form, `Λ ≤ ℓ + 2C′`), a
trajectory with `Y(τ_t) ≤ N`, `g(τ_t) ≤ κ√N` stays below `ℓ` and `κ√ℓ` on `[τ_t, σ]`. -/
def tail_statement : Prop :=
  ∀ (totS : Rhs) (F0 twoC : ℝ) (ac : AlphaEq) (tl : Tail) (τt σ : ℝ) (Λ Y g : ℝ → ℝ) (x : ℝ → VState),
    ac.nonnegB = true → AnchorBound totS tl → JointScaling totS → τt ≤ σ → 0 ≤ F0 → 0 ≤ twoC →
    0 < (tl.rho : ℝ) → (tl.rho : ℝ) ≤ -(tl.Us : ℝ) → (tl.rho : ℝ) < 2 * ac.lamtAbs →
    2 * F0 ≤ tl.rho * tl.LF → 0 < (tl.LF : ℝ) → (tl.LF : ℝ) ≤ tl.N → (tl.lo : ℝ) ≤ tl.N →
    (tl.N : ℝ) * (tl.LF + twoC) < tl.hi * tl.LF →
    0 < (tl.kappa : ℝ) → 0 ≤ (tl.astar : ℝ) → (tl.kappa : ℝ) ^ 2 * tl.N ≤ (tl.astar : ℝ) ^ 2 →
    (∀ l ∈ Icc (tl.LF : ℝ) tl.N,
      ac.beta (tl.kappa * Real.sqrt l) (l + twoC) < ((ac.lamtAbs : ℝ) - tl.rho / 2) * (tl.kappa * Real.sqrt l)) →
    ContinuousOn Λ (Icc τt σ) → ContinuousOn Y (Icc τt σ) → ContinuousOn g (Icc τt σ) →
    (∀ t ∈ Icc τt σ, Y t ≤ Λ t ∧ Λ t ≤ Y t + twoC ∧ lyap (x t) = Λ t ∧ (x t).Nonneg ∧ 0 ≤ g t) →
    IntervalIntegrable (fun u => totS (g u) (x u)) volume τt σ →
    (∀ t' t : ℝ, τt ≤ t' → t' ≤ t → t ≤ σ → Y t - Y t' ≤ 2 * ∫ u in t'..t, (totS (g u) (x u) + F0)) →
    (∀ t ∈ Ico τt σ, 0 < g t → ∃ d : ℝ, HasDerivWithinAt g d (Ici t) t ∧
      d ≤ -(ac.lamtAbs : ℝ) * g t + ac.beta (g t) (Λ t)) →
    Y τt ≤ tl.N → g τt ≤ tl.kappa * Real.sqrt tl.N →
    ∀ t ∈ Icc τt σ, Y t ≤ ellTail tl.LF tl.N tl.rho τt t ∧
      g t ≤ tl.kappa * Real.sqrt (ellTail tl.LF tl.N tl.rho τt t)

/-! ### Cells ⇒ B1 -/

/-- **Cells ⇒ B1(a,b), statement** (Proposition `F:prop:abs` for one production table; `bootstrap_v44.tex` Open,
Step 2). If the table passes `tableCheck`, the verifier's certificates hold for `totS` (`CellsCert`, `JointScaling`),
and the trajectory hypotheses hold on `[τ₁, σ]`, then on all of `[τ₁, σ]`

* B1(a): `|α(τ)| ≤ ᾱ(τ)` (`Table.abar`: the march `α`-barrier, `κ√ℓ ≤ a*λ` in the tail), and
* B1(b): `Λ(τ) ≤ L̄(τ) + 2C′` (`Table.Lbar`: `L(τ)` on the march, `ℓ(τ)` in the tail; `2C′ ≤ T.twoC`).

No B1(a,b) is assumed anywhere on `[τ₁, σ]` (first touch from `τ₁`). -/
def cells_B1_statement (T : Table) : Prop :=
  T.tableCheck = true → ∀ totS : Rhs, CellsCert totS T → JointScaling totS →
    ∀ (τ₁ σ s Cp Sp : ℝ) (tr : Traj), TrajHyp T totS τ₁ σ s Cp Sp tr →
      ∀ τ ∈ Icc τ₁ σ, |tr.al τ| ≤ T.abar τ₁ τ ∧ tr.Λ τ ≤ T.Lbar τ₁ τ + 2 * Cp

/-! ### Short facts -/

theorem reflZ_self (φ : ℝ → ℝ) (s τ₁ : ℝ) : reflZ φ s τ₁ τ₁ = 0 := by
  simp [reflZ]

/-- The conclusion of `cells_B1_statement` gives the `BSConsts` form `Λ ≤ L̄ + twoC` (`2C′ ≤ twoC`). -/
theorem B1b_twoC {T : Table} {Cp L Lb : ℝ} (hCp : 2 * Cp ≤ (T.twoC : ℝ)) (h : L ≤ Lb + 2 * Cp) :
    L ≤ Lb + (T.twoC : ℝ) := by linarith

/-- `lyap` of a scaled state (used by the tail: the scaled state has `Lyap = Λ/λ²`). -/
theorem lyap_smul (l : ℝ) (x : VState) : lyap (x.smul l) = l ^ 2 * lyap x := by
  simp only [lyap, VState.smul]; ring

theorem VState.Nonneg.smul {x : VState} (hx : x.Nonneg) {l : ℝ} (hl : 0 ≤ l) : (x.smul l).Nonneg := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx
  exact ⟨mul_nonneg hl h1, mul_nonneg hl h2, mul_nonneg hl h3, mul_nonneg hl h4, mul_nonneg hl h5, mul_nonneg hl h6⟩

theorem lyap_nonneg {x : VState} : 0 ≤ lyap x := by
  unfold lyap
  have h1 : (0 : ℝ) ≤ (epsQ : ℝ) := by norm_num [epsQ]
  have h2 : (0 : ℝ) ≤ (muQ : ℝ) := by norm_num [muQ]
  have h3 : (0 : ℝ) ≤ (epsIQ : ℝ) := by norm_num [epsIQ]
  positivity

/-! ### Printed statements (kept in `writeup/lean_wp/WP22S/LOG.md`) -/

set_option pp.parens true in
#print cells_B1_statement
set_option pp.parens true in
#print tail_statement
set_option pp.parens true in
#print march_step_statement
set_option pp.parens true in
#print reflected_integral_statement
set_option pp.parens true in
#print reflected_Y_statement
set_option pp.parens true in
#print TrajHyp
set_option pp.parens true in
#print CellsCert

end CWFlow.Hairclip.Cells
