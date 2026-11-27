import CWFlow.Hairclip.U1.Defs
import CWFlow.Hairclip.BSMembers
import CWFlow.Hairclip.Lift.PathSmooth

/-!
# WP-19-S: statement of Proposition (P2′) (modulation)

`v44/U1_regularity_v44.tex:136–158`: the frame and modulation equations (eq. `U:eq:ode`), the constraints
`c_j(P) = ⟨χ(𝒰(P; ·) − αψ̂₃ − α²ĥ₂), f_j⟩_ρ` (U1:140), Proposition (P2′) (a)–(c) (U1:142–150) and its proof
(U1:151–158). `v44/bootstrap_v44.tex:44` (the closed set `𝔅_mod`). Design: `writeup/lean_wp/WP19S/WP19S_DESIGN.md`.

Objects (all explicit; nothing numerical):

* `cMod j P`: the constraint `c_j` at `P = (t, λ, ξ, α)`, with the (GS°) graph function `gsU` and WP-8's `ipRho`,
  `wTilde`, `wOf`, `f1`, `f2`, `D.f3`.
* `mMod P` (`m_{1j} = λ∂_λc_j`, `m_{2j} = −λ∂_ξc_j`, `m_{3j} = ∂_αc_j`), `rMod P`
  (`r_j = λ⁴∂_tc_j − (λ/4)∂_λc_j + λ̃α∂_αc_j`), `AMod = −(mᵀ)⁻¹ r = (a, b, β)` (U1:155), `b` the **frame** `b`
  (`ξ′ = −λb`).
* `OMod = {P : (t, λ, ξ) ∈ 𝒪_GS, det m(P) ≠ 0}` (U1:145); `modField` the right side of `U:eq:ode` with
  `(a, b, β) = 𝒜(P)` (WP-15b `Lift.frameField`).

(P2′)(c) is stated for a general set `𝔅` with the properties its proof uses (U1:157): `𝔅 ⊆ 𝒪` (the Neumann bound
`ν ≤ 0.0466` of `MOD_IBP.md`, a WP-20 input), `|𝒜| ≤ c̄` on `𝔅` (the modulation lemma, WP-20), `|α|` bounded on `𝔅`
(the validity box), and closedness on `{s₀ ≤ t ≤ s, λ ≥ ℓ₀}`. The text's `𝔅_mod` (`BmodSet`, with B1(b) in the
`τ`-free form `Λ ≤ Λ̄`, finding N-2) has the last property by `Bmod_closed_statement`; in (c) it is used as
`BmodSet ∩ {t ∈ I, λ > 0}` (which has the same slabs).

`SlowData` has no regularity field for `f₃ = χF − aη₁ − bη₃`; the statements that integrate against it assume
`Continuous D.f3` (finding N-6 of the design).
-/

open Set Filter Topology Matrix
open scoped ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.U1

open CWFlow.Curve Step3

/-- The test functions `f₁ = χp`, `f₂ = χψ₂`, `f₃` of the constraints (`step3_proof_v32.tex:124`; WP-8). -/
def fMod (S : Shrinker) (D : Step3.SlowData) : Fin 3 → ℝ → ℝ := ![f1 S, f2 S, D.f3]

/-- **The constraint** `c_j(P) = ⟨χ(𝒰(P; ·) − αψ̂₃ − α²ĥ₂), f_j⟩_ρ` (U1:140; `step3_proof_v32.tex:61`), `j = 0, 1, 2`
for the text's `j = 1, 2, 3`. -/
def cMod (S : Shrinker) (D : Step3.SlowData) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (j : Fin 3) (P : P4) : ℝ :=
  ipRho S (wTilde S (wOf D P.2.2.2 (gsU S γ θtip (toFP P)))) (fMod S D j)

/-- The partial derivative `∂_e c_j(P)` in the direction `e ∈ ℝ⁴`. -/
def dcMod (S : Shrinker) (D : Step3.SlowData) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (j : Fin 3) (e P : P4) : ℝ :=
  fderiv ℝ (cMod S D γ θtip j) P e

/-- The coordinate directions `∂_t, ∂_λ, ∂_ξ, ∂_α` of `ℝ⁴`. -/
def eT : P4 := (1, 0, 0, 0)
/-- See `eT`. -/
def eL : P4 := (0, 1, 0, 0)
/-- See `eT`. -/
def eX : P4 := (0, 0, 1, 0)
/-- See `eT`. -/
def eA : P4 := (0, 0, 0, 1)

/-- **The modulation matrix** `m_{ij}(P)`, `i ∈ {a, b, β}`, `j` the constraint (U1:155):
`m_{1j} = λ∂_λc_j`, `m_{2j} = −λ∂_ξc_j`, `m_{3j} = ∂_αc_j`. -/
def mMod (S : Shrinker) (D : Step3.SlowData) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (P : P4) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    ![P.2.1 * dcMod S D γ θtip j eL P, -(P.2.1 * dcMod S D γ θtip j eX P), dcMod S D γ θtip j eA P] i

/-- `r_j(P) = λ⁴∂_tc_j − (λ/4)∂_λc_j + λ̃α∂_αc_j` (U1:155). -/
def rMod (S : Shrinker) (D : Step3.SlowData) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (P : P4) : Fin 3 → ℝ :=
  fun j => P.2.1 ^ 4 * dcMod S D γ θtip j eT P - P.2.1 / 4 * dcMod S D γ θtip j eL P
    + D.lamt * P.2.2.2 * dcMod S D γ θtip j eA P

/-- **The modulation functions** `(a, b, β) = 𝒜(P) = −(mᵀ)⁻¹ r` (U1:155: `Σ_i x_i m_{ij} = −r_j`). -/
def AMod (S : Shrinker) (D : Step3.SlowData) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (P : P4) : Fin 3 → ℝ :=
  -((mMod S D γ θtip P)ᵀ⁻¹ *ᵥ rMod S D γ θtip P)

/-- **`𝒪 = {P ∈ 𝒪_GS : (m_{ij}(P)) invertible}`** (U1:145). -/
def OMod (S : Shrinker) (D : Step3.SlowData) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) : Set P4 :=
  {P | tlx P ∈ OGS S I γ θtip ∧ (mMod S D γ θtip P).det ≠ 0}

/-- The right side of `U:eq:ode` (U1:138) with `(a, b, β) = 𝒜(P)`:
`(λ⁴, −(¼ − a)λ, −λb, λ̃α + β)`. -/
def modField (S : Shrinker) (D : Step3.SlowData) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) : P4 → P4 :=
  Lift.frameField D.lamt (fun P => AMod S D γ θtip P 0) (fun P => AMod S D γ θtip P 1)
    (fun P => AMod S D γ θtip P 2)

/-! ### (P2′) (a), (b), (c) -/

/-- **(P2′)(a)** (U1:145; proof U1:151–155). `𝒪` is open; each `c_j` is `C^∞` where (GS°) holds; `𝒜` is `C^∞` on
`𝒪`; and along any path with `P′ = modField(P)` (derivative within any set `s`, so one-sided derivatives are
included) the constraints have derivative `0`. -/
def modulation_a_statement : Prop :=
  ∀ (S : Shrinker) (D : Step3.SlowData) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ),
    IsCDF I γ → SymAbout I γ θtip → SigmaTipBox S → Continuous D.f3 →
    IsOpen (OMod S D I γ θtip) ∧
    (∀ j : Fin 3, ContDiffOn ℝ ∞ (cMod S D γ θtip j) {P : P4 | tlx P ∈ OGS S I γ θtip}) ∧
    (∀ i : Fin 3, ContDiffOn ℝ ∞ (fun P => AMod S D γ θtip P i) (OMod S D I γ θtip)) ∧
    ∀ (P : ℝ → P4) (s : Set ℝ) (τ : ℝ), P τ ∈ OMod S D I γ θtip →
      HasDerivWithinAt P (modField S D γ θtip (P τ)) s τ →
        ∀ j : Fin 3, HasDerivWithinAt (fun σ => cMod S D γ θtip j (P σ)) 0 s τ

/-- **(P2′)(b)** (U1:146; proof U1:156). From `P₁ ∈ 𝒪` with `c_j(P₁) = 0` there is a solution of `U:eq:ode` with
`(a, b, β) = 𝒜(P)` on `[τ₁, τ_mod)`, `τ_mod ∈ (τ₁, ∞]`, with values in `𝒪`, one-sided at `τ₁` (the `τ₁` endpoint,
K5 C4), along which `c_j ≡ 0`; it is maximal and unique: every solution on `[τ₁, T)` from `P₁` in `𝒪` has `T ≤ τ_mod`
and agrees with it. -/
def modulation_b_statement : Prop :=
  ∀ (S : Shrinker) (D : Step3.SlowData) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ),
    IsCDF I γ → SymAbout I γ θtip → SigmaTipBox S → Continuous D.f3 →
  ∀ (τ₁ : ℝ) (P₁ : P4), P₁ ∈ OMod S D I γ θtip → (∀ j : Fin 3, cMod S D γ θtip j P₁ = 0) →
    ∃ (τm : EReal) (P : ℝ → P4), (τ₁ : EReal) < τm ∧ P τ₁ = P₁ ∧
      (∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
        P τ ∈ OMod S D I γ θtip ∧ HasDerivWithinAt P (modField S D γ θtip (P τ)) (Ici τ₁) τ ∧
        ∀ j : Fin 3, cMod S D γ θtip j (P τ) = 0) ∧
      ∀ (T : ℝ) (Q : ℝ → P4), τ₁ < T → Q τ₁ = P₁ →
        (∀ τ ∈ Ico τ₁ T, Q τ ∈ OMod S D I γ θtip ∧
          HasDerivWithinAt Q (modField S D γ θtip (Q τ)) (Ici τ₁) τ) →
          (T : EReal) ≤ τm ∧ ∀ τ ∈ Ico τ₁ T, Q τ = P τ

/-- The hypotheses of (P2′)(c) on a set `𝔅` of frame points (U1:157): `𝔅 ⊆ 𝒪` (Neumann bound, WP-20), `|𝒜| ≤ c̄`
on `𝔅` (modulation lemma, WP-20), `|α| ≤ α_max` on `𝔅` (validity box), and `𝔅` closed on every slab
`{s₀ ≤ t ≤ s, λ ≥ ℓ₀}` with `t₀ < s₀`, `s < T_end`, `ℓ₀ > 0` (GS-4 limit argument, continuity of the box). -/
structure ContSet (S : Shrinker) (D : Step3.SlowData) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (t₀ : ℝ)
    (Tend : EReal) (𝔅 : Set P4) (cbar αmax : ℝ) : Prop where
  sub : 𝔅 ⊆ OMod S D I γ θtip
  modBound : ∀ P ∈ 𝔅, ∀ i : Fin 3, |AMod S D γ θtip P i| ≤ cbar
  alphaBound : ∀ P ∈ 𝔅, |P.2.2.2| ≤ αmax
  closed : ∀ s₀ s ℓ₀ : ℝ, t₀ < s₀ → (s : EReal) < Tend → 0 < ℓ₀ →
    IsClosed (𝔅 ∩ {P : P4 | s₀ ≤ P.1 ∧ P.1 ≤ s ∧ ℓ₀ ≤ P.2.1})

/-- `P` solves `U:eq:ode` with `(a, b, β) = 𝒜(P)` on `[τ₁, T)` in `𝒪` (one-sided at `τ₁`). -/
def SolvesOn (S : Shrinker) (D : Step3.SlowData) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (P : ℝ → P4)
    (τ₁ T : ℝ) : Prop :=
  ∀ τ ∈ Ico τ₁ T, P τ ∈ OMod S D I γ θtip ∧ HasDerivWithinAt P (modField S D γ θtip (P τ)) (Ici τ₁) τ

/-- **(P2′)(c), continuation** (U1:147; proof U1:157). The flow lives on `I = (t₀, T_end)`, `T_end ∈ (t₀, ∞]`. If a
solution on `[τ₁, τ_m)`, `τ_m < ∞`, stays in a set `𝔅` with the properties `ContSet` and cannot be continued in `𝒪`
past `τ_m`, then `T_end < ∞` and `t(τ) → T_end` as `τ ↑ τ_m`. (With `T_end = t₁ + T_max` this is the text's
`t(τ) ↑ t₁ + T_max`; `T_max = ∫_{τ₁}^{τ_mod} λ⁴` is `t′ = λ⁴`.) -/
def modulation_c_statement : Prop :=
  ∀ (S : Shrinker) (D : Step3.SlowData) (t₀ : ℝ) (Tend : EReal) (γ : ℝ × ℝ → ℂ) (θtip : ℝ),
    IsCDF {t : ℝ | t₀ < t ∧ (t : EReal) < Tend} γ → SymAbout {t : ℝ | t₀ < t ∧ (t : EReal) < Tend} γ θtip → SigmaTipBox S → Continuous D.f3 →
  ∀ (𝔅 : Set P4) (cbar αmax : ℝ),
    ContSet S D {t : ℝ | t₀ < t ∧ (t : EReal) < Tend} γ θtip t₀ Tend 𝔅 cbar αmax →
  ∀ (τ₁ τm : ℝ) (P : ℝ → P4), τ₁ < τm →
    SolvesOn S D {t : ℝ | t₀ < t ∧ (t : EReal) < Tend} γ θtip P τ₁ τm →
    (∀ τ ∈ Ico τ₁ τm, P τ ∈ 𝔅) →
    (¬ ∃ (T : ℝ) (Q : ℝ → P4), τm < T ∧ SolvesOn S D {t : ℝ | t₀ < t ∧ (t : EReal) < Tend} γ θtip Q τ₁ T ∧
        ∀ τ ∈ Ico τ₁ τm, Q τ = P τ) →
      Tend ≠ ⊤ ∧ Tendsto (fun τ => ((P τ).1 : EReal)) (𝓝[<] τm) (𝓝 Tend)

/-! ### The closed set `𝔅_mod` -/

/-- **`𝔅_mod`** (`bootstrap_v44.tex:44`; U1:142): the `P` at which (GS) holds, the modulation validity box holds
(WP-9 `ValidityBox`: `|α| ≤ 5·10⁻⁴`, `A, W₁ ≤ 10⁻³`, `|w|, |w′|, |w″| ≤ 0.02` on `σ ∈ [29, 32]`), and
`Λ ≤ Λ̄`. The text's B1(b) `Λ ≤ L(τ) + 2C′` depends on `τ`; its proof uses only a bound on `Λ`, so the `τ`-free form
`Λ ≤ Λ̄ := sup L + 2C′` is used (finding N-2). -/
def BmodSet (S : Shrinker) (D : Step3.SlowData) (γ : ℝ × ℝ → ℂ) (θtip Λbar : ℝ) : Set P4 :=
  {P | GSat S γ θtip (toFP P) ∧
    ValidityBox S P.2.2.2 (wOf D P.2.2.2 (gsU S γ θtip (toFP P))) ∧
    LamOf S D P.2.2.2 (gsU S γ θtip (toFP P)) ≤ Λbar}

/-- **`𝔅_mod` is closed on the slabs** used by (P2′)(c) (U1:157: "`K` … is bounded, and closed: … (GS) holds at `P`
(the limit argument of Lemma GS-4), and the box inequalities are closed conditions in `P`"). -/
def Bmod_closed_statement : Prop :=
  ∀ (S : Shrinker) (D : Step3.SlowData) (t₀ : ℝ) (Tend : EReal) (γ : ℝ × ℝ → ℂ) (θtip Λbar : ℝ),
    IsCDF {t : ℝ | t₀ < t ∧ (t : EReal) < Tend} γ → SymAbout {t : ℝ | t₀ < t ∧ (t : EReal) < Tend} γ θtip → SigmaTipBox S →
    ∀ s₀ s ℓ₀ : ℝ, t₀ < s₀ → (s : EReal) < Tend → 0 < ℓ₀ →
      IsClosed (BmodSet S D γ θtip Λbar ∩ {P : P4 | s₀ ≤ P.1 ∧ P.1 ≤ s ∧ ℓ₀ ≤ P.2.1})

set_option pp.parens true in
#print modulation_a_statement

set_option pp.parens true in
#print modulation_b_statement

set_option pp.parens true in
#print ContSet

set_option pp.parens true in
#print modulation_c_statement

set_option pp.parens true in
#print Bmod_closed_statement

end CWFlow.Hairclip.U1
