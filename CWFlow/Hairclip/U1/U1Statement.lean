import CWFlow.Hairclip.U1.Defs
import CWFlow.Hairclip.K5JoinV2Statement
import CWFlow.Hairclip.K6.EIStatement

/-!
# WP-19-S: statement of Theorem U-1 (a), (b) and the `Jet4` link of the K6 theorems

`v44/U1_regularity_v44.tex:160–195` (Theorem U-1, Lemmas `U:lem:leib`, `U:lem:ibp`, proof). Design and the
text ↔ Lean table: `writeup/lean_wp/WP19S/WP19S_DESIGN.md` §2. Consumers: WP-21c (`½ d/dτ V₂² = ⟨D₂v, v_τ⟩_W`), the
`Jet4` hypotheses of `K6/EIStatement.lean` (`T1_level0_statement`, `T3_level0_statement`, `K6/HairT13.lean`).

Hypotheses (U1:164–166): the flow `IsCDF I γ` ((S4.1)), its symmetry, `SlowData5`, modulation functions
`Aa, Ab, Aβ` `C^∞` on an open `𝒪` (in the application `AMod` on `OMod`, (P2′)(a)), a path solving `U:eq:ode` on the
**closed** `[τ₁, τ′]` (one-sided derivatives; the `τ₁` endpoint), and (GS°) at every `P(τ)` (weaker than the text's
(GS)). (G) is used by U-1 (d) only, which is not stated here (WP-23-S).

Conclusion `U1Concl` (U-1 (a), (b)), for the canonical chart function `uC`, which is `C^∞` on an open
`W ⊇ [τ₁, τ′] × [−60, 60]` (uniform `ε′` past `±60`; the chart extends past `τ₁`) and equals every (GS°) tip chart:

* the path and `𝒜 ∘ P` are `C^∞` on `[τ₁, τ′]` (the text says `C¹`; K5 C4 "`P ∈ C^∞`");
* `w = uC − αψ̂₃ − α²ĥ₂`: the `x`-jets to order 4 and their `τ`-derivatives are continuous and commute; `∂ₓ⁵w` exists,
  is continuous and bounded off `B = BU1`; `∂ₓ⁴w` is Lipschitz in `x` uniformly in `τ`; every `∂ₓˡw` is jointly
  continuous on `(28, 60]`;
* the `w`-equation `w_τ = Lw + Φ_F + N(w) + M` (WP-16, `M` at `b_graph = −b_frame`) on `[−60, 60]`, and its
  `x`-derivative on `(−60, 60)`;
* `v = ζw′ ∈ Jet4` on `[10.25, 60]` with exceptional set `B`, `v^{(j)} = 0` at both ends for `j ≤ 3`, `v⁗` bounded;
* (b): `A², B², V₀², V₂², Λ` are `C¹` on `[τ₁, τ′]` with the derivatives of U1:169, and the level-0 integration by
  parts.

`τ`-derivatives are taken within `[τ₁, τ′]` (`wTauOf` is `derivWithin`).
-/

open Set Filter Topology MeasureTheory intervalIntegral
open scoped ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.U1

open CWFlow.Curve Step3

/-! ### Functions of `(τ, x)` -/

/-- `w(τ, x) = u(τ, x) − α(τ)ψ̂₃(x) − α(τ)²ĥ₂(x)` (U1:140; WP-8 `wOf`). -/
def wFun (D : Step3.SlowData) (α : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  u p - α p.1 * D.psi3 p.2 - α p.1 ^ 2 * D.h2 p.2

/-- `∂_τ f(τ, x)`, within `[τa, τb]` (one-sided at the ends). -/
def tauD (τa τb : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := derivWithin (fun σ => f (σ, p.2)) (Icc τa τb) p.1

/-- `v(τ, x) = ζ(x) ∂ₓw(τ, x)` (WP-8 `vOf`). -/
def vFun (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := vOf (fun y => f (p.1, y)) p.2

/-- `v_τ = ζ ∂ₓw_τ` (U1:190, `v_τ = ζ g_τ`, `g_τ = ∂ₓw_τ`), for `fτ = ∂_τ f`. -/
def vTau (fτ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := zeta p.2 * dxk 1 fτ p

/-- `D₂v = (Wv″)″/W = v⁗ − 2ψ′v‴ + (ψ′² − ψ″)v″` (U1:169; `ψ′ = dpsi`). -/
def D2v (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  dxk 4 (vFun f) p - 2 * dpsi p.2 * dxk 3 (vFun f) p + (dpsi p.2 ^ 2 - deriv dpsi p.2) * dxk 2 (vFun f) p

/-- `2⟨χw_τ, w̃⟩_ρ` (U1:169, `½ d/dτ A² = ⟨χw_τ, w̃⟩_ρ`). -/
def rhsA (S : Shrinker) (f fτ : ℝ × ℝ → ℝ) (τ : ℝ) : ℝ :=
  2 * ipRho S (fun x => S.chi x * fτ (τ, x)) (wTilde S fun y => f (τ, y))

/-- `2⟨(ρw̃″)″/ρ, χw_τ⟩_ρ` (U1:169, `½ d/dτ B²`, no boundary term). -/
def rhsB (S : Shrinker) (f fτ : ℝ × ℝ → ℝ) (τ : ℝ) : ℝ :=
  2 * ipRho S
    (fun x => deriv (deriv fun y => rho y * iteratedDeriv 2 (wTilde S fun z => f (τ, z)) y) x / rho x)
    (fun x => S.chi x * fτ (τ, x))

/-- `2⟨v, v_τ⟩_W` on `[10.25, 60]` (U1:169; `ei:74`). -/
def rhsV0 (f fτ : ℝ × ℝ → ℝ) (τ : ℝ) : ℝ :=
  2 * ∫ x in xIR0..xOR1, wW x * vFun f (τ, x) * vTau fτ (τ, x)

/-- `2⟨D₂v, v_τ⟩_W` on `[10.25, 60]` (U1:169). -/
def rhsV2 (f fτ : ℝ × ℝ → ℝ) (τ : ℝ) : ℝ :=
  2 * ∫ x in xIR0..xOR1, wW x * D2v f (τ, x) * vTau fτ (τ, x)

/-- The rectangle `[τa, τb] × [−60, 60]`. -/
def rect (τa τb : ℝ) : Set (ℝ × ℝ) := Icc τa τb ×ˢ Icc (-XS) XS

/-! ### The conclusion of U-1 -/

/-- **The conclusion of Theorem U-1 (a), (b)** for the path `(t, λ, ξ, α)` on `[τ₁, τ′]`, the modulation functions
`(a, b, β) = (Aa, Ab, Aβ)(P)`, an open `W` and the chart function `uC` (U1:167–169). -/
structure U1Concl (S : Shrinker) (D : SlowData5) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (Aa Ab Aβ : P4 → ℝ)
    (t lam xi α : ℝ → ℝ) (τ₁ τ' : ℝ) (W : Set (ℝ × ℝ)) (uC : ℝ × ℝ → ℝ) : Prop where
  /-- (a) the unknowns: `t, λ, ξ, α ∈ C^∞([τ₁, τ′])` -/
  path_smooth : ContDiffOn ℝ ∞ t (Icc τ₁ τ') ∧ ContDiffOn ℝ ∞ lam (Icc τ₁ τ') ∧
    ContDiffOn ℝ ∞ xi (Icc τ₁ τ') ∧ ContDiffOn ℝ ∞ α (Icc τ₁ τ')
  /-- (a) `a, b, β ∈ C^∞([τ₁, τ′])` -/
  mod_smooth : ContDiffOn ℝ ∞ (fun τ => Aa (K5.framePt4 t lam xi α τ)) (Icc τ₁ τ') ∧
    ContDiffOn ℝ ∞ (fun τ => Ab (K5.framePt4 t lam xi α τ)) (Icc τ₁ τ') ∧
    ContDiffOn ℝ ∞ (fun τ => Aβ (K5.framePt4 t lam xi α τ)) (Icc τ₁ τ')
  /-- (a) the chart is `C^∞` on an open `W ⊇ [τ₁, τ′] × [−60, 60]` -/
  W_open : IsOpen W
  rect_sub : rect τ₁ τ' ⊆ W
  u_smooth : ContDiffOn ℝ ∞ uC W
  /-- `uC(τ, ·)` is the graph function of every (GS°) tip chart of `Γ_{P(τ)}` (the lift, `IsTipChart`) -/
  u_chart : ∀ τ ∈ Icc τ₁ τ', ∀ u' θ' : ℝ → ℝ,
    IsTipChart S (FramePt.curve ⟨t τ, lam τ, xi τ, α τ⟩ γ) XS u' θ' → θ' 0 = θtip →
      (∀ x ∈ Icc (-XS) XS, |S.k x * u' x| < 1) → ∀ x ∈ Icc (-XS) XS, u' x = uC (τ, x)
  u_gsU : ∀ τ ∈ Icc τ₁ τ', ∀ x ∈ Icc (-XS) XS, gsU S γ θtip ⟨t τ, lam τ, xi τ, α τ⟩ x = uC (τ, x)
  /-- `u` is even -/
  u_even : ∀ p ∈ rect τ₁ τ', uC (p.1, -p.2) = uC p
  /-- (a) `∂ₓᵏw`, `∂ₓᵏw_τ` (`k ≤ 4`) continuous on the rectangle -/
  w_cont : ∀ k ≤ 4, ContinuousOn (dxk k (wFun D.toSlowData α uC)) (rect τ₁ τ') ∧
    ContinuousOn (dxk k (tauD τ₁ τ' (wFun D.toSlowData α uC))) (rect τ₁ τ')
  /-- (a) `∂_τ∂ₓᵏw = ∂ₓᵏ∂_τw` (`k ≤ 4`) -/
  w_tau : ∀ k ≤ 4, ∀ p ∈ rect τ₁ τ',
    HasDerivWithinAt (fun σ => dxk k (wFun D.toSlowData α uC) (σ, p.2))
      (dxk k (tauD τ₁ τ' (wFun D.toSlowData α uC)) p) (Icc τ₁ τ') p.1
  /-- (a) `∂ₓ⁵w` exists off `B` -/
  w_d5 : ∀ τ ∈ Icc τ₁ τ', ∀ x ∈ Ioo (-XS) XS, x ∉ BU1 S →
    HasDerivAt (fun y => dxk 4 (wFun D.toSlowData α uC) (τ, y)) (dxk 5 (wFun D.toSlowData α uC) (τ, x)) x
  /-- (a) `∂ₓ⁵w` continuous on `[τ₁, τ′] × ([−60, 60] ∖ B)` -/
  w_d5_cont : ContinuousOn (dxk 5 (wFun D.toSlowData α uC)) (rect τ₁ τ' ∩ {p | p.2 ∉ BU1 S})
  /-- (a) `∂ₓ⁵w` bounded off `B` -/
  w_d5_bdd : ∃ M : ℝ, ∀ p ∈ rect τ₁ τ', p.2 ∉ BU1 S → |dxk 5 (wFun D.toSlowData α uC) p| ≤ M
  /-- (a) `∂ₓ⁴w = g‴` Lipschitz in `x`, uniformly in `τ` -/
  w_lip : ∃ L : NNReal, ∀ τ ∈ Icc τ₁ τ',
    LipschitzOnWith L (fun y => dxk 4 (wFun D.toSlowData α uC) (τ, y)) (Icc (-XS) XS)
  /-- (a) on `(28, 60]` (`ψ̂₃, ĥ₂` smooth there) every `∂ₓˡw` is jointly continuous; used by U-1 (c) on `OR` -/
  w_far : ∀ l : ℕ, ContinuousOn (dxk l (wFun D.toSlowData α uC)) (Icc τ₁ τ' ×ˢ Ioc 28 XS)
  /-- (a) the `w`-equation `w_τ = Lw + Φ_F + N(w) + M` on `[−60, 60]` (`M` at `b_graph = −b_frame`) -/
  w_eq : ∀ τ ∈ Icc τ₁ τ', ∀ x ∈ Icc (-XS) XS,
    HasDerivWithinAt (fun σ => wFun D.toSlowData α uC (σ, x))
      (K5.wRHS S D.toSlowData α (fun σ => Aa (K5.framePt4 t lam xi α σ))
        (fun σ => -Ab (K5.framePt4 t lam xi α σ)) (fun σ => Aβ (K5.framePt4 t lam xi α σ)) uC τ x)
      (Icc τ₁ τ') τ
  /-- (a) its `x`-derivative: `∂ₓ(Lw + Φ_F + N(w) + M) = ∂ₓw_τ` on `(−60, 60)` (the `v`-equation before the T1–T12
  split, which is WP-21's algebra) -/
  w_eq_x : ∀ τ ∈ Icc τ₁ τ', ∀ x ∈ Ioo (-XS) XS,
    HasDerivAt
      (K5.wRHS S D.toSlowData α (fun σ => Aa (K5.framePt4 t lam xi α σ))
        (fun σ => -Ab (K5.framePt4 t lam xi α σ)) (fun σ => Aβ (K5.framePt4 t lam xi α σ)) uC τ)
      (dxk 1 (tauD τ₁ τ' (wFun D.toSlowData α uC)) (τ, x)) x
  /-- (a) **`v = ζw′ ∈ Jet4` on `[10.25, 60]`** with exceptional set `B` (the hypothesis class of the K6 theorems) -/
  v_jet4 : ∀ τ ∈ Icc τ₁ τ',
    K6.Jet4 xIR0 xOR1 (BU1 S) (fun x => dxk 0 (vFun (wFun D.toSlowData α uC)) (τ, x))
      (fun x => dxk 1 (vFun (wFun D.toSlowData α uC)) (τ, x))
      (fun x => dxk 2 (vFun (wFun D.toSlowData α uC)) (τ, x))
      (fun x => dxk 3 (vFun (wFun D.toSlowData α uC)) (τ, x))
      (fun x => dxk 4 (vFun (wFun D.toSlowData α uC)) (τ, x))
  /-- `v^{(j)}(10.25) = v^{(j)}(60) = 0`, `j ≤ 3` (`ζ, …, ζ‴` vanish there; U1:190) -/
  v_ends : ∀ τ ∈ Icc τ₁ τ', ∀ j ≤ 3,
    dxk j (vFun (wFun D.toSlowData α uC)) (τ, xIR0) = 0 ∧ dxk j (vFun (wFun D.toSlowData α uC)) (τ, xOR1) = 0
  /-- `v⁗` bounded off `B` -/
  v4_bdd : ∃ M : ℝ, ∀ τ ∈ Icc τ₁ τ', ∀ x ∈ Icc xIR0 xOR1, x ∉ BU1 S →
    |dxk 4 (vFun (wFun D.toSlowData α uC)) (τ, x)| ≤ M
  /-- (b) `½ d/dτ A² = ⟨χw_τ, w̃⟩_ρ`, continuous -/
  A_deriv : ∀ τ ∈ Icc τ₁ τ',
    HasDerivWithinAt (fun σ => shapeRhoSq S (fun y => wFun D.toSlowData α uC (σ, y)) 0)
      (rhsA S (wFun D.toSlowData α uC) (tauD τ₁ τ' (wFun D.toSlowData α uC)) τ) (Icc τ₁ τ') τ
  A_cont : ContinuousOn (rhsA S (wFun D.toSlowData α uC) (tauD τ₁ τ' (wFun D.toSlowData α uC))) (Icc τ₁ τ')
  /-- (b) `½ d/dτ B² = ⟨(ρw̃″)″/ρ, χw_τ⟩_ρ` (no boundary term), continuous -/
  B_deriv : ∀ τ ∈ Icc τ₁ τ',
    HasDerivWithinAt (fun σ => shapeRhoSq S (fun y => wFun D.toSlowData α uC (σ, y)) 2)
      (rhsB S (wFun D.toSlowData α uC) (tauD τ₁ τ' (wFun D.toSlowData α uC)) τ) (Icc τ₁ τ') τ
  B_cont : ContinuousOn (rhsB S (wFun D.toSlowData α uC) (tauD τ₁ τ' (wFun D.toSlowData α uC))) (Icc τ₁ τ')
  /-- (b) `½ d/dτ V₀² = ⟨v, v_τ⟩_W`, continuous -/
  V0_deriv : ∀ τ ∈ Icc τ₁ τ',
    HasDerivWithinAt (fun σ => VSq (fun y => wFun D.toSlowData α uC (σ, y)) 0)
      (rhsV0 (wFun D.toSlowData α uC) (tauD τ₁ τ' (wFun D.toSlowData α uC)) τ) (Icc τ₁ τ') τ
  V0_cont : ContinuousOn (rhsV0 (wFun D.toSlowData α uC) (tauD τ₁ τ' (wFun D.toSlowData α uC))) (Icc τ₁ τ')
  /-- (b) `½ d/dτ V₂² = ⟨D₂v, v_τ⟩_W`, continuous -/
  V2_deriv : ∀ τ ∈ Icc τ₁ τ',
    HasDerivWithinAt (fun σ => VSq (fun y => wFun D.toSlowData α uC (σ, y)) 2)
      (rhsV2 (wFun D.toSlowData α uC) (tauD τ₁ τ' (wFun D.toSlowData α uC)) τ) (Icc τ₁ τ') τ
  V2_cont : ContinuousOn (rhsV2 (wFun D.toSlowData α uC) (tauD τ₁ τ' (wFun D.toSlowData α uC))) (Icc τ₁ τ')
  /-- (b) `Λ = E + μE_I` is `C¹` -/
  Lam_deriv : ∀ τ ∈ Icc τ₁ τ',
    HasDerivWithinAt (fun σ => Lam S (fun y => wFun D.toSlowData α uC (σ, y)))
      (rhsA S (wFun D.toSlowData α uC) (tauD τ₁ τ' (wFun D.toSlowData α uC)) τ
        + epsE * rhsB S (wFun D.toSlowData α uC) (tauD τ₁ τ' (wFun D.toSlowData α uC)) τ
        + muL * (rhsV0 (wFun D.toSlowData α uC) (tauD τ₁ τ' (wFun D.toSlowData α uC)) τ
          + epsI * rhsV2 (wFun D.toSlowData α uC) (tauD τ₁ τ' (wFun D.toSlowData α uC)) τ)) (Icc τ₁ τ') τ
  /-- (b) the level-0 integration by parts `⟨v, ζf′⟩_W = −∫(Wζv)′f` for `f ∈ C¹([10.25, 60])` (U1:169) -/
  ibp0 : ∀ τ ∈ Icc τ₁ τ', ∀ f f' : ℝ → ℝ, K6.C1J xIR0 xOR1 f f' →
    (∫ x in xIR0..xOR1, wW x * vFun (wFun D.toSlowData α uC) (τ, x) * (zeta x * f' x))
      = -(∫ x in xIR0..xOR1, deriv (fun y => wW y * zeta y * vFun (wFun D.toSlowData α uC) (τ, y)) x * f x)

/-- **Theorem U-1 (a), (b)** (U1:164–169). For a symmetric curve diffusion flow `γ`, `SlowData5`, modulation functions
`Aa, Ab, Aβ` `C^∞` on an open `𝒪 ⊆ ℝ⁴`, a frame path `P = (t, λ, ξ, α)` in `𝒪` solving
`t′ = λ⁴`, `λ′ = −(¼ − a)λ`, `ξ′ = −λb`, `α′ = λ̃α + β` with `(a, b, β) = (Aa, Ab, Aβ)(P)` on the closed `[τ₁, τ′]`
(one-sided derivatives at the ends), `t(τ) ∈ I`, `λ > 0`, and (GS°) at `P(τ)` for every `τ ∈ [τ₁, τ′]`: there are an
open `W` and a chart function `uC` with `U1Concl`. -/
def U1_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData5) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ),
    IsCDF I γ → SymAbout I γ θtip → SigmaTipBox S →
  ∀ (𝒪 : Set P4) (Aa Ab Aβ : P4 → ℝ), IsOpen 𝒪 →
    ContDiffOn ℝ ∞ Aa 𝒪 → ContDiffOn ℝ ∞ Ab 𝒪 → ContDiffOn ℝ ∞ Aβ 𝒪 →
  ∀ (t lam xi α : ℝ → ℝ) (τ₁ τ' : ℝ), τ₁ < τ' →
    (∀ τ ∈ Icc τ₁ τ', K5.framePt4 t lam xi α τ ∈ 𝒪 ∧ t τ ∈ I ∧ 0 < lam τ ∧
      HasDerivWithinAt t (lam τ ^ 4) (Icc τ₁ τ') τ ∧
      HasDerivWithinAt lam (-(1 / 4 - Aa (K5.framePt4 t lam xi α τ)) * lam τ) (Icc τ₁ τ') τ ∧
      HasDerivWithinAt xi (-(lam τ * Ab (K5.framePt4 t lam xi α τ))) (Icc τ₁ τ') τ ∧
      HasDerivWithinAt α (D.lamt * α τ + Aβ (K5.framePt4 t lam xi α τ)) (Icc τ₁ τ') τ) →
    (∀ τ ∈ Icc τ₁ τ', GSoAt S γ θtip ⟨t τ, lam τ, xi τ, α τ⟩) →
      ∃ (W : Set (ℝ × ℝ)) (uC : ℝ × ℝ → ℝ), U1Concl S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC

set_option pp.parens true in
#print U1Concl

set_option pp.parens true in
#print U1_statement

end CWFlow.Hairclip.U1
