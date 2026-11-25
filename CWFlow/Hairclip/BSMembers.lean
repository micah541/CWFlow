import CWFlow.Hairclip.HandOff

/-!
# WP-9 (Definitions II): the members of the bootstrap set `BS`

`writeup/lean_plan/PLAN.md`, WP-9. Design record: `writeup/lean_wp/WP9/DEFS2_DESIGN.md`.
Text paths are relative to `/home/claude/s1spec/writeup/`; `v44/` abbreviates `lemmaU/bulk/fix27_texts_v44/`.

Sources.

* `v44/bootstrap_v44.tex:32–45` (Definition `BS:def`: the members GS, B1, BF, B2′, B3U, B4, G; the closed set
  `𝔅_mod`), `:46` (B1(a,b) have no gap), `:48` (what is not a member), `:96, :100` (the grouping used by the
  closure proof: GS and G; the scalar members; (F1) and B3U(a); B1(a,b)).
* `v44/ei_lemma_v4c_v44.tex:47–57` (the box hypotheses (B-a)–(B-f), (E0), (E2), (H8) behind B1(c)).
* `v44/lemmaU_v44.tex:403–411` (the same set, far-field members), `:473–475` (Proposition U-fine).
* `v44/flux2_lemma_v44.tex:168, 188` (march cells, tail data: where the barrier functions of B1(a,b) come from).
* `v44/continuation_v44.tex:37–39` (Definition G).

Lean form (PLAN R4). The flow is `γ : ℝ × ℝ → ℂ`; the modulation path is `τ ↦ P(τ) : FramePt`; the chart functions
are functions of `(τ, x)` resp. `(τ, y)`. A member is a predicate of the time `τ`; `BS(τ')` is "every member at
every `τ ∈ [τ₁, τ']`".

**Parameters left abstract** (PLAN, WP-9: "a member that needs machinery not yet built is a predicate parameter,
recorded as such"); see `DEFS2_DESIGN.md` §4:

* the barrier functions of the verifier `τ ↦ ᾱ(τ)` (the `α`-barrier of the march, `a*λ` in the tail) and
  `τ ↦ L̄(τ)` (`L(τ)` on the march, `ℓ(τ)` in the tail), and the constant `2C′`: fields of `BSConsts`;
* the certified constants `Ê^A_j`, `B̂_j`, `C0_k`, `C1_k`: fields of `BSConsts`;
* the modulation functions `a(τ), b(τ)`: fields of `BSData` (their definition through the constraints is not
  formalised here). **Sign convention:** `a`, `b` are the *frame* functions of the frame ODE
  `t′ = λ⁴, λ′ = −(¼ − a)λ, ξ′ = −λ b` (`U1_regularity_v44.tex:139`; `FrameLaw` below; WP-14
  `rescaledFrame_statement`). The graph equation of `EI_SPEC.md` §2.1 uses `b_graph = −b_frame`
  (`lean_wp/WP16/WP16_REPORT.md`, "Sign of b"). The only member that mentions `b`, (F2), bounds `|b|`.
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip

namespace Step3

/-- The time-dependent data of the bootstrap: the hand-off time `τ₁`, the modulation path `P(τ) = (t, λ, ξ, α)(τ)`
of Proposition (P2′), the modulation functions `a, b`, the chart functions `u(τ, x)`, `θ(τ, x)` (tip chart) and
`h(τ, y)`, `ϑ(τ, y)` (ray chart), and the centre data `ϑ₁, θend` of the Lemma O families fixed at the hand-off
(`bootstrap_v44.tex:32`; PLAN R4 "chart function"). -/
structure BSData where
  τ₁ : ℝ
  P : ℝ → FramePt
  /-- the scale modulation function `a` of the frame ODE, `λ′ = −(¼ − a)λ` -/
  a : ℝ → ℝ
  /-- the translation modulation function `b` **of the frame ODE**, `ξ′ = −λ b` (`b_frame`; the graph equation of
  `EI_SPEC.md` §2.1 uses `−b`) -/
  b : ℝ → ℝ
  u : ℝ × ℝ → ℝ
  θ : ℝ × ℝ → ℝ
  h : ℝ × ℝ → ℝ
  ϑ : ℝ × ℝ → ℝ
  ϑ₁ : ℝ → ℝ
  θend : ℝ

/-- The constants and barrier functions that `BS` refers to (not members: `bootstrap_v44.tex:48`). Certified
values (chain v37, verifier `fin13v4c`; `numbers_A_v44.tex`): `Ê^A ≤ (1.2004·10⁻⁶, 1.0442·10⁻⁴, 0.056789)`,
`B̂ ≤ (4.8735·10⁻⁶, 5.5941·10⁻⁴, 0.36712)`, `C0₁ ≤ 1.6635·10⁻⁴`, `C1₁ ≤ 7.6840·10⁻⁸`, `C0₂ ≤ 116.3593`,
`C1₂ ≤ 0.2605999`, `2C′ ≤ 5.304·10⁻²⁶`. -/
structure BSConsts where
  /-- the `α`-barrier: the march barrier, and `a*λ` in the tail (`bootstrap_v44.tex:37`, B1(a)) -/
  alphaBar : ℝ → ℝ
  /-- the `Λ`-barrier: `L(τ)` on the march, `ℓ(τ)` in the tail (`bootstrap_v44.tex:37`, B1(b)) -/
  Lbar : ℝ → ℝ
  /-- `2C′` (flux lemma, `bootstrap_v44.tex:37`) -/
  twoC : ℝ
  /-- `Ê^A_j`, `j = 0, 1, 2` (`bootstrap_v44.tex:39`) -/
  Eh : ℕ → ℝ
  /-- `B̂_j`, `j = 0, 1, 2` (`bootstrap_v44.tex:40`) -/
  Bh : ℕ → ℝ
  /-- `C0_k`, `k = 1, 2` (`bootstrap_v44.tex:38`) -/
  C0 : ℕ → ℝ
  /-- `C1_k`, `k = 1, 2` (`bootstrap_v44.tex:38`) -/
  C1 : ℕ → ℝ

namespace BSData

variable (B : BSData)

/-- `λ(τ)`. -/
def lam (τ : ℝ) : ℝ := (B.P τ).lam
/-- `α(τ)`. -/
def alpha (τ : ℝ) : ℝ := (B.P τ).alpha
/-- `λ₁ = λ(τ₁)`. -/
def lam1 : ℝ := (B.P B.τ₁).lam
/-- `t₁ = t(τ₁)`. -/
def t1 : ℝ := (B.P B.τ₁).t
/-- The rescaled outer end of `Ω(τ) = {14 ≤ y, r ≤ 700λ₁}`: `y ≤ 700λ₁/λ(τ)` (`continuation_v44.tex:38`). -/
def Ymax (τ : ℝ) : ℝ := 700 * B.lam1 / B.lam τ
/-- The graph function `u(τ, ·)` over `S₁`. -/
def uAt (τ : ℝ) : ℝ → ℝ := fun x => B.u (τ, x)
/-- `w(τ, ·) = u − α ψ̂₃ − α² ĥ₂` (`bootstrap_v44.tex:36`). -/
def w (D : SlowData) (τ : ℝ) : ℝ → ℝ := wOf D (B.alpha τ) (B.uAt τ)
/-- The slope `f(τ, ·)` of the ray graph. -/
def f (τ : ℝ) : ℝ → ℝ := slopeOf (B.Ymax τ) fun y => B.h (τ, y)
/-- `y f_y(τ, ·)`. -/
def fD (τ : ℝ) : ℝ → ℝ := slopeD (B.Ymax τ) fun y => B.h (τ, y)
/-- (A)'s variable `v_A = f − U(α(τ), y)` (`lemmaS_A_v44.tex:65`). -/
def vA (τ : ℝ) : ℝ → ℝ := fun y => B.f τ y - Uprof (B.alpha τ) y
/-- Lemma U's variable `v = f − U₁`, `U₁` frozen in physical space (`lemmaU_v44.tex:66–68`). -/
def v (τ : ℝ) : ℝ → ℝ := fun y => B.f τ y - U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) y

/-- At `τ₁` the two far-field variables agree (`lemmaS_A_v44.tex:76`). -/
theorem v_τ₁ (h : B.lam1 ≠ 0) : B.v B.τ₁ = B.vA B.τ₁ := by
  funext y
  simp only [v, vA, alpha, lam, lam1]
  have h' : (B.P B.τ₁).lam ≠ 0 := h
  rw [U1At_handoff _ h' y]

end BSData

/-- **The frame law** at `τ` (`U1_regularity_v44.tex:137–139`, eq. `U:eq:ode`, without the `α`-component):
`t′ = λ⁴`, `λ′ = −(¼ − a)λ`, `ξ′ = −λ b`. This fixes the meaning and the sign of `B.a`, `B.b`: they are the frame
functions, for which `⟨Γ_τ, ν⟩ = −κ_ss + (¼ − a)⟨Γ, ν⟩ + b⟨e₁, ν⟩` (the hypotheses of WP-14's
`rescaledFrame_statement`, in the same form). The `b` of the graph equation (`EI_SPEC.md` §2.1; WP-16
`graphEquation`) is `−B.b`. Not a member of `BS`: it is part of Proposition (P2′). -/
structure FrameLaw (B : BSData) (τ : ℝ) : Prop where
  t_deriv : HasDerivAt (fun σ => (B.P σ).t) (B.lam τ ^ 4) τ
  lam_deriv : HasDerivAt B.lam (-(1 / 4 - B.a τ) * B.lam τ) τ
  xi_deriv : HasDerivAt (fun σ => (B.P σ).xi) (-(B.lam τ * B.b τ)) τ

/-- First and second derivatives of `w` on the closed chart interval `[−60, 60]` (one-sided at `±60`). -/
def wD1 (w : ℝ → ℝ) (x : ℝ) : ℝ := derivWithin w (Icc (-XS) XS) x
/-- See `wD1`. -/
def wD2 (w : ℝ → ℝ) (x : ℝ) : ℝ := iteratedDerivWithin 2 w (Icc (-XS) XS) x

/-! ### The members -/

section members

variable (S : Shrinker) (D : SlowData) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (K : BSConsts) (τ : ℝ)

/-- **Member GS** at `τ`: `u(τ, ·) ∈ C¹([−60, 60])` with `sup|k u| ≤ ½`, `sup|u′| ≤ 1` is the tip chart of
`Γ_{P(τ)}` (`bootstrap_v44.tex:36`). -/
def MemGS : Prop :=
  GSOf S ((B.P τ).curve γ) θ₀ (1 / 2) 1 (B.uAt τ) fun x => B.θ (τ, x)

/-- **Member G** at `τ`: on `{14 ≤ y, r ≤ 700λ₁}` the tip arc is a normal graph over the `S₁` ray with `|f| ≤ ½`,
and a graph over every member of B4 (`bootstrap_v44.tex:42`; `continuation_v44.tex:38`). -/
def MemG : Prop :=
  IsCharts S ((B.P τ).curve γ) θ₀ (B.Ymax τ) (B.uAt τ) (fun x => B.θ (τ, x)) (fun y => B.h (τ, y))
      (fun y => B.ϑ (τ, y)) ∧
    (∀ y ∈ Icc yG0 (B.Ymax τ), |B.f τ y| ≤ 1 / 2) ∧
    OMembersAt γ B.t1 B.lam1 B.ϑ₁ B.θend (B.P τ).t

/-- **Member B1(a)** at `τ`: `|α|` below the `α`-barrier of the march, and `≤ a*λ` in the tail
(`bootstrap_v44.tex:37`). The barrier is the parameter `K.alphaBar`. -/
def MemB1a : Prop := |B.alpha τ| ≤ K.alphaBar τ

/-- **Member B1(b)** at `τ`: `Λ ≤ L(τ) + 2C′` on the march and `Λ ≤ ℓ(τ) + 2C′` in the tail
(`bootstrap_v44.tex:37`). The barrier is the parameter `K.Lbar`. -/
def MemB1b : Prop := LamOf S D (B.alpha τ) (B.uAt τ) ≤ K.Lbar τ + K.twoC

/-- The **modulation validity box** at amplitude `α` for the remainder `w`: `|α| ≤ 5·10⁻⁴`, `A, W₁ ≤ 10⁻³`,
`|w|, |w′|, |w″| ≤ 0.02` on `σ ∈ [29, 32]`, i.e. on `x ∈ [29 − σ_tip, 32 − σ_tip]`
(`bootstrap_v44.tex:37`; `ei_lemma_v4c_v44.tex:54`, (B-f)). The strip is stated in `σ` exactly
(`lean_wp/AUDIT_chi32/AUDIT_CHI32.md` §2(c)). -/
structure ValidityBox (α : ℝ) (w : ℝ → ℝ) : Prop where
  alpha : |α| ≤ 5e-4
  A : shapeRhoSq S w 0 ≤ (1e-3) ^ 2
  W1 : shapeRhoSq S w 1 ≤ (1e-3) ^ 2
  strip : ∀ x ∈ Icc S.xChi0 S.xChi1, |w x| ≤ 0.02 ∧ |wD1 w x| ≤ 0.02 ∧ |wD2 w x| ≤ 0.02

/-- **Member B1(c)**, the box part, at amplitude `α` for the remainder `w`, in the order of
`bootstrap_v44.tex:37`:

* `alpha`: `|α| ≤ 2.5·10⁻⁴` ((B-a), (E0), (E2));
* `ir`: `|w|, |w′| ≤ 10⁻³` on `[10.25, 16.25]` ((B-b));
* `d1`: `|w′| ≤ 0.02` on `[16.25, 60]` ((B-c));
* `w34`: `|w| ≤ 0.02` on `[0, 34.25]` ((E0), (B-d)); `w60`: `|w| ≤ ½` on `[34.25, 60]` ((B-d));
* `tip`: `|w|, |w′| ≤ 10⁻⁴` on `[0, 8]` ((E2));
* `d2a`: `|w|, |w′| ≤ 0.01` on `[16.25, 31.25]` and `|α| ≤ 10⁻³` (the D-2a box of the strip cubic term H8);
* `valid`: the modulation validity box ((B-f)). -/
structure B1cBox (α : ℝ) (w : ℝ → ℝ) : Prop where
  alpha : |α| ≤ 2.5e-4
  ir : ∀ x ∈ Icc (10.25 : ℝ) 16.25, |w x| ≤ 1e-3 ∧ |wD1 w x| ≤ 1e-3
  d1 : ∀ x ∈ Icc (16.25 : ℝ) 60, |wD1 w x| ≤ 0.02
  w34 : ∀ x ∈ Icc (0 : ℝ) 34.25, |w x| ≤ 0.02
  w60 : ∀ x ∈ Icc (34.25 : ℝ) 60, |w x| ≤ 1 / 2
  tip : ∀ x ∈ Icc (0 : ℝ) 8, |w x| ≤ 1e-4 ∧ |wD1 w x| ≤ 1e-4
  d2a : (∀ x ∈ Icc (16.25 : ℝ) 31.25, |w x| ≤ 0.01 ∧ |wD1 w x| ≤ 0.01) ∧ |α| ≤ 1e-3
  valid : ValidityBox S α w

/-- **Member B1(c)** at `τ` (`bootstrap_v44.tex:37`). -/
def MemB1c : Prop := B1cBox S (B.alpha τ) (B.w D τ)

/-- **Member BF (F1)**, (BΦ), at `τ`: for `k = 1, 2` and every window `I = [τ_a, τ_a + T] ⊂ [τ₁, τ]`,
`∫_I ∫_{ln 28}^{ln 350} ε ω (z^A_{k+2})² ds dτ ≤ 2(C0_k + C1_k T)`, `ε = e^{−4s}`, `ω = 28/y`
(`bootstrap_v44.tex:38`). -/
def MemF1 : Prop :=
  ∀ k : ℕ, k = 1 ∨ k = 2 → ∀ τa T : ℝ, B.τ₁ ≤ τa → 0 ≤ T → τa + T ≤ τ →
    ∫ τ' in τa..(τa + T), ∫ s in Real.log 28..Real.log 350,
        Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer (k + 2) (B.vA τ') s ^ 2
      ≤ 2 * (K.C0 k + K.C1 k * T)

/-- **Member BF (F2)** at `τ`: `|(a, b)| ≤ ā_F := 10⁻⁶` (`bootstrap_v44.tex:38`), componentwise. Insensitive to the
sign convention of `b` (frame `b` here; see `FrameLaw`). -/
def MemF2 : Prop := |B.a τ| ≤ 1e-6 ∧ |B.b τ| ≤ 1e-6

/-- **Member B2′** at `τ` (core of (A), `y ∈ [28, 60]`; `bootstrap_v44.tex:39`; `lemmaU_v44.tex:407`):

* `s0`: `sup|v_A| + sup_core|d| ≤ 0.0153`;
* `s1`: `S^V_1 ≤ 0.6`, where `S^V_1 = sup y|w″|` on `x ∈ [34.25, 60]`, `y = x − 2.2490776515`
  (`ei_lemma_v4c_v44.tex:53`, (B-e));
* `f0`, `f1`: `|f| ≤ 0.11`, `|y f_y| ≤ 0.52`;
* `energy`: `E^A_j ≤ β_A Ê^A_j`, `β_A = 2`, `j = 0, 1, 2`. -/
structure MemB2 : Prop where
  s0 : ∀ y ∈ Icc (28 : ℝ) 60, ∀ y' ∈ Icc (28 : ℝ) 60, |B.vA τ y| + |dProf D (B.alpha τ) y'| ≤ 0.0153
  s1 : ∀ x ∈ Icc (34.25 : ℝ) 60, yOf x * |wD2 (B.w D τ) x| ≤ 0.6
  f0 : ∀ y ∈ Icc (28 : ℝ) 60, |B.f τ y| ≤ 0.11
  f1 : ∀ y ∈ Icc (28 : ℝ) 60, |B.fD τ y| ≤ 0.52
  energy : ∀ j < 3, energyA (B.vA τ) j ≤ 2 * K.Eh j

/-- **Member B3U(a)** at `τ`: `𝔈^ρ_j(τ) ≤ 2B̂_j` for every launched centre, `j = 0, 1, 2`
(`bootstrap_v44.tex:40`; `lemmaU_v44.tex:408`). -/
def MemB3Ua : Prop :=
  ∀ ρ : ℝ, Launched B.lam1 B.lam B.τ₁ τ ρ → ∀ j < 3, energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ 2 * K.Bh j

/-- **Member B3U(b), (c)** at `τ`: on `{y ≥ 56, r < 253λ₁}` (zones I/II): `|f| ≤ 0.15`, `|y f_y| ≤ 0.52`, and
`|f − U₁| ≤ 0.16` (`bootstrap_v44.tex:40`). `r = λ(τ) y`. -/
def MemB3Ubc : Prop :=
  ∀ y : ℝ, 56 ≤ y → B.lam τ * y < rChi * B.lam1 →
    |B.f τ y| ≤ 0.15 ∧ |B.fD τ y| ≤ 0.52 ∧ |B.v τ y| ≤ 0.16

/-- **Member B4** at `τ`: the a-priori bounds of Lemma O on the fixed-`L` cone family and on the far family, on
`[t₁, t(τ)]` (`bootstrap_v44.tex:41`). -/
def MemB4 : Prop := B4 γ B.t1 B.lam1 B.ϑ₁ B.θend (B.P τ).t

/-! ### The set `BS`, grouped as in the closure proof -/

/-- GS and G at `τ` (`bootstrap_v44.tex:96, 100`: "first GS and G"); the field `Reg` of WP-10's `BootstrapData`. -/
def MemReg : Prop := MemGS S γ θ₀ B τ ∧ MemG S γ θ₀ B τ

/-- The scalar members with a uniform gap at `τ`: the box part B1(c), (F2), B2′, the scalar parts of B3U and B4
(`bootstrap_v44.tex:100`); the family `Q i τ ≤ c i` of WP-10's `BootstrapData`. -/
def MemScalar : Prop :=
  MemB1c S D B τ ∧ MemF2 B τ ∧ MemB2 D B K τ ∧ MemB3Ubc B τ ∧ MemB4 γ B τ

/-- The non-scalar gap members (F1) and B3U(a) at `τ` (`bootstrap_v44.tex:96, 100`); WP-10's `Late`. -/
def MemLate : Prop := MemF1 B K τ ∧ MemB3Ua B K τ

/-- The members without a gap, B1(a,b), at `τ` (`bootstrap_v44.tex:46`); WP-10's `NoGap`. -/
def MemNoGap : Prop := MemB1a B K τ ∧ MemB1b S D B K τ

/-- All members of `BS` at `τ` (`bootstrap_v44.tex:35–43`). -/
def Mem : Prop :=
  MemReg S γ θ₀ B τ ∧ MemScalar S D γ B K τ ∧ MemLate B K τ ∧ MemNoGap S D B K τ

/-- **`BS(τ')`**: the members hold for every `τ ∈ [τ₁, τ']` (`bootstrap_v44.tex:34`, Definition `BS:def`). -/
def BS (τ' : ℝ) : Prop := ∀ τ ∈ Icc B.τ₁ τ', Mem S D γ θ₀ B K τ

/-- The closed set `𝔅_mod = {P : GS(P), the validity box, B1(b)}` of Proposition (P2′), along the path
(`bootstrap_v44.tex:44`). -/
def InBmod : Prop :=
  MemGS S γ θ₀ B τ ∧ ValidityBox S (B.alpha τ) (B.w D τ) ∧ MemB1b S D B K τ

/-- **U-fine** (statement of `lemmaU_v44.tex:474`, first sentence): every present centre `ρ ∈ [150, 168.67]λ₁`
satisfies `𝔈^ρ_j ≤ B̂^fine_j` on `[τ₁, τ']`. Certified `B̂^fine ≤ (4.8722·10⁻⁶, 2.6267·10⁻⁴, 0.025848)`
(`numbers_A_v44.tex:109`). It is a conclusion (of U-crude), consumed by D5b/H6 (`bootstrap_v44.tex:79–80`), not a
member. -/
def UFine (Bfine : ℕ → ℝ) (τ' : ℝ) : Prop :=
  ∀ τ ∈ Icc B.τ₁ τ', ∀ ρ ∈ Icc (150 * B.lam1) (168.67 * B.lam1), ∀ j < 3,
    energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ Bfine j

end members

/-! ### Sanity lemmas -/

section sanity

variable {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts} {τ τ' : ℝ}

/-- Member GS is (GS) at `P(τ)` in the sense of WP-8. -/
theorem MemGS.gsAt (h : MemGS S γ θ₀ B τ) : GSat S γ θ₀ (B.P τ) := GSOf.gsWith h

/-- Member G is (G) at `P(τ)` in the sense of WP-8 (`DefsChart.Gat`), with the Lemma O clause `OMembersAt`. -/
theorem MemG.gat (h : MemG S γ θ₀ B τ) :
    Gat S γ θ₀ B.lam1 (B.P τ) (OMembersAt γ B.t1 B.lam1 B.ϑ₁ B.θend (B.P τ).t) :=
  ⟨h.1.gRayWith h.2.1, h.2.2⟩

/-- B4 contains the Lemma O clause of G. -/
theorem MemB4.oMembersAt (h : MemB4 γ B τ) : OMembersAt γ B.t1 B.lam1 B.ϑ₁ B.θend (B.P τ).t :=
  B4.oMembersAt h

theorem BS.mono (h : BS S D γ θ₀ B K τ') {σ : ℝ} (hσ : σ ≤ τ') : BS S D γ θ₀ B K σ :=
  fun t ht => h t ⟨ht.1, ht.2.trans hσ⟩

/-- `BS(τ')` implies `P(τ) ∈ 𝔅_mod` on `[τ₁, τ']` (`bootstrap_v44.tex:44`). -/
theorem BS.inBmod (h : BS S D γ θ₀ B K τ') (hτ : τ ∈ Icc B.τ₁ τ') : InBmod S D γ θ₀ B K τ :=
  ⟨(h τ hτ).1.1, (h τ hτ).2.1.1.valid, (h τ hτ).2.2.2.2⟩

/-- The B1(c) box contains the three `α`-boxes; the binding one is `2.5·10⁻⁴`. -/
theorem B1cBox.alpha_le {α : ℝ} {w : ℝ → ℝ} (h : B1cBox S α w) : |α| ≤ 2.5e-4 := h.alpha

/-- The strict B2′ box is inside the box `|w′| ≤ 0.02` of (B-c): `0.0153 < 0.02`
(`bootstrap_v44.tex:82`: "`S^V_0` inside the asserted `0.02`"). -/
theorem s0V_lt_box : (0.0153 : ℝ) < 0.02 := by norm_num

/-- The centres of U-fine are present centres, launched at every time (`lemmaU_v44.tex:474`). -/
theorem launched_of_fine (h1 : 0 < B.lam1) {ρ : ℝ} (hρ : ρ ∈ Icc (150 * B.lam1) (168.67 * B.lam1)) :
    Launched B.lam1 B.lam B.τ₁ τ ρ :=
  Launched.of_present (by nlinarith [hρ.1]) (by unfold rChi; nlinarith [hρ.2]) (by nlinarith [hρ.1])

/-- B3U(a) on `[τ₁, τ']` gives the U-fine statement at the level `2B̂` (the crude level; U-fine proper is the
sharper certified `B̂^fine`). -/
theorem UFine.of_BS (h : BS S D γ θ₀ B K τ') (h1 : 0 < B.lam1) : UFine B (fun j => 2 * K.Bh j) τ' :=
  fun τ hτ ρ hρ j hj => (h τ hτ).2.2.1.2 ρ (launched_of_fine h1 hρ) j hj

/-- At a hand-off, the chart part of member G holds at `τ₁` for the hand-off witnesses
(`bootstrap_v44.tex:92`, "Nonempty"; the slope bound `|f| ≤ ½` at `τ₁` is derived from (K6), not from (H4)). -/
theorem HandOffWith.isCharts_τ₁ {u θ h ϑ : ℝ → ℝ} {θend : ℝ}
    (H : HandOffWith S D γ θ₀ (B.P B.τ₁) u θ h ϑ θend) :
    IsCharts S ((B.P B.τ₁).curve γ) θ₀ (B.Ymax B.τ₁) u θ h ϑ := by
  have : B.Ymax B.τ₁ = 700 := by
    simp only [BSData.Ymax, BSData.lam, BSData.lam1]
    exact Gat_handoff_range H.lam_pos
  rw [this]; exact H.charts

end sanity

end Step3

end CWFlow.Hairclip
