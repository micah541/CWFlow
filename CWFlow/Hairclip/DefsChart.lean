import CWFlow.Hairclip.DefsCutoff

/-!
# WP-8 (Definitions I): the frame point, the tip chart (GS) and the ray graph (G)

`writeup/lean_plan/PLAN.md`, WP-8 and rule R4 ("a curve at one time: `c : ℝ → ℂ`"; used by `HandOff`, `GS`, `G`).
Design record: `writeup/lean_wp/WP8/DEFS_DESIGN.md` (ambiguities A2–A5 concern this file).
Text paths are relative to `/home/claude/s1spec/writeup/`; `v44/` abbreviates `lemmaU/bulk/fix27_texts_v44/`.

Sources.

* `v44/U1_regularity_v44.tex:122–127` (Definition "frame and charts"): `P = (t, λ, ξ, α)`,
  `Γ_P := (γ(t) − ξ e₁)/λ`; (GS) at `P`, (GS°) at `P`, (G) at `P`.
* `v44/GS_lemma_v44.tex:36–42` (Definition GS, GS°), `:34` (the range is `X_S := 60`).
* `v44/bootstrap_v44.tex:36` (member GS), `:42` (member G); `v44/step3_v44_main.tex:51` (hand-off item (GS)).
* `v44/continuation_v44.tex:35–39` (the arc `Γ_tip`; Definition G), `:48–50` (Definition GS).
* `v44/chart_lemma_body_v44.tex:23` (the ray chart `y = Re(e^{−iθ_∞}Γ)`, `h = Im(e^{−iθ_∞}Γ)`, `f = dh/dy`).

All predicates are about one curve `c : ℝ → ℂ` (a time slice in the lift parameter, already rescaled) and the profile
`S`. No hypothesis on `c` is built in: regularity, periodicity and symmetry of `c` are separate hypotheses of the
statements that use these predicates.
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip

namespace Step3

/-! ### The frame point `P` and the rescaled curve `Γ_P` -/

/-- A frame point `P = (t, λ, ξ, α)` (`U1_regularity_v44.tex:123`; `GS_lemma_v44.tex:37`). The conditions
`t ∈ [t₁, t₁ + T_max)`, `λ > 0` of the text are hypotheses where needed, not fields. -/
structure FramePt where
  /-- physical time `t` -/
  t : ℝ
  /-- scale `λ` -/
  lam : ℝ
  /-- centre `ξ` on the axis (`p = ξ e₁`) -/
  xi : ℝ
  /-- slow-mode amplitude `α` -/
  alpha : ℝ

/-- The rescaled curve `Γ_P = (γ(t) − ξ e₁)/λ`, `e₁ = 1 ∈ ℂ` (`U1_regularity_v44.tex:123`). For a path
`τ ↦ (t, λ, ξ)(τ)` this is `frameCurve γ t lam xi (τ, θ)` of `RescaledFrameStatement.lean` (WP-14), by `rfl`. -/
def FramePt.curve (P : FramePt) (γ : ℝ × ℝ → ℂ) (θ : ℝ) : ℂ := (γ (P.t, θ) - (P.xi : ℂ)) / (P.lam : ℂ)

@[simp] theorem FramePt.curve_unit (γ : ℝ × ℝ → ℂ) (t α θ : ℝ) :
    (FramePt.mk t 1 0 α).curve γ θ = γ (t, θ) := by simp [FramePt.curve]

/-- `X_S := 60`, the range of the tip chart (`U1_regularity_v44.tex:125`; `GS_lemma_v44.tex:34`:
"(GS) is posed on `|x| ≤ X_S := 60`", not `60¼`). -/
def XS : ℝ := 60

/-! ### The tip chart -/

/-- `u` and `θ` are a tip chart of the curve `c` over `S` on `|x| ≤ X`: `u ∈ C¹([−X, X])` and
`x ↦ Ψ(x, u(x))` is a `C¹` reparametrisation of a sub-arc of `c`, namely `Ψ(x, u(x)) = c(θ(x))` with `θ` a `C¹`
injective map with non-vanishing derivative (`GS_lemma_v44.tex:39`; `U1_regularity_v44.tex:125`). Derivatives on the
closed interval are `derivWithin`, i.e. one-sided at `±X`. -/
structure IsTipChart (S : Shrinker) (c : ℝ → ℂ) (X : ℝ) (u θ : ℝ → ℝ) : Prop where
  u_contDiffOn : ContDiffOn ℝ 1 u (Icc (-X) X)
  θ_contDiffOn : ContDiffOn ℝ 1 θ (Icc (-X) X)
  θ_injOn : InjOn θ (Icc (-X) X)
  θ_deriv_ne : ∀ x ∈ Icc (-X) X, derivWithin θ (Icc (-X) X) x ≠ 0
  graph : ∀ x ∈ Icc (-X) X, c (θ x) = S.Psi x (u x)

/-- The (GS) family: on `|x| ≤ X` the arc of `c` through the tip parameter `θ₀` is a normal graph `u` over `S` with
`sup |k u| ≤ c₁`, `sup |u′| ≤ c₂`, and the chart sends `x = 0` to the tip, `θ(0) = θ₀`
(`GS_lemma_v44.tex:39`: "a sub-arc of `Γ_P` containing the tip"; `θ(0) = θ₀` is the reading `X(0) = 0` of
`GS_lemma_v44.tex:76`; see `DEFS_DESIGN.md`, ambiguity A2). The sups over the compact interval are stated pointwise.

Instances: `GS` (`X = 60`, `½`, `1`); the hand-off certificate GS-1 (`X = 60¼`, `6.52·10⁻³`, `0.0542`,
`GS_lemma_v44.tex:63–67`); the bootstrap improvement GS-2 (`X = 60`, `5.40·10⁻⁴`, `0.0410`, `GS_lemma_v44.tex:81–85`). -/
def GSWith (S : Shrinker) (c : ℝ → ℂ) (θ₀ X c₁ c₂ : ℝ) : Prop :=
  ∃ u θ : ℝ → ℝ, IsTipChart S c X u θ ∧ θ 0 = θ₀ ∧
    (∀ x ∈ Icc (-X) X, |S.k x * u x| ≤ c₁) ∧
    (∀ x ∈ Icc (-X) X, |derivWithin u (Icc (-X) X) x| ≤ c₂)

/-- **(GS)** for a curve `c` with tip parameter `θ₀`: there is `u ∈ C¹([−60, 60])` with `sup |k u| ≤ ½`,
`sup |u′| ≤ 1`, such that `x ↦ Ψ(x, u(x))` is a `C¹` reparametrisation of a sub-arc of `c` containing the tip
(`GS_lemma_v44.tex:39`; `U1_regularity_v44.tex:125`; `bootstrap_v44.tex:36`; `continuation_v44.tex:49`;
`step3_v44_main.tex:51`). -/
def GS (S : Shrinker) (c : ℝ → ℂ) (θ₀ : ℝ) : Prop := GSWith S c θ₀ XS (1 / 2) 1

/-- **(GS°)**, the open relaxation: the same with `sup |k u| < 1`, `sup |u′| < 2`
(`GS_lemma_v44.tex:40`; `U1_regularity_v44.tex:125`). -/
def GSo (S : Shrinker) (c : ℝ → ℂ) (θ₀ : ℝ) : Prop :=
  ∃ u θ : ℝ → ℝ, IsTipChart S c XS u θ ∧ θ 0 = θ₀ ∧
    (∀ x ∈ Icc (-XS) XS, |S.k x * u x| < 1) ∧
    (∀ x ∈ Icc (-XS) XS, |derivWithin u (Icc (-XS) XS) x| < 2)

/-- (GS) at the frame point `P` of a flow `γ`: `GS` of `Γ_P` (`U1_regularity_v44.tex:125`, "(GS) at `P`"). -/
def GSat (S : Shrinker) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (P : FramePt) : Prop := GS S (P.curve γ) θ₀

/-- (GS°) at the frame point `P` (`U1_regularity_v44.tex:125`). -/
def GSoAt (S : Shrinker) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (P : FramePt) : Prop := GSo S (P.curve γ) θ₀

theorem GSWith.mono {S : Shrinker} {c : ℝ → ℂ} {θ₀ X c₁ c₂ c₁' c₂' : ℝ} (h : GSWith S c θ₀ X c₁ c₂)
    (h1 : c₁ ≤ c₁') (h2 : c₂ ≤ c₂') : GSWith S c θ₀ X c₁' c₂' := by
  obtain ⟨u, θ, hc, h0, hk, hu⟩ := h
  exact ⟨u, θ, hc, h0, fun x hx => (hk x hx).trans h1, fun x hx => (hu x hx).trans h2⟩

/-- (GS) implies (GS°) (`GS_lemma_v44.tex:43`: the open set contains the closed one). -/
theorem GS.gso {S : Shrinker} {c : ℝ → ℂ} {θ₀ : ℝ} (h : GS S c θ₀) : GSo S c θ₀ := by
  obtain ⟨u, θ, hc, h0, hk, hu⟩ := h
  exact ⟨u, θ, hc, h0, fun x hx => (hk x hx).trans_lt (by norm_num),
    fun x hx => (hu x hx).trans_lt (by norm_num)⟩

/-- The certified improvement GS-2 (`5.40·10⁻⁴`, `0.0410`) implies (GS), with room. -/
theorem GS.of_improved {S : Shrinker} {c : ℝ → ℂ} {θ₀ : ℝ} (h : GSWith S c θ₀ XS 5.40e-4 0.0410) :
    GS S c θ₀ := h.mono (by norm_num) (by norm_num)

/-! ### The ray graph -/

/-- `h` and `ϑ` are a ray chart of `c` on `y ∈ [Y₀, Y₁]`: in the ray coordinates `y = Re(e^{−iθ_∞} z)`,
`h = Im(e^{−iθ_∞} z)` the arc `ϑ([Y₀, Y₁])` of `c` is the graph `y ↦ h(y)`, i.e. `c(ϑ(y)) = e^{iθ_∞}(y + i h(y))`
(`chart_lemma_body_v44.tex:23`; "normal graph over the `S₁` ray", `continuation_v44.tex:38`). The slope is
`f = dh/dy = derivWithin h (Icc Y₀ Y₁)`. -/
structure IsRayChart (S : Shrinker) (c : ℝ → ℂ) (Y₀ Y₁ : ℝ) (h ϑ : ℝ → ℝ) : Prop where
  h_contDiffOn : ContDiffOn ℝ 1 h (Icc Y₀ Y₁)
  ϑ_contDiffOn : ContDiffOn ℝ 1 ϑ (Icc Y₀ Y₁)
  ϑ_injOn : InjOn ϑ (Icc Y₀ Y₁)
  ϑ_deriv_ne : ∀ y ∈ Icc Y₀ Y₁, derivWithin ϑ (Icc Y₀ Y₁) y ≠ 0
  graph : ∀ y ∈ Icc Y₀ Y₁, c (ϑ y) = S.rayPt y (h y)

/-- The ray part of (G), with general range and slope bound: on `y ∈ [Y₀, Y₁]` the tip arc of `c` is a graph over
the `S₁` ray with slope `|f| ≤ M` (`continuation_v44.tex:38`; `U1_regularity_v44.tex:126`).

"The tip arc" (`continuation_v44.tex:35`: the arc `Γ_tip` "that contains the tip and continues along the two arms of
`S₁`") is formalised by a tip chart `(u, θ)` on `|x| ≤ 60` with `θ(0) = θ₀`: the ray-graph arc starts on the arm
`x ∈ [0, 60]` of the tip chart (`ϑ(Y₀) = θ(x₀)`) and runs in the same direction as `θ` (the last conjunct). Only the
arm `x > 0` is stated; the other arm is its mirror image when `c` is symmetric (`continuation_v44.tex:35`).
See `DEFS_DESIGN.md`, ambiguities A3–A5. -/
def GRayWith (S : Shrinker) (c : ℝ → ℂ) (θ₀ Y₀ Y₁ M : ℝ) : Prop :=
  ∃ u θ h ϑ : ℝ → ℝ, IsTipChart S c XS u θ ∧ θ 0 = θ₀ ∧ IsRayChart S c Y₀ Y₁ h ϑ ∧
    (∃ x₀ ∈ Icc (0 : ℝ) XS, ϑ Y₀ = θ x₀) ∧
    (∀ y ∈ Icc Y₀ Y₁, |derivWithin h (Icc Y₀ Y₁) y| ≤ M) ∧
    0 ≤ (θ XS - θ 0) * (ϑ Y₁ - ϑ Y₀)

/-- Left end `y = 14` of the region `Ω(τ) = {14 ≤ y, r ≤ 700 λ₁}` of (G) (`continuation_v44.tex:38`). -/
def yG0 : ℝ := 14

/-- **(G)** for a rescaled curve `c`: on `Ω = {14 ≤ y ≤ Ymax}` the tip arc is a normal graph over the `S₁` ray with
slope `|f| ≤ ½`, and for every member of the Lemma O families of B4 the arc is a graph over the member's cylinder as in
Lemma O (H1) (`continuation_v44.tex:38`; `bootstrap_v44.tex:42`; `U1_regularity_v44.tex:126`).

`Ymax` is the rescaled outer radius `700 λ₁/λ(τ)` (`Gat`). The Lemma O clause needs the cylinder families of WP-9; it
is the predicate parameter `OMembers` (PLAN, WP-9: "a member that needs machinery not yet built is a predicate
parameter, recorded as such"). -/
def G (S : Shrinker) (c : ℝ → ℂ) (θ₀ Ymax : ℝ) (OMembers : Prop) : Prop :=
  GRayWith S c θ₀ yG0 Ymax (1 / 2) ∧ OMembers

/-- (G) at the frame point `P` of a flow `γ`, with `λ₁` the scale at the hand-off: `r ≤ 700 λ₁` in physical radius is
`y ≤ 700 λ₁/λ` in the rescaled frame (`continuation_v44.tex:38`, `Ω(τ)`; `:44` "`14 λ(τ) ≤ r ≤ 700 λ₁`"). -/
def Gat (S : Shrinker) (γ : ℝ × ℝ → ℂ) (θ₀ lam1 : ℝ) (P : FramePt) (OMembers : Prop) : Prop :=
  G S (P.curve γ) θ₀ (700 * lam1 / P.lam) OMembers

theorem GRayWith.mono {S : Shrinker} {c : ℝ → ℂ} {θ₀ Y₀ Y₁ M M' : ℝ} (h : GRayWith S c θ₀ Y₀ Y₁ M)
    (hM : M ≤ M') : GRayWith S c θ₀ Y₀ Y₁ M' := by
  obtain ⟨u, θ, hh, ϑ, hc, h0, hr, hx, hs, hd⟩ := h
  exact ⟨u, θ, hh, ϑ, hc, h0, hr, hx, fun y hy => (hs y hy).trans hM, hd⟩

/-- At the hand-off (`λ = λ₁ > 0`) the range of (G) is `y ∈ [14, 700]` (`step3_v44_main.tex:48`, (H4)). -/
theorem Gat_handoff_range {lam1 : ℝ} (h : 0 < lam1) : 700 * lam1 / lam1 = 700 := by
  field_simp

end Step3

end CWFlow.Hairclip
