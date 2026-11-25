import CWFlow.Hairclip.Defs2Far
import CWFlow.Hairclip.Defs2Families

/-!
# WP-9 (Definitions II): the hand-off `(H1)–(H6), (H2f), (GS)` about a curve and a frame

`writeup/lean_plan/PLAN.md`, WP-9 and rule R4. Design record: `writeup/lean_wp/WP9/DEFS2_DESIGN.md`.
Text paths are relative to `/home/claude/s1spec/writeup/`; `v44/` abbreviates `lemmaU/bulk/fix27_texts_v44/`.

Sources.

* `v44/step3_v44_main.tex:40–53` (Theorem "trapping near `S₁` with a floor, v3.3": the hand-off list).
* `v44/step4_handoff_v44.tex:38–48` (the hand-off list as step 3 uses it: (H1)–(H5), the (H4) range, (H6) by C-1,
  (GS); "Lemma O H7 and H9 are internal to step 3").
* `step3_proof_v32/step3_proof_v32.tex:91–99` (the v3.2 list, to which v44 refers with "as v3.2").
* `v44/continuation_v44.tex:46` ("G at `τ₁` needs (H4) on `[14, 700]`"; certified range).
* `v44/bootstrap_v44.tex:48` ("(H1)–(H6), (H2f), GS at `τ₁` are hand-off data").

Lean form. The curve is the time slice `θ ↦ γ(P₁.t, θ)` of a flow `γ : ℝ × ℝ → ℂ` in the lift parameter, the frame is
`P₁ = (t₁, λ₁, ξ₁, α(τ₁))` (`DefsChart.FramePt`), and `Γ₁ = P₁.curve γ = (γ(t₁) − ξ₁)/λ₁`. The hand-off reads `γ` only at
the time `P₁.t`. The chart functions are explicit witnesses `u, θ` (tip chart on `|x| ≤ 60`), `h, ϑ` (ray chart on
`y ∈ [14, 700]`) and the far end `θend` of the arm; `HandOff` is their existence. Every energy and box is written
with these witnesses, so no well-definedness lemma is needed to state the hand-off.

The hand-off contains no modulation function: `a`, `b`, `β` do not occur in (H1)–(H6), (H2f), (GS). The frame
enters only through `Γ₁ = (γ(t₁) − ξ₁ e₁)/λ₁`, `e₁ = 1`. (The sign convention of `b`, frame `ξ′ = −λ b` versus
`b_graph = −b_frame` of `EI_SPEC.md` §2.1, WP-16, is fixed in `BSMembers.FrameLaw`.)
-/

open Set Real
open scoped ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip

namespace Step3

/-! ### Joint charts: the tip chart and the ray chart of one arc -/

/-- `u, θ` (tip chart on `|x| ≤ 60`, `θ(0) = θ₀`) and `h, ϑ` (ray chart on `y ∈ [14, Ymax]`) are charts of **one**
arc of `c`, the arc `Γ_tip` "that contains the tip and continues along the two arms of `S₁`"
(`continuation_v44.tex:35`): the ray-graph arc starts on the arm `x ∈ [0, 60]` of the tip chart and runs in the
same direction. This is the witness form of `DefsChart.GRayWith` without a slope bound (WP-8 `DEFS_DESIGN.md`
A2–A4). -/
structure IsCharts (S : Shrinker) (c : ℝ → ℂ) (θ₀ Ymax : ℝ) (u θ h ϑ : ℝ → ℝ) : Prop where
  tip : IsTipChart S c XS u θ
  tip0 : θ 0 = θ₀
  ray : IsRayChart S c yG0 Ymax h ϑ
  link : ∃ x₀ ∈ Icc (0 : ℝ) XS, ϑ yG0 = θ x₀
  dir : 0 ≤ (θ XS - θ 0) * (ϑ Ymax - ϑ yG0)

/-- The slope `f = dh/dy` of the ray graph (`chart_lemma_body_v44.tex:23`), as the derivative within the chart
interval `[14, Ymax]` (one-sided at the ends). -/
def slopeOf (Ymax : ℝ) (h : ℝ → ℝ) (y : ℝ) : ℝ := derivWithin h (Icc yG0 Ymax) y

/-- `y f_y` (`= z₁ + pU`; the quantity of the boxes "`|y f_y| ≤ 0.52`", `bootstrap_v44.tex:39–40`). -/
def slopeD (Ymax : ℝ) (h : ℝ → ℝ) (y : ℝ) : ℝ := y * derivWithin (slopeOf Ymax h) (Icc yG0 Ymax) y

/-- Witness form of `GSWith`: the tip chart `(u, θ)` with `θ(0) = θ₀`, `sup|k u| ≤ c₁`, `sup|u′| ≤ c₂` on `|x| ≤ 60`
(`GS_lemma_v44.tex:39`). -/
def GSOf (S : Shrinker) (c : ℝ → ℂ) (θ₀ c₁ c₂ : ℝ) (u θ : ℝ → ℝ) : Prop :=
  IsTipChart S c XS u θ ∧ θ 0 = θ₀ ∧
    (∀ x ∈ Icc (-XS) XS, |S.k x * u x| ≤ c₁) ∧
    (∀ x ∈ Icc (-XS) XS, |derivWithin u (Icc (-XS) XS) x| ≤ c₂)

theorem GSOf.gsWith {S : Shrinker} {c : ℝ → ℂ} {θ₀ c₁ c₂ : ℝ} {u θ : ℝ → ℝ} (h : GSOf S c θ₀ c₁ c₂ u θ) :
    GSWith S c θ₀ XS c₁ c₂ := ⟨u, θ, h⟩

theorem IsCharts.gRayWith {S : Shrinker} {c : ℝ → ℂ} {θ₀ Ymax M : ℝ} {u θ h ϑ : ℝ → ℝ}
    (hc : IsCharts S c θ₀ Ymax u θ h ϑ) (hM : ∀ y ∈ Icc yG0 Ymax, |slopeOf Ymax h y| ≤ M) :
    GRayWith S c θ₀ yG0 Ymax M :=
  ⟨u, θ, h, ϑ, hc.tip, hc.tip0, hc.ray, hc.link, hM, hc.dir⟩

/-! ### Thresholds -/

/-- `α₁ = 1.5·10⁻⁴` (`step3_v44_main.tex:43`). -/
def alpha1 : ℝ := 3 / 20000
/-- `√Λ₁ = 5·10⁻⁸` (`step3_v44_main.tex:43`). -/
def sqrtLam1 : ℝ := 5 / 100000000

theorem alpha1_eq : alpha1 = 1.5e-4 := by norm_num [alpha1]
theorem sqrtLam1_eq : sqrtLam1 = 5e-8 := by norm_num [sqrtLam1]

/-- The tightened thresholds of (H2): `(10⁻⁸, 10⁻⁶, 10⁻³)` (`step3_v44_main.tex:44`, macro `\HtwoV` of
`numbers_A_v44.tex:155`; `step4/p2/v33/h2u_v33.py:19`). -/
def H2thr : ℕ → ℝ
  | 0 => 1e-8
  | 1 => 1e-6
  | _ => 1e-3

/-- The thresholds of (H2f): `(10⁻⁶, 5·10⁻⁶, 10⁻⁵)` (`step3_v44_main.tex:46`, macro `\HtwofV` of
`numbers_A_v44.tex:156`). -/
def H2fthr : ℕ → ℝ
  | 0 => 1e-6
  | 1 => 5e-6
  | _ => 1e-5

/-- The thresholds of (H3): `E₀ ≤ 2·10⁻⁷`, `E₁, E₂, E₃ ≤ 10⁻⁵` (`step3_v44_main.tex:47`). -/
def H3thr : ℕ → ℝ
  | 0 => 2e-7
  | _ => 1e-5

/-- The windows of (H3) are `[y_w, 1.5 y_w]`, `y_w ∈ [50, 253.125]` (`step3_v44_main.tex:47`). -/
def yWin0 : ℝ := 50
/-- See `yWin0`. -/
def yWin1 : ℝ := 2025 / 8

theorem yWin1_eq : yWin1 = 253.125 := by norm_num [yWin1]
/-- The windows of (H3) end at `379.6875`, inside the chart range `[14, 700]`. -/
theorem yWin1_end : (3 / 2 : ℝ) * yWin1 = 379.6875 := by norm_num [yWin1]

/-! ### (H6) -/

/-- **(H6)**, regularity and symmetry: the curve is smooth, closed (`2π`-periodic in the lift parameter), immersed,
and symmetric about the `x`-axis, the reflection fixing the tip parameter `θ₀`
(`step3_v44_main.tex:50`; `step4_handoff_v44.tex:43`). With `θ₀ = 0` the symmetry is the light form
`γ(t, −θ) = conj γ(t, θ)` of PLAN §1 (`H6.sym_zero`). The clause "the forcing norm is determined by `α(τ₁)`" has no
content as a hypothesis on the curve (`DEFS2_DESIGN.md` B8). -/
structure H6 (c : ℝ → ℂ) (θ₀ : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ c
  periodic : ∀ θ, c (θ + 2 * π) = c θ
  immersed : ∀ θ, deriv c θ ≠ 0
  sym : ∀ θ, c (2 * θ₀ - θ) = conj (c θ)

theorem H6.sym_zero {c : ℝ → ℂ} (h : H6 c 0) (θ : ℝ) : c (-θ) = conj (c θ) := by
  simpa using h.sym θ

/-- The tip lies on the axis. -/
theorem H6.tip_im {c : ℝ → ℂ} {θ₀ : ℝ} (h : H6 c θ₀) : (c θ₀).im = 0 := by
  have h0 := h.sym θ₀
  rw [show 2 * θ₀ - θ₀ = θ₀ by ring] at h0
  have := congrArg Complex.im h0
  simp only [Complex.conj_im] at this
  linarith

/-! ### The hand-off -/

/-- **The hand-off conditions**, with explicit chart witnesses: `u, θ` the tip chart of `Γ₁ = P₁.curve γ` on
`|x| ≤ 60`, `h, ϑ` its ray chart on `y ∈ [14, 700]`, `θend` the far end of the arm (`step3_v44_main.tex:41–52`;
`step4_handoff_v44.tex:39–47`). `v₁ = f − U₁ = f − U(α(τ₁), ·)` is the deviation of the slope from the frozen
profile at `τ₁`.

* `lam_pos`: `λ₁ > 0` (`U1_regularity_v44.tex:123`).
* `charts`: (H4), the arc is a graph over the `S₁` ray, on `y ∈ [14, 700]`, and it is the arc of the tip chart
  (`step3_v44_main.tex:48`: stated on `[48, 700]`, certified on `[14, 700]`; `continuation_v44.tex:46`: "G at `τ₁`
  needs (H4) on `[14, 700]`"; the shells of (H2) need `f` on `[14, 60]`). No slope bound
  (`step3_proof_v32.tex:96`).
* `h1_constr`, `h1_alpha`, `h1_Lam`: (H1), the modulated decomposition at `τ₁` with the three constraints,
  `|α(τ₁)| ≤ 1.5·10⁻⁴`, `√Λ(τ₁) ≤ 5·10⁻⁸` (`step3_v44_main.tex:43`; `step3_proof_v32.tex:93`).
* `h2`: (H2), `E_j(τ₁) ≤ (10⁻⁸, 10⁻⁶, 10⁻³)` on `y ∈ [14, 60]` for `f − U₁`, `ω = 28/y`
  (`step3_v44_main.tex:44–45`; `lemmaS_A_v44.tex:312`).
* `h2f`: (H2f), `G_j = ∫_{ln 60}^{ln 700} (28/y)(∂_s^j(f − U₁))² ds ≤ (10⁻⁶, 5·10⁻⁶, 10⁻⁵)`
  (`step3_v44_main.tex:46`).
* `h3`: (H3), on every window `[y_w, 1.5 y_w]`, `y_w ∈ [50, 253.125]`: `E₀ ≤ 2·10⁻⁷`, `E₁, E₂, E₃ ≤ 10⁻⁵`
  (`step3_v44_main.tex:47`); `h3_K4`: `K₄ ≤ 0.06` on the cylinder with centre `200λ₁`, `L = 50λ₁`, `X = 3`
  (`step3_proof_v32.tex:95`; `step4_proof_v3.tex:677`; `DEFS2_DESIGN.md` B5).
* `h5`: (H5), the Lemma O data of the two families (`step3_v44_main.tex:49`; `Defs2Families.H5`).
* `h6`: (H6) (`step3_v44_main.tex:50`).
* `far_end`: `θend` is the far point of the symmetry axis, half a period from the tip, on the side of the arm
  `x > 0` (`step4_proof_v3.tex:737` "to the far end"; `DEFS2_DESIGN.md` B4).
* `gs_ku`, `gs_du`: (GS), `sup|k u| ≤ ½`, `sup|u′| ≤ 1` on `|x| ≤ 60` (`step3_v44_main.tex:51`). -/
structure HandOffWith (S : Shrinker) (D : SlowData) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (P₁ : FramePt)
    (u θ h ϑ : ℝ → ℝ) (θend : ℝ) : Prop where
  lam_pos : 0 < P₁.lam
  charts : IsCharts S (P₁.curve γ) θ₀ 700 u θ h ϑ
  h1_constr : Constraints S D (wOf D P₁.alpha u)
  h1_alpha : |P₁.alpha| ≤ alpha1
  h1_Lam : LamOf S D P₁.alpha u ≤ sqrtLam1 ^ 2
  h2 : ∀ j < 3, shellE (fun y => slopeOf 700 h y - Uprof P₁.alpha y) j 14 60 ≤ H2thr j
  h2f : ∀ j < 3, shellE (fun y => slopeOf 700 h y - Uprof P₁.alpha y) j 60 700 ≤ H2fthr j
  h3 : ∀ yw ∈ Icc yWin0 yWin1, ∀ j < 4,
    shellE (fun y => slopeOf 700 h y - Uprof P₁.alpha y) j yw (3 / 2 * yw) ≤ H3thr j
  h3_K4 : K4At γ P₁.t P₁.lam (ϑ 200)
  h5 : H5 γ P₁.t P₁.lam ϑ θend
  h6 : H6 (fun θ' => γ (P₁.t, θ')) θ₀
  far_end : (θend = θ₀ + π ∨ θend = θ₀ - π) ∧ 0 ≤ (θend - θ₀) * (θ XS - θ 0)
  gs_ku : ∀ x ∈ Icc (-XS) XS, |S.k x * u x| ≤ 1 / 2
  gs_du : ∀ x ∈ Icc (-XS) XS, |derivWithin u (Icc (-XS) XS) x| ≤ 1

/-- **The hand-off** `(H1)–(H6), (H2f), (GS)` for the curve `γ(P₁.t, ·)` and the frame `P₁`, with tip parameter
`θ₀` (`step3_v44_main.tex:41–52`). -/
def HandOff (S : Shrinker) (D : SlowData) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (P₁ : FramePt) : Prop :=
  ∃ (u θ h ϑ : ℝ → ℝ) (θend : ℝ), HandOffWith S D γ θ₀ P₁ u θ h ϑ θend

namespace HandOffWith

variable {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}

theorem gsOf (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) : GSOf S (P₁.curve γ) θ₀ (1 / 2) 1 u θ :=
  ⟨H.charts.tip, H.charts.tip0, H.gs_ku, H.gs_du⟩

/-- The hand-off contains (GS) at `P₁` in the sense of WP-8 (`bootstrap_v44.tex:92`, "Nonempty": GS by GS-1). -/
theorem gsAt (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) : GSat S γ θ₀ P₁ := H.gsOf.gsWith

/-- (H1) in the form `Λ(τ₁) ≤ 2.5·10⁻¹⁵`. -/
theorem h1_Lam' (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) : LamOf S D P₁.alpha u ≤ 2.5e-15 := by
  have := H.h1_Lam
  norm_num [sqrtLam1] at this ⊢
  exact this

/-- `|α(τ₁)|` is inside every `α`-box of the bootstrap (`2.5·10⁻⁴`, `5·10⁻⁴`, `10⁻³`; `bootstrap_v44.tex:37`). -/
theorem h1_alpha' (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) : |P₁.alpha| ≤ 2.5e-4 :=
  H.h1_alpha.trans (by norm_num [alpha1])

/-- The frozen profile at `τ₁` in the rescaled variable is `U(α(τ₁), ·)`, the profile used in `h2`, `h2f`, `h3`
(`lemmaS_A_v44.tex:76`). -/
theorem U1_eq (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (y : ℝ) :
    U1At P₁.alpha P₁.lam P₁.lam y = Uprof P₁.alpha y := U1At_handoff _ H.lam_pos.ne' y

/-- The physical curve at `t₁` is symmetric and its tip is on the axis. -/
theorem tip_im (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) : (γ (P₁.t, θ₀)).im = 0 := H.h6.tip_im

/-- The Lemma O clause of (G) holds at `t₁` (`continuation_v44.tex:44`: "(H5) (Lemma O H1 for every member)"). -/
theorem oMembersAt (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) : OMembersAt γ P₁.t P₁.lam ϑ θend P₁.t := by
  refine ⟨fun θc hθ C hC => ?_, fun θc hθ C hC => ?_⟩
  · obtain ⟨a, b, ⟨harc, hmem⟩, -⟩ := H.h5.1 θc hθ C hC
    exact ⟨fun _ => a, fun _ => b, harc, hmem⟩
  · obtain ⟨a, b, ⟨harc, hmem⟩, -⟩ := H.h5.2 θc hθ C hC
    exact ⟨fun _ => a, fun _ => b, harc, hmem⟩

end HandOffWith

theorem HandOff.gsAt {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {P₁ : FramePt}
    (H : HandOff S D γ θ₀ P₁) : GSat S γ θ₀ P₁ := by
  obtain ⟨u, θ, h, ϑ, θend, H⟩ := H
  exact H.gsAt

end Step3

end CWFlow.Hairclip
