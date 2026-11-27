import CWFlow.Hairclip.SA.Consts

/-!
# WP-23-S: the hypotheses of Lemma S(A)

`writeup/lean_plan/PLAN_CORE_v2.md`, WP-23-S. Design: `writeup/lean_wp/WP23S/WP23S_DESIGN.md` §2–§3.
Text paths relative to `/home/claude/s1spec/writeup/`; `SA:` = `lemmaU/bulk/fix27_texts_v44/lemmaS_A_v44.tex`,
`CL:` = `lemmaU/bulk/fix27_texts_v44/chart_lemma_body_v44.tex`.

Proposition A:prop:level (`SA:115`) assumes: "the verifier conclusions D1 (B1, `ā, b̄, β̄`, the pointwise ramp values,
H-J-W of Lemma A:lem:HJ); the boxes of §boxes; H-O2′; and `|α| ≤ α₁`", with the standing smoothness (P1) and the
graph property (`SA:203`). `SAHyp` lists these in Lean objects. Two items that the text proves elsewhere are
hypotheses here, recorded as such (design D-6, D-8): the far-field slope equation (`SA:88–92`, symbolic in
`C/r3/r3_symcheck.py`) and the chart identification with its certified bounds (`CL:25–63`, Lemmas C:lem:id,
C:lem:bd). The facts about the profile difference `d` are facts about `D : SlowData` (certified by `b0_dprof`).

**Junk values at the edge of the ray chart.** `B.f τ` is a derivative *within* `[14, Ymax]` (`HandOff.slopeOf`), so
`sDer k (B.vA τ)` (a two-sided iterated derivative in `s`) is meaningful only for `14 < y < Ymax`. Every pointwise
identity below is therefore required only where the ray-chart point is interior (`14 < Y σ`), and integrals over
`[ln 14, ln 700]` do not see the end points. Without this restriction `RampChart` would be unsatisfiable.
-/

open Set Real MeasureTheory intervalIntegral
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.SA

/-! ### The profile difference `d` (facts about `D`) -/

/-- **The `d` tables** (`SA:69`; certificate `step4/p2/out_v33/b0_dprof.json` `at_alpha_1`, constants `dRamp`,
`dCore`, `dWram` of `SA/Consts.lean`): for `|α| ≤ α₁`, `sup|D^k d|` on the ramp chart range
`[14 − 2⁻¹⁹, 28 + 2⁻¹⁹]`, `sup_{[28,60]}|D^k d|` and `∫ W(y + yShift)(∂_y^m d)² dy` over the ramp chart range,
`k, m ≤ 3`, `D = y d/dy`, `W = wW` (`= (1 + x²)⁻²` for `x ≤ 30.25`).
RC1 S-1: the ramp chart point `σ` of `y ∈ [14, 28]` can lie in the end slivers (`RampChart`), so `ramp` and `wnorm`
are stated on `[14 − 2⁻¹⁹, 28 + 2⁻¹⁹]`: `[14, 28]` from `b0_dprof`, the two slivers from
`C/n1/out/n1_chart_fin13v4c.json` `dB0_slivers` (`sup`: below the same `dRamp` literals; `W`: added in `dWram`), as the
chain does (`C/t2_A/rigor/assembly_rep.py:82, 88`). -/
structure DProfFacts (D : SlowData) : Prop where
  ramp : ∀ α : ℝ, |α| ≤ alpha1 → ∀ k : Fin 4, ∀ y ∈ Icc (14 - ws19) (28 + ws19),
    |sDer k (dProf D α) (Real.log y)| ≤ dRamp k
  core : ∀ α : ℝ, |α| ≤ alpha1 → ∀ k : Fin 4, ∀ y ∈ Icc (28 : ℝ) 60, |sDer k (dProf D α) (Real.log y)| ≤ dCore k
  wnorm : ∀ α : ℝ, |α| ≤ alpha1 → ∀ m : Fin 4,
    ∫ y in (14 - ws19)..(28 + ws19), wW (y + yShift) * iteratedDeriv m (dProf D α) y ^ 2 ≤ dWram m

/-! ### The chart identification (Lemmas C:lem:id, C:lem:bd) -/

/-- The witnesses of the chart identification at one time: `Y(σ)` the ray coordinate of the curve point with `S₁`
arclength `σ`, its derivative `dY`, the chart terms `χ^add_k` and the relative coefficients `β₂₂, β₃₂, β₃₃`
(`CL:25–39`, `CL:44–47`). -/
structure ChartW where
  Y : ℝ → ℝ
  dY : ℝ → ℝ
  χ : Fin 4 → ℝ → ℝ
  β22 : ℝ → ℝ
  β32 : ℝ → ℝ
  β33 : ℝ → ℝ

/-- **The identity C:lem:id(d), (e) at `σ`** (`CL:35–36`): for `k ≤ 3`,
`z^A_k(Y(σ)) = D^k(w′ + d)(σ) + χ^add_k(σ) + β_{k2}(σ) D²w′(σ) + β_{k3}(σ) D³w′(σ)`, `D = σ d/dσ`, with
`β_{02} = β_{03} = β_{12} = β_{13} = β_{23} = 0` (`CL:37`). Required where `Y(σ) > 14` (junk values, module doc). -/
def ChartIdAt (D : SlowData) (B : BSData) (τ : ℝ) (W : ChartW) (σ : ℝ) : Prop :=
  14 < W.Y σ →
    sDer 0 (B.vA τ) (Real.log (W.Y σ)) = sDer 0 (wdS D B τ) (Real.log σ) + W.χ 0 σ ∧
    sDer 1 (B.vA τ) (Real.log (W.Y σ)) = sDer 1 (wdS D B τ) (Real.log σ) + W.χ 1 σ ∧
    sDer 2 (B.vA τ) (Real.log (W.Y σ)) =
      sDer 2 (wdS D B τ) (Real.log σ) + W.χ 2 σ + W.β22 σ * sDer 2 (wpS D B τ) (Real.log σ) ∧
    sDer 3 (B.vA τ) (Real.log (W.Y σ)) =
      sDer 3 (wdS D B τ) (Real.log σ) + W.χ 3 σ + W.β32 σ * sDer 2 (wpS D B τ) (Real.log σ)
        + W.β33 σ * sDer 3 (wpS D B τ) (Real.log σ)

/-- **The chart on (A)'s ramp at time `τ`** (`CL:44–47`, C:lem:bd(ii); certificate
`C/n1/out/n1_chart_fin13v4c.json` `ramp`): on `σ ∈ [14 − 2⁻¹⁹, 28 + 2⁻¹⁹]`, `Y` is differentiable with `Y′ > 0`,
covers `[14, 28]`, `|Y − σ| ≤ e`, `|Y/(σY′) − 1| ≤ ε_c` (`CL:31`, `1 + ε_c = Y/(σY′)`), the weight transfer
`Y′(σ/Y)^{2m} W(Y + yShift)/W(σ + yShift) ≤ 1 + ρ_meas` for `m ≤ 3` (`CL:47`), the identity, and the certified
bounds of `χ^add_k`, `β`, `Dβ₂₂` and of `∫ W(σ + yShift)(χ^add_k)² dσ`. -/
def RampChart (D : SlowData) (B : BSData) (τ : ℝ) : Prop :=
  ∃ W : ChartW,
    (∀ y ∈ Icc (14 : ℝ) 28, ∃ σ ∈ Icc (14 - ws19) (28 + ws19), W.Y σ = y) ∧
    (∀ σ ∈ Icc (14 - ws19) (28 + ws19),
      HasDerivAt W.Y (W.dY σ) σ ∧ 0 < W.dY σ ∧ ChartIdAt D B τ W σ ∧
      |W.Y σ - σ| ≤ eR ∧ |W.Y σ / (σ * W.dY σ) - 1| ≤ epsR ∧
      (∀ m : ℕ, m ≤ 3 →
        W.dY σ * (σ / W.Y σ) ^ (2 * m) * wW (W.Y σ + yShift) / wW (σ + yShift) ≤ 1 + rhoR) ∧
      (∀ k : Fin 4, |W.χ k σ| ≤ chiRamp k) ∧
      |W.β22 σ| ≤ b22R ∧ |W.β32 σ| ≤ b32R ∧ |W.β33 σ| ≤ b33R ∧ |sDer 1 W.β22 (Real.log σ)| ≤ db22R) ∧
    (∀ k : Fin 4, ∫ σ in (14 - ws19)..(28 + ws19), wW (σ + yShift) * W.χ k σ ^ 2 ≤ XRamp k)

/-- **The chart on (A)'s core at time `τ`**, levels `0, 1` (`CL:48`, C:lem:bd(iii); `n1_chart_fin13v4c.json`
`core`): on `σ ∈ [28, 60]`, `|Y − σ| ≤ e_core`, the identity where `Y(σ) > 14` and the tip-chart point is
interior (`σ + yShift < 60`; junk values of the two-sided derivative of `w` at `x = 60`), and
`|χ^add_0|, |χ^add_1| ≤` the certified core values. Used by Theorem (c) for the verifier's `S^V_1` (`SA:331`). -/
def CoreChart (D : SlowData) (B : BSData) (τ : ℝ) : Prop :=
  ∃ W : ChartW, ∀ σ ∈ Icc (28 : ℝ) 60,
    |W.Y σ - σ| ≤ eC ∧ (σ + yShift < XS → ChartIdAt D B τ W σ) ∧ |W.χ 0 σ| ≤ chiC0 ∧ |W.χ 1 σ| ≤ chiC1

/-! ### The hypotheses of Proposition A:prop:level -/

/-- `E^A_j(τ) = ∫ ω η_A² (z^A_j)² ds` along the bootstrap data (`SA:61`; `Defs2Far.energyA`). -/
def EA (B : BSData) (j : Fin 3) (τ : ℝ) : ℝ := energyA (B.vA τ) j

/-- `X_j(τ) = ∫_{ln 28}^{ln 350} ε ω (z^A_{j+2})² ds` along the bootstrap data (`SA:117`). -/
def XA (B : BSData) (j : Fin 3) (τ : ℝ) : ℝ := Xd (B.vA τ) j

/-- **The hypotheses of Proposition A:prop:level on `[τ₁, τ′]`** (`SA:115`), with the outer data `N̄² = N2`.

* `smooth`, `u_smooth`, `alpha_smooth`: (P1) (`SA:203`; U-1), on the closed time interval (design D-7); the ray chart
  in `(τ, s)`, `s = ln y`, `y ∈ [14, 700]` (`Ymax ≥ 700`), the tip chart on `|x| ≤ 60`.
* `alpha_le`: `|α| ≤ α₁` (`SA:115`).
* `alpha_mod`: `α_τ = λ̃α + β`, `|β| ≤ β̄`, for a `λ̃` with `|λ̃ + p/4| ≤ D_L` (`SA:284–286`: `D_L` covers both
  readings `λ̃ = −0.2561532224577463` and `LAMT = −0.2561532`).
* `ab`: `|a|, |b| ≤ ā = b̄` (`SA:92`, value `\abarV` of `SA:286`; design T-2).
* `slope`: the far-field slope equation (design D-6).
* `box_*`: the coefficient boxes of `SA:97–102` (ramp: the intersection `(0.05, 0.52)`, `|z₀| ≤ 1/50`, `|z₁| ≤ 0.52` of
  the two ramp boxes, `SA:103`).
* `outer`: H-O2′, `∫_O (z^A_k)² ds ≤ N̄_k²` (`SA:115`).
* `hjw_int`, `hjw`: Lemma A:lem:HJ, `m ∈ {0, 1, 2, 4}` (`SA:183`), for the verifier norms `V_m² = VSq w m`.
* `sigmaTip`, `lam_peak`: `√Λ ≤ peak` (`SA:197`; `Λ = LamOf`, `Λ ≥ μV₀² + με_I V₂²` needs `σ_tip ≤ 32`).
* `interp`: the verifier interpolation `V_m² ≤ V_{m−1}V_{m+1} + c_{1W}V_{m−1}²`, `m = 1, 3` (`SA:180, 197`, tH).
* `chart`: the chart identification on the ramp (`SA:84`, `CL`).
* `dprof`: the `d` tables. -/
structure SAHyp (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ) : Prop where
  le : B.τ₁ ≤ τ'
  smooth : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2))
    (Icc B.τ₁ τ' ×ˢ Icc (Real.log 14) (Real.log 700))
  u_smooth : ContDiffOn ℝ ∞ B.u (Icc B.τ₁ τ' ×ˢ Icc (-XS) XS)
  alpha_smooth : ContDiffOn ℝ ∞ B.alpha (Icc B.τ₁ τ')
  alpha_le : ∀ τ ∈ Icc B.τ₁ τ', |B.alpha τ| ≤ alpha1
  alpha_mod : ∃ lt : ℝ, |lt + pExp / 4| ≤ DL ∧
    ∀ τ ∈ Ioo B.τ₁ τ', |deriv B.alpha τ - lt * B.alpha τ| ≤ betabar
  ab : ∀ τ ∈ Icc B.τ₁ τ', |B.a τ| ≤ abar ∧ |B.b τ| ≤ abar
  slope : ∃ cθ : ℝ, |cθ| ≤ 1 ∧ ∀ τ ∈ Ioo B.τ₁ τ', ∀ s ∈ Ioo (Real.log 14) (Real.log 700),
    SlopeEqAt (B.a τ) (B.b τ) cθ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2)) τ s
  box_ramp : ∀ τ ∈ Icc B.τ₁ τ', ∀ y ∈ Icc (14 : ℝ) 28, BoxAt B (1 / 20) (52 / 100) (1 / 50) (52 / 100) τ y
  box_core : ∀ τ ∈ Icc B.τ₁ τ', ∀ y ∈ Icc (28 : ℝ) 60, BoxAt B (11 / 100) (52 / 100) (1 / 50) (52 / 100) τ y
  box_seg : ∀ τ ∈ Icc B.τ₁ τ', ∀ y ∈ Icc (60 : ℝ) 350, BoxAt B (3 / 20) (13 / 25) (161 / 1000) (61 / 100) τ y
  box_out : ∀ τ ∈ Icc B.τ₁ τ', ∀ y ∈ Icc (350 : ℝ) 700, BoxAt B (1 / 2) 1 (331 / 500) (1166 / 1000) τ y
  outer : ∀ τ ∈ Icc B.τ₁ τ', ∀ k : Fin 3, outerL2 (B.vA τ) k ≤ N2 k
  hjw_int : ∀ m ∈ ({0, 1, 2, 4} : Finset ℕ),
    IntervalIntegrable (fun τ => VSq (B.w D τ) m) volume B.τ₁ τ'
  hjw : ∀ m ∈ ({0, 1, 2, 4} : Finset ℕ), ∀ τa T : ℝ, Window B.τ₁ τ' τa T →
    ∫ τ in τa..τa + T, VSq (B.w D τ) m ≤ Jm m * (1 + kappaJ) + sm m * T
  sigmaTip : S.sigmaTip ≤ 32
  lam_peak : ∀ τ ∈ Icc B.τ₁ τ', LamOf S D (B.alpha τ) (B.uAt τ) ≤ peak ^ 2
  interp : ∀ τ ∈ Icc B.τ₁ τ', ∀ m ∈ ({1, 3} : Finset ℕ),
    VSq (B.w D τ) m ≤ √(VSq (B.w D τ) (m - 1) * VSq (B.w D τ) (m + 1)) + c1W * VSq (B.w D τ) (m - 1)
  chart : ∀ τ ∈ Icc B.τ₁ τ', RampChart D B τ
  dprof : DProfFacts D

end CWFlow.Hairclip.Step3.SA
