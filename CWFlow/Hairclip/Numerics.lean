import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Hairclip: numerical hypotheses (WP-13 skeleton)

The standing list of everything the Lean development assumes from computation
(`writeup/lean_plan/PLAN.md` section 4).  One field is one inequality about one certified quantity.

Docstring tag read by `tools/numerics_table.py`:
`@cert <file under /home/claude> key=<json key path> value=<certified value> kind=<a|b|c|d> [status]`.
Kinds (SCOPE2 1.2): (a) closed arithmetic (theorems here, `norm_num`, never fields), (b) cell inequalities,
(c) profile constants (arb), (d) trajectory facts of the step-4 chain.
Field names are the ledger names of `writeup/paper_v1/numbers/ledger.json` where one exists
(prefix `N`); a quantity that is not a ledger entry has a descriptive name.

Status (WP-13 skeleton): the quantities are plain reals.  Linking them to `Shrinker` data and to the
curve at `t₁` is done by later packages (WP-8); until then no field says anything about a curve.
Ledger caveat: `ledger.json` still quotes `fin12f4` values for `NAbarUpper`, `NBetabarUpper`
(2.19103e-7 vs the current `fin13v4c` 2.14039e-7); the tags below cite the current v4c files.
-/

namespace Hairclip.Num

/-! ### Endgame (M1: `CWFlow.Curve.endgame_hairclip`) -/

/-- Constants used by `endgame_hairclip`: the frame-scale amplitude `ā`, the scale at the hand-off,
and the typed bounds. -/
structure Endgame where
  /-- `ā = sup |a|` (frame law, `U1_regularity_v44`). -/
  abar : ℝ
  abar_nonneg : 0 ≤ abar
  /-- typed bound of the flux lemma, `ā ≤ 10⁻⁶`.
  @cert s1spec/step3nl_v4c/runs/P/modsups_fin13v4c/final_alpha_points_5e-8.json key=1.5e-4.sup_ab value=2.14039e-07 kind=c (certified 2.14039e-7 below the typed 1e-6, ratio 4.67) -/
  NAbarUpper : abar ≤ 1e-6
  /-- `λ₁ = λ(t₁)`. -/
  lam1 : ℝ
  /-- `λ₁ ≤ 6.75·10⁻⁵` (Main Theorem (i)).
  @cert s1spec/step4/p2/out/t1clock.json key=lnlam.1 value=-9.604850949657664 (ln λ₁, so λ₁ ≤ 6.7401e-5) kind=d -/
  NLambdaOneUpper : lam1 ≤ 6.75e-5

/-- Tip arc inputs (author_items Theorem 9(b), inputs (S2), (S3)); these are numbers about `S₁`.
TODO(WP-8): replace the bare reals by `Shrinker` expressions. -/
structure Tip where
  /-- tangent-angle turning of `S₁` between the tip and `x = X₀` -/
  turnHalf : ℝ
  /-- `X₀ = 8 − σ_tip` -/
  X0 : ℝ
  /-- curvature at the tip -/
  k0 : ℝ
  /-- distance of the tip from the origin -/
  D : ℝ
  /-- turning `≥ 3.4321` per half branch.
  @cert s1_tight/prof/prof_tight.txt key=hull of the angle on the last box, in [-3.43242,-3.43211] value=3.4321 kind=c (sha256 c55625ae...; read from author_items.tex:216 / S3) -/
  turnHalf_ge : (3.4321 : ℝ) ≤ turnHalf
  /-- `X₀ ≤ 10.2491`.
  @cert s1_tight/prof/prof_tight.txt key=X0 value=10.2491 kind=c (author_items.tex S3) -/
  X0_le : X0 ≤ 10.2491
  /-- `k(0) ≥ 1.5398`.
  @cert s1_tight/README.md key=k(0) in [1.53982063762, 1.53982063822] value=1.5398 kind=c -/
  k0_ge : (1.5398 : ℝ) ≤ k0
  /-- `D ≤ 2.5009`.
  @cert s1_tight/README.md key=D in [2.50080627654, 2.50080627668] value=2.5009 kind=c -/
  D_le : D ≤ 2.5009

/-! ### Hand-off (H1) -/

/-- (H1) and the scale at the hand-off: smallness of the modulation parameters at `τ₁`. -/
structure HandOffH1 where
  alpha : ℝ
  sqrtLam : ℝ
  Ybar : ℝ
  /-- `|α| ≤ 1.1739·10⁻⁴` over all of slab 180 (`×1.27` below the threshold).
  @cert s1spec/step4/p2/out/h1slab/summary.json key=alpha_abs_max value=0.00011738738414036986 kind=d -/
  NHOneAlphaBase : |alpha| ≤ 1.1739e-4
  /-- `√Λ ≤ 2.29·10⁻⁸` (`×2.18`).
  @cert s1spec/step4/p2/out/t9_h1_clam_s180.json key=sqrtLam_total_Wp value=2.283694843023718e-08 kind=d -/
  NHOneSqrtLamTotal : sqrtLam ≤ 2.29e-8
  /-- the step-4 `Ȳ` chosen for the chain (hand, exact).  Requirement `NHOneYbarLimit`.
  @cert s1spec/step4/p2/out/t9_h1_clam_s180.json key=Ybar_limit_H1 value=1.1252489218183113e-09 kind=d (limit; typed Ȳ = 1e-12) -/
  NYbarStep : Ybar ≤ 1e-12

/-! ### Hand-off (H2), tightened, variable `f − U₁`, and (H2f) -/

/-- (H2) shell energies `E_j(τ₁)`, `j = 0,1,2`, `ω`-normalised on `y ∈ [14,60]`. -/
structure HandOffH2 where
  E0 : ℝ
  E1 : ℝ
  E2 : ℝ
  /-- `@cert s1spec/step4/p2/out_v33/FINAL_manifest_v33.json key=results.M9_H2_tightened_fU1.rows.0.bound value=3.658e-10 (printed; margin 27.34) kind=d` -/
  NSfourResultsMNineHTwoTightenedFUOneRowsZeroBound : E0 ≤ 3.658e-10
  /-- `@cert s1spec/step4/p2/out_v33/FINAL_manifest_v33.json key=results.M9_H2_tightened_fU1.rows.1.bound value=1.777e-9 (margin 562.8) kind=d` -/
  NSfourResultsMNineHTwoTightenedFUOneRowsOneBound : E1 ≤ 1.777e-9
  /-- `@cert s1spec/step4/p2/out_v33/FINAL_manifest_v33.json key=results.M9_H2_tightened_fU1.rows.2.bound value=1.665e-6 (margin 600.9) kind=d` -/
  NSfourResultsMNineHTwoTightenedFUOneRowsTwoBound : E2 ≤ 1.665e-6

/-- (H2f) far datum `G_j = ∫_{ln 60}^{ln 700} (28/y)(∂ₛʲ(f−U₁))² ds`, with step-4 error. -/
structure HandOffH2f where
  G0 : ℝ
  G1 : ℝ
  G2 : ℝ
  /-- `@cert s1spec/step4/p2/out_v33/FINAL_manifest_v33.json key=results.M9_H2f.rows.0.with_error value=3.136241956055503e-07 (margin 3.1885) kind=d` -/
  NHThreeErrZero : G0 ≤ 3.1363e-7
  /-- `@cert s1spec/step4/p2/out_v33/FINAL_manifest_v33.json key=results.M9_H2f.rows.1.with_error value=1.0033298561582159e-06 (margin 4.9834) kind=d` -/
  NHThreeErrOne : G1 ≤ 1.0034e-6
  /-- `@cert s1spec/step4/p2/out_v33/FINAL_manifest_v33.json key=results.M9_H2f.rows.2.with_error value=2.435022378793254e-06 (margin 4.1067) kind=d` -/
  NHThreeErrTwo : G2 ≤ 2.4351e-6

-- TODO(WP-9/WP-12): (H3) windows (`NHFour*`), (H4) graph coverage, (H5) Lemma O data, (H6)/(GS) (`NMinRhoC`,
--   `NHSixFarKtwo`), each added by the package that consumes it.
-- TODO(WP-5): Lemma O constants (`t*`, `(M,K)`) as `norm_num` theorems, not fields.
-- TODO(WP-8): step-3 constants (`NTailRate`, `NPeakSqrtLam`, `NMOneRamp`, `NSupBetaVerifier`, `NFloorSqrtLam`,
--   `NAlphaFloor`), kind (c)/(b); `Num.Spectral` (coercivity, Garding) as a separate structure.
-- TODO(WP-8): `All S c₁` aggregating Tip, Endgame, HandOff*, in the order of `bootstrap_v44.tex:66-83`.

/-! ### Kind (a): closed arithmetic as theorems -/

section closed

/-- Tip arc turning (author_items Thm 9(b)): `2·3.4321 − 0.0819 ≥ 6.782`. -/
theorem tip_turning_const : (6.782 : ℝ) ≤ 2 * 3.4321 - 0.0819 := by norm_num

/-- Tip arc length (the angle loss 0.0819 is `2·arctan` of the GS bound, not recomputed here): `2·10.2491·1.00138 ≤ 20.53`. -/
theorem tip_length_const : 2 * (10.2491 : ℝ) * 1.00138 ≤ 20.53 := by norm_num

/-- `Θ²/ℓ ≥ 2.24`. -/
theorem tip_energy_const : (2.24 : ℝ) ≤ 6.782 ^ 2 / 20.53 := by norm_num

/-- `Θ/ℓ ≥ 0.3303`. -/
theorem tip_curv_const : (0.3303 : ℝ) ≤ 6.782 / 20.53 := by norm_num

/-- Position of the tip arc: `|Γ| ≤ 2.5009 + 10.25 + 5.4e-4/1.5398 + 0.040936·10.25 ≤ 13.2`. -/
theorem tip_radius_const :
    (2.5009 : ℝ) + 10.25 + 5.4e-4 / 1.5398 + 0.040936 * 10.25 ≤ 13.2 := by norm_num

/-- Rate constant: `0.33 · (20.53/6.782)·(1+4ā)^{1/4}` is `≤ 1`, in rational form
`(0.33·20.53/6.782)⁴ · (1 + 4·10⁻⁶) ≤ 1`. -/
theorem rate_const : ((0.33 : ℝ) * 20.53 / 6.782) ^ 4 * (1 + 4 * 1e-6) ≤ 1 := by norm_num

/-- Time constant: `λ₁⁴/(1 − 4ā) ≤ 2.1·10⁻¹⁷` for `λ₁ ≤ 6.75·10⁻⁵`, `ā ≤ 10⁻⁶`. -/
theorem time_const : (6.75e-5 : ℝ) ^ 4 / (1 - 4 * 1e-6) ≤ 2.1e-17 := by norm_num

/-- Margin of (H1), `α`: threshold `1.5·10⁻⁴` against `1.1739·10⁻⁴` (stated `×1.27`).
@cert s1spec/step4/p2/out/h1slab/summary.json key=alpha_abs_max value=0.00011738738414036986 kind=a (threshold NHOneAlphaThr, hand exact 1.5e-4) -/
theorem H1_alpha_margin : (1.27 : ℝ) * 1.1739e-4 ≤ 1.5e-4 := by norm_num

/-- Margin of (H1), `√Λ`: threshold `5·10⁻⁸` against `2.29·10⁻⁸` (`×2.18`). -/
theorem H1_sqrtLam_margin : (2.18 : ℝ) * 2.29e-8 ≤ 5e-8 := by norm_num

/-- `Ȳ = 10⁻¹²` below the H1 limit `1.12·10⁻⁹` (`NHOneYbarLimit`). -/
theorem H1_Ybar_margin : (1e-12 : ℝ) ≤ 1.12e-9 := by norm_num

/-- (H2) tightened thresholds `(10⁻⁸, 10⁻⁶, 10⁻³)` against the `f − U₁` bounds (margins 27.34, 562.8, 600.9). -/
theorem H2_margins :
    (27.3 : ℝ) * 3.658e-10 ≤ 1e-8 ∧ (562 : ℝ) * 1.777e-9 ≤ 1e-6 ∧ (600 : ℝ) * 1.665e-6 ≤ 1e-3 := by norm_num

/-- (H2f) thresholds `(10⁻⁶, 5·10⁻⁶, 10⁻⁵)` against the with-error values (margins 3.1885, 4.9834, 4.1067). -/
theorem H2f_margins :
    (3.18 : ℝ) * 3.1363e-7 ≤ 1e-6 ∧ (4.98 : ℝ) * 1.0034e-6 ≤ 5e-6 ∧ (4.1 : ℝ) * 2.4351e-6 ≤ 1e-5 := by norm_num

end closed

/-! ### Non-vacuity: the structures are inhabited by the certified values -/

example : Endgame := ⟨2.14039e-7, by norm_num, by norm_num, 6.7401e-5, by norm_num⟩

example : Tip := ⟨3.4321, 10.2491, 1.5398, 2.5009, le_rfl, le_rfl, le_rfl, le_rfl⟩

example : HandOffH1 := ⟨1.17388e-4, 2.2837e-8, 1e-12, by rw [abs_of_pos (by norm_num)]; norm_num, by norm_num, le_rfl⟩

example : HandOffH2 := ⟨8.0e-11, 1.0e-9, 1.0e-6, by norm_num, by norm_num, by norm_num⟩

example : HandOffH2f := ⟨3.1263e-7, 1.0e-6, 2.4e-6, by norm_num, by norm_num, by norm_num⟩

end Hairclip.Num
