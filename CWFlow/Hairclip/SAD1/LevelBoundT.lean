import CWFlow.Hairclip.SAD1.LevelBound
import CWFlow.Hairclip.SAD1.EnergyIdT

/-!
# `LevelBound.lean` for the true-reading hypotheses `SAHypT` (REVIEW_CONV2 F-2)

Records `writeup/lean_wp/TRUE_READ/`. `LevelBound.lean` (sha256 `f28eafd2fc6827fa…`) is **unchanged**. Its lemmas take
`h : SAHyp S D B τ' N2` (Lean-reading chart) but use only the fields `le`, `smooth`, `alpha_smooth`, `ab`
(`grep 'h\.'`). Here `EA_eq_zJ`, `level_bound_0`, `level_bound_1` are restated for `h : SARegAB B τ'` with the **same proof text** and renamed `X ↦ XR`
(generated mechanically by `TRUE_READ/tools/gen_T.py`, which also checks the file); then `XT` states each for
`h : SAHypT S D B τ' N2` (`HypT.lean`) with the same binders after `h` and the same conclusion, proved by
`XR h.toRegAB`. Definitions and hypothesis-free lemmas are reused from `LevelBound.lean`.
-/

open Set Real MeasureTheory intervalIntegral Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1

open Cut (JetOn XiJ epsF)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700

/-- **`SAReg` plus the `(a, b)` bound** (`SAHyp.ab` = `SAHypT.ab`, verbatim): the fields used by
`LevelBound.lean` (`le`, `smooth`, `alpha_smooth`, `ab`; checked: `grep 'h\.' LevelBound.lean` gives `h.ab` only, the
other uses go through the jets/energy lemmas). REVIEW_CONV2 F-2: `SAReg` lacked `ab`. -/
structure SARegAB (B : BSData) (τ' : ℝ) : Prop extends SAReg B τ' where
  ab : ∀ τ ∈ Icc B.τ₁ τ', |B.a τ| ≤ abar ∧ |B.b τ| ≤ abar

set_option pp.parens true in
#print SARegAB

/-- `SAHypT → SARegAB` (true reading). -/
theorem SAHypT.toRegAB {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}
    (h : SAHypT S D B τ' N2) : SARegAB B τ' := ⟨h.toReg, h.ab⟩

/-- `SAHyp → SARegAB` (Lean reading): the generic lemmas below serve both hypothesis sets. -/
theorem SAHyp.toRegAB {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}
    (h : SAHyp S D B τ' N2) : SARegAB B τ' := ⟨SAHyp.toReg h, h.ab⟩

variable {B : BSData} {τ' : ℝ}

/-- `E^A_j = ∫ Ξ z_j²` in the jets `zJ`. -/
theorem EA_eq_zJR (h : SARegAB B τ') {τ : ℝ} (hτ : τ ∈ Ioo B.τ₁ τ') (j : Fin 3) :
    EA B j τ = ∫ s in lo..hi, wA s * zJ B τ' τ j s ^ 2 :=
  EA_eq_zetaR h.toSAReg (hτ.1.trans hτ.2) j ⟨hτ.1.le, hτ.2.le⟩

/-- **(D1) skeleton, level 0**: Step 1 and Step 6 applied to `energy_id_0` (`F2` field-parametric). -/
theorem level_bound_0R (h : SARegAB B τ') {cθ : ℝ} (hcθ : |cθ| ≤ 1)
    (hsl : ∀ τ ∈ Ioo B.τ₁ τ', ∀ s ∈ Ioo lo hi,
      SlopeEqAt (B.a τ) (B.b τ) cθ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2)) τ s)
    {τ : ℝ} (hτ : τ ∈ Ioo B.τ₁ τ') {F2 : ℝ}
    (hF : (∫ s in lo..hi, Cut.om s * Rforc B cθ τ s ^ 2) ≤ F2) :
    EAd B τ' 0 τ ≤
      -((1 / 4 - abar - abar / 14) - abar / 14) * EA B 0 τ
      + (1 / 4 + abar + abar / 14) * (∫ s in lo..Real.log 28, Cut.om s * Cut.rem1 s * zJ B τ' τ 0 s ^ 2)
      + ((∫ s in lo..hi, Div.CZ_0_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s) (fun k => zJ B τ' τ k s))
        + (∫ s in lo..hi, Div.CZ_0_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s) (fun k => zJ B τ' τ k s))
        + (∫ s in lo..hi, Div.CZ_0_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s)))
      + 2 * √(EA B 0 τ) * √F2 := by
  have hlt : B.τ₁ < τ' := hτ.1.trans hτ.2
  have hτI : τ ∈ Icc B.τ₁ τ' := ⟨hτ.1.le, hτ.2.le⟩
  have hz := jetOn_zJR h.toSAReg hlt hτI 1
  obtain ⟨ha, hb⟩ := h.ab τ hτI
  have hT := Cut.transport_le (k := 1) ha hb hcθ abar_small (by norm_num) (hz.1 0 (by norm_num))
  have hFo := forcing_le (hz.1 0 (by norm_num)) (Rforc_contDiff B cθ τ).continuous.continuousOn hF
  have e0 : EA B 0 τ = ∫ s in lo..hi, wA s * zJ B τ' τ 0 s ^ 2 := EA_eq_zJR h hτ 0
  have eT : (∫ s in lo..hi, (-(cOf (B.a τ) (B.b τ) cθ s * wA s) + cOf (B.a τ) (B.b τ) cθ s * Cut.om s * Cut.rem1 s
      + wA s * Cut.c1Of (B.b τ) cθ s) * zJ B τ' τ 0 s ^ 2)
      = ∫ s in lo..hi, (-(cOf (B.a τ) (B.b τ) cθ s * wA s) + cOf (B.a τ) (B.b τ) cθ s * Cut.om s * Cut.rem1 s
      + 1 * (wA s * Cut.c1Of (B.b τ) cθ s)) * zJ B τ' τ 0 s ^ 2 :=
    intervalIntegral.integral_congr fun s _ => by ring
  rw [← eT, abs_one, one_mul, ← e0] at hT
  rw [← e0] at hFo
  rw [energy_id_0R h.toSAReg hsl hτ]
  linarith

/-- **(D1) skeleton, level 1**: Step 1 and Step 6 applied to `energy_id_1` (`F2` field-parametric). -/
theorem level_bound_1R (h : SARegAB B τ') {cθ : ℝ} (hcθ : |cθ| ≤ 1)
    (hsl : ∀ τ ∈ Ioo B.τ₁ τ', ∀ s ∈ Ioo lo hi,
      SlopeEqAt (B.a τ) (B.b τ) cθ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2)) τ s)
    {τ : ℝ} (hτ : τ ∈ Ioo B.τ₁ τ') {F2 : ℝ}
    (hF : (∫ s in lo..hi, Cut.om s * deriv (Rforc B cθ τ) s ^ 2) ≤ F2) :
    EAd B τ' 1 τ ≤
      -((1 / 4 - abar - abar / 14) - abar / 14) * EA B 1 τ
      + (1 / 4 + abar + abar / 14) * (∫ s in lo..Real.log 28, Cut.om s * Cut.rem1 s * zJ B τ' τ 1 s ^ 2)
      + ((∫ s in lo..hi, Div.CZ_1_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s) (fun k => zJ B τ' τ k s))
        + (∫ s in lo..hi, Div.CZ_1_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s) (fun k => zJ B τ' τ k s))
        + (∫ s in lo..hi, Div.CZ_1_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s)))
      + 2 * √(EA B 1 τ) * √F2 := by
  have hlt : B.τ₁ < τ' := hτ.1.trans hτ.2
  have hτI : τ ∈ Icc B.τ₁ τ' := ⟨hτ.1.le, hτ.2.le⟩
  have hz := jetOn_zJR h.toSAReg hlt hτI 1
  obtain ⟨ha, hb⟩ := h.ab τ hτI
  have hT := Cut.transport_le (k := -1) ha hb hcθ abar_small (by norm_num) (hz.1 1 (by norm_num))
  have hFo := forcing_le (hz.1 1 (by norm_num))
    ((Rforc_contDiff B cθ τ).continuous_deriv (by simp)).continuousOn hF
  have e1 : EA B 1 τ = ∫ s in lo..hi, wA s * zJ B τ' τ 1 s ^ 2 := EA_eq_zJR h hτ 1
  have eT : (∫ s in lo..hi, (-(cOf (B.a τ) (B.b τ) cθ s * wA s) + cOf (B.a τ) (B.b τ) cθ s * Cut.om s * Cut.rem1 s
      - wA s * Cut.c1Of (B.b τ) cθ s) * zJ B τ' τ 1 s ^ 2)
      = ∫ s in lo..hi, (-(cOf (B.a τ) (B.b τ) cθ s * wA s) + cOf (B.a τ) (B.b τ) cθ s * Cut.om s * Cut.rem1 s
      + -1 * (wA s * Cut.c1Of (B.b τ) cθ s)) * zJ B τ' τ 1 s ^ 2 :=
    intervalIntegral.integral_congr fun s _ => by ring
  rw [← eT, abs_neg, abs_one, one_mul, ← e1] at hT
  rw [← e1] at hFo
  rw [energy_id_1R h.toSAReg hsl hτ]
  linarith

/-! ### The true-reading forms (`SAHypT`) -/

variable {S : Shrinker} {D : SlowData} {N2 : Fin 3 → ℝ}

/-- `EA_eq_zJ` (`SAHyp`) for the true-reading hypotheses `SAHypT` (via `EA_eq_zJR`). -/
theorem EA_eq_zJT (h : SAHypT S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Ioo B.τ₁ τ') (j : Fin 3) :
    EA B j τ = ∫ s in lo..hi, wA s * zJ B τ' τ j s ^ 2 :=
  EA_eq_zJR h.toRegAB hτ j

/-- `level_bound_0` (`SAHyp`) for the true-reading hypotheses `SAHypT` (via `level_bound_0R`). -/
theorem level_bound_0T (h : SAHypT S D B τ' N2) {cθ : ℝ} (hcθ : |cθ| ≤ 1)
    (hsl : ∀ τ ∈ Ioo B.τ₁ τ', ∀ s ∈ Ioo lo hi,
      SlopeEqAt (B.a τ) (B.b τ) cθ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2)) τ s)
    {τ : ℝ} (hτ : τ ∈ Ioo B.τ₁ τ') {F2 : ℝ}
    (hF : (∫ s in lo..hi, Cut.om s * Rforc B cθ τ s ^ 2) ≤ F2) :
    EAd B τ' 0 τ ≤
      -((1 / 4 - abar - abar / 14) - abar / 14) * EA B 0 τ
      + (1 / 4 + abar + abar / 14) * (∫ s in lo..Real.log 28, Cut.om s * Cut.rem1 s * zJ B τ' τ 0 s ^ 2)
      + ((∫ s in lo..hi, Div.CZ_0_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s) (fun k => zJ B τ' τ k s))
        + (∫ s in lo..hi, Div.CZ_0_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s) (fun k => zJ B τ' τ k s))
        + (∫ s in lo..hi, Div.CZ_0_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s)))
      + 2 * √(EA B 0 τ) * √F2 :=
  level_bound_0R h.toRegAB hcθ hsl hτ hF

/-- `level_bound_1` (`SAHyp`) for the true-reading hypotheses `SAHypT` (via `level_bound_1R`). -/
theorem level_bound_1T (h : SAHypT S D B τ' N2) {cθ : ℝ} (hcθ : |cθ| ≤ 1)
    (hsl : ∀ τ ∈ Ioo B.τ₁ τ', ∀ s ∈ Ioo lo hi,
      SlopeEqAt (B.a τ) (B.b τ) cθ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2)) τ s)
    {τ : ℝ} (hτ : τ ∈ Ioo B.τ₁ τ') {F2 : ℝ}
    (hF : (∫ s in lo..hi, Cut.om s * deriv (Rforc B cθ τ) s ^ 2) ≤ F2) :
    EAd B τ' 1 τ ≤
      -((1 / 4 - abar - abar / 14) - abar / 14) * EA B 1 τ
      + (1 / 4 + abar + abar / 14) * (∫ s in lo..Real.log 28, Cut.om s * Cut.rem1 s * zJ B τ' τ 1 s ^ 2)
      + ((∫ s in lo..hi, Div.CZ_1_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s) (fun k => zJ B τ' τ k s))
        + (∫ s in lo..hi, Div.CZ_1_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s) (fun k => zJ B τ' τ k s))
        + (∫ s in lo..hi, Div.CZ_1_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s)))
      + 2 * √(EA B 1 τ) * √F2 :=
  level_bound_1R h.toRegAB hcθ hsl hτ hF

set_option pp.parens true in
#check @level_bound_0T
set_option pp.parens true in
#check @level_bound_1T

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.EA_eq_zJR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EA_eq_zJR
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.level_bound_0R' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms level_bound_0R
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.level_bound_1R' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms level_bound_1R
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.EA_eq_zJT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EA_eq_zJT
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.level_bound_0T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms level_bound_0T
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.level_bound_1T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms level_bound_1T
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.SAHypT.toRegAB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SAHypT.toRegAB
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.SAHyp.toRegAB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SAHyp.toRegAB

end CWFlow.Hairclip.Step3.SA.D1
