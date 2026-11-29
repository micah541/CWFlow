import CWFlow.Hairclip.SAD1.Asm2Stmt
import CWFlow.Hairclip.SAD1.PW2CrossCore

/-!
# WP23b_X: `CrossSpec2` — the `c_ss` cross term `xterm2` at level 2 (review `R_L2S` R-1, route (a))

Records `writeup/lean_wp/WP23b_X/`. New file; nothing existing is edited. Review `lean_wp/R_L2S/REVIEW_L2S.md` §1.

* `CrossSpec2` (statement of the review, `Icc` times) and its proof `crossSpec2` from `Cross.cross_core`
  (`PW2CrossCore.lean`) with `z₁ = zJ 1`, `z₂ = zJ 2` (`jetOn_zJT`: continuity on `[ln 14, ln 700]`, `z₁′ = z₂` inside);
* the unit-M comparisons `KX2_le : KX2 ≤ 28⁻⁴·Ĝ22` and `Cross.KX1_le : KX1 ≤ G21·28⁻⁴` (re-exported as `KX1_le'`).

Unit M must keep the ramp pieces `e28·Gh22·∫_{lo}^{l28} wA z₂²` and `G21·e28·∫_{lo}^{l28} wA z₁²` (not spend them elsewhere).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.Asm2

open Cross (KX1 KX2)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700
local notation "l28" => Real.log 28

/-- **`CrossSpec2`** (review `R_L2S` §1): the level-2 `c_ss` cross term is absorbed by `(ā/14)E^A_2` plus ramp pieces. -/
def CrossSpec2 : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHypT S D B τ' N2 → B.τ₁ < τ' →
    ∀ τ ∈ Icc B.τ₁ τ',
      xterm2 B τ' τ ≤ abar / 14 * (∫ s in lo..hi, wA s * zJ B τ' τ 2 s ^ 2)
        + KX2 * (∫ s in lo..l28, wA s * zJ B τ' τ 2 s ^ 2) + KX1 * (∫ s in lo..l28, wA s * zJ B τ' τ 1 s ^ 2)

theorem crossSpec2 : CrossSpec2 := by
  intro S D B τ' N2 h hlt τ hτ
  have J := jetOn_zJT h hlt hτ 3
  exact Cross.cross_core (J.1 1 (by omega)) (J.1 2 (by omega)) (J.2 1 (by omega))

/-- **Unit-M comparison** `KX2 = 4ā/19 ≤ 28⁻⁴ Ĝ22`. -/
theorem KX2_le : KX2 ≤ e28 * Gh22 := by
  unfold KX2 abar e28 Gh22; norm_num

/-- **Unit-M comparison** `KX1 = ā(1/14 + 15/(19 ln 2)) ≤ G21·28⁻⁴`. -/
theorem KX1_le' : KX1 ≤ G21 * e28 := Cross.KX1_le

/-- `CrossSpec2` with `E^A_2` on the right (interior times, `EA_eq_zJT`): the form consumed by unit M. -/
theorem crossSpec2_EA {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}
    (h : SAHypT S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Ioo B.τ₁ τ') :
    xterm2 B τ' τ ≤ abar / 14 * EA B 2 τ
      + KX2 * (∫ s in lo..l28, wA s * zJ B τ' τ 2 s ^ 2) + KX1 * (∫ s in lo..l28, wA s * zJ B τ' τ 1 s ^ 2) := by
  rw [EA_eq_zJT h hτ 2]
  exact crossSpec2 S D B τ' N2 h (hτ.1.trans hτ.2) τ (Ioo_subset_Icc_self hτ)

set_option pp.parens true in
#print CrossSpec2

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm2.crossSpec2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms crossSpec2
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm2.KX2_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KX2_le
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm2.crossSpec2_EA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms crossSpec2_EA
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm2.KX1_le'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KX1_le'

end CWFlow.Hairclip.Step3.SA.D1.Asm2
