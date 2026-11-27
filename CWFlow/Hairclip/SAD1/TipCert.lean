import CWFlow.Hairclip.SAD1.ChartTrue

/-!
# Certificate tags for the tip enclosure `TipEncl` (REVIEW_CONV2 F-6) and a doc correction (F-5)

Records `writeup/lean_wp/TRUE_READ/`. `SAD1/ChartTrue.lean` is **unchanged**; its literals `tipLo`, `tipHi` carry no
certificate tag. Here the two certified sources are tagged (plan tag format, read by `lean_plan/tools/numerics_table.py`)
and tied to `tipLo`, `tipHi` by exact identities:

* `ttLo`, `ttHi`: the ends of the `τ_tip` ball of the chain's chart (`step4/p2/t9h/s1chart.py:18`,
  `TT = arb(mid, rad·1.000001) ∪ lo ∪ hi`; `σ_tip = 8 − TT`), outward decimals; `tipLo = ttLo − 8`, `tipHi = ttHi − 8`.
  The radius factor `1.000001` widens the ball by `4.7·10⁻¹⁶` per side, inside the `7.2·10⁻¹⁴`, `5.7·10⁻¹⁴` margins of
  the decimals (REVIEW_CONV2 §0, arb).
* `tipLoS1`, `tipHiS1`: the step-1 record (`s1_tight/README.md:19`, `σ_tip ∈ [−2.2490776515195, −2.2490776505754]`);
  `tipLo = tipLoS1`, `tipHi = tipHiS1`.

`tipEncl_iff_tt`: `TipEncl S ↔ ttLo − 8 ≤ −σ_tip ≤ ttHi − 8`. At the WP-13 discharge the hypotheses
`−2.25 ≤ σ_tip ≤ −2.249` of `EIS/EIStatement.lean:48, 59` follow from `TipEncl` (`TR.tipEncl_bounds`).

**Doc correction (F-5).** The docstring of `TR.rhoT` (`ChartTrue.lean:57`) says "`1 + ρ` of the true-reading
instance"; `rhoT c` is `ρ` itself: `1 + rhoT c = (1 + ρ_meas)(1 + mixK c)` (`one_add_rhoT`).
-/

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.TR

/-- Lower end of the chain's `τ_tip` ball (outward decimal).
@cert file=s1spec/step4/p2/t9h/s1chart.py key=re:TT\s=\sarb\(\(([0-9.]+)\s\+ raw=10.249077650575472 lit=10.2490776505754 dir=down kind=c -/
def ttLo : ℝ := 10.2490776505754

/-- Upper end of the chain's `τ_tip` ball (outward decimal).
@cert file=s1spec/step4/p2/t9h/s1chart.py key=re:TT\s=\sarb\(\([0-9.]+\s\+\s([0-9.]+)\) raw=10.249077651519443 lit=10.2490776515195 dir=up kind=c -/
def ttHi : ℝ := 10.2490776515195

/-- Lower end of the step-1 enclosure of `−σ_tip` (`s1_tight/README.md:19`).
@cert file=s1_tight/README.md key=re:σ_tip\s∈\s\[−[0-9.]+,\s−([0-9.]+)\] raw=2.2490776505754 lit=2.2490776505754 dir=down kind=c -/
def tipLoS1 : ℝ := 2.2490776505754

/-- Upper end of the step-1 enclosure of `−σ_tip` (`s1_tight/README.md:19`).
@cert file=s1_tight/README.md key=re:σ_tip\s∈\s\[−([0-9.]+), raw=2.2490776515195 lit=2.2490776515195 dir=up kind=c -/
def tipHiS1 : ℝ := 2.2490776515195

theorem tipLo_eq_tt : tipLo = ttLo - 8 := by norm_num [tipLo, ttLo]
theorem tipHi_eq_tt : tipHi = ttHi - 8 := by norm_num [tipHi, ttHi]
theorem tipLo_eq_S1 : tipLo = tipLoS1 := by norm_num [tipLo, tipLoS1]
theorem tipHi_eq_S1 : tipHi = tipHiS1 := by norm_num [tipHi, tipHiS1]

/-- `TipEncl` in the chain's `τ_tip` ball. -/
theorem tipEncl_iff_tt (S : Shrinker) : TipEncl S ↔ ttLo - 8 ≤ -S.sigmaTip ∧ -S.sigmaTip ≤ ttHi - 8 := by
  rw [TipEncl, tipLo_eq_tt, tipHi_eq_tt]

/-- `rhoT c` is `ρ` (not `1 + ρ`): `1 + rhoT c = (1 + ρ_meas)(1 + mixK c)` (F-5). -/
theorem one_add_rhoT (c : ℝ) : 1 + rhoT c = (1 + rhoR) * (1 + mixK c) := by
  rw [rhoT]; ring

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.TR.tipLo_eq_tt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tipLo_eq_tt
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.TR.tipHi_eq_tt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tipHi_eq_tt
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.TR.tipLo_eq_S1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tipLo_eq_S1
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.TR.tipHi_eq_S1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tipHi_eq_S1
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.TR.tipEncl_iff_tt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tipEncl_iff_tt
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.TR.one_add_rhoT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one_add_rhoT

end CWFlow.Hairclip.Step3.SA.D1.TR
