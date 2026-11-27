import CWFlow.Hairclip.K6.CLinkDefs

/-!
# K6: certified sups of `c = 1 − J⁻⁴`, `c^a`, `c^b` (stage C2 tables, `α`-level `2.5·10⁻⁴`)

Source `s1spec/step3nl_v4c/v4cert/out/c2_t3d.json` keys `tables/0.00025/{IR,ZA,ZB}/sup/{c,c_a,c_b}`, read by the
verifier through `constants_v4.json` keys `TQ[0.00025][{IR,ZA,ZB}][{c,c_a,c_b}]` (all `dir=up`). Box of each zone
(`c2_t3d.py:144–149`, `box_new`): `α ∈ [−2.5·10⁻⁴, 2.5·10⁻⁴]`, `u₀ = αψ̂₃ + α²ĥ₂` with its jets, `w ∈ [−e₀, e₀]`,
`w′ ∈ [−e₁, e₁]`; IR: `e₀ = e₁ = 10⁻³`; ZA: `e₁ = 0.02`, `e₀ = 0.02` for `x < 26`, `0.5` from `26`; ZB: `e₀ = 0.5`,
`e₁ = 0.02`. Each field is the statement "sup of `|·|` over the zone × box ≤ value" (`c2_t3d.py:6`, "sup of |.|").
-/

open Set

noncomputable section

namespace CWFlow.Hairclip.K6.NumK6

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6

/-- `U₀, U₁, a₂` of the slow part at `(α, x)`. -/
def u0j (D : SlowData) (α x : ℝ) (j : ℕ) : ℝ := iteratedDeriv j (u0 D α) x

/-- The box predicate of one zone at `x`. -/
def ZoneBox (e0 e1 α ω0 ω1 : ℝ) : Prop := |α| ≤ 2.5e-4 ∧ |ω0| ≤ e0 ∧ |ω1| ≤ e1

/-- The three coefficient sups on one zone `[x₀, x₁]` with `w`-box `e₀(x)`, `e₁`. -/
def CoefSup (S : Shrinker) (D : SlowData) (x0 x1 : ℝ) (e0 : ℝ → ℝ) (e1 cS caS cbS : ℝ) : Prop :=
  ∀ x ∈ Icc x0 x1, ∀ α ω0 ω1, ZoneBox (e0 x) e1 α ω0 ω1 →
    |cQ (S.k x) (u0j D α x 0 + ω0) (u0j D α x 1 + ω1)| ≤ cS ∧
    |cA (S.k x) (S.m x) (u0j D α x 0 + ω0) (u0j D α x 1 + ω1) (u0j D α x 2)| ≤ caS ∧
    |cU1 (S.k x) (u0j D α x 0 + ω0) (u0j D α x 1 + ω1)| ≤ cbS

/-- Stage C2 tables at `α`-level `2.5·10⁻⁴`. -/
structure CTables (S : Shrinker) (D : SlowData) : Prop where
  /-- IR = [10.25, 16.25], box `10⁻³`.
  @cert s1spec/step3nl_v4c/v4cert/out/c2_t3d.json key=tables/0.00025/IR/sup/{c,c_a,c_b} value=(6.921919145952418e-05, 1.776851482304665e-05, 0.023534269304946072) kind=c ; constants_v4.json TQ[0.00025][IR][*] dir=up -/
  IR : CoefSup S D xIR0 xIR1 (fun _ => 1e-3) 1e-3 6.921919145952418e-05 1.776851482304665e-05 0.023534269304946072
  /-- ZA = [16.25, 34.25], box `|w′| ≤ 0.02`, `|w| ≤ 0.02` (`x < 26`) / `0.5`.
  @cert s1spec/step3nl_v4c/v4cert/out/c2_t3d.json key=tables/0.00025/ZA/sup/{c,c_a,c_b} value=(0.0019776843109866613, 4.6238196659942346e-05, 0.12625007936730986) kind=c ; constants_v4.json TQ[0.00025][ZA][*] dir=up -/
  ZA : CoefSup S D xIR1 34.25 (fun x => if x < 26 then 0.02 else 0.5) 0.02 0.0019776843109866613
    4.6238196659942346e-05 0.12625007936730986
  /-- ZB = [34.25, 60], box `|w| ≤ 0.5`, `|w′| ≤ 0.02`.
  @cert s1spec/step3nl_v4c/v4cert/out/c2_t3d.json key=tables/0.00025/ZB/sup/{c,c_a,c_b} value=(0.0033654761100478945, 6.164049716517186e-05, 0.1651209793053568) kind=c ; constants_v4.json TQ[0.00025][ZB][*] dir=up -/
  ZB : CoefSup S D 34.25 xOR1 (fun _ => 0.5) 0.02 0.0033654761100478945 6.164049716517186e-05 0.1651209793053568

end CWFlow.Hairclip.K6.NumK6
