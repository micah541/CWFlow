import CWFlow.Hairclip.SAD1.LevelAt

/-!
# WP-23a unit U7: **statement** of the conversion lemma A:lem:conv (for review gate G1; no proof here)

Design `writeup/lean_wp/WP23a_DESIGN/DESIGN_D1.md` §2.6 (`conv_ramp`), §5 R-2, §6 FC-4. Records `lean_wp/WP23a_L2/`.
Text `SA:179–186` (`lemmaU/bulk/fix27_texts_v44/lemmaS_A_v44.tex`, Lemma A:lem:conv). Chain:
`C/base_ibp/rigor/assembly_arb.py:79–87` (`convk`, `STIR`, `BELL`, `sliver_G`), `C/rigor/assembly_rep.py:95,
136–146` (`cvd`, `cvw` with the N1 chart: `RHO = 1 + ρ_meas`, `BK = {2: {2: β₂₂}, 3: {2: β₃₂, 3: β₃₃}}`,
`X = X_W`, `_a0`). `C/ = lemmaU/bulk/fix13_v37chain/t2_A/`.

**Status: statement only.** `ConvRampStatement` is a `Prop`; nothing proves it yet. Its proof (Stirling identity
`z_k = Σ_m S(k,m) y^m ∂_y^m`, change of variables `y = Y(σ)` with the weight transfer of `RampChart`, the chart
identity `ChartIdAt`, Leibniz for `w′ = (ζw′)·ζ⁻¹` on the sliver, Minkowski, Cauchy–Schwarz `(Σ S x)² ≤ Bell Σ S x²`,
and `(a + b)² ≤ (1+η)a² + (1+η⁻¹)b²`) is the next unit, after the G1 review.

Reading of the chain, term by term (fidelity table in `L2_REPORT.md` §2):

* `convBase a J k` = chain `base(k)`: `a₀J₀` at `k = 0`, `Bell_k Σ_{m=1}^k S(k,m) a_m J_m` at `k ≥ 1`. The chain's
  `a₀ = a[0] if 0 in a else a[1]/196` is the table entry `a 0` here; the instantiation supplies `a 0 := a 1 / 196`
  where the chain has no `m = 0` key (valid because `y ≥ 14`).
* `convK a J G k` = chain `convk(k, a, J, G)`: `(√b_k + Σ_{i=0}^k C(k,i) G_i √b_{k−i})²`.
* `convW` = chain `cvw` (N1): `(1 + ρ_meas)(√C_k + Σ_i β_{ki} √C_i)²`, `C_i = convK a J G i` **with the same table `a`**.
* `convD` = chain `cvd` (N1): `(1 + ρ_meas)(√(convBase a W_d k) + √(a₀ X_k))²`, `W_d = dWram`, `X_k = XRamp`
  (no sliver factor: `d` is explicit, `SA:183`).
* `tab m ≥ sup_{y ∈ [14,28]} F(y) y^{2m−1}/W(y + yShift)` (`SA:181`; the weight is at the curve point `Y = y`, which
  is what the weight transfer of `RampChart` needs).
* `G i ≥ sup |D^i(1/ζ) − δ_{i0}|` over the chart range `σ ∈ [14 − 2⁻¹⁹, 28 + 2⁻¹⁹]`, `D = σ d/dσ`, `ζ` the verifier
  cutoff at `x = σ + yShift` (`SA:183`; family F5; it vanishes where `ζ = 1`, so the certified range
  `[14 − 2⁻¹⁹, 16.25 − X₀]` is the whole content).
* `V_m² = VSq (B.w D τ) m = ∫_{10.25}^{60} W ((ζw′)^{(m)})² dx` (`DefsEnergy.lean`), `m ≤ 3`, at the one time `τ`
  (the time integration, `J₃ ≤ √(J₂J₄) + c_{1W}J₂` and the choice of `η` belong to U11).
* `η > 0` arbitrary (the chain takes `η = (t_d/(γ′t_w))^{1/2}` per term, `SA:186`).

Regularity hypotheses (to be discharged from `SAHyp` / U-1 in the proof unit): `w(τ, ·)` and `d(α, ·)` are `C^∞` on open
intervals containing the `x`- resp. `y`-ranges of the chart (`x = σ + yShift ∈ [16.249, 30.250]`).
-/

open Set Real MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.Conv

/-- Stirling numbers of the second kind `S(k, m)`, `k ≤ 3` (chain `STIR`). -/
def stir : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 1, 1 => 1
  | 2, 1 => 1
  | 2, 2 => 1
  | 3, 1 => 1
  | 3, 2 => 3
  | 3, 3 => 1
  | _, _ => 0

/-- Bell numbers `Bell_k = Σ_m S(k, m)`, `k ≤ 3` (chain `BELL`). -/
def bell : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 5
  | _ => 0

/-- Chain `base(k)`: `b₀ = a₀J₀`, `b_k = Bell_k Σ_{m=1}^k S(k,m) a_m J_m`. -/
def convBase (a J : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then a 0 * J 0 else bell k * ∑ m ∈ Finset.Icc 1 k, stir k m * a m * J m

/-- Chain `convk(k, a, J, G)` with the sliver sups `G`: `(√b_k + Σ_{i=0}^k C(k,i) G_i √b_{k−i})²`. -/
def convK (a J G : ℕ → ℝ) (k : ℕ) : ℝ :=
  (√(convBase a J k) + ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * G i * √(convBase a J (k - i))) ^ 2

/-- The chart coefficients `β_{ki}` (chain `BK`): `β₂₂`, `β₃₂`, `β₃₃`, all others `0`. -/
def betaK : ℕ → ℕ → ℝ
  | 2, 2 => b22R
  | 3, 2 => b32R
  | 3, 3 => b33R
  | _, _ => 0

/-- Chain `cvw` (N1): `(1 + ρ_meas)(√C_k + Σ_i β_{ki}√C_i)²`, `C_i = convK a J G i`. -/
def convW (a J G : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1 + rhoR) * (√(convK a J G k) + ∑ i ∈ Finset.range (k + 1), betaK k i * √(convK a J G i)) ^ 2

/-- `W_d = dWram` as a function on `ℕ` (`0` beyond `3`). -/
def dW (m : ℕ) : ℝ := if h : m < 4 then dWram ⟨m, h⟩ else 0

/-- Chain `cvd` (N1): `(1 + ρ_meas)(√(base_k(a; W_d)) + √(a₀X_k))²`. -/
def convD (a : ℕ → ℝ) (k : Fin 4) : ℝ :=
  (1 + rhoR) * (√(convBase a dW k) + √(a 0 * XRamp k)) ^ 2

/-- **The conversion lemma A:lem:conv at one time `τ`** (`SA:179–186`; design §2.6 `conv_ramp`). Statement only. -/
def ConvRampStatement : Prop :=
  ∀ (D : SlowData) (B : BSData) (τ : ℝ) (k : Fin 4) (F : ℝ → ℝ) (tab G : ℕ → ℝ) (η : ℝ),
    (∀ y ∈ Icc (14 : ℝ) 28, 0 ≤ F y) → ContinuousOn F (Icc (14 : ℝ) 28) →
    (∀ y ∈ Icc (14 : ℝ) 28, ∀ m : ℕ, m ≤ 3 → F y * y ^ (2 * (m : ℤ) - 1) / wW (y + yShift) ≤ tab m) →
    (∀ i : ℕ, i ≤ 3 → ∀ σ ∈ Icc (14 - ws19) (28 + ws19),
      |sDer i (fun σ' => (Step3.zeta (σ' + yShift))⁻¹) (Real.log σ) - (if i = 0 then 1 else 0)| ≤ G i) →
    RampChart D B τ → DProfFacts D → |B.alpha τ| ≤ alpha1 →
    ContDiffOn ℝ ∞ (B.w D τ) (Ioo xIR0 xOR1) → ContDiffOn ℝ ∞ (dProf D (B.alpha τ)) (Ioo 13 29) → 0 < η →
    (∫ s in (Real.log 14)..(Real.log 28), F (Real.exp s) * sDer k (B.vA τ) s ^ 2)
      ≤ (1 + η) * convW tab (fun m => VSq (B.w D τ) m) G k + (1 + η⁻¹) * convD tab k

set_option pp.parens true in
#print ConvRampStatement

end CWFlow.Hairclip.Step3.SA.D1.Conv
