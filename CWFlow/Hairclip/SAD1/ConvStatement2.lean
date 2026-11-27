import CWFlow.Hairclip.SAD1.ConvStatement
import CWFlow.Hairclip.SA.RampChartI
import CWFlow.Hairclip.K6.HairWeight

/-!
# WP-23a unit U7: the **corrected** statement of the conversion lemma A:lem:conv (G1 findings F-1 … F-6)

Records `writeup/lean_wp/G1_FIX/`. Review `writeup/lean_wp/G1_CONV/REVIEW_G1.md` (§1 findings, §3 proposal).
The old `ConvStatement.lean` is **unchanged**; its definitions `stir`, `bell`, `convBase`, `convK`, `betaK`, `convW`,
`dW`, `convD` are reused. Text `SA:179–186` (`lemmaU/bulk/fix27_texts_v44/lemmaS_A_v44.tex`).

Changes against `ConvRampStatement` (REVIEW_G1 §1):

* **F-1.** `ContDiffOn ℝ ∞ (B.w D τ) (Ioo xIR0 xOR1)` (false for `α ≠ 0`: `ψ̂₃, ĥ₂` are only `C⁴`) is replaced by
  `ContDiffOn ℝ 4 (B.w D τ) (Icc xIR0 xOR1)`; it is dischargeable from `SAHyp.u_smooth` and `SlowData.psi3_contDiff`,
  `SlowData.h2_contDiff` (`w_contDiffOn_of_SAHyp`). The `dProf` hypothesis is **dropped**: `dProf D α ∈ C³` on `y > 0`
  is the lemma `dProf_contDiffOn` (from `SlowData.psi3_contDiff`, `SlowData.h2_contDiff`).
* **F-2.** The closed interval makes the `VSq` integrands integrable (`vSq_integrand_intervalIntegrable`, `m ≤ 3`), so
  `VSq` is no junk `0`.
* **F-3.** `RampChart` → `RampChartI` (`SA/RampChartI.lean`: integrability of `W χ_k²` inside the existential).
* **F-5.** The table hypothesis is required for `m ≤ k` only (the chain's tables have the keys `STIR[k]`).
* **F-4.** The proof goes through the shift-parametric core `ConvCoreStatement`: functions of `σ`, `x = σ + c`, the
  table weight at `Y + ct`, the chart witness with its bounds and the F-3 integrability as explicit hypotheses, `d` an
  arbitrary `C³` function with its weighted-norm bounds, the literal constants (`ρ`, `β`-bounds, `X`, `W_d`) as
  parameters. `ConvRampStatement2` is its instance `c = ct = yShift` (the Lean reading `σ_L = x − yShift`).
* **F-6.** Regularity sources named above.

**F-4: which reading each certified input supports** (REVIEW_G1 F-4; Lean reading `c = yShift`, true reading
`c = −σ_tip`, `σ_tip` enclosed in `[−2.2490776515195, −2.2490776505754]`, `δ = σ_tip + yShift ≤ 9.25·10⁻¹⁰`):

| input | where in `ConvCoreStatement` | certified for |
|---|---|---|
| tables `tab m ≥ sup F y^{2m−1}/W(y + yShift)` | `ct` | `ct = yShift` (chain `Wt`, `assembly_arb.py:53`); the same in both readings |
| sliver sups `G` (`sliver_G`, `f12_sliver`) | `c` in `ζ(σ + c)` | `c = yShift` (`X0 = 2.2490776515`); true reading: shifted sliver covered, factor `ymax^m` short by `6e-11` rel. (no pad) |
| `DProfFacts` (`b0_dprof`) | `d`, `dWv` | both (`b0_dprof` evaluates over the whole `σ_tip` ball) |
| `RampChart` literals `b22R, b32R, b33R, rhoR, XRamp` (`n1_chart`) | `ρ`, `b22`, `b32`, `b33`, `X`, `c` in the chart | **true reading `c = −σ_tip` only**; in the Lean reading they are off by up to `~6 %` of `b22R`, `b33R` [hand, REVIEW_G1 F-4] |

So `ConvRampStatement2` (Lean reading) is a correct theorem, but discharging its `RampChartI` hypothesis with the
`n1_chart` literals needs either option (a) (restate the chart in the true `σ`, use the core at `c = −σ_tip`) or
option (b) (recertify the chart bounds in the Lean reading). Main session's / Micah's call; the core serves both.
-/

open Set Real MeasureTheory intervalIntegral Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.Conv

/-! ### Field-parametric versions of the chain's formulas -/

/-- `betaK` with the three bounds as parameters (`β₂₂`, `β₃₂`, `β₃₃`; all other entries `0`). -/
def betaKg (b22 b32 b33 : ℝ) : ℕ → ℕ → ℝ
  | 2, 2 => b22
  | 3, 2 => b32
  | 3, 3 => b33
  | _, _ => 0

/-- `convW` with `ρ` and the `β`-bounds as parameters. -/
def convWg (ρ b22 b32 b33 : ℝ) (a J G : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1 + ρ) * (√(convK a J G k) + ∑ i ∈ Finset.range (k + 1), betaKg b22 b32 b33 k i * √(convK a J G i)) ^ 2

/-- `convD` with `ρ`, `W_d` and `X` as parameters. -/
def convDg (ρ : ℝ) (dWv : ℕ → ℝ) (X : Fin 4 → ℝ) (a : ℕ → ℝ) (k : Fin 4) : ℝ :=
  (1 + ρ) * (√(convBase a dWv k) + √(a 0 * X k)) ^ 2

theorem betaK_eq : betaK = betaKg b22R b32R b33R := by
  funext k i
  rcases k with _ | _ | _ | _ | k <;> rcases i with _ | _ | _ | _ | i <;> rfl

theorem convW_eq (a J G : ℕ → ℝ) (k : ℕ) : convW a J G k = convWg rhoR b22R b32R b33R a J G k := by
  rw [convW, convWg, betaK_eq]

theorem convD_eq (a : ℕ → ℝ) (k : Fin 4) : convD a k = convDg rhoR dW XRamp a k := rfl

/-! ### The chart identity with a general shift -/

/-- `ChartIdAt` (`SA/Hyp.lean`) with the shift `c` as a parameter and the functions explicit: `z = v_A(τ, ·)`,
`w = w(τ, ·)` (a function of `x`), `d` (a function of `σ`); `w′` is read at `x = σ + c`. -/
def ChartIdC (c : ℝ) (z w d : ℝ → ℝ) (W : ChartW) (σ : ℝ) : Prop :=
  14 < W.Y σ →
    sDer 0 z (Real.log (W.Y σ)) = sDer 0 (fun σ' => deriv w (σ' + c) + d σ') (Real.log σ) + W.χ 0 σ ∧
    sDer 1 z (Real.log (W.Y σ)) = sDer 1 (fun σ' => deriv w (σ' + c) + d σ') (Real.log σ) + W.χ 1 σ ∧
    sDer 2 z (Real.log (W.Y σ)) =
      sDer 2 (fun σ' => deriv w (σ' + c) + d σ') (Real.log σ) + W.χ 2 σ
        + W.β22 σ * sDer 2 (fun σ' => deriv w (σ' + c)) (Real.log σ) ∧
    sDer 3 z (Real.log (W.Y σ)) =
      sDer 3 (fun σ' => deriv w (σ' + c) + d σ') (Real.log σ) + W.χ 3 σ
        + W.β32 σ * sDer 2 (fun σ' => deriv w (σ' + c)) (Real.log σ)
        + W.β33 σ * sDer 3 (fun σ' => deriv w (σ' + c)) (Real.log σ)

/-- `ChartIdAt` is `ChartIdC` at the Lean shift `c = yShift`. -/
theorem chartIdAt_iff (D : SlowData) (B : BSData) (τ : ℝ) (W : ChartW) (σ : ℝ) :
    ChartIdAt D B τ W σ ↔ ChartIdC yShift (B.vA τ) (B.w D τ) (dProf D (B.alpha τ)) W σ := Iff.rfl

/-! ### The statements -/

/-- **The shift-parametric core of A:lem:conv** (REVIEW_G1 F-4 recommendation). Functions of `σ`, `x = σ + c`; the
table weight at the curve point `Y + ct`; the chart witness `W` with exactly the properties the proof uses (cover,
`Y′ > 0`, identity, weight transfer `m ≤ k`, `β`-bounds), the F-3 integrability and bound of `W χ_k²`; `d ∈ C³`
near the chart range with its weighted norms (`m ≤ k`); `w ∈ C⁴` on the closed `E_I` interval (F-1, F-2); the
literals `ρ`, `β`-bounds, `X`, `W_d` as parameters. Condition on `c`: `(13 + c, 29 + c) ⊆ (xIR0, xOR1)`. -/
def ConvCoreStatement : Prop :=
  ∀ (c ct ρ b22 b32 b33 : ℝ) (dWv : ℕ → ℝ) (X : Fin 4 → ℝ) (k : Fin 4) (F : ℝ → ℝ) (tab G : ℕ → ℝ) (η : ℝ)
    (z w d : ℝ → ℝ) (W : ChartW),
    xIR0 ≤ 13 + c → 29 + c ≤ xOR1 →
    (∀ y ∈ Icc (14 : ℝ) 28, 0 ≤ F y) → ContinuousOn F (Icc (14 : ℝ) 28) →
    (∀ y ∈ Icc (14 : ℝ) 28, ∀ m : ℕ, m ≤ k → F y * y ^ (2 * (m : ℤ) - 1) / wW (y + ct) ≤ tab m) →
    (∀ i : ℕ, i ≤ k → ∀ σ ∈ Icc (14 - ws19) (28 + ws19),
      |sDer i (fun σ' => (Step3.zeta (σ' + c))⁻¹) (Real.log σ) - (if i = 0 then 1 else 0)| ≤ G i) →
    (∀ y ∈ Icc (14 : ℝ) 28, ∃ σ ∈ Icc (14 - ws19) (28 + ws19), W.Y σ = y) →
    (∀ σ ∈ Icc (14 - ws19) (28 + ws19),
      HasDerivAt W.Y (W.dY σ) σ ∧ 0 < W.dY σ ∧ ChartIdC c z w d W σ ∧
      (∀ m : ℕ, m ≤ k → W.dY σ * (σ / W.Y σ) ^ (2 * m) * wW (W.Y σ + ct) / wW (σ + c) ≤ 1 + ρ) ∧
      |W.β22 σ| ≤ b22 ∧ |W.β32 σ| ≤ b32 ∧ |W.β33 σ| ≤ b33) →
    IntervalIntegrable (fun σ => wW (σ + c) * W.χ k σ ^ 2) volume (14 - ws19) (28 + ws19) →
    (∫ σ in (14 - ws19)..(28 + ws19), wW (σ + c) * W.χ k σ ^ 2) ≤ X k →
    ContDiffOn ℝ 3 d (Ioo 13 29) →
    (∀ m : ℕ, m ≤ k → (∫ σ in (14 - ws19)..(28 + ws19), wW (σ + c) * iteratedDeriv m d σ ^ 2) ≤ dWv m) →
    ContDiffOn ℝ 4 w (Icc xIR0 xOR1) → 0 < η →
    (∫ s in (Real.log 14)..(Real.log 28), F (Real.exp s) * sDer k z s ^ 2)
      ≤ (1 + η) * convWg ρ b22 b32 b33 tab (fun m => VSq w m) G k + (1 + η⁻¹) * convDg ρ dWv X tab k

set_option pp.parens true in
#print ConvCoreStatement

/-- **The conversion lemma A:lem:conv at one time `τ`, corrected** (REVIEW_G1 §3 with F-1, F-2, F-3, F-5; Lean
reading `σ = x − yShift`, see the module doc for F-4). -/
def ConvRampStatement2 : Prop :=
  ∀ (D : SlowData) (B : BSData) (τ : ℝ) (k : Fin 4) (F : ℝ → ℝ) (tab G : ℕ → ℝ) (η : ℝ),
    (∀ y ∈ Icc (14 : ℝ) 28, 0 ≤ F y) → ContinuousOn F (Icc (14 : ℝ) 28) →
    (∀ y ∈ Icc (14 : ℝ) 28, ∀ m : ℕ, m ≤ k → F y * y ^ (2 * (m : ℤ) - 1) / wW (y + yShift) ≤ tab m) →
    (∀ i : ℕ, i ≤ 3 → ∀ σ ∈ Icc (14 - ws19) (28 + ws19),
      |sDer i (fun σ' => (Step3.zeta (σ' + yShift))⁻¹) (Real.log σ) - (if i = 0 then 1 else 0)| ≤ G i) →
    RampChartI D B τ → DProfFacts D → |B.alpha τ| ≤ alpha1 →
    ContDiffOn ℝ 4 (B.w D τ) (Icc xIR0 xOR1) → 0 < η →
    (∫ s in (Real.log 14)..(Real.log 28), F (Real.exp s) * sDer k (B.vA τ) s ^ 2)
      ≤ (1 + η) * convW tab (fun m => VSq (B.w D τ) m) G k + (1 + η⁻¹) * convD tab k

set_option pp.parens true in
#print ConvRampStatement2

/-! ### F-1: the regularity facts -/

/-- `ζ ∈ C³` (the product form of `DefsCutoff.zeta`). -/
theorem conv_contDiff_zeta : ContDiff ℝ 3 Step3.zeta := by
  show ContDiff ℝ 3 fun x => smooth7 ((x - xIR0) / 6) * smooth7 ((xOR1 - x) / 3)
  exact (K6.contDiff_smooth7.comp (by fun_prop)).mul (K6.contDiff_smooth7.comp (by fun_prop))

/-- **F-1 (d).** `d(α, ·) = α(ψ̂₃′(· + yShift) − 1.3056 y^p) + α² ĥ₂′(· + yShift)` is `C³` on `y > 0`, from
`SlowData.psi3_contDiff`, `SlowData.h2_contDiff` (`C⁴`). -/
theorem dProf_contDiffOn (D : SlowData) (α : ℝ) : ContDiffOn ℝ 3 (dProf D α) (Ioi 0) := by
  have hψ : ContDiff ℝ 3 (deriv D.psi3) := (show ContDiff ℝ (3 + 1) D.psi3 from D.psi3_contDiff).deriv'
  have hh : ContDiff ℝ 3 (deriv D.h2) := (show ContDiff ℝ (3 + 1) D.h2 from D.h2_contDiff).deriv'
  have h1 : ContDiffOn ℝ 3 (fun y => deriv D.psi3 (y + yShift)) (Ioi 0) :=
    (hψ.comp (contDiff_id.add contDiff_const)).contDiffOn
  have h2 : ContDiffOn ℝ 3 (fun y => deriv D.h2 (y + yShift)) (Ioi 0) :=
    (hh.comp (contDiff_id.add contDiff_const)).contDiffOn
  have h3 : ContDiffOn ℝ 3 (fun y : ℝ => y ^ pExp) (Ioi 0) := fun y hy =>
    (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hy)).contDiffWithinAt
  show ContDiffOn ℝ 3 (fun y => α * (deriv D.psi3 (y + yShift) - cU * y ^ pExp) + α ^ 2 * deriv D.h2 (y + yShift)) _
  exact (contDiffOn_const.mul (h1.sub (contDiffOn_const.mul h3))).add (contDiffOn_const.mul h2)

/-- **F-1 (w).** Under `SAHyp`, `w(τ, ·) = u(τ, ·) − αψ̂₃ − α²ĥ₂` is `C⁴` on the closed interval `[xIR0, xOR1]`
(`SAHyp.u_smooth` on `[τ₁, τ′] × [−60, 60]`, `SlowData.psi3_contDiff`, `SlowData.h2_contDiff`). -/
theorem w_contDiffOn_of_SAHyp {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}
    (h : SAHyp S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') : ContDiffOn ℝ 4 (B.w D τ) (Icc xIR0 xOR1) := by
  have hmap : MapsTo (fun x : ℝ => (τ, x)) (Icc xIR0 xOR1) (Icc B.τ₁ τ' ×ˢ Icc (-XS) XS) := fun x hx =>
    ⟨hτ, ⟨by have := hx.1; norm_num [xIR0, XS] at this ⊢; linarith,
      by have := hx.2; norm_num [xOR1, XS] at this ⊢; linarith⟩⟩
  have hu : ContDiffOn ℝ 4 (fun x => B.u (τ, x)) (Icc xIR0 xOR1) :=
    (h.u_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn hmap).of_le (WithTop.coe_le_coe.2 le_top)
  show ContDiffOn ℝ 4 (fun x => B.u (τ, x) - B.alpha τ * D.psi3 x - B.alpha τ ^ 2 * D.h2 x) _
  exact (hu.sub (contDiffOn_const.mul D.psi3_contDiff.contDiffOn)).sub
    (contDiffOn_const.mul D.h2_contDiff.contDiffOn)

/-! ### F-2: the `VSq` integrands are integrable -/

/-- On the interior of `[a, b]`, the two-sided iterated derivative of a `Cⁿ`-on-`[a, b]` function is the
within-derivative (which is continuous on `[a, b]`). -/
theorem eqOn_iteratedDeriv_Ioo {f : ℝ → ℝ} {a b : ℝ} {n : ℕ} (hf : ContDiffOn ℝ n f (Icc a b)) {m : ℕ}
    (hm : m ≤ n) : EqOn (iteratedDeriv m f) (iteratedDerivWithin m f (Icc a b)) (Ioo a b) := by
  intro x hx
  have hN : Icc a b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  exact (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (hx.1.trans hx.2))
    ((hf.contDiffAt hN).of_le (by exact_mod_cast hm)) (Ioo_subset_Icc_self hx)).symm

/-- `v = ζ w′` agrees on `(xIR0, xOR1)` with `v̂ = ζ · (within-derivative of w on [xIR0, xOR1])`, which is `C³` on
the closed interval. -/
theorem vOf_eqOn_hat (w : ℝ → ℝ) :
    EqOn (vOf w) (fun x => Step3.zeta x * derivWithin w (Icc xIR0 xOR1) x) (Ioo xIR0 xOR1) := by
  intro x hx
  simp only [vOf]
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]

theorem vHat_contDiffOn {w : ℝ → ℝ} (hw : ContDiffOn ℝ 4 w (Icc xIR0 xOR1)) :
    ContDiffOn ℝ 3 (fun x => Step3.zeta x * derivWithin w (Icc xIR0 xOR1) x) (Icc xIR0 xOR1) :=
  conv_contDiff_zeta.contDiffOn.mul
    (hw.derivWithin (uniqueDiffOn_Icc (by norm_num [xIR0, xOR1])) (by norm_num))

/-- **F-2.** For `w ∈ C⁴` on `[xIR0, xOR1]` the integrand `W (v^{(m)})²` of `VSq w m`, `m ≤ 3`, is interval
integrable (it agrees off the two end points with a function continuous on the closed interval). -/
theorem vSq_integrand_intervalIntegrable {w : ℝ → ℝ} (hw : ContDiffOn ℝ 4 w (Icc xIR0 xOR1)) {m : ℕ}
    (hm : m ≤ 3) :
    IntervalIntegrable (fun x => wW x * iteratedDeriv m (vOf w) x ^ 2) volume xIR0 xOR1 := by
  have hab : xIR0 < xOR1 := by norm_num [xIR0, xOR1]
  set vh := fun x => Step3.zeta x * derivWithin w (Icc xIR0 xOR1) x
  have hvh : ContDiffOn ℝ 3 vh (Icc xIR0 xOR1) := vHat_contDiffOn hw
  have hc : ContinuousOn (fun x => wW x * iteratedDerivWithin m vh (Icc xIR0 xOR1) x ^ 2) (Icc xIR0 xOR1) :=
    K6.continuous_wW.continuousOn.mul
      ((hvh.continuousOn_iteratedDerivWithin (by exact_mod_cast hm) (uniqueDiffOn_Icc hab)).pow 2)
  have hI : IntegrableOn (fun x => wW x * iteratedDerivWithin m vh (Icc xIR0 xOR1) x ^ 2) (Ioo xIR0 xOR1) :=
    (hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have heq : EqOn (fun x => wW x * iteratedDeriv m (vOf w) x ^ 2)
      (fun x => wW x * iteratedDerivWithin m vh (Icc xIR0 xOR1) x ^ 2) (Ioo xIR0 xOR1) := by
    intro x hx
    have e1 := (vOf_eqOn_hat w).iteratedDeriv_of_isOpen isOpen_Ioo m hx
    have e2 := eqOn_iteratedDeriv_Ioo hvh hm hx
    show wW x * iteratedDeriv m (vOf w) x ^ 2 = _
    rw [e1]
    exact congrArg (fun t => wW x * t ^ 2) e2
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 (hI.congr_fun heq.symm measurableSet_Ioo)

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Conv.convW_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms convW_eq
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Conv.dProf_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dProf_contDiffOn
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Conv.w_contDiffOn_of_SAHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms w_contDiffOn_of_SAHyp
/--
info: 'CWFlow.Hairclip.Step3.SA.D1.Conv.vSq_integrand_intervalIntegrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms vSq_integrand_intervalIntegrable

end CWFlow.Hairclip.Step3.SA.D1.Conv
