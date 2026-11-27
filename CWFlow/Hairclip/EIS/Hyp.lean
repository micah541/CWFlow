import CWFlow.Hairclip.EIS.Expr

/-!
# WP-21-S: the hypotheses of the `E_I` lemma

`ei_lemma_v4c_v44.tex:46–60` (`ei` below): (B-a)–(B-f), (E0), (E2), (H8), (I3′), the regularity of Theorem U-1, and
the two interfaces the lemma uses without proving them: the **meaning of the base sups** (`SupHyp`) and the
**modulation bounds** `|(a, b)| ≤ AB`, `|β| ≤ BT_x + BT_c` (`ModBounds`, `ei:89, 137`).

* The boxes are stated pointwise for the true `w` (what the stage-C2 tables need, `c2_t3d.py:144–149`); the verifier
  asserts them through its sup bounds (`closure.py:83–101`, `box_assert`). WP-9's `B1cBox` (`BSMembers.lean`) is the
  bootstrap member that implies `EIBox` and `E0Box`, `E2Box`, `H8Box` (to be proved in WP-21d; `B1cBox` uses
  `derivWithin` on `[−60, 60]`, equal to `deriv` inside).
* `EIReg` is this package's minimal form of Theorem U-1 (U-1 (a), `U1_regularity_v44.tex:142–195`): `w ∈ C⁴` near
  `[0, 60]`, `C⁵` off a finite set `B` with `w⁽⁵⁾` bounded, and the same for `ψ̂₃, ĥ₂` (piecewise `C⁵`, the
  breakpoints of `agent_int/v3/c4fun.py`; `SlowData` records only `C⁴`). It is to be replaced by WP-19-S's class.
  `B` must contain `10.25, 16.25, 57, 60`, where `ζ⁗` jumps.
* `KUBox`: `|k u| < 1` on `[10.25, 60]`, the non-vanishing of `1 − ku` (`R_WP15_16` F2, `R_K6` F5). Since RC1 (fix
  E-2) it is **not** a hypothesis of the lemma: it follows from (B-b)–(B-d) (`EIBox`), the `kU` table fields
  `IR_kU`, `ZA_kU`, `ZB_kU` of `NumEIT` and `EIArith` (`KUDerive.lean`, `kuBox_of`). The same fields at `ω₀ = 0`
  give `1 − ku₀ ≠ 0` on `[10.25, 60]` (`E_A`, `E_B`, `A₁(u₀)`, `B₁(u₀)`).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EIS

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp

/-- The regularity used by the `E_I` lemma (U-1 (a), minimal form; see the module doc). -/
structure EIReg (D : SlowData) (B : Finset ℝ) (w : ℝ → ℝ) : Prop where
  w4 : ContDiffOn ℝ 4 w (Ioo (-1) 61)
  w5 : ∀ x ∈ Ioo (-1 : ℝ) 61, x ∉ B → ContDiffAt ℝ 5 w x
  w5b : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 60, x ∉ B → |iteratedDeriv 5 w x| ≤ M
  s5 : ∀ x ∈ Ioo (-1 : ℝ) 61, x ∉ B → ContDiffAt ℝ 5 D.psi3 x ∧ ContDiffAt ℝ 5 D.h2 x
  s5b : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 60, x ∉ B → |iteratedDeriv 5 D.psi3 x| ≤ M ∧ |iteratedDeriv 5 D.h2 x| ≤ M
  zB : xIR0 ∈ B ∧ xIR1 ∈ B ∧ xOR0 ∈ B ∧ xOR1 ∈ B
  /-- even class (`ei:36`): odd derivatives vanish at the tip (needed by the `ρ`-interpolation, WP-21d). -/
  even : deriv w 0 = 0 ∧ iteratedDeriv 3 w 0 = 0

/-- **The base sups** (`ei:42`): the meaning of each field of `P : EISup`. -/
structure SupHyp (w : ℝ → ℝ) (P : EISup) : Prop where
  S0r : ∀ x ∈ Icc xIR0 xIR1, |w x| ≤ P.S0r
  S1r : ∀ x ∈ Icc xIR0 xIR1, |deriv w x| ≤ P.S1r
  S2r : ∀ x ∈ Icc xIR0 xIR1, |iteratedDeriv 2 w x| ≤ P.S2r
  sI1r : ∀ x ∈ Icc xIR1 34.25, |vOf w x| ≤ P.sI1r
  sI2r : ∀ x ∈ Icc xIR1 34.25, |deriv (vOf w) x| ≤ P.sI2r
  sw16 : |w xIR1| ≤ P.sw16
  S0s : ∀ x ∈ Icc xIR1 34.25, |w x| ≤ P.S0s
  supv2 : ∀ x ∈ Icc xIR1 34.25, |iteratedDeriv 2 (vOf w) x| ≤ P.supv2
  Sall34 : ∀ x ∈ Icc (0 : ℝ) 34.25, |w x| ≤ P.Sall34

/-- **(B-a)–(B-d), (B-f)** (`ei:49–54`), pointwise. -/
structure EIBox (S : Shrinker) (α : ℝ) (w : ℝ → ℝ) : Prop where
  /-- (B-a) table level -/
  Ba : |α| ≤ 2.5e-4
  /-- (B-b) IR jet box -/
  Bb : ∀ x ∈ Icc xIR0 xIR1, |w x| ≤ 1e-3 ∧ |deriv w x| ≤ 1e-3
  /-- (B-c) -/
  Bc : ∀ x ∈ Icc xIR1 xOR1, |deriv w x| ≤ 0.02
  /-- (B-d) -/
  Bd : (∀ x ∈ Icc xIR1 26, |w x| ≤ 0.02) ∧ ∀ x ∈ Icc 26 xOR1, |w x| ≤ 1 / 2
  /-- (B-f) the modulation validity box (WP-9 `ValidityBox`: `|α| ≤ 5·10⁻⁴`, `A, W₁ ≤ 10⁻³`, strip sups `≤ 0.02`) -/
  Bf : ValidityBox S α w

/-- **(B-e)** (`ei:53`): the inputs from Lemma S(A), interface (I2): `sup|w′| ≤ S^V_0`, `sup y|w″| ≤ S^V_1` on
`[34.25, 60]`, `y = x − 2.2490776515` (`S^V_0 = 0.0153`, `S^V_1 = 0.6` in `eiC`, `run_v4c.sh`). -/
def BeBox (C : EIC) (w : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc (34.25 : ℝ) xOR1, |deriv w x| ≤ C.S0V ∧ |yOf x * iteratedDeriv 2 w x| ≤ C.S1V

/-- `|k u| < 1` on `[10.25, 60]`. Derived, not assumed (RC1 E-2): `KUDerive.lean` `kuBox_of`. -/
def KUBox (S : Shrinker) (D : SlowData) (α : ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc xIR0 xOR1, |S.k x * uOf D α w x| < 1

/-- **The modulation interface** (`ei:85–89, 137`): `|(a, b)| ≤ AB` and `|β| ≤ BT_x + BT_c`, with `N`, `P` the
norms and base sups of the state. Discharged by the modulation lemma (`agent_mod/ibp`, `final_5e-4.json`;
U-3 state form `u3_strip_form.py`) — WP-19/20, `Num.Mod`. `b` is the graph-equation parameter; only `|b|` enters. -/
def ModBounds (C : EIC) (α a b β : ℝ) (N : EINorms) (P : EISup) : Prop :=
  Real.sqrt (a ^ 2 + b ^ 2) ≤ AB C |α| N P ∧ |β| ≤ BTx C |α| N P + BTc C |α|

/-! ### Hypotheses of the E and E2 blocks (used by the verifier-form corollary, not by the lemma) -/

/-- **(E0)** (`ei:55`): `|α| ≤ 2.5·10⁻⁴`, `|w| ≤ 0.02` on `[0, 34.25]`. -/
def E0Box (α : ℝ) (w : ℝ → ℝ) : Prop := |α| ≤ 2.5e-4 ∧ ∀ x ∈ Icc (0 : ℝ) 34.25, |w x| ≤ 0.02

/-- **(E2)** (`ei:56`): `|α| ≤ 2.5·10⁻⁴`, `max(|w|, |w′|) ≤ 10⁻⁴` on `[0, 8]`. -/
def E2Box (α : ℝ) (w : ℝ → ℝ) : Prop :=
  |α| ≤ 2.5e-4 ∧ ∀ x ∈ Icc (0 : ℝ) 8, |w x| ≤ 1e-4 ∧ |deriv w x| ≤ 1e-4

/-- **(H8)** (`ei:57`): the `cubic_E0fine` box on `[16.25, 31.25]` (`|w|, |w′| ≤ 0.01`, `|α| ≤ 10⁻³`) and, for the
strip cubic term, `|α| ≤ 2.5·10⁻⁴`, `|w|, |w′|, |w″| ≤ 0.02` on `[31.25, 34.25]`. -/
def H8Box (α : ℝ) (w : ℝ → ℝ) : Prop :=
  (|α| ≤ 1e-3 ∧ ∀ x ∈ Icc xIR1 31.25, |w x| ≤ 0.01 ∧ |deriv w x| ≤ 0.01) ∧
    |α| ≤ 2.5e-4 ∧ ∀ x ∈ Icc (31.25 : ℝ) 34.25, |w x| ≤ 0.02 ∧ |deriv w x| ≤ 0.02 ∧ |iteratedDeriv 2 w x| ≤ 0.02

/-- **(I3′)** (`ei:58`), the combined outer-ramp hypothesis on a time interval `I`: for a.e. `τ ∈ I`,
`μK₀^OR + με_I K₂^OR ≤ μ(FLUX0 + ε_I FLUX2) − s + φ(τ)`, with `s > 0`, `φ ≥ 0`, `∫_σ^τ φ ≤ C′ + S′(τ − σ)`, `S′ ≤ s`.
`K0 τ`, `K2 τ` are `K₀^OR`, `K₂^OR` of the state at `τ`. This is conclusion (d) of flux lemma v2
(`flux2_lemma_v44.tex`). -/
def I3p (C : EIC) (I : Set ℝ) (K0 K2 φ : ℝ → ℝ) (s Cp Sp : ℝ) : Prop :=
  0 < s ∧ Sp ≤ s ∧ (∀ τ ∈ I, 0 ≤ φ τ) ∧
    (∀ᵐ τ ∂volume, τ ∈ I → muL * K0 τ + muL * epsI * K2 τ ≤ muL * (C.FLUX0 + epsI * C.FLUX2) - s + φ τ) ∧
    ∀ σ ∈ I, ∀ τ ∈ I, σ ≤ τ → IntervalIntegrable φ volume σ τ ∧ (∫ t in σ..τ, φ t) ≤ Cp + Sp * (τ - σ)

/-! ### Closed arithmetic used with the fields (kind a; proved by `norm_num` in WP-21a/21d) -/

/-- The closed-arithmetic facts among `EIC` entries that the lemma uses: `2·PSI1 ≤ two_PSI1`;
`kU_IR < 1` and `(1 − kU_IR)⁻¹ ≤ QUF` (`c5_constants.py:85–87`); the order `KAP_IR, KAP_Z1 ≤ KAP` is not needed
(`KAP` has its own field).
RC1 E-2: `ZA_kU < 1`, `ZB_kU < 1` (with the `kU` fields: `|ku| < 1` and `1 − ku₀ ≠ 0` on `[16.25, 60]`).
RC1 E-1: the six Hardy constants are nonnegative (the fields `hd_A0`, `hd_B0`, `hd_EA1` bound only their squares; for
`eiC` these are positive literals). -/
def EIArith (C : EIC) : Prop :=
  2 * C.PSI1 ≤ C.two_PSI1 ∧ C.IR_kU < 1 ∧ (1 - C.IR_kU)⁻¹ ≤ C.QUF ∧ C.ZA_kU < 1 ∧ C.ZB_kU < 1 ∧
    0 ≤ C.hA0 ∧ 0 ≤ C.HA0 ∧ 0 ≤ C.hB0 ∧ 0 ≤ C.HB0 ∧ 0 ≤ C.hEA1 ∧ 0 ≤ C.HEA1

end CWFlow.Hairclip.EIS
