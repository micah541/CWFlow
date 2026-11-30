import CWFlow.Hairclip.ModM.NlPairDefs

/-!
# Unit M stage 2 (M-S2): `Num.Nl` (G-g fields), the two Lean obligations, the reduction statement

DESIGN: `writeup/lean_wp/UNITM_S2/UNITM_S2_REPORT.md` §DESIGN. All objects are those of `NlPairDefs.lean`.

* **`NumNl`** (certified numeric hypotheses, not proved in Lean): fixed-function facts about `S`, `D` and the true
  `H`, over the `α`-ball `|α| ≤ 5·10⁻⁴` (and the jet box `|z₀|, |z₁| ≤ 0.02` for the remainder families). Certificate:
  `step3nl_v4c/agent_mod/ibp/ibp_run.py` (n8), literals the tagged `ModC` fields (`Const.lean`). G1 replay
  (`UNITM_S2/tools/g1_replay.py`): every node below its literal, reproduces the pinned JSON bit for bit.
  - `lin i`, `off`: `∫_core Λ_i²/ρ ≤ (m_iα)²`, `|∫_core Λ_aΛ_b/ρ| ≤ off·α²` (`m_i`, `offdiag_ab`: `Σ W|κ_i|²`,
    `Σ W|κ_a||κ_b|`, `κ = ∂_αΛ/ρ` on the ball, mean value in `α`), plus the integrability of `Λ_i`, `Λ_i²/ρ`;
  - `sl i`: `∫_strip |Λ_i| ≤ sl_i|α|` (`L1k_strip_i`);
  - `gq i`: `|γ^i_kl(x)| ≤ gq^i_kl ρ(x)` on the core (`core.gam`, a sup over the boxes);
  - `mc i`: the remainder families on the core, `|t_s| ≤ M ρ(x)` on the jet box (`core.M1..M3`);
  - `sg i`, `sm i`: the strip `L¹` versions (`strip_L1`), the remainder ones through a majorant `K`.
* **`NlIBP`** (Lean obligation M6b): the integration by parts `Ψ_i-pairing of N(w) = ∫wΛ_i + ∫QR_i(w, w′, w″)`
  on `[0, x_χ₁]` (boundary terms: tip parity, `χ` flat at `x_χ₁`).
* **`QRAlg`** (Lean obligation M6c): `QR` is quadratic in `z₂` (the `w″³` cancellation), vanishes to second order at
  `z = 0`, and its slices are smooth on the jet box (`al ≠ 0` there).
* **`nlPair_reduction_statement`**: `NumNl ∧ NlIBP ∧ QRAlg → NlPair` (unit M6a).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

variable (S : Shrinker) (D : SlowData)

/-! ### Shapes of the fields -/

/-- `f` integrable on `[a, b]` and `∫ₐᵇ |f| ≤ c`. -/
def L1le (f : ℝ → ℝ) (a b c : ℝ) : Prop :=
  IntervalIntegrable f volume a b ∧ ∫ x in a..b, |f x| ≤ c

/-- The linear field of one component: `Λ`, `Λ²/ρ` integrable on the core and `∫_core Λ²/ρ ≤ (mα)²`. -/
def LinL2 (Ψ : ℝ → ℝ) (α mI : ℝ) : Prop :=
  IntervalIntegrable (Lam S D Ψ α) volume 0 S.xChi0 ∧
    IntervalIntegrable (fun x => Lam S D Ψ α x ^ 2 / rho x) volume 0 S.xChi0 ∧
    ∫ x in (0 : ℝ)..S.xChi0, Lam S D Ψ α x ^ 2 / rho x ≤ (mI * α) ^ 2

/-- Pointwise bounds of the six Taylor coefficients at `x` (scale `c·ρ(x)` on the core). -/
def GamPt (Ψ : ℝ → ℝ) (α x c00 c01 c11 c02 c12 c22 : ℝ) : Prop :=
  |gam00 S D Ψ α x| ≤ c00 ∧ |gam01 S D Ψ α x| ≤ c01 ∧ |gam11 S D Ψ α x| ≤ c11 ∧
    |gam02 S D Ψ α x| ≤ c02 ∧ |gam12 S D Ψ α x| ≤ c12 ∧ |gam22 S D Ψ α x| ≤ c22

/-- The remainder families at `x` on the jet box `|z₀|, |z₁| ≤ 0.02`. -/
def RemBox (Ψ : ℝ → ℝ) (α x M1 M2 M3 : ℝ) : Prop :=
  ∀ z0 z1 : ℝ, |z0| ≤ 0.02 → |z1| ≤ 0.02 →
    (∀ s ≤ 3, |tq3 S D Ψ s α x z0 z1| ≤ M3) ∧ (∀ s ≤ 2, |tq2 S D Ψ s α x z0 z1| ≤ M2) ∧
      ∀ s ≤ 1, |tq1 S D Ψ s α x z0 z1| ≤ M1

/-- The strip `L¹` bounds of the six Taylor coefficients. -/
def GamL1 (Ψ : ℝ → ℝ) (α c00 c01 c11 c02 c12 c22 : ℝ) : Prop :=
  L1le (gam00 S D Ψ α) S.xChi0 S.xChi1 c00 ∧ L1le (gam01 S D Ψ α) S.xChi0 S.xChi1 c01 ∧
    L1le (gam11 S D Ψ α) S.xChi0 S.xChi1 c11 ∧ L1le (gam02 S D Ψ α) S.xChi0 S.xChi1 c02 ∧
    L1le (gam12 S D Ψ α) S.xChi0 S.xChi1 c12 ∧ L1le (gam22 S D Ψ α) S.xChi0 S.xChi1 c22

/-- The strip `L¹` bound of the remainder families, through majorants `K₁, K₂, K₃` (`Σ_box W·sup`). -/
def RemL1 (Ψ : ℝ → ℝ) (α M1 M2 M3 : ℝ) : Prop :=
  ∃ K1 K2 K3 : ℝ → ℝ, L1le K1 S.xChi0 S.xChi1 M1 ∧ L1le K2 S.xChi0 S.xChi1 M2 ∧ L1le K3 S.xChi0 S.xChi1 M3 ∧
    ∀ x ∈ Icc S.xChi0 S.xChi1, RemBox S D Ψ α x (K1 x) (K2 x) (K3 x)

/-! ### `Num.Nl` -/

/-- **`Num.Nl`: the G-g fields** (certified numeric hypotheses; DESIGN §2 of `UNITM_S2_REPORT.md`). Fixed functions
of `S`, `D` (`Ψ_i = PsiI S D i` uses the true `H`), for every `|α| ≤ 5·10⁻⁴`. -/
structure NumNl (C : ModC) : Prop where
  lin0 : ∀ α : ℝ, |α| ≤ 5e-4 → LinL2 S D (PsiI S D 0) α C.mI0
  lin1 : ∀ α : ℝ, |α| ≤ 5e-4 → LinL2 S D (PsiI S D 1) α C.mI1
  lin2 : ∀ α : ℝ, |α| ≤ 5e-4 → LinL2 S D (PsiI S D 2) α C.mI2
  off : ∀ α : ℝ, |α| ≤ 5e-4 →
    IntervalIntegrable (fun x => Lam S D (PsiI S D 0) α x * Lam S D (PsiI S D 1) α x / rho x) volume 0 S.xChi0 ∧
      |∫ x in (0 : ℝ)..S.xChi0, Lam S D (PsiI S D 0) α x * Lam S D (PsiI S D 1) α x / rho x| ≤ C.offab * α ^ 2
  sl0 : ∀ α : ℝ, |α| ≤ 5e-4 → L1le (Lam S D (PsiI S D 0) α) S.xChi0 S.xChi1 (C.sl0 * |α|)
  sl1 : ∀ α : ℝ, |α| ≤ 5e-4 → L1le (Lam S D (PsiI S D 1) α) S.xChi0 S.xChi1 (C.sl1 * |α|)
  sl2 : ∀ α : ℝ, |α| ≤ 5e-4 → L1le (Lam S D (PsiI S D 2) α) S.xChi0 S.xChi1 (C.sl2 * |α|)
  gq0 : ∀ α : ℝ, |α| ≤ 5e-4 → ∀ x ∈ Icc (0 : ℝ) S.xChi0, GamPt S D (PsiI S D 0) α x
    (C.gq0_00 * rho x) (C.gq0_01 * rho x) (C.gq0_11 * rho x) (C.gq0_02 * rho x) (C.gq0_12 * rho x) (C.gq0_22 * rho x)
  gq1 : ∀ α : ℝ, |α| ≤ 5e-4 → ∀ x ∈ Icc (0 : ℝ) S.xChi0, GamPt S D (PsiI S D 1) α x
    (C.gq1_00 * rho x) (C.gq1_01 * rho x) (C.gq1_11 * rho x) (C.gq1_02 * rho x) (C.gq1_12 * rho x) (C.gq1_22 * rho x)
  gq2 : ∀ α : ℝ, |α| ≤ 5e-4 → ∀ x ∈ Icc (0 : ℝ) S.xChi0, GamPt S D (PsiI S D 2) α x
    (C.gq2_00 * rho x) (C.gq2_01 * rho x) (C.gq2_11 * rho x) (C.gq2_02 * rho x) (C.gq2_12 * rho x) (C.gq2_22 * rho x)
  mc0 : ∀ α : ℝ, |α| ≤ 5e-4 → ∀ x ∈ Icc (0 : ℝ) S.xChi0,
    RemBox S D (PsiI S D 0) α x (C.Mc0_1 * rho x) (C.Mc0_2 * rho x) (C.Mc0_3 * rho x)
  mc1 : ∀ α : ℝ, |α| ≤ 5e-4 → ∀ x ∈ Icc (0 : ℝ) S.xChi0,
    RemBox S D (PsiI S D 1) α x (C.Mc1_1 * rho x) (C.Mc1_2 * rho x) (C.Mc1_3 * rho x)
  mc2 : ∀ α : ℝ, |α| ≤ 5e-4 → ∀ x ∈ Icc (0 : ℝ) S.xChi0,
    RemBox S D (PsiI S D 2) α x (C.Mc2_1 * rho x) (C.Mc2_2 * rho x) (C.Mc2_3 * rho x)
  sg0 : ∀ α : ℝ, |α| ≤ 5e-4 → GamL1 S D (PsiI S D 0) α C.sg0_00 C.sg0_01 C.sg0_11 C.sg0_02 C.sg0_12 C.sg0_22
  sg1 : ∀ α : ℝ, |α| ≤ 5e-4 → GamL1 S D (PsiI S D 1) α C.sg1_00 C.sg1_01 C.sg1_11 C.sg1_02 C.sg1_12 C.sg1_22
  sg2 : ∀ α : ℝ, |α| ≤ 5e-4 → GamL1 S D (PsiI S D 2) α C.sg2_00 C.sg2_01 C.sg2_11 C.sg2_02 C.sg2_12 C.sg2_22
  sm0 : ∀ α : ℝ, |α| ≤ 5e-4 → RemL1 S D (PsiI S D 0) α C.sM0_1 C.sM0_2 C.sM0_3
  sm1 : ∀ α : ℝ, |α| ≤ 5e-4 → RemL1 S D (PsiI S D 1) α C.sM1_1 C.sM1_2 C.sM1_3
  sm2 : ∀ α : ℝ, |α| ≤ 5e-4 → RemL1 S D (PsiI S D 2) α C.sM2_1 C.sM2_2 C.sM2_3

/-! ### The two Lean obligations -/

/-- The `i`-th dual pairing `Ψ_i` of `Core` (`Σ_j H_ij⟨χN(w), f_j⟩_ρ`) at the state. -/
def PsiPair (i : Fin 3) (α : ℝ) (w : ℝ → ℝ) : ℝ :=
  let v := gvOf S D (0, 0, 0)
  let m := msOf S D α 0 0 0 w 0 0 0 0
  match i with
  | 0 => Psi0 v m
  | 1 => Psi1 v m
  | 2 => Psi2 v m

/-- **M6b, the integration by parts** (`ibp_sym.py`: `Y₀Lin = w₀Λ + D_x(B_lin)`, `Y₀R = QR + D_x(B_q)`; boundary terms
vanish at `x = 0` by parity and at `x_χ₁` because `χ, χ′, χ″, χ‴` vanish there): for the states of `NlPair`,
`Ψ_i-pairing = ∫₀^{x_χ₁} wΛ_i + ∫₀^{x_χ₁} QR_i(x; w, w′, w″)`, both integrands integrable. -/
def NlIBP (B : Finset ℝ) : Prop :=
  ∀ (α : ℝ) (w : ℝ → ℝ) (S0 S1 S2 S3 : ℝ), EIReg D B w → E02Tip w → Constraints S D w →
    NlBox S α w S0 S1 S2 S3 → ∀ i : Fin 3,
      IntervalIntegrable (fun x => w x * Lam S D (PsiI S D i) α x) volume 0 S.xChi1 ∧
      IntervalIntegrable (fun x => QR S D (PsiI S D i) α x (w x) (deriv w x) (iteratedDeriv 2 w x)) volume 0 S.xChi1 ∧
      PsiPair S D i α w = (∫ x in (0 : ℝ)..S.xChi1, w x * Lam S D (PsiI S D i) α x)
        + ∫ x in (0 : ℝ)..S.xChi1, QR S D (PsiI S D i) α x (w x) (deriv w x) (iteratedDeriv 2 w x)

/-- **M6c, the algebra of `QR`** at one `x` of `[0, x_χ₁]`, for `|α| ≤ 5·10⁻⁴` (with `ε = 1/40` of room around the
jet box): (shape) `QR = Q₀ + Q₁z₂ + Q₂z₂²`; (vanish) `Q₀(0) = ∂_{z₀}Q₀(0) = ∂_{z₁}Q₀(0) = Q₁(0) = 0`; (smooth) the
slices used by the two-step Taylor expansion are smooth on `(−1/40, 1/40)`. -/
structure QRAt (Ψ : ℝ → ℝ) (α x : ℝ) : Prop where
  shape : ∀ z0 z1 z2 : ℝ, |z0| ≤ 0.02 → |z1| ≤ 0.02 →
    QR S D Ψ α x z0 z1 z2 = Q0 S D Ψ α x z0 z1 + Q1 S D Ψ α x z0 z1 * z2 + Q2 S D Ψ α x z0 z1 * z2 ^ 2
  v0 : Q0 S D Ψ α x 0 0 = 0
  v1 : pd2 (Q0 S D Ψ α x) 1 0 0 0 = 0
  v2 : pd2 (Q0 S D Ψ α x) 0 1 0 0 = 0
  v3 : Q1 S D Ψ α x 0 0 = 0
  s0 : ∀ z0 ∈ Ioo (-(1 / 40) : ℝ) (1 / 40), ContDiffOn ℝ 3 (fun t => Q0 S D Ψ α x z0 t) (Ioo (-(1 / 40)) (1 / 40))
  s0j : ∀ j ≤ 3, ContDiffOn ℝ (3 - j : ℕ) (fun s => iteratedDeriv j (fun t => Q0 S D Ψ α x s t) 0) (Ioo (-(1 / 40)) (1 / 40))
  s1 : ∀ z0 ∈ Ioo (-(1 / 40) : ℝ) (1 / 40), ContDiffOn ℝ 2 (fun t => Q1 S D Ψ α x z0 t) (Ioo (-(1 / 40)) (1 / 40))
  s1j : ∀ j ≤ 2, ContDiffOn ℝ (2 - j : ℕ) (fun s => iteratedDeriv j (fun t => Q1 S D Ψ α x s t) 0) (Ioo (-(1 / 40)) (1 / 40))
  s2 : ∀ z0 ∈ Ioo (-(1 / 40) : ℝ) (1 / 40), ContDiffOn ℝ 1 (fun t => Q2 S D Ψ α x z0 t) (Ioo (-(1 / 40)) (1 / 40))
  s2j : ∀ j ≤ 1, ContDiffOn ℝ (1 - j : ℕ) (fun s => iteratedDeriv j (fun t => Q2 S D Ψ α x s t) 0) (Ioo (-(1 / 40)) (1 / 40))

/-- `QRAt` for the three dual test functions on `[0, x_χ₁]`. -/
def QRAlg : Prop :=
  ∀ (i : Fin 3) (α : ℝ), |α| ≤ 5e-4 → ∀ x ∈ Icc (0 : ℝ) S.xChi1, QRAt S D (PsiI S D i) α x

/-! ### The reduction (unit M6a) -/

/-- **M6a target**: the stage-1 interface `NlPair` from `Num.Nl` and the two Lean obligations (and the tip box,
which `ModHyp` carries), and `0 ≤ C.mI2` (review RM2 R-1: `NlPairV` bounds `|λ₂|` by `C.mI2·|α|A`, and `LinL2`
only sees `(mI·α)²`; true at `modC`, `mI2 = 4.48…`; added by UNITM_M6, the weakest of the two options). -/
def nlPair_reduction_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (C : ModC) (B : Finset ℝ), -2.25 ≤ S.sigmaTip → S.sigmaTip ≤ -2.249 →
    0 ≤ C.mI2 → NumNl S D C → NlIBP S D B → QRAlg S D → NlPair S D C B

end CWFlow.Hairclip.ModM
