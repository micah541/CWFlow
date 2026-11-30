import CWFlow.Hairclip.ModM.Statement

/-!
# Unit M stage 2 (M-S2): the `NlPair` data, defined through derivatives

DESIGN: `writeup/lean_wp/UNITM_S2/UNITM_S2_REPORT.md` §DESIGN. Certificate: `step3nl_v4c/agent_mod/ibp/` (`ibp_sym.py`
derivation, `ibp_gen.py` = its arb code, `ibp_run.py` the box loop, `MOD_IBP.md`). Gate G1: `UNITM_S2/tools/g1_defs.py`
(these definitions, transcribed into sympy with `diff` of applied functions, against `ibp_gen.py` on random states) and
`UNITM_S2/tools/g1_replay.py` (the numeric nodes against the `modC` literals).

Nothing here is an expanded formula: every object is built from the Lean graph operator `GraphOp.Fgr`, partial
derivatives of its slices (`deriv` in one jet slot) and `deriv`/`iteratedDeriv` in `x`.

* jet level: `FgrV` (`Fgr` on a jet vector), `dF i U` (the partial derivative in slot `i`);
* along `x`, for the background `u₀ = αψ̂₃ + α²ĥ₂` and a test function `Ψ`:
  `aV` (jets of `u₀`), `Rr` (the second-order Taylor remainder of `F` in the slots `u₀, u₁, u₂`, `u₃, u₄` frozen),
  `D4f`, `D3f` (`c₄(a+z) − c₄(a)`, `c₃(a+z) − c₃(a)` with `c₄ = ∂_{u₄}F`, `c₃ = ∂_{u₃}F`),
  `Th` (`Θ = ΨD₃ − D_x(ΨD₄)`, total derivative at fixed jet variables), `Pq` (`P = ∫₀^{z₂} Θ`, affine `Θ`),
  `Pex` (`D_xP − Θz₃`), **`QR = ΨR_rest − Pex`** (the integrated-by-parts quadratic density, free of `w‴, w⁗`);
* the Taylor data of `QR` at `z = 0` (`gam*`), its `z₂`-coefficients `Q0, Q1, Q2` and their mixed partials
  (`tq3 s`, `tq2 s`, `tq1 s`: the remainder families `t3_s, t2_s, t1_s` of `ibp_codegen.py`);
* the linear part: `dCf i = ∂_iF(a) − ∂_iF(0)` (`∂F(0) = L`), **`Lam Ψ = Σᵢ (−1)ⁱ (dC_i Ψ)⁽ⁱ⁾`**;
* the dual test functions `PsiH h = ρχ(h₀f₁ + h₁f₂ + h₂f₃)` and `PsiI i` (the row `i` of the true `H`).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

/-! ### Jet level -/

/-- `F` on a jet vector `U = (u₀, …, u₄)`. -/
def FgrV (k m p q : ℝ) (U : Fin 5 → ℝ) : ℝ := Fgr k m p q (U 0) (U 1) (U 2) (U 3) (U 4)

/-- `∂_{u_i}F(U)`: the derivative of the slice `t ↦ F(U + t eᵢ)` at `t = 0`. -/
def dF (i : Fin 5) (k m p q : ℝ) (U : Fin 5 → ℝ) : ℝ :=
  deriv (fun t => FgrV k m p q (Function.update U i (U i + t))) 0

/-- The jet vector `a + (z₀, z₁, z₂, 0, 0)`. -/
def shift3 (U : Fin 5 → ℝ) (z0 z1 z2 : ℝ) : Fin 5 → ℝ := ![U 0 + z0, U 1 + z1, U 2 + z2, U 3, U 4]

/-! ### Along `x` -/

variable (S : Shrinker) (D : SlowData)

/-- The jets `u₀^{(j)}(x)`, `j ≤ 4`, of the background `u₀ = αψ̂₃ + α²ĥ₂`. -/
def aV (α x : ℝ) : Fin 5 → ℝ := fun j => iteratedDeriv j (u0 D α) x

/-- `F` at the profile of `x` (`k, m, p, q` of `S`). -/
def FX (x : ℝ) (U : Fin 5 → ℝ) : ℝ := FgrV (S.k x) (S.m x) (S.p x) (S.q x) U

/-- `∂_{u_i}F` at the profile of `x`. -/
def dFX (i : Fin 5) (x : ℝ) (U : Fin 5 → ℝ) : ℝ := dF i (S.k x) (S.m x) (S.p x) (S.q x) U

/-- `R_rest(x; z) = F(a + (z₀,z₁,z₂,0,0)) − F(a) − Σ_{i≤2} z_i ∂_iF(a)`, `a = aV α x`. -/
def Rr (α x z0 z1 z2 : ℝ) : ℝ :=
  FX S x (shift3 (aV D α x) z0 z1 z2) - FX S x (aV D α x)
    - (z0 * dFX S 0 x (aV D α x) + z1 * dFX S 1 x (aV D α x) + z2 * dFX S 2 x (aV D α x))

/-- `D₄(x; z₀, z₁) = c₄(a + z) − c₄(a)`, `c₄ = ∂_{u₄}F`. -/
def D4f (α x z0 z1 : ℝ) : ℝ := dFX S 4 x (shift3 (aV D α x) z0 z1 0) - dFX S 4 x (aV D α x)

/-- `D₃(x; z₀, z₁, z₂) = c₃(a + z) − c₃(a)`, `c₃ = ∂_{u₃}F`. -/
def D3f (α x z0 z1 z2 : ℝ) : ℝ := dFX S 3 x (shift3 (aV D α x) z0 z1 z2) - dFX S 3 x (aV D α x)

/-- `Ψ D₄` as a function of `(x, z₀, z₁)`. -/
def YD4 (Ψ : ℝ → ℝ) (α x z0 z1 : ℝ) : ℝ := Ψ x * D4f S D α x z0 z1

/-- `Θ = ΨD₃ − D_x(ΨD₄)`, `D_x = ∂_x + z₁∂_{z₀} + z₂∂_{z₁}` (the total derivative at the jet `z`). -/
def Th (Ψ : ℝ → ℝ) (α x z0 z1 z2 : ℝ) : ℝ :=
  Ψ x * D3f S D α x z0 z1 z2
    - (deriv (fun y => YD4 S D Ψ α y z0 z1) x + deriv (fun t => YD4 S D Ψ α x t z1) z0 * z1
      + deriv (fun t => YD4 S D Ψ α x z0 t) z1 * z2)

/-- `P = ∫₀^{z₂} Θ`, written with the affine form of `Θ` in `z₂` (`Θ(z₂) = Θ(0) + (Θ(1) − Θ(0))z₂`). -/
def Pq (Ψ : ℝ → ℝ) (α x z0 z1 z2 : ℝ) : ℝ :=
  Th S D Ψ α x z0 z1 0 * z2 + (Th S D Ψ α x z0 z1 1 - Th S D Ψ α x z0 z1 0) * z2 ^ 2 / 2

/-- `P_ex = D_x P − Θ z₃ = ∂_xP + z₁∂_{z₀}P + z₂∂_{z₁}P` (`∂_{z₂}P = Θ`). -/
def Pex (Ψ : ℝ → ℝ) (α x z0 z1 z2 : ℝ) : ℝ :=
  deriv (fun y => Pq S D Ψ α y z0 z1 z2) x + deriv (fun t => Pq S D Ψ α x t z1 z2) z0 * z1
    + deriv (fun t => Pq S D Ψ α x z0 t z2) z1 * z2

/-- **`QR = ΨR_rest − P_ex`** (`ibp_sym.py`: `QR`), the quadratic density after the integration by parts. -/
def QR (Ψ : ℝ → ℝ) (α x z0 z1 z2 : ℝ) : ℝ := Ψ x * Rr S D α x z0 z1 z2 - Pex S D Ψ α x z0 z1 z2

/-- `Q₀ = QR|_{z₂=0}`. -/
def Q0 (Ψ : ℝ → ℝ) (α x z0 z1 : ℝ) : ℝ := QR S D Ψ α x z0 z1 0
/-- `Q₁ = ∂_{z₂}QR|_{z₂=0}`. -/
def Q1 (Ψ : ℝ → ℝ) (α x z0 z1 : ℝ) : ℝ := deriv (fun t => QR S D Ψ α x z0 z1 t) 0
/-- `Q₂ = ½∂²_{z₂}QR|_{z₂=0}`. -/
def Q2 (Ψ : ℝ → ℝ) (α x z0 z1 : ℝ) : ℝ := iteratedDeriv 2 (fun t => QR S D Ψ α x z0 z1 t) 0 / 2

/-- Mixed partial `∂^i_{z₀}∂^j_{z₁} f` at `(z₀, z₁)`. -/
def pd2 (f : ℝ → ℝ → ℝ) (i j : ℕ) (z0 z1 : ℝ) : ℝ :=
  iteratedDeriv i (fun s => iteratedDeriv j (fun t => f s t) z1) z0

/-- The six Taylor coefficients of `QR` at `z = 0` (`ibp_codegen.py` `c{kl}`, contracted with `Ψ, Ψ′, Ψ″`). -/
def gam00 (Ψ : ℝ → ℝ) (α x : ℝ) : ℝ := pd2 (Q0 S D Ψ α x) 2 0 0 0 / 2
/-- `γ₀₁`. -/
def gam01 (Ψ : ℝ → ℝ) (α x : ℝ) : ℝ := pd2 (Q0 S D Ψ α x) 1 1 0 0
/-- `γ₁₁`. -/
def gam11 (Ψ : ℝ → ℝ) (α x : ℝ) : ℝ := pd2 (Q0 S D Ψ α x) 0 2 0 0 / 2
/-- `γ₀₂`. -/
def gam02 (Ψ : ℝ → ℝ) (α x : ℝ) : ℝ := pd2 (Q1 S D Ψ α x) 1 0 0 0
/-- `γ₁₂`. -/
def gam12 (Ψ : ℝ → ℝ) (α x : ℝ) : ℝ := pd2 (Q1 S D Ψ α x) 0 1 0 0
/-- `γ₂₂`. -/
def gam22 (Ψ : ℝ → ℝ) (α x : ℝ) : ℝ := Q2 S D Ψ α x 0 0

/-- The remainder families: `t3_s = ∂^{3−s}_{z₀}∂^s_{z₁}Q₀` (`s ≤ 3`). -/
def tq3 (Ψ : ℝ → ℝ) (s : ℕ) (α x z0 z1 : ℝ) : ℝ := pd2 (Q0 S D Ψ α x) (3 - s) s z0 z1
/-- `t2_s = ∂^{2−s}_{z₀}∂^s_{z₁}Q₁` (`s ≤ 2`). -/
def tq2 (Ψ : ℝ → ℝ) (s : ℕ) (α x z0 z1 : ℝ) : ℝ := pd2 (Q1 S D Ψ α x) (2 - s) s z0 z1
/-- `t1_s = ∂^{1−s}_{z₀}∂^s_{z₁}Q₂` (`s ≤ 1`). -/
def tq1 (Ψ : ℝ → ℝ) (s : ℕ) (α x z0 z1 : ℝ) : ℝ := pd2 (Q2 S D Ψ α x) (1 - s) s z0 z1

/-- `dC_i = ∂_iF(a) − ∂_iF(0)` (`∂F(0)` = the coefficients of `L`). -/
def dCf (i : Fin 5) (α x : ℝ) : ℝ := dFX S i x (aV D α x) - dFX S i x 0

/-- **`Λ[Ψ] = Σ_{i≤4} (−1)ⁱ (dC_i Ψ)⁽ⁱ⁾`** (`ibp_sym.py` `Lam`): `∫ΨLin(w) = ∫wΛ` up to the flux. -/
def Lam (Ψ : ℝ → ℝ) (α x : ℝ) : ℝ :=
  ∑ i : Fin 5, (-1 : ℝ) ^ (i : ℕ) * iteratedDeriv i (fun y => dCf S D i α y * Ψ y) x

/-- The dual test function `ρχ(h₀f₁ + h₁f₂ + h₂f₃)`. -/
def PsiH (h0 h1 h2 : ℝ) (x : ℝ) : ℝ := rho x * S.chi x * (h0 * f1 S x + h1 * f2 S x + h2 * D.f3 x)

/-- `Ψ_i = Σ_j H_ij ρχf_j` with the **true** `H` (rows of `HDefs` at `gvOf S D 0`; only `m, c, r, g₃₃` are read). -/
def PsiI (i : Fin 3) : ℝ → ℝ :=
  let v := gvOf S D (0, 0, 0)
  match i with
  | 0 => PsiH S D (H00 v) (H01 v) (H02 v)
  | 1 => PsiH S D (H10 v) (H11 v) (H12 v)
  | 2 => PsiH S D (H20 v) (H21 v) (ischur v)

end CWFlow.Hairclip.ModM
