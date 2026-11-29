import CWFlow.Hairclip.SAD1.DivAlg

/-!
# WP23b_S: the divergence-form identities (Id-j) at level 2, split by `A_i`

Design `writeup/lean_wp/WP23b_DESIGN/DESIGN_L2.md` §4 (unit S; level-2 analogue of `DivAlg.lean`). **Generated** by
`writeup/lean_wp/WP23b_S/tools/gen_divalg2.py` (the generator of `DivAlg.lean` with the filter `j = 2`) from the U0 outputs
`WP23a_U0/out/divAlg_L012.lean.txt` and `divform_L012.json` (`gen_divform.py --levels 0 1 2`, residual 0). Do not edit.

Jet symbols at one point: `e = ε` (rule `De = −4e`), `X m = Ξ^{(m)}`, `a r = A_i^{(r)}`, `z k = z_k`.
For level `j` and coefficient `A_i`, `T_j_i = −2 Ξ z_j D^j(ε(D² − 5D + 6)(A_i z_i))` (the integrand of
`−2∫Ξ z_j ∂_s^j(−ε L 𝒢)`, the `A_i` share, `𝒢 = A₂z₂ + A₁z₁ + A₀z₀`, `SA:91`), and

* `divAlg_j_i` (verbatim U0 statement): `T_j_i = Σ C_ab z_a z_b + DΦ_j_i` in scalar jets, by `ring`;
* `idAlg_j_i`: the same in indexed jets;
* `hasDerivAt_Phi_j_i`: `DΦ_j_i` is the derivative of `Φ_j_i` along any jets obeying the rules (flux identity);
* `divForm_j_i`: the integrated form `∫ T_j_i = ∫ Σ C_ab z_a z_b` on `[lo, hi]`, for jets continuous on `[lo, hi]`
  that obey the rules off a finite break set, with `Ξ_m = 0` at both ends (`K6.integral_eq_of_flux`; every monomial
  of `Φ_j_i` carries exactly one factor `Ξ_m`, asserted by the generator). Instantiated with `Cut.Xi*` (which vanish
  at `ln 14`, `ln 700`) and the jets of U1/U3 in the (D1) assembly.

The `C_ab` parenthesis is the signed table `signed_tables` of `divform_L012.json`; `Ξ₃` (`X 3`) occurs only in
`C_{j,j+1}` and never in `Φ` (U0 §6). Sympy re-checks of this generator: `WP23b_S/logs/gen_divalg2.json`.
-/

open Set MeasureTheory

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.Div


/-! ### Level 2, coefficient `A_0` -/

theorem divAlg_2_0 (X0 X1 X2 a0_0 a0_1 a0_2 a0_3 a0_4 e z0 z1 z2 z3 z4 : ℝ) :
    -192*X0*a0_0*e*z0*z2 + 256*X0*a0_0*e*z1*z2 - 124*X0*a0_0*e*z2^2 + 26*X0*a0_0*e*z2*z3 - 2*X0*a0_0*e*z2*z4 + 256*X0*a0_1*e*z0*z2 - 248*X0*a0_1*e*z1*z2 + 78*X0*a0_1*e*z2^2 - 8*X0*a0_1*e*z2*z3 - 124*X0*a0_2*e*z0*z2 + 78*X0*a0_2*e*z1*z2 - 12*X0*a0_2*e*z2^2 + 26*X0*a0_3*e*z0*z2 - 8*X0*a0_3*e*z1*z2 - 2*X0*a0_4*e*z0*z2
      = (-48*X0*a0_0*e*z0*z3 + 52*X0*a0_0*e*z1*z3 - 18*X0*a0_0*e*z2*z3 + 2*X0*a0_0*e*z3^2 + 52*X0*a0_1*e*z0*z3 - 36*X0*a0_1*e*z1*z3 + 6*X0*a0_1*e*z2*z3 - 18*X0*a0_2*e*z0*z3 + 6*X0*a0_2*e*z1*z3 + 2*X0*a0_3*e*z0*z3 - 12*X1*a0_0*e*z0*z3 + 10*X1*a0_0*e*z1*z3 - 2*X1*a0_0*e*z2*z3 + 10*X1*a0_1*e*z0*z3 - 4*X1*a0_1*e*z1*z3 - 2*X1*a0_2*e*z0*z3 - 12*X2*a0_0*e*z0*z2 + 10*X2*a0_0*e*z1*z2 - 2*X2*a0_0*e*z2^2 + 10*X2*a0_1*e*z0*z2 - 4*X2*a0_1*e*z1*z2 - 2*X2*a0_2*e*z0*z2) + (-192*X0*a0_0*e*z0*z2 + 48*X0*a0_0*e*z0*z3 + 256*X0*a0_0*e*z1*z2 - 52*X0*a0_0*e*z1*z3 - 124*X0*a0_0*e*z2^2 + 44*X0*a0_0*e*z2*z3 - 2*X0*a0_0*e*z2*z4 - 2*X0*a0_0*e*z3^2 + 256*X0*a0_1*e*z0*z2 - 52*X0*a0_1*e*z0*z3 - 248*X0*a0_1*e*z1*z2 + 36*X0*a0_1*e*z1*z3 + 78*X0*a0_1*e*z2^2 - 14*X0*a0_1*e*z2*z3 - 124*X0*a0_2*e*z0*z2 + 18*X0*a0_2*e*z0*z3 + 78*X0*a0_2*e*z1*z2 - 6*X0*a0_2*e*z1*z3 - 12*X0*a0_2*e*z2^2 + 26*X0*a0_3*e*z0*z2 - 2*X0*a0_3*e*z0*z3 - 8*X0*a0_3*e*z1*z2 - 2*X0*a0_4*e*z0*z2 + 12*X1*a0_0*e*z0*z3 - 10*X1*a0_0*e*z1*z3 + 2*X1*a0_0*e*z2*z3 - 10*X1*a0_1*e*z0*z3 + 4*X1*a0_1*e*z1*z3 + 2*X1*a0_2*e*z0*z3 + 12*X2*a0_0*e*z0*z2 - 10*X2*a0_0*e*z1*z2 + 2*X2*a0_0*e*z2^2 - 10*X2*a0_1*e*z0*z2 + 4*X2*a0_1*e*z1*z2 + 2*X2*a0_2*e*z0*z2) := by
  ring

/-- `T_2_0`: the `A_0` share of `−2Ξz_2D^2(εL𝒢)` in indexed jets. -/
def T_2_0 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  -192*(X 0)*(a 0)*e*(z 0)*(z 2) + 256*(X 0)*(a 0)*e*(z 1)*(z 2) - 124*(X 0)*(a 0)*e*(z 2)^2 + 26*(X 0)*(a 0)*e*(z 2)*(z 3) - 2*(X 0)*(a 0)*e*(z 2)*(z 4) + 256*(X 0)*(a 1)*e*(z 0)*(z 2) - 248*(X 0)*(a 1)*e*(z 1)*(z 2) + 78*(X 0)*(a 1)*e*(z 2)^2 - 8*(X 0)*(a 1)*e*(z 2)*(z 3) - 124*(X 0)*(a 2)*e*(z 0)*(z 2) + 78*(X 0)*(a 2)*e*(z 1)*(z 2) - 12*(X 0)*(a 2)*e*(z 2)^2 + 26*(X 0)*(a 3)*e*(z 0)*(z 2) - 8*(X 0)*(a 3)*e*(z 1)*(z 2) - 2*(X 0)*(a 4)*e*(z 0)*(z 2)

/-- The quadratic form `Σ C_ab z_a z_b` (signed table). -/
def CZ_2_0 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  -48*(X 0)*(a 0)*e*(z 0)*(z 3) + 52*(X 0)*(a 0)*e*(z 1)*(z 3) - 18*(X 0)*(a 0)*e*(z 2)*(z 3) + 2*(X 0)*(a 0)*e*(z 3)^2 + 52*(X 0)*(a 1)*e*(z 0)*(z 3) - 36*(X 0)*(a 1)*e*(z 1)*(z 3) + 6*(X 0)*(a 1)*e*(z 2)*(z 3) - 18*(X 0)*(a 2)*e*(z 0)*(z 3) + 6*(X 0)*(a 2)*e*(z 1)*(z 3) + 2*(X 0)*(a 3)*e*(z 0)*(z 3) - 12*(X 1)*(a 0)*e*(z 0)*(z 3) + 10*(X 1)*(a 0)*e*(z 1)*(z 3) - 2*(X 1)*(a 0)*e*(z 2)*(z 3) + 10*(X 1)*(a 1)*e*(z 0)*(z 3) - 4*(X 1)*(a 1)*e*(z 1)*(z 3) - 2*(X 1)*(a 2)*e*(z 0)*(z 3) - 12*(X 2)*(a 0)*e*(z 0)*(z 2) + 10*(X 2)*(a 0)*e*(z 1)*(z 2) - 2*(X 2)*(a 0)*e*(z 2)^2 + 10*(X 2)*(a 1)*e*(z 0)*(z 2) - 4*(X 2)*(a 1)*e*(z 1)*(z 2) - 2*(X 2)*(a 2)*e*(z 0)*(z 2)

/-- The flux `Φ_2_0`. -/
def Phi_2_0 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  48*(X 0)*(a 0)*e*(z 0)*(z 2) - 52*(X 0)*(a 0)*e*(z 1)*(z 2) + 18*(X 0)*(a 0)*e*(z 2)^2 - 2*(X 0)*(a 0)*e*(z 2)*(z 3) - 52*(X 0)*(a 1)*e*(z 0)*(z 2) + 36*(X 0)*(a 1)*e*(z 1)*(z 2) - 6*(X 0)*(a 1)*e*(z 2)^2 + 18*(X 0)*(a 2)*e*(z 0)*(z 2) - 6*(X 0)*(a 2)*e*(z 1)*(z 2) - 2*(X 0)*(a 3)*e*(z 0)*(z 2) + 12*(X 1)*(a 0)*e*(z 0)*(z 2) - 10*(X 1)*(a 0)*e*(z 1)*(z 2) + 2*(X 1)*(a 0)*e*(z 2)^2 - 10*(X 1)*(a 1)*e*(z 0)*(z 2) + 4*(X 1)*(a 1)*e*(z 1)*(z 2) + 2*(X 1)*(a 2)*e*(z 0)*(z 2)

/-- `DΦ_2_0`, expanded with the jet rules. -/
def DPhi_2_0 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  -192*(X 0)*(a 0)*e*(z 0)*(z 2) + 48*(X 0)*(a 0)*e*(z 0)*(z 3) + 256*(X 0)*(a 0)*e*(z 1)*(z 2) - 52*(X 0)*(a 0)*e*(z 1)*(z 3) - 124*(X 0)*(a 0)*e*(z 2)^2 + 44*(X 0)*(a 0)*e*(z 2)*(z 3) - 2*(X 0)*(a 0)*e*(z 2)*(z 4) - 2*(X 0)*(a 0)*e*(z 3)^2 + 256*(X 0)*(a 1)*e*(z 0)*(z 2) - 52*(X 0)*(a 1)*e*(z 0)*(z 3) - 248*(X 0)*(a 1)*e*(z 1)*(z 2) + 36*(X 0)*(a 1)*e*(z 1)*(z 3) + 78*(X 0)*(a 1)*e*(z 2)^2 - 14*(X 0)*(a 1)*e*(z 2)*(z 3) - 124*(X 0)*(a 2)*e*(z 0)*(z 2) + 18*(X 0)*(a 2)*e*(z 0)*(z 3) + 78*(X 0)*(a 2)*e*(z 1)*(z 2) - 6*(X 0)*(a 2)*e*(z 1)*(z 3) - 12*(X 0)*(a 2)*e*(z 2)^2 + 26*(X 0)*(a 3)*e*(z 0)*(z 2) - 2*(X 0)*(a 3)*e*(z 0)*(z 3) - 8*(X 0)*(a 3)*e*(z 1)*(z 2) - 2*(X 0)*(a 4)*e*(z 0)*(z 2) + 12*(X 1)*(a 0)*e*(z 0)*(z 3) - 10*(X 1)*(a 0)*e*(z 1)*(z 3) + 2*(X 1)*(a 0)*e*(z 2)*(z 3) - 10*(X 1)*(a 1)*e*(z 0)*(z 3) + 4*(X 1)*(a 1)*e*(z 1)*(z 3) + 2*(X 1)*(a 2)*e*(z 0)*(z 3) + 12*(X 2)*(a 0)*e*(z 0)*(z 2) - 10*(X 2)*(a 0)*e*(z 1)*(z 2) + 2*(X 2)*(a 0)*e*(z 2)^2 - 10*(X 2)*(a 1)*e*(z 0)*(z 2) + 4*(X 2)*(a 1)*e*(z 1)*(z 2) + 2*(X 2)*(a 2)*e*(z 0)*(z 2)

theorem idAlg_2_0 (e : ℝ) (X a z : ℕ → ℝ) : T_2_0 e X a z = CZ_2_0 e X a z + DPhi_2_0 e X a z := by
  unfold T_2_0 CZ_2_0 DPhi_2_0; ring

/-- The flux identity `d/ds Φ_2_0(jets(s)) = DΦ_2_0(jets(s))` along jets obeying the rules. -/
theorem hasDerivAt_Phi_2_0 {e : ℝ → ℝ} {X a z : ℕ → ℝ → ℝ} {s : ℝ} (he : HasDerivAt e (-4 * e s) s)
    (hX : ∀ m < 2, HasDerivAt (X m) (X (m + 1) s) s) (ha : ∀ r < 4, HasDerivAt (a r) (a (r + 1) s) s)
    (hz : ∀ k < 4, HasDerivAt (z k) (z (k + 1) s) s) :
    HasDerivAt (fun t => Phi_2_0 (e t) (fun m => X m t) (fun r => a r t) (fun k => z k t))
      (DPhi_2_0 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) s := by
  have H := (((((((((((((((((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 1) (a 2 s) s from ha 1 (by norm_num))).mul he).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (-6 : ℝ)).add
      ((((((show HasDerivAt (X 1) (X 2 s) s from hX 1 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (2 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (18 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (-52 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 1) (a 2 s) s from ha 1 (by norm_num))).mul he).mul (show HasDerivAt (z 0) (z 1 s) s from hz 0 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (-52 : ℝ))).add
      ((((((show HasDerivAt (X 1) (X 2 s) s from hX 1 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (-10 : ℝ))).add
      ((((((show HasDerivAt (X 1) (X 2 s) s from hX 1 (by norm_num)).mul (show HasDerivAt (a 1) (a 2 s) s from ha 1 (by norm_num))).mul he).mul (show HasDerivAt (z 0) (z 1 s) s from hz 0 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (-10 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 2) (a 3 s) s from ha 2 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (-6 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).mul (show HasDerivAt (z 3) (z 4 s) s from hz 3 (by norm_num))).const_mul (-2 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 3) (a 4 s) s from ha 3 (by norm_num))).mul he).mul (show HasDerivAt (z 0) (z 1 s) s from hz 0 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (-2 : ℝ))).add
      ((((((show HasDerivAt (X 1) (X 2 s) s from hX 1 (by norm_num)).mul (show HasDerivAt (a 2) (a 3 s) s from ha 2 (by norm_num))).mul he).mul (show HasDerivAt (z 0) (z 1 s) s from hz 0 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (2 : ℝ))).add
      ((((((show HasDerivAt (X 1) (X 2 s) s from hX 1 (by norm_num)).mul (show HasDerivAt (a 1) (a 2 s) s from ha 1 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (4 : ℝ))).add
      ((((((show HasDerivAt (X 1) (X 2 s) s from hX 1 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 0) (z 1 s) s from hz 0 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (12 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 2) (a 3 s) s from ha 2 (by norm_num))).mul he).mul (show HasDerivAt (z 0) (z 1 s) s from hz 0 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (18 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 1) (a 2 s) s from ha 1 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (36 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 0) (z 1 s) s from hz 0 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (48 : ℝ)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  · simp only [DPhi_2_0, Pi.mul_apply]; ring
  · simp only [Phi_2_0, Pi.add_apply, Pi.mul_apply]; ring

/-- **The integrated divergence form** `∫ T_2_0 = ∫ Σ C_ab z_a z_b` on `[lo, hi]` (flux zero at both ends). -/
theorem divForm_2_0 {e : ℝ → ℝ} {X a z : ℕ → ℝ → ℝ} {lo hi : ℝ} (hlh : lo ≤ hi) (Bk : Finset ℝ)
    (hd : ∀ s ∈ Ioo lo hi, s ∉ Bk → HasDerivAt e (-4 * e s) s ∧ (∀ m < 2, HasDerivAt (X m) (X (m + 1) s) s) ∧
      (∀ r < 4, HasDerivAt (a r) (a (r + 1) s) s) ∧ (∀ k < 4, HasDerivAt (z k) (z (k + 1) s) s))
    (hce : ContinuousOn e (Icc lo hi)) (hcX : ∀ m < 2, ContinuousOn (X m) (Icc lo hi))
    (hca : ∀ r < 4, ContinuousOn (a r) (Icc lo hi)) (hcz : ∀ k < 4, ContinuousOn (z k) (Icc lo hi))
    (hXlo : ∀ m < 2, X m lo = 0) (hXhi : ∀ m < 2, X m hi = 0)
    (hT : IntervalIntegrable (fun s => T_2_0 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) volume lo hi)
    (hC : IntervalIntegrable (fun s => CZ_2_0 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) volume lo hi) :
    ∫ s in lo..hi, T_2_0 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s) = ∫ s in lo..hi, CZ_2_0 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s) := by
  refine K6.integral_eq_of_flux hlh Bk (R := fun s => Phi_2_0 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) ?_ ?_ ?_ ?_ hT hC
  · simp only [Phi_2_0]
    have := hcX 0 (by norm_num)
    have := hcX 1 (by norm_num)
    have := hca 0 (by norm_num)
    have := hca 1 (by norm_num)
    have := hca 2 (by norm_num)
    have := hca 3 (by norm_num)
    have := hcz 0 (by norm_num)
    have := hcz 1 (by norm_num)
    have := hcz 2 (by norm_num)
    have := hcz 3 (by norm_num)
    fun_prop
  · simp only [Phi_2_0, hXlo 0 (by norm_num), hXlo 1 (by norm_num)]; ring
  · simp only [Phi_2_0, hXhi 0 (by norm_num), hXhi 1 (by norm_num)]; ring
  · intro s hs hB
    obtain ⟨he, hX, ha, hz⟩ := hd s hs hB
    refine (hasDerivAt_Phi_2_0 he hX ha hz).congr_deriv ?_
    rw [idAlg_2_0]; ring


/-! ### Level 2, coefficient `A_1` -/

theorem divAlg_2_1 (X0 X1 X2 a1_0 a1_1 a1_2 a1_3 a1_4 e z1 z2 z3 z4 z5 : ℝ) :
    -192*X0*a1_0*e*z1*z2 + 256*X0*a1_0*e*z2^2 - 124*X0*a1_0*e*z2*z3 + 26*X0*a1_0*e*z2*z4 - 2*X0*a1_0*e*z2*z5 + 256*X0*a1_1*e*z1*z2 - 248*X0*a1_1*e*z2^2 + 78*X0*a1_1*e*z2*z3 - 8*X0*a1_1*e*z2*z4 - 124*X0*a1_2*e*z1*z2 + 78*X0*a1_2*e*z2^2 - 12*X0*a1_2*e*z2*z3 + 26*X0*a1_3*e*z1*z2 - 8*X0*a1_3*e*z2^2 - 2*X0*a1_4*e*z1*z2
      = (-48*X0*a1_0*e*z1*z3 + 52*X0*a1_0*e*z2*z3 - 14*X0*a1_0*e*z3^2 + 52*X0*a1_1*e*z1*z3 - 36*X0*a1_1*e*z2*z3 + 5*X0*a1_1*e*z3^2 - 18*X0*a1_2*e*z1*z3 + 6*X0*a1_2*e*z2*z3 + 2*X0*a1_3*e*z1*z3 - 12*X1*a1_0*e*z1*z3 + 10*X1*a1_0*e*z2*z3 - 3*X1*a1_0*e*z3^2 + 10*X1*a1_1*e*z1*z3 - 4*X1*a1_1*e*z2*z3 - 2*X1*a1_2*e*z1*z3 - 12*X2*a1_0*e*z1*z2 + 10*X2*a1_0*e*z2^2 - 2*X2*a1_0*e*z2*z3 + 10*X2*a1_1*e*z1*z2 - 4*X2*a1_1*e*z2^2 - 2*X2*a1_2*e*z1*z2) + (-192*X0*a1_0*e*z1*z2 + 48*X0*a1_0*e*z1*z3 + 256*X0*a1_0*e*z2^2 - 176*X0*a1_0*e*z2*z3 + 26*X0*a1_0*e*z2*z4 - 2*X0*a1_0*e*z2*z5 + 14*X0*a1_0*e*z3^2 + 256*X0*a1_1*e*z1*z2 - 52*X0*a1_1*e*z1*z3 - 248*X0*a1_1*e*z2^2 + 114*X0*a1_1*e*z2*z3 - 8*X0*a1_1*e*z2*z4 - 5*X0*a1_1*e*z3^2 - 124*X0*a1_2*e*z1*z2 + 18*X0*a1_2*e*z1*z3 + 78*X0*a1_2*e*z2^2 - 18*X0*a1_2*e*z2*z3 + 26*X0*a1_3*e*z1*z2 - 2*X0*a1_3*e*z1*z3 - 8*X0*a1_3*e*z2^2 - 2*X0*a1_4*e*z1*z2 + 12*X1*a1_0*e*z1*z3 - 10*X1*a1_0*e*z2*z3 + 3*X1*a1_0*e*z3^2 - 10*X1*a1_1*e*z1*z3 + 4*X1*a1_1*e*z2*z3 + 2*X1*a1_2*e*z1*z3 + 12*X2*a1_0*e*z1*z2 - 10*X2*a1_0*e*z2^2 + 2*X2*a1_0*e*z2*z3 - 10*X2*a1_1*e*z1*z2 + 4*X2*a1_1*e*z2^2 + 2*X2*a1_2*e*z1*z2) := by
  ring

/-- `T_2_1`: the `A_1` share of `−2Ξz_2D^2(εL𝒢)` in indexed jets. -/
def T_2_1 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  -192*(X 0)*(a 0)*e*(z 1)*(z 2) + 256*(X 0)*(a 0)*e*(z 2)^2 - 124*(X 0)*(a 0)*e*(z 2)*(z 3) + 26*(X 0)*(a 0)*e*(z 2)*(z 4) - 2*(X 0)*(a 0)*e*(z 2)*(z 5) + 256*(X 0)*(a 1)*e*(z 1)*(z 2) - 248*(X 0)*(a 1)*e*(z 2)^2 + 78*(X 0)*(a 1)*e*(z 2)*(z 3) - 8*(X 0)*(a 1)*e*(z 2)*(z 4) - 124*(X 0)*(a 2)*e*(z 1)*(z 2) + 78*(X 0)*(a 2)*e*(z 2)^2 - 12*(X 0)*(a 2)*e*(z 2)*(z 3) + 26*(X 0)*(a 3)*e*(z 1)*(z 2) - 8*(X 0)*(a 3)*e*(z 2)^2 - 2*(X 0)*(a 4)*e*(z 1)*(z 2)

/-- The quadratic form `Σ C_ab z_a z_b` (signed table). -/
def CZ_2_1 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  -48*(X 0)*(a 0)*e*(z 1)*(z 3) + 52*(X 0)*(a 0)*e*(z 2)*(z 3) - 14*(X 0)*(a 0)*e*(z 3)^2 + 52*(X 0)*(a 1)*e*(z 1)*(z 3) - 36*(X 0)*(a 1)*e*(z 2)*(z 3) + 5*(X 0)*(a 1)*e*(z 3)^2 - 18*(X 0)*(a 2)*e*(z 1)*(z 3) + 6*(X 0)*(a 2)*e*(z 2)*(z 3) + 2*(X 0)*(a 3)*e*(z 1)*(z 3) - 12*(X 1)*(a 0)*e*(z 1)*(z 3) + 10*(X 1)*(a 0)*e*(z 2)*(z 3) - 3*(X 1)*(a 0)*e*(z 3)^2 + 10*(X 1)*(a 1)*e*(z 1)*(z 3) - 4*(X 1)*(a 1)*e*(z 2)*(z 3) - 2*(X 1)*(a 2)*e*(z 1)*(z 3) - 12*(X 2)*(a 0)*e*(z 1)*(z 2) + 10*(X 2)*(a 0)*e*(z 2)^2 - 2*(X 2)*(a 0)*e*(z 2)*(z 3) + 10*(X 2)*(a 1)*e*(z 1)*(z 2) - 4*(X 2)*(a 1)*e*(z 2)^2 - 2*(X 2)*(a 2)*e*(z 1)*(z 2)

/-- The flux `Φ_2_1`. -/
def Phi_2_1 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  48*(X 0)*(a 0)*e*(z 1)*(z 2) - 52*(X 0)*(a 0)*e*(z 2)^2 + 18*(X 0)*(a 0)*e*(z 2)*(z 3) - 2*(X 0)*(a 0)*e*(z 2)*(z 4) + (X 0)*(a 0)*e*(z 3)^2 - 52*(X 0)*(a 1)*e*(z 1)*(z 2) + 36*(X 0)*(a 1)*e*(z 2)^2 - 6*(X 0)*(a 1)*e*(z 2)*(z 3) + 18*(X 0)*(a 2)*e*(z 1)*(z 2) - 6*(X 0)*(a 2)*e*(z 2)^2 - 2*(X 0)*(a 3)*e*(z 1)*(z 2) + 12*(X 1)*(a 0)*e*(z 1)*(z 2) - 10*(X 1)*(a 0)*e*(z 2)^2 + 2*(X 1)*(a 0)*e*(z 2)*(z 3) - 10*(X 1)*(a 1)*e*(z 1)*(z 2) + 4*(X 1)*(a 1)*e*(z 2)^2 + 2*(X 1)*(a 2)*e*(z 1)*(z 2)

/-- `DΦ_2_1`, expanded with the jet rules. -/
def DPhi_2_1 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  -192*(X 0)*(a 0)*e*(z 1)*(z 2) + 48*(X 0)*(a 0)*e*(z 1)*(z 3) + 256*(X 0)*(a 0)*e*(z 2)^2 - 176*(X 0)*(a 0)*e*(z 2)*(z 3) + 26*(X 0)*(a 0)*e*(z 2)*(z 4) - 2*(X 0)*(a 0)*e*(z 2)*(z 5) + 14*(X 0)*(a 0)*e*(z 3)^2 + 256*(X 0)*(a 1)*e*(z 1)*(z 2) - 52*(X 0)*(a 1)*e*(z 1)*(z 3) - 248*(X 0)*(a 1)*e*(z 2)^2 + 114*(X 0)*(a 1)*e*(z 2)*(z 3) - 8*(X 0)*(a 1)*e*(z 2)*(z 4) - 5*(X 0)*(a 1)*e*(z 3)^2 - 124*(X 0)*(a 2)*e*(z 1)*(z 2) + 18*(X 0)*(a 2)*e*(z 1)*(z 3) + 78*(X 0)*(a 2)*e*(z 2)^2 - 18*(X 0)*(a 2)*e*(z 2)*(z 3) + 26*(X 0)*(a 3)*e*(z 1)*(z 2) - 2*(X 0)*(a 3)*e*(z 1)*(z 3) - 8*(X 0)*(a 3)*e*(z 2)^2 - 2*(X 0)*(a 4)*e*(z 1)*(z 2) + 12*(X 1)*(a 0)*e*(z 1)*(z 3) - 10*(X 1)*(a 0)*e*(z 2)*(z 3) + 3*(X 1)*(a 0)*e*(z 3)^2 - 10*(X 1)*(a 1)*e*(z 1)*(z 3) + 4*(X 1)*(a 1)*e*(z 2)*(z 3) + 2*(X 1)*(a 2)*e*(z 1)*(z 3) + 12*(X 2)*(a 0)*e*(z 1)*(z 2) - 10*(X 2)*(a 0)*e*(z 2)^2 + 2*(X 2)*(a 0)*e*(z 2)*(z 3) - 10*(X 2)*(a 1)*e*(z 1)*(z 2) + 4*(X 2)*(a 1)*e*(z 2)^2 + 2*(X 2)*(a 2)*e*(z 1)*(z 2)

theorem idAlg_2_1 (e : ℝ) (X a z : ℕ → ℝ) : T_2_1 e X a z = CZ_2_1 e X a z + DPhi_2_1 e X a z := by
  unfold T_2_1 CZ_2_1 DPhi_2_1; ring

/-- The flux identity `d/ds Φ_2_1(jets(s)) = DΦ_2_1(jets(s))` along jets obeying the rules. -/
theorem hasDerivAt_Phi_2_1 {e : ℝ → ℝ} {X a z : ℕ → ℝ → ℝ} {s : ℝ} (he : HasDerivAt e (-4 * e s) s)
    (hX : ∀ m < 2, HasDerivAt (X m) (X (m + 1) s) s) (ha : ∀ r < 4, HasDerivAt (a r) (a (r + 1) s) s)
    (hz : ∀ k < 5, HasDerivAt (z k) (z (k + 1) s) s) :
    HasDerivAt (fun t => Phi_2_1 (e t) (fun m => X m t) (fun r => a r t) (fun k => z k t))
      (DPhi_2_1 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) s := by
  have H := ((((((((((((((((((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 3) (z 4 s) s from hz 3 (by norm_num))).mul (show HasDerivAt (z 3) (z 4 s) s from hz 3 (by norm_num))).const_mul (1 : ℝ)).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (-52 : ℝ))).add
      ((((((show HasDerivAt (X 1) (X 2 s) s from hX 1 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (-10 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 2) (a 3 s) s from ha 2 (by norm_num))).mul he).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (-6 : ℝ))).add
      ((((((show HasDerivAt (X 1) (X 2 s) s from hX 1 (by norm_num)).mul (show HasDerivAt (a 1) (a 2 s) s from ha 1 (by norm_num))).mul he).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (4 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 1) (a 2 s) s from ha 1 (by norm_num))).mul he).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (36 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 1) (a 2 s) s from ha 1 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (-52 : ℝ))).add
      ((((((show HasDerivAt (X 1) (X 2 s) s from hX 1 (by norm_num)).mul (show HasDerivAt (a 1) (a 2 s) s from ha 1 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (-10 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 1) (a 2 s) s from ha 1 (by norm_num))).mul he).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).mul (show HasDerivAt (z 3) (z 4 s) s from hz 3 (by norm_num))).const_mul (-6 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).mul (show HasDerivAt (z 4) (z 5 s) s from hz 4 (by norm_num))).const_mul (-2 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 3) (a 4 s) s from ha 3 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (-2 : ℝ))).add
      ((((((show HasDerivAt (X 1) (X 2 s) s from hX 1 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).mul (show HasDerivAt (z 3) (z 4 s) s from hz 3 (by norm_num))).const_mul (2 : ℝ))).add
      ((((((show HasDerivAt (X 1) (X 2 s) s from hX 1 (by norm_num)).mul (show HasDerivAt (a 2) (a 3 s) s from ha 2 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (2 : ℝ))).add
      ((((((show HasDerivAt (X 1) (X 2 s) s from hX 1 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (12 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).mul (show HasDerivAt (z 3) (z 4 s) s from hz 3 (by norm_num))).const_mul (18 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 2) (a 3 s) s from ha 2 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (18 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (48 : ℝ)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  · simp only [DPhi_2_1, Pi.mul_apply]; ring
  · simp only [Phi_2_1, Pi.add_apply, Pi.mul_apply]; ring

/-- **The integrated divergence form** `∫ T_2_1 = ∫ Σ C_ab z_a z_b` on `[lo, hi]` (flux zero at both ends). -/
theorem divForm_2_1 {e : ℝ → ℝ} {X a z : ℕ → ℝ → ℝ} {lo hi : ℝ} (hlh : lo ≤ hi) (Bk : Finset ℝ)
    (hd : ∀ s ∈ Ioo lo hi, s ∉ Bk → HasDerivAt e (-4 * e s) s ∧ (∀ m < 2, HasDerivAt (X m) (X (m + 1) s) s) ∧
      (∀ r < 4, HasDerivAt (a r) (a (r + 1) s) s) ∧ (∀ k < 5, HasDerivAt (z k) (z (k + 1) s) s))
    (hce : ContinuousOn e (Icc lo hi)) (hcX : ∀ m < 2, ContinuousOn (X m) (Icc lo hi))
    (hca : ∀ r < 4, ContinuousOn (a r) (Icc lo hi)) (hcz : ∀ k < 5, ContinuousOn (z k) (Icc lo hi))
    (hXlo : ∀ m < 2, X m lo = 0) (hXhi : ∀ m < 2, X m hi = 0)
    (hT : IntervalIntegrable (fun s => T_2_1 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) volume lo hi)
    (hC : IntervalIntegrable (fun s => CZ_2_1 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) volume lo hi) :
    ∫ s in lo..hi, T_2_1 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s) = ∫ s in lo..hi, CZ_2_1 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s) := by
  refine K6.integral_eq_of_flux hlh Bk (R := fun s => Phi_2_1 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) ?_ ?_ ?_ ?_ hT hC
  · simp only [Phi_2_1]
    have := hcX 0 (by norm_num)
    have := hcX 1 (by norm_num)
    have := hca 0 (by norm_num)
    have := hca 1 (by norm_num)
    have := hca 2 (by norm_num)
    have := hca 3 (by norm_num)
    have := hcz 1 (by norm_num)
    have := hcz 2 (by norm_num)
    have := hcz 3 (by norm_num)
    have := hcz 4 (by norm_num)
    fun_prop
  · simp only [Phi_2_1, hXlo 0 (by norm_num), hXlo 1 (by norm_num)]; ring
  · simp only [Phi_2_1, hXhi 0 (by norm_num), hXhi 1 (by norm_num)]; ring
  · intro s hs hB
    obtain ⟨he, hX, ha, hz⟩ := hd s hs hB
    refine (hasDerivAt_Phi_2_1 he hX ha hz).congr_deriv ?_
    rw [idAlg_2_1]; ring


/-! ### Level 2, coefficient `A_2` -/

theorem divAlg_2_2 (X0 X1 X2 X3 a2_0 a2_1 a2_2 a2_3 a2_4 e z2 z3 z4 z5 z6 : ℝ) :
    -192*X0*a2_0*e*z2^2 + 256*X0*a2_0*e*z2*z3 - 124*X0*a2_0*e*z2*z4 + 26*X0*a2_0*e*z2*z5 - 2*X0*a2_0*e*z2*z6 + 256*X0*a2_1*e*z2^2 - 248*X0*a2_1*e*z2*z3 + 78*X0*a2_1*e*z2*z4 - 8*X0*a2_1*e*z2*z5 - 124*X0*a2_2*e*z2^2 + 78*X0*a2_2*e*z2*z3 - 12*X0*a2_2*e*z2*z4 + 26*X0*a2_3*e*z2^2 - 8*X0*a2_3*e*z2*z3 - 2*X0*a2_4*e*z2^2
      = (-48*X0*a2_0*e*z2*z3 + 32*X0*a2_0*e*z3^2 - 2*X0*a2_0*e*z4^2 + 52*X0*a2_1*e*z2*z3 - 23*X0*a2_1*e*z3^2 - 18*X0*a2_2*e*z2*z3 + 4*X0*a2_2*e*z3^2 + 2*X0*a2_3*e*z2*z3 - 12*X1*a2_0*e*z2*z3 + 7*X1*a2_0*e*z3^2 + 10*X1*a2_1*e*z2*z3 - 4*X1*a2_1*e*z3^2 - 2*X1*a2_2*e*z2*z3 - 12*X2*a2_0*e*z2^2 + 2*X2*a2_0*e*z2*z3 + 4*X2*a2_0*e*z3^2 + 10*X2*a2_1*e*z2^2 - 2*X2*a2_1*e*z2*z3 - 2*X2*a2_2*e*z2^2 + 2*X3*a2_0*e*z2*z3) + (-192*X0*a2_0*e*z2^2 + 304*X0*a2_0*e*z2*z3 - 124*X0*a2_0*e*z2*z4 + 26*X0*a2_0*e*z2*z5 - 2*X0*a2_0*e*z2*z6 - 32*X0*a2_0*e*z3^2 + 2*X0*a2_0*e*z4^2 + 256*X0*a2_1*e*z2^2 - 300*X0*a2_1*e*z2*z3 + 78*X0*a2_1*e*z2*z4 - 8*X0*a2_1*e*z2*z5 + 23*X0*a2_1*e*z3^2 - 124*X0*a2_2*e*z2^2 + 96*X0*a2_2*e*z2*z3 - 12*X0*a2_2*e*z2*z4 - 4*X0*a2_2*e*z3^2 + 26*X0*a2_3*e*z2^2 - 10*X0*a2_3*e*z2*z3 - 2*X0*a2_4*e*z2^2 + 12*X1*a2_0*e*z2*z3 - 7*X1*a2_0*e*z3^2 - 10*X1*a2_1*e*z2*z3 + 4*X1*a2_1*e*z3^2 + 2*X1*a2_2*e*z2*z3 + 12*X2*a2_0*e*z2^2 - 2*X2*a2_0*e*z2*z3 - 4*X2*a2_0*e*z3^2 - 10*X2*a2_1*e*z2^2 + 2*X2*a2_1*e*z2*z3 + 2*X2*a2_2*e*z2^2 - 2*X3*a2_0*e*z2*z3) := by
  ring

/-- `T_2_2`: the `A_2` share of `−2Ξz_2D^2(εL𝒢)` in indexed jets. -/
def T_2_2 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  -192*(X 0)*(a 0)*e*(z 2)^2 + 256*(X 0)*(a 0)*e*(z 2)*(z 3) - 124*(X 0)*(a 0)*e*(z 2)*(z 4) + 26*(X 0)*(a 0)*e*(z 2)*(z 5) - 2*(X 0)*(a 0)*e*(z 2)*(z 6) + 256*(X 0)*(a 1)*e*(z 2)^2 - 248*(X 0)*(a 1)*e*(z 2)*(z 3) + 78*(X 0)*(a 1)*e*(z 2)*(z 4) - 8*(X 0)*(a 1)*e*(z 2)*(z 5) - 124*(X 0)*(a 2)*e*(z 2)^2 + 78*(X 0)*(a 2)*e*(z 2)*(z 3) - 12*(X 0)*(a 2)*e*(z 2)*(z 4) + 26*(X 0)*(a 3)*e*(z 2)^2 - 8*(X 0)*(a 3)*e*(z 2)*(z 3) - 2*(X 0)*(a 4)*e*(z 2)^2

/-- The quadratic form `Σ C_ab z_a z_b` (signed table). -/
def CZ_2_2 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  -48*(X 0)*(a 0)*e*(z 2)*(z 3) + 32*(X 0)*(a 0)*e*(z 3)^2 - 2*(X 0)*(a 0)*e*(z 4)^2 + 52*(X 0)*(a 1)*e*(z 2)*(z 3) - 23*(X 0)*(a 1)*e*(z 3)^2 - 18*(X 0)*(a 2)*e*(z 2)*(z 3) + 4*(X 0)*(a 2)*e*(z 3)^2 + 2*(X 0)*(a 3)*e*(z 2)*(z 3) - 12*(X 1)*(a 0)*e*(z 2)*(z 3) + 7*(X 1)*(a 0)*e*(z 3)^2 + 10*(X 1)*(a 1)*e*(z 2)*(z 3) - 4*(X 1)*(a 1)*e*(z 3)^2 - 2*(X 1)*(a 2)*e*(z 2)*(z 3) - 12*(X 2)*(a 0)*e*(z 2)^2 + 2*(X 2)*(a 0)*e*(z 2)*(z 3) + 4*(X 2)*(a 0)*e*(z 3)^2 + 10*(X 2)*(a 1)*e*(z 2)^2 - 2*(X 2)*(a 1)*e*(z 2)*(z 3) - 2*(X 2)*(a 2)*e*(z 2)^2 + 2*(X 3)*(a 0)*e*(z 2)*(z 3)

/-- The flux `Φ_2_2`. -/
def Phi_2_2 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  48*(X 0)*(a 0)*e*(z 2)^2 - 52*(X 0)*(a 0)*e*(z 2)*(z 3) + 18*(X 0)*(a 0)*e*(z 2)*(z 4) - 2*(X 0)*(a 0)*e*(z 2)*(z 5) - 5*(X 0)*(a 0)*e*(z 3)^2 + 2*(X 0)*(a 0)*e*(z 3)*(z 4) - 52*(X 0)*(a 1)*e*(z 2)^2 + 36*(X 0)*(a 1)*e*(z 2)*(z 3) - 6*(X 0)*(a 1)*e*(z 2)*(z 4) + 2*(X 0)*(a 1)*e*(z 3)^2 + 18*(X 0)*(a 2)*e*(z 2)^2 - 6*(X 0)*(a 2)*e*(z 2)*(z 3) - 2*(X 0)*(a 3)*e*(z 2)^2 + 12*(X 1)*(a 0)*e*(z 2)^2 - 10*(X 1)*(a 0)*e*(z 2)*(z 3) + 2*(X 1)*(a 0)*e*(z 2)*(z 4) - 2*(X 1)*(a 0)*e*(z 3)^2 - 10*(X 1)*(a 1)*e*(z 2)^2 + 4*(X 1)*(a 1)*e*(z 2)*(z 3) + 2*(X 1)*(a 2)*e*(z 2)^2 - 2*(X 2)*(a 0)*e*(z 2)*(z 3)

/-- `DΦ_2_2`, expanded with the jet rules. -/
def DPhi_2_2 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  -192*(X 0)*(a 0)*e*(z 2)^2 + 304*(X 0)*(a 0)*e*(z 2)*(z 3) - 124*(X 0)*(a 0)*e*(z 2)*(z 4) + 26*(X 0)*(a 0)*e*(z 2)*(z 5) - 2*(X 0)*(a 0)*e*(z 2)*(z 6) - 32*(X 0)*(a 0)*e*(z 3)^2 + 2*(X 0)*(a 0)*e*(z 4)^2 + 256*(X 0)*(a 1)*e*(z 2)^2 - 300*(X 0)*(a 1)*e*(z 2)*(z 3) + 78*(X 0)*(a 1)*e*(z 2)*(z 4) - 8*(X 0)*(a 1)*e*(z 2)*(z 5) + 23*(X 0)*(a 1)*e*(z 3)^2 - 124*(X 0)*(a 2)*e*(z 2)^2 + 96*(X 0)*(a 2)*e*(z 2)*(z 3) - 12*(X 0)*(a 2)*e*(z 2)*(z 4) - 4*(X 0)*(a 2)*e*(z 3)^2 + 26*(X 0)*(a 3)*e*(z 2)^2 - 10*(X 0)*(a 3)*e*(z 2)*(z 3) - 2*(X 0)*(a 4)*e*(z 2)^2 + 12*(X 1)*(a 0)*e*(z 2)*(z 3) - 7*(X 1)*(a 0)*e*(z 3)^2 - 10*(X 1)*(a 1)*e*(z 2)*(z 3) + 4*(X 1)*(a 1)*e*(z 3)^2 + 2*(X 1)*(a 2)*e*(z 2)*(z 3) + 12*(X 2)*(a 0)*e*(z 2)^2 - 2*(X 2)*(a 0)*e*(z 2)*(z 3) - 4*(X 2)*(a 0)*e*(z 3)^2 - 10*(X 2)*(a 1)*e*(z 2)^2 + 2*(X 2)*(a 1)*e*(z 2)*(z 3) + 2*(X 2)*(a 2)*e*(z 2)^2 - 2*(X 3)*(a 0)*e*(z 2)*(z 3)

theorem idAlg_2_2 (e : ℝ) (X a z : ℕ → ℝ) : T_2_2 e X a z = CZ_2_2 e X a z + DPhi_2_2 e X a z := by
  unfold T_2_2 CZ_2_2 DPhi_2_2; ring

/-- The flux identity `d/ds Φ_2_2(jets(s)) = DΦ_2_2(jets(s))` along jets obeying the rules. -/
theorem hasDerivAt_Phi_2_2 {e : ℝ → ℝ} {X a z : ℕ → ℝ → ℝ} {s : ℝ} (he : HasDerivAt e (-4 * e s) s)
    (hX : ∀ m < 3, HasDerivAt (X m) (X (m + 1) s) s) (ha : ∀ r < 4, HasDerivAt (a r) (a (r + 1) s) s)
    (hz : ∀ k < 6, HasDerivAt (z k) (z (k + 1) s) s) :
    HasDerivAt (fun t => Phi_2_2 (e t) (fun m => X m t) (fun r => a r t) (fun k => z k t))
      (DPhi_2_2 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) s := by
  have H := ((((((((((((((((((((((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 1) (a 2 s) s from ha 1 (by norm_num))).mul he).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (-52 : ℝ)).add
      ((((((show HasDerivAt (X 1) (X 2 s) s from hX 1 (by norm_num)).mul (show HasDerivAt (a 1) (a 2 s) s from ha 1 (by norm_num))).mul he).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (-10 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 3) (z 4 s) s from hz 3 (by norm_num))).mul (show HasDerivAt (z 3) (z 4 s) s from hz 3 (by norm_num))).const_mul (-5 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 3) (a 4 s) s from ha 3 (by norm_num))).mul he).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (-2 : ℝ))).add
      ((((((show HasDerivAt (X 1) (X 2 s) s from hX 1 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 3) (z 4 s) s from hz 3 (by norm_num))).mul (show HasDerivAt (z 3) (z 4 s) s from hz 3 (by norm_num))).const_mul (-2 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 1) (a 2 s) s from ha 1 (by norm_num))).mul he).mul (show HasDerivAt (z 3) (z 4 s) s from hz 3 (by norm_num))).mul (show HasDerivAt (z 3) (z 4 s) s from hz 3 (by norm_num))).const_mul (2 : ℝ))).add
      ((((((show HasDerivAt (X 1) (X 2 s) s from hX 1 (by norm_num)).mul (show HasDerivAt (a 2) (a 3 s) s from ha 2 (by norm_num))).mul he).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (2 : ℝ))).add
      ((((((show HasDerivAt (X 1) (X 2 s) s from hX 1 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (12 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 2) (a 3 s) s from ha 2 (by norm_num))).mul he).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (18 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (48 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).mul (show HasDerivAt (z 3) (z 4 s) s from hz 3 (by norm_num))).const_mul (-52 : ℝ))).add
      ((((((show HasDerivAt (X 1) (X 2 s) s from hX 1 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).mul (show HasDerivAt (z 3) (z 4 s) s from hz 3 (by norm_num))).const_mul (-10 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 1) (a 2 s) s from ha 1 (by norm_num))).mul he).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).mul (show HasDerivAt (z 4) (z 5 s) s from hz 4 (by norm_num))).const_mul (-6 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 2) (a 3 s) s from ha 2 (by norm_num))).mul he).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).mul (show HasDerivAt (z 3) (z 4 s) s from hz 3 (by norm_num))).const_mul (-6 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).mul (show HasDerivAt (z 5) (z 6 s) s from hz 5 (by norm_num))).const_mul (-2 : ℝ))).add
      ((((((show HasDerivAt (X 2) (X 3 s) s from hX 2 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).mul (show HasDerivAt (z 3) (z 4 s) s from hz 3 (by norm_num))).const_mul (-2 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 3) (z 4 s) s from hz 3 (by norm_num))).mul (show HasDerivAt (z 4) (z 5 s) s from hz 4 (by norm_num))).const_mul (2 : ℝ))).add
      ((((((show HasDerivAt (X 1) (X 2 s) s from hX 1 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).mul (show HasDerivAt (z 4) (z 5 s) s from hz 4 (by norm_num))).const_mul (2 : ℝ))).add
      ((((((show HasDerivAt (X 1) (X 2 s) s from hX 1 (by norm_num)).mul (show HasDerivAt (a 1) (a 2 s) s from ha 1 (by norm_num))).mul he).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).mul (show HasDerivAt (z 3) (z 4 s) s from hz 3 (by norm_num))).const_mul (4 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).mul (show HasDerivAt (z 4) (z 5 s) s from hz 4 (by norm_num))).const_mul (18 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 1) (a 2 s) s from ha 1 (by norm_num))).mul he).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).mul (show HasDerivAt (z 3) (z 4 s) s from hz 3 (by norm_num))).const_mul (36 : ℝ)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  · simp only [DPhi_2_2, Pi.mul_apply]; ring
  · simp only [Phi_2_2, Pi.add_apply, Pi.mul_apply]; ring

/-- **The integrated divergence form** `∫ T_2_2 = ∫ Σ C_ab z_a z_b` on `[lo, hi]` (flux zero at both ends). -/
theorem divForm_2_2 {e : ℝ → ℝ} {X a z : ℕ → ℝ → ℝ} {lo hi : ℝ} (hlh : lo ≤ hi) (Bk : Finset ℝ)
    (hd : ∀ s ∈ Ioo lo hi, s ∉ Bk → HasDerivAt e (-4 * e s) s ∧ (∀ m < 3, HasDerivAt (X m) (X (m + 1) s) s) ∧
      (∀ r < 4, HasDerivAt (a r) (a (r + 1) s) s) ∧ (∀ k < 6, HasDerivAt (z k) (z (k + 1) s) s))
    (hce : ContinuousOn e (Icc lo hi)) (hcX : ∀ m < 3, ContinuousOn (X m) (Icc lo hi))
    (hca : ∀ r < 4, ContinuousOn (a r) (Icc lo hi)) (hcz : ∀ k < 6, ContinuousOn (z k) (Icc lo hi))
    (hXlo : ∀ m < 3, X m lo = 0) (hXhi : ∀ m < 3, X m hi = 0)
    (hT : IntervalIntegrable (fun s => T_2_2 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) volume lo hi)
    (hC : IntervalIntegrable (fun s => CZ_2_2 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) volume lo hi) :
    ∫ s in lo..hi, T_2_2 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s) = ∫ s in lo..hi, CZ_2_2 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s) := by
  refine K6.integral_eq_of_flux hlh Bk (R := fun s => Phi_2_2 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) ?_ ?_ ?_ ?_ hT hC
  · simp only [Phi_2_2]
    have := hcX 0 (by norm_num)
    have := hcX 1 (by norm_num)
    have := hcX 2 (by norm_num)
    have := hca 0 (by norm_num)
    have := hca 1 (by norm_num)
    have := hca 2 (by norm_num)
    have := hca 3 (by norm_num)
    have := hcz 2 (by norm_num)
    have := hcz 3 (by norm_num)
    have := hcz 4 (by norm_num)
    have := hcz 5 (by norm_num)
    fun_prop
  · simp only [Phi_2_2, hXlo 0 (by norm_num), hXlo 1 (by norm_num), hXlo 2 (by norm_num)]; ring
  · simp only [Phi_2_2, hXhi 0 (by norm_num), hXhi 1 (by norm_num), hXhi 2 (by norm_num)]; ring
  · intro s hs hB
    obtain ⟨he, hX, ha, hz⟩ := hd s hs hB
    refine (hasDerivAt_Phi_2_2 he hX ha hz).congr_deriv ?_
    rw [idAlg_2_2]; ring


/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Div.divForm_2_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms divForm_2_2
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Div.divForm_2_0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms divForm_2_0
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Div.divForm_2_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms divForm_2_1
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Div.idAlg_2_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms idAlg_2_2
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Div.divAlg_2_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms divAlg_2_2

end CWFlow.Hairclip.Step3.SA.D1.Div
