import CWFlow.Hairclip.K6.IBP

/-!
# WP-23a unit U4: the divergence-form identities (Id-j) at levels 0, 1, split by `A_i`

Design `writeup/lean_wp/WP23a_DESIGN/DESIGN_D1.md` §2.4, §2.9. **Generated** by
`writeup/lean_wp/WP23a_L/tools/gen_divalg_lean.py` from the U0 outputs `WP23a_U0/out/divAlg_L01.lean.txt` and
`divform_L01.json` (`gen_divform.py`, FC-1: signed tables = `tables_exact.pkl` `|co|`, residual 0). Do not edit.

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

The `C_ab` parenthesis is the signed table `signed_tables` of `divform_L01.json`; `Ξ₃` (`X 3`) occurs only in
`C_{j,j+1}` and never in `Φ` (U0 §6). Sympy re-checks of this generator: `gen_divalg.json`.
-/

open Set MeasureTheory

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.Div


/-! ### Level 0, coefficient `A_0` -/

theorem divAlg_0_0 (X0 X1 a0_0 a0_1 a0_2 e z0 z1 z2 : ℝ) :
    -12*X0*a0_0*e*z0^2 + 10*X0*a0_0*e*z0*z1 - 2*X0*a0_0*e*z0*z2 + 10*X0*a0_1*e*z0^2 - 4*X0*a0_1*e*z0*z1 - 2*X0*a0_2*e*z0^2
      = (-12*X0*a0_0*e*z0^2 + 2*X0*a0_0*e*z0*z1 + 2*X0*a0_0*e*z1^2 + 10*X0*a0_1*e*z0^2 - 2*X0*a0_1*e*z0*z1 - 2*X0*a0_2*e*z0^2 + 2*X1*a0_0*e*z0*z1) + (8*X0*a0_0*e*z0*z1 - 2*X0*a0_0*e*z0*z2 - 2*X0*a0_0*e*z1^2 - 2*X0*a0_1*e*z0*z1 - 2*X1*a0_0*e*z0*z1) := by
  ring

/-- `T_0_0`: the `A_0` share of `−2Ξz_0D^0(εL𝒢)` in indexed jets. -/
def T_0_0 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  -12*(X 0)*(a 0)*e*(z 0)^2 + 10*(X 0)*(a 0)*e*(z 0)*(z 1) - 2*(X 0)*(a 0)*e*(z 0)*(z 2) + 10*(X 0)*(a 1)*e*(z 0)^2 - 4*(X 0)*(a 1)*e*(z 0)*(z 1) - 2*(X 0)*(a 2)*e*(z 0)^2

/-- The quadratic form `Σ C_ab z_a z_b` (signed table). -/
def CZ_0_0 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  -12*(X 0)*(a 0)*e*(z 0)^2 + 2*(X 0)*(a 0)*e*(z 0)*(z 1) + 2*(X 0)*(a 0)*e*(z 1)^2 + 10*(X 0)*(a 1)*e*(z 0)^2 - 2*(X 0)*(a 1)*e*(z 0)*(z 1) - 2*(X 0)*(a 2)*e*(z 0)^2 + 2*(X 1)*(a 0)*e*(z 0)*(z 1)

/-- The flux `Φ_0_0`. -/
def Phi_0_0 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  -2*(X 0)*(a 0)*e*(z 0)*(z 1)

/-- `DΦ_0_0`, expanded with the jet rules. -/
def DPhi_0_0 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  8*(X 0)*(a 0)*e*(z 0)*(z 1) - 2*(X 0)*(a 0)*e*(z 0)*(z 2) - 2*(X 0)*(a 0)*e*(z 1)^2 - 2*(X 0)*(a 1)*e*(z 0)*(z 1) - 2*(X 1)*(a 0)*e*(z 0)*(z 1)

theorem idAlg_0_0 (e : ℝ) (X a z : ℕ → ℝ) : T_0_0 e X a z = CZ_0_0 e X a z + DPhi_0_0 e X a z := by
  unfold T_0_0 CZ_0_0 DPhi_0_0; ring

/-- The flux identity `d/ds Φ_0_0(jets(s)) = DΦ_0_0(jets(s))` along jets obeying the rules. -/
theorem hasDerivAt_Phi_0_0 {e : ℝ → ℝ} {X a z : ℕ → ℝ → ℝ} {s : ℝ} (he : HasDerivAt e (-4 * e s) s)
    (hX : ∀ m < 1, HasDerivAt (X m) (X (m + 1) s) s) (ha : ∀ r < 1, HasDerivAt (a r) (a (r + 1) s) s)
    (hz : ∀ k < 2, HasDerivAt (z k) (z (k + 1) s) s) :
    HasDerivAt (fun t => Phi_0_0 (e t) (fun m => X m t) (fun r => a r t) (fun k => z k t))
      (DPhi_0_0 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) s := by
  have H := ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 0) (z 1 s) s from hz 0 (by norm_num))).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).const_mul (-2 : ℝ))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  · simp only [DPhi_0_0, Pi.mul_apply]; ring
  · simp only [Phi_0_0, Pi.add_apply, Pi.mul_apply]; ring

/-- **The integrated divergence form** `∫ T_0_0 = ∫ Σ C_ab z_a z_b` on `[lo, hi]` (flux zero at both ends). -/
theorem divForm_0_0 {e : ℝ → ℝ} {X a z : ℕ → ℝ → ℝ} {lo hi : ℝ} (hlh : lo ≤ hi) (Bk : Finset ℝ)
    (hd : ∀ s ∈ Ioo lo hi, s ∉ Bk → HasDerivAt e (-4 * e s) s ∧ (∀ m < 1, HasDerivAt (X m) (X (m + 1) s) s) ∧
      (∀ r < 1, HasDerivAt (a r) (a (r + 1) s) s) ∧ (∀ k < 2, HasDerivAt (z k) (z (k + 1) s) s))
    (hce : ContinuousOn e (Icc lo hi)) (hcX : ∀ m < 1, ContinuousOn (X m) (Icc lo hi))
    (hca : ∀ r < 1, ContinuousOn (a r) (Icc lo hi)) (hcz : ∀ k < 2, ContinuousOn (z k) (Icc lo hi))
    (hXlo : ∀ m < 1, X m lo = 0) (hXhi : ∀ m < 1, X m hi = 0)
    (hT : IntervalIntegrable (fun s => T_0_0 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) volume lo hi)
    (hC : IntervalIntegrable (fun s => CZ_0_0 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) volume lo hi) :
    ∫ s in lo..hi, T_0_0 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s) = ∫ s in lo..hi, CZ_0_0 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s) := by
  refine K6.integral_eq_of_flux hlh Bk (R := fun s => Phi_0_0 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) ?_ ?_ ?_ ?_ hT hC
  · simp only [Phi_0_0]
    have := hcX 0 (by norm_num)
    have := hca 0 (by norm_num)
    have := hcz 0 (by norm_num)
    have := hcz 1 (by norm_num)
    fun_prop
  · simp only [Phi_0_0, hXlo 0 (by norm_num)]; ring
  · simp only [Phi_0_0, hXhi 0 (by norm_num)]; ring
  · intro s hs hB
    obtain ⟨he, hX, ha, hz⟩ := hd s hs hB
    refine (hasDerivAt_Phi_0_0 he hX ha hz).congr_deriv ?_
    rw [idAlg_0_0]; ring


/-! ### Level 0, coefficient `A_1` -/

theorem divAlg_0_1 (X0 X1 X2 a1_0 a1_1 a1_2 e z0 z1 z2 z3 : ℝ) :
    -12*X0*a1_0*e*z0*z1 + 10*X0*a1_0*e*z0*z2 - 2*X0*a1_0*e*z0*z3 + 10*X0*a1_1*e*z0*z1 - 4*X0*a1_1*e*z0*z2 - 2*X0*a1_2*e*z0*z1
      = (-4*X0*a1_0*e*z0*z1 + 2*X0*a1_0*e*z1^2 + X0*a1_1*e*z1^2 + 6*X1*a1_0*e*z0*z1 - 3*X1*a1_0*e*z1^2 - 2*X2*a1_0*e*z0*z1) + (-8*X0*a1_0*e*z0*z1 + 10*X0*a1_0*e*z0*z2 - 2*X0*a1_0*e*z0*z3 - 2*X0*a1_0*e*z1^2 + 10*X0*a1_1*e*z0*z1 - 4*X0*a1_1*e*z0*z2 - X0*a1_1*e*z1^2 - 2*X0*a1_2*e*z0*z1 - 6*X1*a1_0*e*z0*z1 + 3*X1*a1_0*e*z1^2 + 2*X2*a1_0*e*z0*z1) := by
  ring

/-- `T_0_1`: the `A_1` share of `−2Ξz_0D^0(εL𝒢)` in indexed jets. -/
def T_0_1 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  -12*(X 0)*(a 0)*e*(z 0)*(z 1) + 10*(X 0)*(a 0)*e*(z 0)*(z 2) - 2*(X 0)*(a 0)*e*(z 0)*(z 3) + 10*(X 0)*(a 1)*e*(z 0)*(z 1) - 4*(X 0)*(a 1)*e*(z 0)*(z 2) - 2*(X 0)*(a 2)*e*(z 0)*(z 1)

/-- The quadratic form `Σ C_ab z_a z_b` (signed table). -/
def CZ_0_1 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  -4*(X 0)*(a 0)*e*(z 0)*(z 1) + 2*(X 0)*(a 0)*e*(z 1)^2 + (X 0)*(a 1)*e*(z 1)^2 + 6*(X 1)*(a 0)*e*(z 0)*(z 1) - 3*(X 1)*(a 0)*e*(z 1)^2 - 2*(X 2)*(a 0)*e*(z 0)*(z 1)

/-- The flux `Φ_0_1`. -/
def Phi_0_1 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  2*(X 0)*(a 0)*e*(z 0)*(z 1) - 2*(X 0)*(a 0)*e*(z 0)*(z 2) + (X 0)*(a 0)*e*(z 1)^2 - 2*(X 0)*(a 1)*e*(z 0)*(z 1) + 2*(X 1)*(a 0)*e*(z 0)*(z 1)

/-- `DΦ_0_1`, expanded with the jet rules. -/
def DPhi_0_1 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  -8*(X 0)*(a 0)*e*(z 0)*(z 1) + 10*(X 0)*(a 0)*e*(z 0)*(z 2) - 2*(X 0)*(a 0)*e*(z 0)*(z 3) - 2*(X 0)*(a 0)*e*(z 1)^2 + 10*(X 0)*(a 1)*e*(z 0)*(z 1) - 4*(X 0)*(a 1)*e*(z 0)*(z 2) - (X 0)*(a 1)*e*(z 1)^2 - 2*(X 0)*(a 2)*e*(z 0)*(z 1) - 6*(X 1)*(a 0)*e*(z 0)*(z 1) + 3*(X 1)*(a 0)*e*(z 1)^2 + 2*(X 2)*(a 0)*e*(z 0)*(z 1)

theorem idAlg_0_1 (e : ℝ) (X a z : ℕ → ℝ) : T_0_1 e X a z = CZ_0_1 e X a z + DPhi_0_1 e X a z := by
  unfold T_0_1 CZ_0_1 DPhi_0_1; ring

/-- The flux identity `d/ds Φ_0_1(jets(s)) = DΦ_0_1(jets(s))` along jets obeying the rules. -/
theorem hasDerivAt_Phi_0_1 {e : ℝ → ℝ} {X a z : ℕ → ℝ → ℝ} {s : ℝ} (he : HasDerivAt e (-4 * e s) s)
    (hX : ∀ m < 2, HasDerivAt (X m) (X (m + 1) s) s) (ha : ∀ r < 2, HasDerivAt (a r) (a (r + 1) s) s)
    (hz : ∀ k < 3, HasDerivAt (z k) (z (k + 1) s) s) :
    HasDerivAt (fun t => Phi_0_1 (e t) (fun m => X m t) (fun r => a r t) (fun k => z k t))
      (DPhi_0_1 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) s := by
  have H := ((((((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).const_mul (1 : ℝ)).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 0) (z 1 s) s from hz 0 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (-2 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 1) (a 2 s) s from ha 1 (by norm_num))).mul he).mul (show HasDerivAt (z 0) (z 1 s) s from hz 0 (by norm_num))).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).const_mul (-2 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 0) (z 1 s) s from hz 0 (by norm_num))).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).const_mul (2 : ℝ))).add
      ((((((show HasDerivAt (X 1) (X 2 s) s from hX 1 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 0) (z 1 s) s from hz 0 (by norm_num))).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).const_mul (2 : ℝ)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  · simp only [DPhi_0_1, Pi.mul_apply]; ring
  · simp only [Phi_0_1, Pi.add_apply, Pi.mul_apply]; ring

/-- **The integrated divergence form** `∫ T_0_1 = ∫ Σ C_ab z_a z_b` on `[lo, hi]` (flux zero at both ends). -/
theorem divForm_0_1 {e : ℝ → ℝ} {X a z : ℕ → ℝ → ℝ} {lo hi : ℝ} (hlh : lo ≤ hi) (Bk : Finset ℝ)
    (hd : ∀ s ∈ Ioo lo hi, s ∉ Bk → HasDerivAt e (-4 * e s) s ∧ (∀ m < 2, HasDerivAt (X m) (X (m + 1) s) s) ∧
      (∀ r < 2, HasDerivAt (a r) (a (r + 1) s) s) ∧ (∀ k < 3, HasDerivAt (z k) (z (k + 1) s) s))
    (hce : ContinuousOn e (Icc lo hi)) (hcX : ∀ m < 2, ContinuousOn (X m) (Icc lo hi))
    (hca : ∀ r < 2, ContinuousOn (a r) (Icc lo hi)) (hcz : ∀ k < 3, ContinuousOn (z k) (Icc lo hi))
    (hXlo : ∀ m < 2, X m lo = 0) (hXhi : ∀ m < 2, X m hi = 0)
    (hT : IntervalIntegrable (fun s => T_0_1 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) volume lo hi)
    (hC : IntervalIntegrable (fun s => CZ_0_1 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) volume lo hi) :
    ∫ s in lo..hi, T_0_1 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s) = ∫ s in lo..hi, CZ_0_1 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s) := by
  refine K6.integral_eq_of_flux hlh Bk (R := fun s => Phi_0_1 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) ?_ ?_ ?_ ?_ hT hC
  · simp only [Phi_0_1]
    have := hcX 0 (by norm_num)
    have := hcX 1 (by norm_num)
    have := hca 0 (by norm_num)
    have := hca 1 (by norm_num)
    have := hcz 0 (by norm_num)
    have := hcz 1 (by norm_num)
    have := hcz 2 (by norm_num)
    fun_prop
  · simp only [Phi_0_1, hXlo 0 (by norm_num), hXlo 1 (by norm_num)]; ring
  · simp only [Phi_0_1, hXhi 0 (by norm_num), hXhi 1 (by norm_num)]; ring
  · intro s hs hB
    obtain ⟨he, hX, ha, hz⟩ := hd s hs hB
    refine (hasDerivAt_Phi_0_1 he hX ha hz).congr_deriv ?_
    rw [idAlg_0_1]; ring


/-! ### Level 0, coefficient `A_2` -/

theorem divAlg_0_2 (X0 X1 X2 X3 a2_0 a2_1 a2_2 e z0 z1 z2 z3 z4 : ℝ) :
    -12*X0*a2_0*e*z0*z2 + 10*X0*a2_0*e*z0*z3 - 2*X0*a2_0*e*z0*z4 + 10*X0*a2_1*e*z0*z2 - 4*X0*a2_1*e*z0*z3 - 2*X0*a2_2*e*z0*z2
      = (-16*X0*a2_0*e*z0*z1 + 16*X0*a2_0*e*z1^2 - 2*X0*a2_0*e*z2^2 + 4*X0*a2_1*e*z0*z1 - 3*X0*a2_1*e*z1^2 + 28*X1*a2_0*e*z0*z1 - 17*X1*a2_0*e*z1^2 - 6*X1*a2_1*e*z0*z1 + 2*X1*a2_1*e*z1^2 - 14*X2*a2_0*e*z0*z1 + 4*X2*a2_0*e*z1^2 + 2*X2*a2_1*e*z0*z1 + 2*X3*a2_0*e*z0*z1) + (16*X0*a2_0*e*z0*z1 - 12*X0*a2_0*e*z0*z2 + 10*X0*a2_0*e*z0*z3 - 2*X0*a2_0*e*z0*z4 - 16*X0*a2_0*e*z1^2 + 2*X0*a2_0*e*z2^2 - 4*X0*a2_1*e*z0*z1 + 10*X0*a2_1*e*z0*z2 - 4*X0*a2_1*e*z0*z3 + 3*X0*a2_1*e*z1^2 - 2*X0*a2_2*e*z0*z2 - 28*X1*a2_0*e*z0*z1 + 17*X1*a2_0*e*z1^2 + 6*X1*a2_1*e*z0*z1 - 2*X1*a2_1*e*z1^2 + 14*X2*a2_0*e*z0*z1 - 4*X2*a2_0*e*z1^2 - 2*X2*a2_1*e*z0*z1 - 2*X3*a2_0*e*z0*z1) := by
  ring

/-- `T_0_2`: the `A_2` share of `−2Ξz_0D^0(εL𝒢)` in indexed jets. -/
def T_0_2 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  -12*(X 0)*(a 0)*e*(z 0)*(z 2) + 10*(X 0)*(a 0)*e*(z 0)*(z 3) - 2*(X 0)*(a 0)*e*(z 0)*(z 4) + 10*(X 0)*(a 1)*e*(z 0)*(z 2) - 4*(X 0)*(a 1)*e*(z 0)*(z 3) - 2*(X 0)*(a 2)*e*(z 0)*(z 2)

/-- The quadratic form `Σ C_ab z_a z_b` (signed table). -/
def CZ_0_2 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  -16*(X 0)*(a 0)*e*(z 0)*(z 1) + 16*(X 0)*(a 0)*e*(z 1)^2 - 2*(X 0)*(a 0)*e*(z 2)^2 + 4*(X 0)*(a 1)*e*(z 0)*(z 1) - 3*(X 0)*(a 1)*e*(z 1)^2 + 28*(X 1)*(a 0)*e*(z 0)*(z 1) - 17*(X 1)*(a 0)*e*(z 1)^2 - 6*(X 1)*(a 1)*e*(z 0)*(z 1) + 2*(X 1)*(a 1)*e*(z 1)^2 - 14*(X 2)*(a 0)*e*(z 0)*(z 1) + 4*(X 2)*(a 0)*e*(z 1)^2 + 2*(X 2)*(a 1)*e*(z 0)*(z 1) + 2*(X 3)*(a 0)*e*(z 0)*(z 1)

/-- The flux `Φ_0_2`. -/
def Phi_0_2 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  -4*(X 0)*(a 0)*e*(z 0)*(z 1) + 2*(X 0)*(a 0)*e*(z 0)*(z 2) - 2*(X 0)*(a 0)*e*(z 0)*(z 3) + 3*(X 0)*(a 0)*e*(z 1)^2 + 2*(X 0)*(a 0)*e*(z 1)*(z 2) - 2*(X 0)*(a 1)*e*(z 0)*(z 2) + 6*(X 1)*(a 0)*e*(z 0)*(z 1) + 2*(X 1)*(a 0)*e*(z 0)*(z 2) - 2*(X 1)*(a 0)*e*(z 1)^2 - 2*(X 2)*(a 0)*e*(z 0)*(z 1)

/-- `DΦ_0_2`, expanded with the jet rules. -/
def DPhi_0_2 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  16*(X 0)*(a 0)*e*(z 0)*(z 1) - 12*(X 0)*(a 0)*e*(z 0)*(z 2) + 10*(X 0)*(a 0)*e*(z 0)*(z 3) - 2*(X 0)*(a 0)*e*(z 0)*(z 4) - 16*(X 0)*(a 0)*e*(z 1)^2 + 2*(X 0)*(a 0)*e*(z 2)^2 - 4*(X 0)*(a 1)*e*(z 0)*(z 1) + 10*(X 0)*(a 1)*e*(z 0)*(z 2) - 4*(X 0)*(a 1)*e*(z 0)*(z 3) + 3*(X 0)*(a 1)*e*(z 1)^2 - 2*(X 0)*(a 2)*e*(z 0)*(z 2) - 28*(X 1)*(a 0)*e*(z 0)*(z 1) + 17*(X 1)*(a 0)*e*(z 1)^2 + 6*(X 1)*(a 1)*e*(z 0)*(z 1) - 2*(X 1)*(a 1)*e*(z 1)^2 + 14*(X 2)*(a 0)*e*(z 0)*(z 1) - 4*(X 2)*(a 0)*e*(z 1)^2 - 2*(X 2)*(a 1)*e*(z 0)*(z 1) - 2*(X 3)*(a 0)*e*(z 0)*(z 1)

theorem idAlg_0_2 (e : ℝ) (X a z : ℕ → ℝ) : T_0_2 e X a z = CZ_0_2 e X a z + DPhi_0_2 e X a z := by
  unfold T_0_2 CZ_0_2 DPhi_0_2; ring

/-- The flux identity `d/ds Φ_0_2(jets(s)) = DΦ_0_2(jets(s))` along jets obeying the rules. -/
theorem hasDerivAt_Phi_0_2 {e : ℝ → ℝ} {X a z : ℕ → ℝ → ℝ} {s : ℝ} (he : HasDerivAt e (-4 * e s) s)
    (hX : ∀ m < 3, HasDerivAt (X m) (X (m + 1) s) s) (ha : ∀ r < 2, HasDerivAt (a r) (a (r + 1) s) s)
    (hz : ∀ k < 4, HasDerivAt (z k) (z (k + 1) s) s) :
    HasDerivAt (fun t => Phi_0_2 (e t) (fun m => X m t) (fun r => a r t) (fun k => z k t))
      (DPhi_0_2 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) s := by
  have H := (((((((((((((((show HasDerivAt (X 1) (X 2 s) s from hX 1 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).const_mul (-2 : ℝ)).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).const_mul (3 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 0) (z 1 s) s from hz 0 (by norm_num))).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).const_mul (-4 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 0) (z 1 s) s from hz 0 (by norm_num))).mul (show HasDerivAt (z 3) (z 4 s) s from hz 3 (by norm_num))).const_mul (-2 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 1) (a 2 s) s from ha 1 (by norm_num))).mul he).mul (show HasDerivAt (z 0) (z 1 s) s from hz 0 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (-2 : ℝ))).add
      ((((((show HasDerivAt (X 2) (X 3 s) s from hX 2 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 0) (z 1 s) s from hz 0 (by norm_num))).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).const_mul (-2 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 0) (z 1 s) s from hz 0 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (2 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (2 : ℝ))).add
      ((((((show HasDerivAt (X 1) (X 2 s) s from hX 1 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 0) (z 1 s) s from hz 0 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (2 : ℝ))).add
      ((((((show HasDerivAt (X 1) (X 2 s) s from hX 1 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 0) (z 1 s) s from hz 0 (by norm_num))).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).const_mul (6 : ℝ)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  · simp only [DPhi_0_2, Pi.mul_apply]; ring
  · simp only [Phi_0_2, Pi.add_apply, Pi.mul_apply]; ring

/-- **The integrated divergence form** `∫ T_0_2 = ∫ Σ C_ab z_a z_b` on `[lo, hi]` (flux zero at both ends). -/
theorem divForm_0_2 {e : ℝ → ℝ} {X a z : ℕ → ℝ → ℝ} {lo hi : ℝ} (hlh : lo ≤ hi) (Bk : Finset ℝ)
    (hd : ∀ s ∈ Ioo lo hi, s ∉ Bk → HasDerivAt e (-4 * e s) s ∧ (∀ m < 3, HasDerivAt (X m) (X (m + 1) s) s) ∧
      (∀ r < 2, HasDerivAt (a r) (a (r + 1) s) s) ∧ (∀ k < 4, HasDerivAt (z k) (z (k + 1) s) s))
    (hce : ContinuousOn e (Icc lo hi)) (hcX : ∀ m < 3, ContinuousOn (X m) (Icc lo hi))
    (hca : ∀ r < 2, ContinuousOn (a r) (Icc lo hi)) (hcz : ∀ k < 4, ContinuousOn (z k) (Icc lo hi))
    (hXlo : ∀ m < 3, X m lo = 0) (hXhi : ∀ m < 3, X m hi = 0)
    (hT : IntervalIntegrable (fun s => T_0_2 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) volume lo hi)
    (hC : IntervalIntegrable (fun s => CZ_0_2 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) volume lo hi) :
    ∫ s in lo..hi, T_0_2 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s) = ∫ s in lo..hi, CZ_0_2 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s) := by
  refine K6.integral_eq_of_flux hlh Bk (R := fun s => Phi_0_2 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) ?_ ?_ ?_ ?_ hT hC
  · simp only [Phi_0_2]
    have := hcX 0 (by norm_num)
    have := hcX 1 (by norm_num)
    have := hcX 2 (by norm_num)
    have := hca 0 (by norm_num)
    have := hca 1 (by norm_num)
    have := hcz 0 (by norm_num)
    have := hcz 1 (by norm_num)
    have := hcz 2 (by norm_num)
    have := hcz 3 (by norm_num)
    fun_prop
  · simp only [Phi_0_2, hXlo 0 (by norm_num), hXlo 1 (by norm_num), hXlo 2 (by norm_num)]; ring
  · simp only [Phi_0_2, hXhi 0 (by norm_num), hXhi 1 (by norm_num), hXhi 2 (by norm_num)]; ring
  · intro s hs hB
    obtain ⟨he, hX, ha, hz⟩ := hd s hs hB
    refine (hasDerivAt_Phi_0_2 he hX ha hz).congr_deriv ?_
    rw [idAlg_0_2]; ring


/-! ### Level 1, coefficient `A_0` -/

theorem divAlg_1_0 (X0 X1 a0_0 a0_1 a0_2 a0_3 e z0 z1 z2 z3 : ℝ) :
    48*X0*a0_0*e*z0*z1 - 52*X0*a0_0*e*z1^2 + 18*X0*a0_0*e*z1*z2 - 2*X0*a0_0*e*z1*z3 - 52*X0*a0_1*e*z0*z1 + 36*X0*a0_1*e*z1^2 - 6*X0*a0_1*e*z1*z2 + 18*X0*a0_2*e*z0*z1 - 6*X0*a0_2*e*z1^2 - 2*X0*a0_3*e*z0*z1
      = (12*X0*a0_0*e*z0*z2 - 10*X0*a0_0*e*z1*z2 + 2*X0*a0_0*e*z2^2 - 10*X0*a0_1*e*z0*z2 + 4*X0*a0_1*e*z1*z2 + 2*X0*a0_2*e*z0*z2 + 12*X1*a0_0*e*z0*z1 - 10*X1*a0_0*e*z1^2 + 2*X1*a0_0*e*z1*z2 - 10*X1*a0_1*e*z0*z1 + 4*X1*a0_1*e*z1^2 + 2*X1*a0_2*e*z0*z1) + (48*X0*a0_0*e*z0*z1 - 12*X0*a0_0*e*z0*z2 - 52*X0*a0_0*e*z1^2 + 28*X0*a0_0*e*z1*z2 - 2*X0*a0_0*e*z1*z3 - 2*X0*a0_0*e*z2^2 - 52*X0*a0_1*e*z0*z1 + 10*X0*a0_1*e*z0*z2 + 36*X0*a0_1*e*z1^2 - 10*X0*a0_1*e*z1*z2 + 18*X0*a0_2*e*z0*z1 - 2*X0*a0_2*e*z0*z2 - 6*X0*a0_2*e*z1^2 - 2*X0*a0_3*e*z0*z1 - 12*X1*a0_0*e*z0*z1 + 10*X1*a0_0*e*z1^2 - 2*X1*a0_0*e*z1*z2 + 10*X1*a0_1*e*z0*z1 - 4*X1*a0_1*e*z1^2 - 2*X1*a0_2*e*z0*z1) := by
  ring

/-- `T_1_0`: the `A_0` share of `−2Ξz_1D^1(εL𝒢)` in indexed jets. -/
def T_1_0 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  48*(X 0)*(a 0)*e*(z 0)*(z 1) - 52*(X 0)*(a 0)*e*(z 1)^2 + 18*(X 0)*(a 0)*e*(z 1)*(z 2) - 2*(X 0)*(a 0)*e*(z 1)*(z 3) - 52*(X 0)*(a 1)*e*(z 0)*(z 1) + 36*(X 0)*(a 1)*e*(z 1)^2 - 6*(X 0)*(a 1)*e*(z 1)*(z 2) + 18*(X 0)*(a 2)*e*(z 0)*(z 1) - 6*(X 0)*(a 2)*e*(z 1)^2 - 2*(X 0)*(a 3)*e*(z 0)*(z 1)

/-- The quadratic form `Σ C_ab z_a z_b` (signed table). -/
def CZ_1_0 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  12*(X 0)*(a 0)*e*(z 0)*(z 2) - 10*(X 0)*(a 0)*e*(z 1)*(z 2) + 2*(X 0)*(a 0)*e*(z 2)^2 - 10*(X 0)*(a 1)*e*(z 0)*(z 2) + 4*(X 0)*(a 1)*e*(z 1)*(z 2) + 2*(X 0)*(a 2)*e*(z 0)*(z 2) + 12*(X 1)*(a 0)*e*(z 0)*(z 1) - 10*(X 1)*(a 0)*e*(z 1)^2 + 2*(X 1)*(a 0)*e*(z 1)*(z 2) - 10*(X 1)*(a 1)*e*(z 0)*(z 1) + 4*(X 1)*(a 1)*e*(z 1)^2 + 2*(X 1)*(a 2)*e*(z 0)*(z 1)

/-- The flux `Φ_1_0`. -/
def Phi_1_0 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  -12*(X 0)*(a 0)*e*(z 0)*(z 1) + 10*(X 0)*(a 0)*e*(z 1)^2 - 2*(X 0)*(a 0)*e*(z 1)*(z 2) + 10*(X 0)*(a 1)*e*(z 0)*(z 1) - 4*(X 0)*(a 1)*e*(z 1)^2 - 2*(X 0)*(a 2)*e*(z 0)*(z 1)

/-- `DΦ_1_0`, expanded with the jet rules. -/
def DPhi_1_0 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  48*(X 0)*(a 0)*e*(z 0)*(z 1) - 12*(X 0)*(a 0)*e*(z 0)*(z 2) - 52*(X 0)*(a 0)*e*(z 1)^2 + 28*(X 0)*(a 0)*e*(z 1)*(z 2) - 2*(X 0)*(a 0)*e*(z 1)*(z 3) - 2*(X 0)*(a 0)*e*(z 2)^2 - 52*(X 0)*(a 1)*e*(z 0)*(z 1) + 10*(X 0)*(a 1)*e*(z 0)*(z 2) + 36*(X 0)*(a 1)*e*(z 1)^2 - 10*(X 0)*(a 1)*e*(z 1)*(z 2) + 18*(X 0)*(a 2)*e*(z 0)*(z 1) - 2*(X 0)*(a 2)*e*(z 0)*(z 2) - 6*(X 0)*(a 2)*e*(z 1)^2 - 2*(X 0)*(a 3)*e*(z 0)*(z 1) - 12*(X 1)*(a 0)*e*(z 0)*(z 1) + 10*(X 1)*(a 0)*e*(z 1)^2 - 2*(X 1)*(a 0)*e*(z 1)*(z 2) + 10*(X 1)*(a 1)*e*(z 0)*(z 1) - 4*(X 1)*(a 1)*e*(z 1)^2 - 2*(X 1)*(a 2)*e*(z 0)*(z 1)

theorem idAlg_1_0 (e : ℝ) (X a z : ℕ → ℝ) : T_1_0 e X a z = CZ_1_0 e X a z + DPhi_1_0 e X a z := by
  unfold T_1_0 CZ_1_0 DPhi_1_0; ring

/-- The flux identity `d/ds Φ_1_0(jets(s)) = DΦ_1_0(jets(s))` along jets obeying the rules. -/
theorem hasDerivAt_Phi_1_0 {e : ℝ → ℝ} {X a z : ℕ → ℝ → ℝ} {s : ℝ} (he : HasDerivAt e (-4 * e s) s)
    (hX : ∀ m < 1, HasDerivAt (X m) (X (m + 1) s) s) (ha : ∀ r < 3, HasDerivAt (a r) (a (r + 1) s) s)
    (hz : ∀ k < 3, HasDerivAt (z k) (z (k + 1) s) s) :
    HasDerivAt (fun t => Phi_1_0 (e t) (fun m => X m t) (fun r => a r t) (fun k => z k t))
      (DPhi_1_0 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) s := by
  have H := (((((((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 1) (a 2 s) s from ha 1 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).const_mul (-4 : ℝ)).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).const_mul (10 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 0) (z 1 s) s from hz 0 (by norm_num))).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).const_mul (-12 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (-2 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 2) (a 3 s) s from ha 2 (by norm_num))).mul he).mul (show HasDerivAt (z 0) (z 1 s) s from hz 0 (by norm_num))).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).const_mul (-2 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 1) (a 2 s) s from ha 1 (by norm_num))).mul he).mul (show HasDerivAt (z 0) (z 1 s) s from hz 0 (by norm_num))).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).const_mul (10 : ℝ)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  · simp only [DPhi_1_0, Pi.mul_apply]; ring
  · simp only [Phi_1_0, Pi.add_apply, Pi.mul_apply]; ring

/-- **The integrated divergence form** `∫ T_1_0 = ∫ Σ C_ab z_a z_b` on `[lo, hi]` (flux zero at both ends). -/
theorem divForm_1_0 {e : ℝ → ℝ} {X a z : ℕ → ℝ → ℝ} {lo hi : ℝ} (hlh : lo ≤ hi) (Bk : Finset ℝ)
    (hd : ∀ s ∈ Ioo lo hi, s ∉ Bk → HasDerivAt e (-4 * e s) s ∧ (∀ m < 1, HasDerivAt (X m) (X (m + 1) s) s) ∧
      (∀ r < 3, HasDerivAt (a r) (a (r + 1) s) s) ∧ (∀ k < 3, HasDerivAt (z k) (z (k + 1) s) s))
    (hce : ContinuousOn e (Icc lo hi)) (hcX : ∀ m < 1, ContinuousOn (X m) (Icc lo hi))
    (hca : ∀ r < 3, ContinuousOn (a r) (Icc lo hi)) (hcz : ∀ k < 3, ContinuousOn (z k) (Icc lo hi))
    (hXlo : ∀ m < 1, X m lo = 0) (hXhi : ∀ m < 1, X m hi = 0)
    (hT : IntervalIntegrable (fun s => T_1_0 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) volume lo hi)
    (hC : IntervalIntegrable (fun s => CZ_1_0 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) volume lo hi) :
    ∫ s in lo..hi, T_1_0 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s) = ∫ s in lo..hi, CZ_1_0 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s) := by
  refine K6.integral_eq_of_flux hlh Bk (R := fun s => Phi_1_0 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) ?_ ?_ ?_ ?_ hT hC
  · simp only [Phi_1_0]
    have := hcX 0 (by norm_num)
    have := hca 0 (by norm_num)
    have := hca 1 (by norm_num)
    have := hca 2 (by norm_num)
    have := hcz 0 (by norm_num)
    have := hcz 1 (by norm_num)
    have := hcz 2 (by norm_num)
    fun_prop
  · simp only [Phi_1_0, hXlo 0 (by norm_num)]; ring
  · simp only [Phi_1_0, hXhi 0 (by norm_num)]; ring
  · intro s hs hB
    obtain ⟨he, hX, ha, hz⟩ := hd s hs hB
    refine (hasDerivAt_Phi_1_0 he hX ha hz).congr_deriv ?_
    rw [idAlg_1_0]; ring


/-! ### Level 1, coefficient `A_1` -/

theorem divAlg_1_1 (X0 X1 X2 a1_0 a1_1 a1_2 a1_3 e z1 z2 z3 z4 : ℝ) :
    48*X0*a1_0*e*z1^2 - 52*X0*a1_0*e*z1*z2 + 18*X0*a1_0*e*z1*z3 - 2*X0*a1_0*e*z1*z4 - 52*X0*a1_1*e*z1^2 + 36*X0*a1_1*e*z1*z2 - 6*X0*a1_1*e*z1*z3 + 18*X0*a1_2*e*z1^2 - 6*X0*a1_2*e*z1*z2 - 2*X0*a1_3*e*z1^2
      = (12*X0*a1_0*e*z1*z2 - 6*X0*a1_0*e*z2^2 - 10*X0*a1_1*e*z1*z2 + 3*X0*a1_1*e*z2^2 + 2*X0*a1_2*e*z1*z2 + 12*X1*a1_0*e*z1^2 - 2*X1*a1_0*e*z1*z2 - 3*X1*a1_0*e*z2^2 - 10*X1*a1_1*e*z1^2 + 2*X1*a1_1*e*z1*z2 + 2*X1*a1_2*e*z1^2 - 2*X2*a1_0*e*z1*z2) + (48*X0*a1_0*e*z1^2 - 64*X0*a1_0*e*z1*z2 + 18*X0*a1_0*e*z1*z3 - 2*X0*a1_0*e*z1*z4 + 6*X0*a1_0*e*z2^2 - 52*X0*a1_1*e*z1^2 + 46*X0*a1_1*e*z1*z2 - 6*X0*a1_1*e*z1*z3 - 3*X0*a1_1*e*z2^2 + 18*X0*a1_2*e*z1^2 - 8*X0*a1_2*e*z1*z2 - 2*X0*a1_3*e*z1^2 - 12*X1*a1_0*e*z1^2 + 2*X1*a1_0*e*z1*z2 + 3*X1*a1_0*e*z2^2 + 10*X1*a1_1*e*z1^2 - 2*X1*a1_1*e*z1*z2 - 2*X1*a1_2*e*z1^2 + 2*X2*a1_0*e*z1*z2) := by
  ring

/-- `T_1_1`: the `A_1` share of `−2Ξz_1D^1(εL𝒢)` in indexed jets. -/
def T_1_1 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  48*(X 0)*(a 0)*e*(z 1)^2 - 52*(X 0)*(a 0)*e*(z 1)*(z 2) + 18*(X 0)*(a 0)*e*(z 1)*(z 3) - 2*(X 0)*(a 0)*e*(z 1)*(z 4) - 52*(X 0)*(a 1)*e*(z 1)^2 + 36*(X 0)*(a 1)*e*(z 1)*(z 2) - 6*(X 0)*(a 1)*e*(z 1)*(z 3) + 18*(X 0)*(a 2)*e*(z 1)^2 - 6*(X 0)*(a 2)*e*(z 1)*(z 2) - 2*(X 0)*(a 3)*e*(z 1)^2

/-- The quadratic form `Σ C_ab z_a z_b` (signed table). -/
def CZ_1_1 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  12*(X 0)*(a 0)*e*(z 1)*(z 2) - 6*(X 0)*(a 0)*e*(z 2)^2 - 10*(X 0)*(a 1)*e*(z 1)*(z 2) + 3*(X 0)*(a 1)*e*(z 2)^2 + 2*(X 0)*(a 2)*e*(z 1)*(z 2) + 12*(X 1)*(a 0)*e*(z 1)^2 - 2*(X 1)*(a 0)*e*(z 1)*(z 2) - 3*(X 1)*(a 0)*e*(z 2)^2 - 10*(X 1)*(a 1)*e*(z 1)^2 + 2*(X 1)*(a 1)*e*(z 1)*(z 2) + 2*(X 1)*(a 2)*e*(z 1)^2 - 2*(X 2)*(a 0)*e*(z 1)*(z 2)

/-- The flux `Φ_1_1`. -/
def Phi_1_1 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  -12*(X 0)*(a 0)*e*(z 1)^2 + 10*(X 0)*(a 0)*e*(z 1)*(z 2) - 2*(X 0)*(a 0)*e*(z 1)*(z 3) + (X 0)*(a 0)*e*(z 2)^2 + 10*(X 0)*(a 1)*e*(z 1)^2 - 4*(X 0)*(a 1)*e*(z 1)*(z 2) - 2*(X 0)*(a 2)*e*(z 1)^2 + 2*(X 1)*(a 0)*e*(z 1)*(z 2)

/-- `DΦ_1_1`, expanded with the jet rules. -/
def DPhi_1_1 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  48*(X 0)*(a 0)*e*(z 1)^2 - 64*(X 0)*(a 0)*e*(z 1)*(z 2) + 18*(X 0)*(a 0)*e*(z 1)*(z 3) - 2*(X 0)*(a 0)*e*(z 1)*(z 4) + 6*(X 0)*(a 0)*e*(z 2)^2 - 52*(X 0)*(a 1)*e*(z 1)^2 + 46*(X 0)*(a 1)*e*(z 1)*(z 2) - 6*(X 0)*(a 1)*e*(z 1)*(z 3) - 3*(X 0)*(a 1)*e*(z 2)^2 + 18*(X 0)*(a 2)*e*(z 1)^2 - 8*(X 0)*(a 2)*e*(z 1)*(z 2) - 2*(X 0)*(a 3)*e*(z 1)^2 - 12*(X 1)*(a 0)*e*(z 1)^2 + 2*(X 1)*(a 0)*e*(z 1)*(z 2) + 3*(X 1)*(a 0)*e*(z 2)^2 + 10*(X 1)*(a 1)*e*(z 1)^2 - 2*(X 1)*(a 1)*e*(z 1)*(z 2) - 2*(X 1)*(a 2)*e*(z 1)^2 + 2*(X 2)*(a 0)*e*(z 1)*(z 2)

theorem idAlg_1_1 (e : ℝ) (X a z : ℕ → ℝ) : T_1_1 e X a z = CZ_1_1 e X a z + DPhi_1_1 e X a z := by
  unfold T_1_1 CZ_1_1 DPhi_1_1; ring

/-- The flux identity `d/ds Φ_1_1(jets(s)) = DΦ_1_1(jets(s))` along jets obeying the rules. -/
theorem hasDerivAt_Phi_1_1 {e : ℝ → ℝ} {X a z : ℕ → ℝ → ℝ} {s : ℝ} (he : HasDerivAt e (-4 * e s) s)
    (hX : ∀ m < 2, HasDerivAt (X m) (X (m + 1) s) s) (ha : ∀ r < 3, HasDerivAt (a r) (a (r + 1) s) s)
    (hz : ∀ k < 4, HasDerivAt (z k) (z (k + 1) s) s) :
    HasDerivAt (fun t => Phi_1_1 (e t) (fun m => X m t) (fun r => a r t) (fun k => z k t))
      (DPhi_1_1 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) s := by
  have H := (((((((((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (1 : ℝ)).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).const_mul (-12 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 2) (a 3 s) s from ha 2 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).const_mul (-2 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 1) (a 2 s) s from ha 1 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).const_mul (10 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 1) (a 2 s) s from ha 1 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (-4 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 3) (z 4 s) s from hz 3 (by norm_num))).const_mul (-2 : ℝ))).add
      ((((((show HasDerivAt (X 1) (X 2 s) s from hX 1 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (2 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (10 : ℝ)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  · simp only [DPhi_1_1, Pi.mul_apply]; ring
  · simp only [Phi_1_1, Pi.add_apply, Pi.mul_apply]; ring

/-- **The integrated divergence form** `∫ T_1_1 = ∫ Σ C_ab z_a z_b` on `[lo, hi]` (flux zero at both ends). -/
theorem divForm_1_1 {e : ℝ → ℝ} {X a z : ℕ → ℝ → ℝ} {lo hi : ℝ} (hlh : lo ≤ hi) (Bk : Finset ℝ)
    (hd : ∀ s ∈ Ioo lo hi, s ∉ Bk → HasDerivAt e (-4 * e s) s ∧ (∀ m < 2, HasDerivAt (X m) (X (m + 1) s) s) ∧
      (∀ r < 3, HasDerivAt (a r) (a (r + 1) s) s) ∧ (∀ k < 4, HasDerivAt (z k) (z (k + 1) s) s))
    (hce : ContinuousOn e (Icc lo hi)) (hcX : ∀ m < 2, ContinuousOn (X m) (Icc lo hi))
    (hca : ∀ r < 3, ContinuousOn (a r) (Icc lo hi)) (hcz : ∀ k < 4, ContinuousOn (z k) (Icc lo hi))
    (hXlo : ∀ m < 2, X m lo = 0) (hXhi : ∀ m < 2, X m hi = 0)
    (hT : IntervalIntegrable (fun s => T_1_1 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) volume lo hi)
    (hC : IntervalIntegrable (fun s => CZ_1_1 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) volume lo hi) :
    ∫ s in lo..hi, T_1_1 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s) = ∫ s in lo..hi, CZ_1_1 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s) := by
  refine K6.integral_eq_of_flux hlh Bk (R := fun s => Phi_1_1 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) ?_ ?_ ?_ ?_ hT hC
  · simp only [Phi_1_1]
    have := hcX 0 (by norm_num)
    have := hcX 1 (by norm_num)
    have := hca 0 (by norm_num)
    have := hca 1 (by norm_num)
    have := hca 2 (by norm_num)
    have := hcz 1 (by norm_num)
    have := hcz 2 (by norm_num)
    have := hcz 3 (by norm_num)
    fun_prop
  · simp only [Phi_1_1, hXlo 0 (by norm_num), hXlo 1 (by norm_num)]; ring
  · simp only [Phi_1_1, hXhi 0 (by norm_num), hXhi 1 (by norm_num)]; ring
  · intro s hs hB
    obtain ⟨he, hX, ha, hz⟩ := hd s hs hB
    refine (hasDerivAt_Phi_1_1 he hX ha hz).congr_deriv ?_
    rw [idAlg_1_1]; ring


/-! ### Level 1, coefficient `A_2` -/

theorem divAlg_1_2 (X0 X1 X2 X3 a2_0 a2_1 a2_2 a2_3 e z1 z2 z3 z4 z5 : ℝ) :
    48*X0*a2_0*e*z1*z2 - 52*X0*a2_0*e*z1*z3 + 18*X0*a2_0*e*z1*z4 - 2*X0*a2_0*e*z1*z5 - 52*X0*a2_1*e*z1*z2 + 36*X0*a2_1*e*z1*z3 - 6*X0*a2_1*e*z1*z4 + 18*X0*a2_2*e*z1*z2 - 6*X0*a2_2*e*z1*z3 - 2*X0*a2_3*e*z1*z2
      = (8*X0*a2_0*e*z2^2 - 2*X0*a2_0*e*z3^2 - 5*X0*a2_1*e*z2^2 + X0*a2_2*e*z2^2 + 4*X1*a2_0*e*z1*z2 - 5*X1*a2_0*e*z2^2 - X1*a2_1*e*z2^2 - 6*X2*a2_0*e*z1*z2 + 4*X2*a2_0*e*z2^2 + 2*X3*a2_0*e*z1*z2) + (48*X0*a2_0*e*z1*z2 - 52*X0*a2_0*e*z1*z3 + 18*X0*a2_0*e*z1*z4 - 2*X0*a2_0*e*z1*z5 - 8*X0*a2_0*e*z2^2 + 2*X0*a2_0*e*z3^2 - 52*X0*a2_1*e*z1*z2 + 36*X0*a2_1*e*z1*z3 - 6*X0*a2_1*e*z1*z4 + 5*X0*a2_1*e*z2^2 + 18*X0*a2_2*e*z1*z2 - 6*X0*a2_2*e*z1*z3 - X0*a2_2*e*z2^2 - 2*X0*a2_3*e*z1*z2 - 4*X1*a2_0*e*z1*z2 + 5*X1*a2_0*e*z2^2 + X1*a2_1*e*z2^2 + 6*X2*a2_0*e*z1*z2 - 4*X2*a2_0*e*z2^2 - 2*X3*a2_0*e*z1*z2) := by
  ring

/-- `T_1_2`: the `A_2` share of `−2Ξz_1D^1(εL𝒢)` in indexed jets. -/
def T_1_2 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  48*(X 0)*(a 0)*e*(z 1)*(z 2) - 52*(X 0)*(a 0)*e*(z 1)*(z 3) + 18*(X 0)*(a 0)*e*(z 1)*(z 4) - 2*(X 0)*(a 0)*e*(z 1)*(z 5) - 52*(X 0)*(a 1)*e*(z 1)*(z 2) + 36*(X 0)*(a 1)*e*(z 1)*(z 3) - 6*(X 0)*(a 1)*e*(z 1)*(z 4) + 18*(X 0)*(a 2)*e*(z 1)*(z 2) - 6*(X 0)*(a 2)*e*(z 1)*(z 3) - 2*(X 0)*(a 3)*e*(z 1)*(z 2)

/-- The quadratic form `Σ C_ab z_a z_b` (signed table). -/
def CZ_1_2 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  8*(X 0)*(a 0)*e*(z 2)^2 - 2*(X 0)*(a 0)*e*(z 3)^2 - 5*(X 0)*(a 1)*e*(z 2)^2 + (X 0)*(a 2)*e*(z 2)^2 + 4*(X 1)*(a 0)*e*(z 1)*(z 2) - 5*(X 1)*(a 0)*e*(z 2)^2 - (X 1)*(a 1)*e*(z 2)^2 - 6*(X 2)*(a 0)*e*(z 1)*(z 2) + 4*(X 2)*(a 0)*e*(z 2)^2 + 2*(X 3)*(a 0)*e*(z 1)*(z 2)

/-- The flux `Φ_1_2`. -/
def Phi_1_2 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  -12*(X 0)*(a 0)*e*(z 1)*(z 2) + 10*(X 0)*(a 0)*e*(z 1)*(z 3) - 2*(X 0)*(a 0)*e*(z 1)*(z 4) - (X 0)*(a 0)*e*(z 2)^2 + 2*(X 0)*(a 0)*e*(z 2)*(z 3) + 10*(X 0)*(a 1)*e*(z 1)*(z 2) - 4*(X 0)*(a 1)*e*(z 1)*(z 3) + (X 0)*(a 1)*e*(z 2)^2 - 2*(X 0)*(a 2)*e*(z 1)*(z 2) - 2*(X 1)*(a 0)*e*(z 1)*(z 2) + 2*(X 1)*(a 0)*e*(z 1)*(z 3) - 2*(X 1)*(a 0)*e*(z 2)^2 + 2*(X 1)*(a 1)*e*(z 1)*(z 2) - 2*(X 2)*(a 0)*e*(z 1)*(z 2)

/-- `DΦ_1_2`, expanded with the jet rules. -/
def DPhi_1_2 (e : ℝ) (X a z : ℕ → ℝ) : ℝ :=
  48*(X 0)*(a 0)*e*(z 1)*(z 2) - 52*(X 0)*(a 0)*e*(z 1)*(z 3) + 18*(X 0)*(a 0)*e*(z 1)*(z 4) - 2*(X 0)*(a 0)*e*(z 1)*(z 5) - 8*(X 0)*(a 0)*e*(z 2)^2 + 2*(X 0)*(a 0)*e*(z 3)^2 - 52*(X 0)*(a 1)*e*(z 1)*(z 2) + 36*(X 0)*(a 1)*e*(z 1)*(z 3) - 6*(X 0)*(a 1)*e*(z 1)*(z 4) + 5*(X 0)*(a 1)*e*(z 2)^2 + 18*(X 0)*(a 2)*e*(z 1)*(z 2) - 6*(X 0)*(a 2)*e*(z 1)*(z 3) - (X 0)*(a 2)*e*(z 2)^2 - 2*(X 0)*(a 3)*e*(z 1)*(z 2) - 4*(X 1)*(a 0)*e*(z 1)*(z 2) + 5*(X 1)*(a 0)*e*(z 2)^2 + (X 1)*(a 1)*e*(z 2)^2 + 6*(X 2)*(a 0)*e*(z 1)*(z 2) - 4*(X 2)*(a 0)*e*(z 2)^2 - 2*(X 3)*(a 0)*e*(z 1)*(z 2)

theorem idAlg_1_2 (e : ℝ) (X a z : ℕ → ℝ) : T_1_2 e X a z = CZ_1_2 e X a z + DPhi_1_2 e X a z := by
  unfold T_1_2 CZ_1_2 DPhi_1_2; ring

/-- The flux identity `d/ds Φ_1_2(jets(s)) = DΦ_1_2(jets(s))` along jets obeying the rules. -/
theorem hasDerivAt_Phi_1_2 {e : ℝ → ℝ} {X a z : ℕ → ℝ → ℝ} {s : ℝ} (he : HasDerivAt e (-4 * e s) s)
    (hX : ∀ m < 3, HasDerivAt (X m) (X (m + 1) s) s) (ha : ∀ r < 3, HasDerivAt (a r) (a (r + 1) s) s)
    (hz : ∀ k < 5, HasDerivAt (z k) (z (k + 1) s) s) :
    HasDerivAt (fun t => Phi_1_2 (e t) (fun m => X m t) (fun r => a r t) (fun k => z k t))
      (DPhi_1_2 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) s := by
  have H := (((((((((((((((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 1) (a 2 s) s from ha 1 (by norm_num))).mul he).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (1 : ℝ)).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (-1 : ℝ))).add
      ((((((show HasDerivAt (X 1) (X 2 s) s from hX 1 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (-2 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (-12 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 1) (a 2 s) s from ha 1 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 3) (z 4 s) s from hz 3 (by norm_num))).const_mul (-4 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 4) (z 5 s) s from hz 4 (by norm_num))).const_mul (-2 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 2) (a 3 s) s from ha 2 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (-2 : ℝ))).add
      ((((((show HasDerivAt (X 1) (X 2 s) s from hX 1 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (-2 : ℝ))).add
      ((((((show HasDerivAt (X 2) (X 3 s) s from hX 2 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (-2 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).mul (show HasDerivAt (z 3) (z 4 s) s from hz 3 (by norm_num))).const_mul (2 : ℝ))).add
      ((((((show HasDerivAt (X 1) (X 2 s) s from hX 1 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 3) (z 4 s) s from hz 3 (by norm_num))).const_mul (2 : ℝ))).add
      ((((((show HasDerivAt (X 1) (X 2 s) s from hX 1 (by norm_num)).mul (show HasDerivAt (a 1) (a 2 s) s from ha 1 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (2 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 0) (a 1 s) s from ha 0 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 3) (z 4 s) s from hz 3 (by norm_num))).const_mul (10 : ℝ))).add
      ((((((show HasDerivAt (X 0) (X 1 s) s from hX 0 (by norm_num)).mul (show HasDerivAt (a 1) (a 2 s) s from ha 1 (by norm_num))).mul he).mul (show HasDerivAt (z 1) (z 2 s) s from hz 1 (by norm_num))).mul (show HasDerivAt (z 2) (z 3 s) s from hz 2 (by norm_num))).const_mul (10 : ℝ)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  · simp only [DPhi_1_2, Pi.mul_apply]; ring
  · simp only [Phi_1_2, Pi.add_apply, Pi.mul_apply]; ring

/-- **The integrated divergence form** `∫ T_1_2 = ∫ Σ C_ab z_a z_b` on `[lo, hi]` (flux zero at both ends). -/
theorem divForm_1_2 {e : ℝ → ℝ} {X a z : ℕ → ℝ → ℝ} {lo hi : ℝ} (hlh : lo ≤ hi) (Bk : Finset ℝ)
    (hd : ∀ s ∈ Ioo lo hi, s ∉ Bk → HasDerivAt e (-4 * e s) s ∧ (∀ m < 3, HasDerivAt (X m) (X (m + 1) s) s) ∧
      (∀ r < 3, HasDerivAt (a r) (a (r + 1) s) s) ∧ (∀ k < 5, HasDerivAt (z k) (z (k + 1) s) s))
    (hce : ContinuousOn e (Icc lo hi)) (hcX : ∀ m < 3, ContinuousOn (X m) (Icc lo hi))
    (hca : ∀ r < 3, ContinuousOn (a r) (Icc lo hi)) (hcz : ∀ k < 5, ContinuousOn (z k) (Icc lo hi))
    (hXlo : ∀ m < 3, X m lo = 0) (hXhi : ∀ m < 3, X m hi = 0)
    (hT : IntervalIntegrable (fun s => T_1_2 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) volume lo hi)
    (hC : IntervalIntegrable (fun s => CZ_1_2 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) volume lo hi) :
    ∫ s in lo..hi, T_1_2 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s) = ∫ s in lo..hi, CZ_1_2 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s) := by
  refine K6.integral_eq_of_flux hlh Bk (R := fun s => Phi_1_2 (e s) (fun m => X m s) (fun r => a r s) (fun k => z k s)) ?_ ?_ ?_ ?_ hT hC
  · simp only [Phi_1_2]
    have := hcX 0 (by norm_num)
    have := hcX 1 (by norm_num)
    have := hcX 2 (by norm_num)
    have := hca 0 (by norm_num)
    have := hca 1 (by norm_num)
    have := hca 2 (by norm_num)
    have := hcz 1 (by norm_num)
    have := hcz 2 (by norm_num)
    have := hcz 3 (by norm_num)
    have := hcz 4 (by norm_num)
    fun_prop
  · simp only [Phi_1_2, hXlo 0 (by norm_num), hXlo 1 (by norm_num), hXlo 2 (by norm_num)]; ring
  · simp only [Phi_1_2, hXhi 0 (by norm_num), hXhi 1 (by norm_num), hXhi 2 (by norm_num)]; ring
  · intro s hs hB
    obtain ⟨he, hX, ha, hz⟩ := hd s hs hB
    refine (hasDerivAt_Phi_1_2 he hX ha hz).congr_deriv ?_
    rw [idAlg_1_2]; ring


/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Div.divForm_1_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms divForm_1_2
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Div.divForm_0_0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms divForm_0_0
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Div.hasDerivAt_Phi_1_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasDerivAt_Phi_1_2
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Div.idAlg_1_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms idAlg_1_2
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Div.divAlg_1_0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms divAlg_1_0

end CWFlow.Hairclip.Step3.SA.D1.Div
