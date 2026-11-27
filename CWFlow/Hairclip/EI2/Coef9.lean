import CWFlow.Hairclip.EI2.ModL2b
import Mathlib.Analysis.Calculus.Deriv.Pi

/-!
# WP-21c: calculus of the zone-table coefficients `Coef9` (for `N_low′`, `ei:133–134` at level 2)

The stage-C2 table rows `X^a = D X|_{g′=0}` (`EIS.Dtot`) and `X^b = ∂X/∂U₁` (`EIS.dU1`) are stated through partial
derivatives of a coefficient `X(k, m, p, q, U₀, U₁, a₂, a₃, a₄)` written as `deriv` of one-slot slices. Here:

* `U9 F`: the coefficient as a function on `Fin 9 → ℝ`; `pd F v i = fderiv (U9 F) v (eᵢ)`;
* `Dtot_eq_pd`, `dU1_eq_pd`: if `U9 F` is differentiable at the jet point, the slice derivatives are the partials, so
  `Dtot F = Σᵢ pdᵢ rᵢ` with the rule `r = (m, p/4, −kq, 1 + kp, U₁, a₂, a₃, a₄, a₅)` and `dU1 F = pd₅`;
* `hasDerivAt_comp9`: the chain rule `(F∘γ)′ = Σᵢ pdᵢ γᵢ′`;
* `hasDerivAt_atB`: along the state, `x ↦ X(x; w, w′)` has derivative `X^a + X^b·w″` off `B` (`ei:44`:
  `|DX| ≤ X^a + X^b|g′|`; here `γ′ = r + w″e₅` since `U₁′ = u₀″ + w″`).
-/

open Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EI2

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS

/-- A coefficient as a function on `Fin 9 → ℝ`. -/
def U9 (F : Coef9) (v : Fin 9 → ℝ) : ℝ := F (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)

/-- The `i`-th partial derivative. -/
def pd (F : Coef9) (v : Fin 9 → ℝ) (i : Fin 9) : ℝ := fderiv ℝ (U9 F) v (Pi.single i 1)

/-- The jet point. -/
def v9 (k m p q U0 U1 a2 a3 a4 : ℝ) : Fin 9 → ℝ := ![k, m, p, q, U0, U1, a2, a3, a4]

/-- The rule `r` of `Dtot` (`c2_t3d.py:43`, `g′ = 0`). -/
def r9 (k m p q U1 a2 a3 a4 a5 : ℝ) : Fin 9 → ℝ := ![m, p / 4, -(k * q), 1 + k * p, U1, a2, a3, a4, a5]

theorem sum9 (f : Fin 9 → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight]; simp only [add_assoc]; rfl

theorem hasDerivAt_upd (F : Coef9) {v : Fin 9 → ℝ} (h : DifferentiableAt ℝ (U9 F) v) (i : Fin 9) :
    HasDerivAt (fun t => U9 F (Function.update v i t)) (pd F v i) (v i) := by
  have h' : HasFDerivAt (U9 F) (fderiv ℝ (U9 F) v) (Function.update v i (v i)) := by
    rw [Function.update_eq_self]; exact h.hasFDerivAt
  exact h'.comp_hasDerivAt (v i) (hasDerivAt_update v i (v i))

section slices
variable (F : Coef9) (k m p q U0 U1 a2 a3 a4 : ℝ)

theorem sl0 : (fun t => F t m p q U0 U1 a2 a3 a4) = fun t => U9 F (Function.update (v9 k m p q U0 U1 a2 a3 a4) 0 t) := by
  funext t; simp [U9, v9]
theorem sl1 : (fun t => F k t p q U0 U1 a2 a3 a4) = fun t => U9 F (Function.update (v9 k m p q U0 U1 a2 a3 a4) 1 t) := by
  funext t; simp [U9, v9]
theorem sl2 : (fun t => F k m t q U0 U1 a2 a3 a4) = fun t => U9 F (Function.update (v9 k m p q U0 U1 a2 a3 a4) 2 t) := by
  funext t; simp [U9, v9]
theorem sl3 : (fun t => F k m p t U0 U1 a2 a3 a4) = fun t => U9 F (Function.update (v9 k m p q U0 U1 a2 a3 a4) 3 t) := by
  funext t; simp [U9, v9]
theorem sl4 : (fun t => F k m p q t U1 a2 a3 a4) = fun t => U9 F (Function.update (v9 k m p q U0 U1 a2 a3 a4) 4 t) := by
  funext t; simp [U9, v9]
theorem sl5 : (fun t => F k m p q U0 t a2 a3 a4) = fun t => U9 F (Function.update (v9 k m p q U0 U1 a2 a3 a4) 5 t) := by
  funext t; simp [U9, v9]
theorem sl6 : (fun t => F k m p q U0 U1 t a3 a4) = fun t => U9 F (Function.update (v9 k m p q U0 U1 a2 a3 a4) 6 t) := by
  funext t; simp [U9, v9]
theorem sl7 : (fun t => F k m p q U0 U1 a2 t a4) = fun t => U9 F (Function.update (v9 k m p q U0 U1 a2 a3 a4) 7 t) := by
  funext t; simp [U9, v9]
theorem sl8 : (fun t => F k m p q U0 U1 a2 a3 t) = fun t => U9 F (Function.update (v9 k m p q U0 U1 a2 a3 a4) 8 t) := by
  funext t; simp [U9, v9]

end slices

theorem deriv_sl {F : Coef9} {v : Fin 9 → ℝ} (h : DifferentiableAt ℝ (U9 F) v) (i : Fin 9) {f : ℝ → ℝ}
    (hf : f = fun t => U9 F (Function.update v i t)) : deriv f (v i) = pd F v i := by
  rw [hf]; exact (hasDerivAt_upd F h i).deriv

theorem Dtot_eq_pd (F : Coef9) {k m p q U0 U1 a2 a3 a4 a5 : ℝ}
    (h : DifferentiableAt ℝ (U9 F) (v9 k m p q U0 U1 a2 a3 a4)) :
    Dtot F k m p q U0 U1 a2 a3 a4 a5
      = ∑ i, pd F (v9 k m p q U0 U1 a2 a3 a4) i * r9 k m p q U1 a2 a3 a4 a5 i := by
  have e0 := deriv_sl h 0 (sl0 F k m p q U0 U1 a2 a3 a4)
  have e1 := deriv_sl h 1 (sl1 F k m p q U0 U1 a2 a3 a4)
  have e2 := deriv_sl h 2 (sl2 F k m p q U0 U1 a2 a3 a4)
  have e3 := deriv_sl h 3 (sl3 F k m p q U0 U1 a2 a3 a4)
  have e4 := deriv_sl h 4 (sl4 F k m p q U0 U1 a2 a3 a4)
  have e5 := deriv_sl h 5 (sl5 F k m p q U0 U1 a2 a3 a4)
  have e6 := deriv_sl h 6 (sl6 F k m p q U0 U1 a2 a3 a4)
  have e7 := deriv_sl h 7 (sl7 F k m p q U0 U1 a2 a3 a4)
  have e8 := deriv_sl h 8 (sl8 F k m p q U0 U1 a2 a3 a4)
  simp only [v9, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2 e3 e4 e5 e6 e7 e8
  unfold Dtot
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]
  rw [sum9]
  simp only [r9, v9, Matrix.cons_val]

theorem dU1_eq_pd (F : Coef9) {k m p q U0 U1 a2 a3 a4 : ℝ}
    (h : DifferentiableAt ℝ (U9 F) (v9 k m p q U0 U1 a2 a3 a4)) :
    dU1 F k m p q U0 U1 a2 a3 a4 = pd F (v9 k m p q U0 U1 a2 a3 a4) 5 := by
  have e5 := deriv_sl h 5 (sl5 F k m p q U0 U1 a2 a3 a4)
  simp only [v9, Matrix.cons_val] at e5
  unfold dU1
  rw [e5]; rfl

/-- The chain rule along a curve of jets. -/
theorem hasDerivAt_comp9 (F : Coef9) {γ : Fin 9 → ℝ → ℝ} {γ' : Fin 9 → ℝ} {x : ℝ}
    (hF : DifferentiableAt ℝ (U9 F) (fun i => γ i x)) (hγ : ∀ i, HasDerivAt (γ i) (γ' i) x) :
    HasDerivAt (fun y => U9 F (fun i => γ i y)) (∑ i, pd F (fun i => γ i x) i * γ' i) x := by
  have h := hF.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_pi.2 hγ)
  have e : γ' = ∑ i, γ' i • (Pi.single i (1 : ℝ) : Fin 9 → ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have key : (fderiv ℝ (U9 F) (fun i => γ i x)) γ' = ∑ i, pd F (fun i => γ i x) i * γ' i := by
    calc (fderiv ℝ (U9 F) (fun i => γ i x)) γ'
        = (fderiv ℝ (U9 F) (fun i => γ i x)) (∑ i, γ' i • (Pi.single i (1 : ℝ) : Fin 9 → ℝ)) := by rw [← e]
      _ = ∑ i, pd F (fun i => γ i x) i * γ' i := by
          rw [map_sum]
          simp only [map_smul, smul_eq_mul, pd]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  exact h.congr_deriv key

/-! ### Along the state -/

section state

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {α : ℝ} {w : ℝ → ℝ}

/-- The jet curve `γ_U(x) = (k, m, p, q, u₀ + w, u₀′ + w′, u₀″, u₀‴, u₀⁗)`. -/
def gU (S : Shrinker) (D : SlowData) (α : ℝ) (w : ℝ → ℝ) : Fin 9 → ℝ → ℝ :=
  ![S.k, S.m, S.p, S.q, fun y => u0d D α y 0 + w y, fun y => u0d D α y 1 + deriv w y, fun y => u0d D α y 2,
    fun y => u0d D α y 3, fun y => u0d D α y 4]

/-- The slow jet curve `γ₀(x) = (k, m, p, q, u₀, u₀′, u₀″, u₀‴, u₀⁗)`. -/
def g0 (S : Shrinker) (D : SlowData) (α : ℝ) : Fin 9 → ℝ → ℝ :=
  ![S.k, S.m, S.p, S.q, fun y => u0d D α y 0, fun y => u0d D α y 1, fun y => u0d D α y 2,
    fun y => u0d D α y 3, fun y => u0d D α y 4]

theorem gU_pt (x : ℝ) : (fun i => gU S D α w i x)
    = v9 (S.k x) (S.m x) (S.p x) (S.q x) (u0d D α x 0 + w x) (u0d D α x 1 + deriv w x) (u0d D α x 2)
        (u0d D α x 3) (u0d D α x 4) := by
  funext i; fin_cases i <;> rfl

theorem g0_pt (x : ℝ) : (fun i => g0 S D α i x)
    = v9 (S.k x) (S.m x) (S.p x) (S.q x) (u0d D α x 0) (u0d D α x 1) (u0d D α x 2) (u0d D α x 3)
        (u0d D α x 4) := by
  funext i; fin_cases i <;> rfl

theorem atB_eq (F : Coef9) (y : ℝ) : atB S D F α y (w y) (deriv w y) = U9 F (fun i => gU S D α w i y) := by
  rw [gU_pt]; rfl

theorem hasDerivAt_u0d (hr : EIReg D B w) {x : ℝ} (hx : x ∈ Icc xIR0 xOR1) (hB : x ∉ B) (j : ℕ) (hj : j < 5) :
    HasDerivAt (fun y => u0d D α y j) (u0d D α x (j + 1)) x := by
  rcases Nat.lt_or_ge j 4 with h | h
  · exact EIJoin.hd_ud x j h
  · obtain rfl : j = 4 := by omega
    exact EIJoin.u0_d4 hr hx hB

/-- **The coefficient along the state**: derivative `X^a + X^b·w″` off `B`. -/
theorem hasDerivAt_atB (hr : EIReg D B w) (F : Coef9) {x : ℝ} (hx : x ∈ Ioo xIR0 xOR1) (hB : x ∉ B)
    (hF : DifferentiableAt ℝ (U9 F) (fun i => gU S D α w i x)) :
    HasDerivAt (fun y => atB S D F α y (w y) (deriv w y))
      (atBa S D F α x (w x) (deriv w x) + atBb S D F α x (w x) (deriv w x) * iteratedDeriv 2 w x) x := by
  have hxI := Ioo_subset_Icc_self hx
  have hO := EIJoin.mem_O61 hxI
  set γ' : Fin 9 → ℝ := ![S.m x, S.p x / 4, -(S.k x * S.q x), 1 + S.k x * S.p x, u0d D α x 1 + deriv w x,
    u0d D α x 2 + iteratedDeriv 2 w x, u0d D α x 3, u0d D α x 4, u0d D α x 5]
  have hγ : ∀ i, HasDerivAt (gU S D α w i) (γ' i) x := by
    intro i; fin_cases i
    · exact GraphOp.Fr.hasDerivAt_k S x
    · exact GraphOp.Fr.hasDerivAt_m S x
    · exact GraphOp.Fr.hasDerivAt_p S x
    · exact GraphOp.Fr.hasDerivAt_q S x
    · exact (hasDerivAt_u0d hr hxI hB 0 (by norm_num)).add (EI.hasDerivAt_w hr hO)
    · exact (hasDerivAt_u0d hr hxI hB 1 (by norm_num)).add (EI.hasDerivAt_w1 hr hO)
    · exact hasDerivAt_u0d hr hxI hB 2 (by norm_num)
    · exact hasDerivAt_u0d hr hxI hB 3 (by norm_num)
    · exact hasDerivAt_u0d hr hxI hB 4 (by norm_num)
  have h := hasDerivAt_comp9 F hF hγ
  have e : (fun y => atB S D F α y (w y) (deriv w y)) = fun y => U9 F (fun i => gU S D α w i y) :=
    funext fun y => atB_eq F y
  rw [e]
  convert h using 1
  rw [gU_pt] at hF ⊢
  unfold atBa atBb
  rw [Dtot_eq_pd F hF, dU1_eq_pd F hF, sum9, sum9]
  simp only [r9, γ', Matrix.cons_val]
  ring

/-- **The slow coefficient along `x`**: `x ↦ X(x; u₀)` has derivative `Dtot X` (`U₁′ = u₀″` exactly) off `B`. -/
theorem hasDerivAt_at0 (hr : EIReg D B w) (F : Coef9) {x : ℝ} (hx : x ∈ Ioo xIR0 xOR1) (hB : x ∉ B)
    (hF : DifferentiableAt ℝ (U9 F) (fun i => g0 S D α i x)) :
    HasDerivAt (fun y => U9 F (fun i => g0 S D α i y))
      (Dtot F (S.k x) (S.m x) (S.p x) (S.q x) (u0d D α x 0) (u0d D α x 1) (u0d D α x 2) (u0d D α x 3)
        (u0d D α x 4) (u0d D α x 5)) x := by
  have hxI := Ioo_subset_Icc_self hx
  set γ' : Fin 9 → ℝ := ![S.m x, S.p x / 4, -(S.k x * S.q x), 1 + S.k x * S.p x, u0d D α x 1,
    u0d D α x 2, u0d D α x 3, u0d D α x 4, u0d D α x 5]
  have hγ : ∀ i, HasDerivAt (g0 S D α i) (γ' i) x := by
    intro i; fin_cases i
    · exact GraphOp.Fr.hasDerivAt_k S x
    · exact GraphOp.Fr.hasDerivAt_m S x
    · exact GraphOp.Fr.hasDerivAt_p S x
    · exact GraphOp.Fr.hasDerivAt_q S x
    · exact hasDerivAt_u0d hr hxI hB 0 (by norm_num)
    · exact hasDerivAt_u0d hr hxI hB 1 (by norm_num)
    · exact hasDerivAt_u0d hr hxI hB 2 (by norm_num)
    · exact hasDerivAt_u0d hr hxI hB 3 (by norm_num)
    · exact hasDerivAt_u0d hr hxI hB 4 (by norm_num)
  have h := hasDerivAt_comp9 F hF hγ
  convert h using 1
  rw [g0_pt] at hF ⊢
  rw [Dtot_eq_pd F hF, sum9, sum9]
  simp only [r9, γ', Matrix.cons_val]

end state

/-- info: 'CWFlow.Hairclip.EI2.hasDerivAt_atB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasDerivAt_atB
/-- info: 'CWFlow.Hairclip.EI2.hasDerivAt_at0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasDerivAt_at0

end CWFlow.Hairclip.EI2
