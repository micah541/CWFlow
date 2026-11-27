import CWFlow.Hairclip.LemmaO.Coef
import CWFlow.Hairclip.Prelude

/-!
# WP-23a unit U3: coefficient jets of (A) to order 2 (levels 0, 1)

Design `writeup/lean_wp/WP23a_DESIGN/DESIGN_D1.md` §2.3 (risk R-3 alternative). Text `SA:91–94`
(`lemmaU/bulk/fix27_texts_v44/lemmaS_A_v44.tex`): `𝒢 = A₂u_ss + A₁u_s + A₀u` with `A₂ = 𝔞(V)`,
`A₁ = −𝔞(V) + 𝔟(V)(V_s + U_s)`, `A₀ = Δ̄𝔞(U_ss − U_s) + Δ̄𝔟 U_s²` (difference quotients), `𝔞 = (1+p²)⁻²`,
`𝔟 = −3p(1+p²)⁻³` (`LemmaO.coefA`, `coefB`).

* `coefA3 = 𝔞‴ = −24p(5p²−3)(1+p²)⁻⁵`, `coefB3 = 𝔟‴ = 18(35p⁴−42p²+3)(1+p²)⁻⁶` (sympy record:
  `lean_wp/WP23a_L/L_LOG.md`), with `HasDerivAt` from `LemmaO.coefA2`, `LemmaO.coefC4` (`= 𝔟″`).
* **Difference quotients as explicit rational functions** (R-3 alternative: no singularity at `u = 0`):
  `dqA U V = −(U+V)(2+U²+V²)/((1+U²)²(1+V²)²)`, `dqB U V = −3Q(U,V)/((1+U²)³(1+V²)³)`, `Q` the polynomial quotient
  of `V(1+U²)³ − U(1+V²)³` by `V − U`. Exact identities `𝔞(V) − 𝔞(U) = (V−U)·dqA U V` (`coefA_sub`), likewise `𝔟`;
  integral form `dqA U V = ∫₀¹ 𝔞′(U + θ(V−U)) dθ` (`dqA_eq_integral`, the form the chain bounds by `faa`); both are
  `C^∞` on `ℝ²` (`contDiff_dqA`, `contDiff_dqB`).
* **Faà di Bruno to order 2, by hand**: the jets `A_i^{(r)}`, `r ≤ 2`, `i = 1, 2`, as explicit expressions in the
  jets `V₀..V₃`, `U₁..U₃` (`A2j`, `A1j`), with the `HasDerivAt` chain `D A_i^{(r)} = A_i^{(r+1)}`, `r ≤ 1`
  (`hasDerivAt_A2j`, `hasDerivAt_A1j`). `A₀`'s jets are taken from `contDiff_dqA/B` (abstract `iteratedDeriv`).
* `slopeG_sub`: the pointwise algebra `G(V) − G(U) = A₂u_ss + A₁u_s + A₀u` at one point, from jet values.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.Coef

open LemmaO (coefA coefB coefA1 coefA2 coefB1 coefC4 hasDerivAt_coefA hasDerivAt_coefB hasDerivAt_coefA1
  hasDerivAt_coefB1)

/-! ### Third derivatives -/

/-- `𝔞‴(p) = −24p(5p² − 3)(1+p²)⁻⁵`. -/
def coefA3 (p : ℝ) : ℝ := -24 * p * (5 * p ^ 2 - 3) * ((1 + p ^ 2) ^ 5)⁻¹
/-- `𝔟‴(p) = 18(35p⁴ − 42p² + 3)(1+p²)⁻⁶`. -/
def coefB3 (p : ℝ) : ℝ := 18 * (35 * p ^ 4 - 42 * p ^ 2 + 3) * ((1 + p ^ 2) ^ 6)⁻¹

theorem sq1_pos (p : ℝ) : 0 < 1 + p ^ 2 := by positivity

/-- `d/dp (N(p)·(1+p²)^{−(k+1)}) = (N′(1+p²) − 2(k+1)pN)(1+p²)^{−(k+2)}`. -/
theorem hasDerivAt_ratl {N : ℝ → ℝ} {N' : ℝ} (k : ℕ) (p : ℝ) (hN : HasDerivAt N N' p) :
    HasDerivAt (fun p => N p * ((1 + p ^ 2) ^ (k + 1))⁻¹)
      ((N' * (1 + p ^ 2) - 2 * (k + 1) * p * N p) * ((1 + p ^ 2) ^ (k + 2))⁻¹) p := by
  have hs := (sq1_pos p).ne'
  have hS : HasDerivAt (fun p : ℝ => 1 + p ^ 2) (2 * p) p := by
    simpa using (hasDerivAt_pow 2 p).const_add 1
  have hP : HasDerivAt (fun p : ℝ => (1 + p ^ 2) ^ (k + 1)) (((k : ℝ) + 1) * (1 + p ^ 2) ^ k * (2 * p)) p := by
    have := hS.pow (k + 1)
    simp only [Nat.add_sub_cancel] at this
    exact this.congr_deriv (by push_cast; ring)
  have hI : HasDerivAt (fun p : ℝ => ((1 + p ^ 2) ^ (k + 1))⁻¹)
      (-(((k : ℝ) + 1) * (1 + p ^ 2) ^ k * (2 * p)) / ((1 + p ^ 2) ^ (k + 1)) ^ 2) p :=
    hP.inv (pow_ne_zero _ hs)
  refine (hN.mul hI).congr_deriv ?_
  have hk : (1 + p ^ 2) ^ k ≠ 0 := pow_ne_zero _ hs
  rw [show (1 + p ^ 2) ^ (k + 2) = (1 + p ^ 2) ^ k * (1 + p ^ 2) * (1 + p ^ 2) by ring,
    show (1 + p ^ 2) ^ (k + 1) = (1 + p ^ 2) ^ k * (1 + p ^ 2) by ring]
  field_simp
  ring

theorem hasDerivAt_coefA2 (p : ℝ) : HasDerivAt coefA2 (coefA3 p) p := by
  have hN : HasDerivAt (fun p : ℝ => -4 * (1 - 5 * p ^ 2)) (40 * p) p := by
    have := (((hasDerivAt_pow 2 p).const_mul (5 : ℝ)).const_sub 1).const_mul (-4 : ℝ)
    exact this.congr_deriv (by push_cast; ring)
  have h := hasDerivAt_ratl 3 p hN
  have e : coefA2 = fun p => -4 * (1 - 5 * p ^ 2) * ((1 + p ^ 2) ^ (3 + 1))⁻¹ := by
    funext y; simp [coefA2]
  rw [e]; refine h.congr_deriv ?_
  have hs := (sq1_pos p).ne'
  simp only [coefA3]; field_simp; push_cast; ring

theorem hasDerivAt_coefC4 (p : ℝ) : HasDerivAt coefC4 (coefB3 p) p := by
  have hN : HasDerivAt (fun p : ℝ => -18 * p * (5 * p ^ 2 - 3)) (-270 * p ^ 2 + 54) p := by
    have h1 := ((hasDerivAt_id' p).const_mul (-18 : ℝ)).mul
      (((hasDerivAt_pow 2 p).const_mul (5 : ℝ)).sub_const 3)
    exact h1.congr_deriv (by push_cast; ring)
  have h := hasDerivAt_ratl 4 p hN
  have e : coefC4 = fun p => -18 * p * (5 * p ^ 2 - 3) * ((1 + p ^ 2) ^ (4 + 1))⁻¹ := by
    funext y; simp [coefC4]
  rw [e]; refine h.congr_deriv ?_
  have hs := (sq1_pos p).ne'
  simp only [coefB3]; field_simp; push_cast; ring

theorem continuous_of_hasDerivAt {f g : ℝ → ℝ} (h : ∀ p, HasDerivAt f (g p) p) : Continuous f :=
  continuous_iff_continuousAt.2 fun p => (h p).continuousAt

theorem continuous_coefA1 : Continuous coefA1 := continuous_of_hasDerivAt hasDerivAt_coefA1
theorem continuous_coefB1 : Continuous coefB1 := continuous_of_hasDerivAt hasDerivAt_coefB1

/-! ### Difference quotients -/

/-- `Δ̄𝔞(U, V) = (𝔞(V) − 𝔞(U))/(V − U)`, as a rational function without singularity. -/
def dqA (U V : ℝ) : ℝ := -(U + V) * (2 + U ^ 2 + V ^ 2) * (((1 + U ^ 2) ^ 2)⁻¹ * ((1 + V ^ 2) ^ 2)⁻¹)

/-- The polynomial quotient `(V(1+U²)³ − U(1+V²)³)/(V − U)`. -/
def qB (U V : ℝ) : ℝ :=
  1 - 3 * U * V - 3 * U * V ^ 3 - 3 * U ^ 2 * V ^ 2 - 3 * U ^ 3 * V - U * V ^ 5 - U ^ 2 * V ^ 4 - U ^ 3 * V ^ 3
    - U ^ 4 * V ^ 2 - U ^ 5 * V

/-- `Δ̄𝔟(U, V) = (𝔟(V) − 𝔟(U))/(V − U)`. -/
def dqB (U V : ℝ) : ℝ := -3 * qB U V * (((1 + U ^ 2) ^ 3)⁻¹ * ((1 + V ^ 2) ^ 3)⁻¹)

theorem qB_mul (U V : ℝ) : (V - U) * qB U V = V * (1 + U ^ 2) ^ 3 - U * (1 + V ^ 2) ^ 3 := by
  unfold qB; ring

theorem coefA_sub (U V : ℝ) : coefA V - coefA U = (V - U) * dqA U V := by
  have hU := (sq1_pos U).ne'; have hV := (sq1_pos V).ne'
  unfold coefA dqA; field_simp; ring

theorem coefB_sub (U V : ℝ) : coefB V - coefB U = (V - U) * dqB U V := by
  have hU := (sq1_pos U).ne'; have hV := (sq1_pos V).ne'
  have e := qB_mul U V
  unfold coefB dqB
  rw [show (V - U) * (-3 * qB U V * (((1 + U ^ 2) ^ 3)⁻¹ * ((1 + V ^ 2) ^ 3)⁻¹))
      = -3 * ((V - U) * qB U V) * (((1 + U ^ 2) ^ 3)⁻¹ * ((1 + V ^ 2) ^ 3)⁻¹) by ring, e]
  field_simp; ring

theorem dqA_self (U : ℝ) : dqA U U = coefA1 U := by
  have hU := (sq1_pos U).ne'
  unfold dqA coefA1; field_simp; ring

/-- **The integral form** `Δ̄𝔞(U, V) = ∫₀¹ 𝔞′(U + θ(V − U)) dθ` (the form bounded by the chain's `faa`). -/
theorem dqA_eq_integral (U V : ℝ) : dqA U V = ∫ θ in (0 : ℝ)..1, coefA1 (U + θ * (V - U)) := by
  have hc : Continuous fun θ : ℝ => coefA1 (U + θ * (V - U)) := continuous_coefA1.comp (by fun_prop)
  have hd : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun θ => coefA (U + θ * (V - U)))
      (coefA1 (U + θ * (V - U)) * (V - U)) θ := fun θ _ => by
    exact ((hasDerivAt_coefA _).comp θ (((hasDerivAt_id θ).mul_const (V - U)).const_add U)).congr_deriv
      (by simp)
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hc.mul continuous_const).intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const] at hF
  simp only [one_mul, zero_mul, add_zero, add_sub_cancel] at hF
  rcases eq_or_ne V U with h | h
  · subst h; simp [dqA_self]
  · have h' : V - U ≠ 0 := sub_ne_zero.2 h
    rw [coefA_sub] at hF
    exact mul_right_cancel₀ h' (by rw [mul_comm (dqA U V), hF])

theorem contDiff_dqA : ContDiff ℝ ⊤ fun q : ℝ × ℝ => dqA q.1 q.2 := by
  unfold dqA
  refine ((contDiff_fst.add contDiff_snd).neg.mul ((contDiff_const.add (contDiff_fst.pow 2)).add
    (contDiff_snd.pow 2))).mul ((((contDiff_const.add (contDiff_fst.pow 2)).pow 2).inv fun q => ?_).mul
    (((contDiff_const.add (contDiff_snd.pow 2)).pow 2).inv fun q => ?_))
  · exact pow_ne_zero _ (sq1_pos _).ne'
  · exact pow_ne_zero _ (sq1_pos _).ne'

theorem contDiff_dqB : ContDiff ℝ ⊤ fun q : ℝ × ℝ => dqB q.1 q.2 := by
  unfold dqB qB
  refine (contDiff_const.mul (by fun_prop)).mul ((((contDiff_const.add (contDiff_fst.pow 2)).pow 3).inv
    fun q => ?_).mul (((contDiff_const.add (contDiff_snd.pow 2)).pow 3).inv fun q => ?_))
  · exact pow_ne_zero _ (sq1_pos _).ne'
  · exact pow_ne_zero _ (sq1_pos _).ne'

/-! ### Faà di Bruno to order 2 and the jets of `A₂`, `A₁` -/

/-- The jets of `A₂ = 𝔞(V)`: `r = 0, 1, 2` (`V k` = `∂_s^k V`). -/
def A2j (V : ℕ → ℝ) : ℕ → ℝ
  | 0 => coefA (V 0)
  | 1 => coefA1 (V 0) * V 1
  | 2 => coefA2 (V 0) * V 1 ^ 2 + coefA1 (V 0) * V 2
  | _ => 0

/-- The jets of `A₁ = −𝔞(V) + 𝔟(V)(V_s + U_s)`: `r = 0, 1, 2` (`U k` = `∂_s^k U`). -/
def A1j (V U : ℕ → ℝ) : ℕ → ℝ
  | 0 => -coefA (V 0) + coefB (V 0) * (V 1 + U 1)
  | 1 => -(coefA1 (V 0) * V 1) + coefB1 (V 0) * V 1 * (V 1 + U 1) + coefB (V 0) * (V 2 + U 2)
  | 2 => -(coefA2 (V 0) * V 1 ^ 2 + coefA1 (V 0) * V 2)
      + (coefC4 (V 0) * V 1 ^ 2 + coefB1 (V 0) * V 2) * (V 1 + U 1)
      + 2 * (coefB1 (V 0) * V 1) * (V 2 + U 2) + coefB (V 0) * (V 3 + U 3)
  | _ => 0

variable {V U : ℕ → ℝ → ℝ} {s : ℝ}

/-- `D A₂^{(r)} = A₂^{(r+1)}`, `r ≤ 1`, along jets `V k` with `D V_k = V_{k+1}` (`k ≤ 2`). -/
theorem hasDerivAt_A2j (hV : ∀ k < 3, HasDerivAt (V k) (V (k + 1) s) s) (r : ℕ) (hr : r < 2) :
    HasDerivAt (fun t => A2j (fun k => V k t) r) (A2j (fun k => V k s) (r + 1)) s := by
  have h0 : HasDerivAt (V 0) (V 1 s) s := hV 0 (by norm_num)
  have h1 : HasDerivAt (V 1) (V 2 s) s := hV 1 (by norm_num)
  have h2 : HasDerivAt (V 2) (V 3 s) s := hV 2 (by norm_num)
  have hA := (hasDerivAt_coefA (V 0 s)).comp s h0
  have hA1 := (hasDerivAt_coefA1 (V 0 s)).comp s h0
  interval_cases r
  · have H := hA
    simp only [Function.comp_def] at H
    simp only [A2j]
    exact H
  · have H := hA1.mul h1
    simp only [Function.comp_def] at H
    simp only [A2j]
    exact H.congr_deriv (by ring)

/-- `D A₁^{(r)} = A₁^{(r+1)}`, `r ≤ 1`, along jets `V k`, `U k` (`k ≤ 2`). -/
theorem hasDerivAt_A1j (hV : ∀ k < 3, HasDerivAt (V k) (V (k + 1) s) s)
    (hU : ∀ k < 3, HasDerivAt (U k) (U (k + 1) s) s) (r : ℕ) (hr : r < 2) :
    HasDerivAt (fun t => A1j (fun k => V k t) (fun k => U k t) r)
      (A1j (fun k => V k s) (fun k => U k s) (r + 1)) s := by
  have h0 : HasDerivAt (V 0) (V 1 s) s := hV 0 (by norm_num)
  have h1 : HasDerivAt (V 1) (V 2 s) s := hV 1 (by norm_num)
  have h2 : HasDerivAt (V 2) (V 3 s) s := hV 2 (by norm_num)
  have g1 : HasDerivAt (U 1) (U 2 s) s := hU 1 (by norm_num)
  have g2 : HasDerivAt (U 2) (U 3 s) s := hU 2 (by norm_num)
  have hA := (hasDerivAt_coefA (V 0 s)).comp s h0
  have hA1 := (hasDerivAt_coefA1 (V 0 s)).comp s h0
  have hB := (hasDerivAt_coefB (V 0 s)).comp s h0
  have hB1 := (hasDerivAt_coefB1 (V 0 s)).comp s h0
  interval_cases r
  · have H := hA.neg.add (hB.mul (h1.add g1))
    simp only [Function.comp_def] at H
    simp only [A1j]
    exact H.congr_deriv (by simp only [Pi.add_apply]; ring)
  · have H := ((hA1.mul h1).neg.add ((hB1.mul h1).mul (h1.add g1))).add (hB.mul (h2.add g2))
    simp only [Function.comp_def] at H
    simp only [A1j]
    exact H.congr_deriv (by simp only [Pi.add_apply, Pi.mul_apply]; ring)

/-! ### The pointwise decomposition of `G(V) − G(U)` -/

/-- `G` at one point from jet values: `𝔞(V₀)(V₂ − V₁) + 𝔟(V₀)V₁²` (`SA/Defs.lean` `slopeG`). -/
def Gpt (V0 V1 V2 : ℝ) : ℝ := coefA V0 * (V2 - V1) + coefB V0 * V1 ^ 2

/-- `A₀ = Δ̄𝔞(U_ss − U_s) + Δ̄𝔟 U_s²` at one point. -/
def A0pt (U0 U1 U2 V0 : ℝ) : ℝ := dqA U0 V0 * (U2 - U1) + dqB U0 V0 * U1 ^ 2

/-- **(A:eq:u), coefficient algebra** (`SA:91–92`): with `u_k = V_k − U_k`,
`G(V) − G(U) = A₂u₂ + A₁u₁ + A₀u₀`, `A₂ = 𝔞(V)`, `A₁ = −𝔞(V) + 𝔟(V)(V₁ + U₁)`. -/
theorem slopeG_sub (V0 V1 V2 U0 U1 U2 : ℝ) :
    Gpt V0 V1 V2 - Gpt U0 U1 U2 =
      coefA V0 * (V2 - U2) + (-coefA V0 + coefB V0 * (V1 + U1)) * (V1 - U1) + A0pt U0 U1 U2 V0 * (V0 - U0) := by
  have ha := coefA_sub U0 V0
  have hb := coefB_sub U0 V0
  unfold Gpt A0pt
  linear_combination (U2 - U1) * ha + U1 ^ 2 * hb

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Coef.dqA_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dqA_eq_integral
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Coef.slopeG_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slopeG_sub
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Coef.hasDerivAt_A1j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasDerivAt_A1j
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Coef.hasDerivAt_coefC4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasDerivAt_coefC4

end CWFlow.Hairclip.Step3.SA.D1.Coef
