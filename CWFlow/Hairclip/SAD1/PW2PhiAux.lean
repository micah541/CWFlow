import CWFlow.Hairclip.SAD1.ConvCore3
import CWFlow.Hairclip.SAD1.NumD1Basis
import CWFlow.Hairclip.SAProof.Phi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# D1_L2 fork D2: auxiliary lemmas for the cubic ramp density (Lemma Φ, chain route)

Records `writeup/lean_wp/D1_L2/LOG_D2.md`. New file. Elementary pieces of the cube split of the chain
(`assembly_rep.py:151–163`, `trc`): `(a+b)³ ≤ (1+η)²a³ + (1+η⁻¹)²b³`; integrals against `Dom` majorants; the reverse
weight transfer `εω(σ)/σ ≤ (1+κ)μ(σ)` (`κ = (1+ε_c)(1+e/13)⁵ − 1`) and the length bound of the `ln σ`-interval.
-/

open Set Real MeasureTheory intervalIntegral Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW2.D2

open Conv

/-- `(a + b)³ ≤ (1 + η)² a³ + (1 + η⁻¹)² b³` for `a, b ≥ 0`, `η > 0` (`trc`). -/
theorem cube_split {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) :
    (a + b) ^ 3 ≤ (1 + t) ^ 2 * a ^ 3 + (1 + t⁻¹) ^ 2 * b ^ 3 := by
  have key : 0 ≤ (a * t - b) ^ 2 * (a * t ^ 2 + 2 * a * t + 2 * b * t + b) := by positivity
  have e : t ^ 2 * ((1 + t) ^ 2 * a ^ 3 + (1 + t⁻¹) ^ 2 * b ^ 3 - (a + b) ^ 3)
      = (a * t - b) ^ 2 * (a * t ^ 2 + 2 * a * t + 2 * b * t + b) := by
    field_simp; ring
  have ht2 : 0 < t ^ 2 := by positivity
  have : 0 ≤ (1 + t) ^ 2 * a ^ 3 + (1 + t⁻¹) ^ 2 * b ^ 3 - (a + b) ^ 3 := by
    by_contra hc; rw [not_le] at hc
    have := mul_neg_of_pos_of_neg ht2 hc
    linarith
  linarith

/-- **Linear form of `integral_le_of_dom`**: `∫ q ≤ C₁N² + C₂M²` for `0 ≤ q ≤ C₁μf² + C₂μg²`. -/
theorem integral_le_of_dom_lin {a b : ℝ} (hab : a ≤ b) {μ f g q : ℝ → ℝ} {N M C1 C2 : ℝ} (hC1 : 0 ≤ C1)
    (hC2 : 0 ≤ C2) (hq : ∀ σ ∈ Ioc a b, 0 ≤ q σ ∧ q σ ≤ C1 * (μ σ * f σ ^ 2) + C2 * (μ σ * g σ ^ 2))
    (hf : Dom a b μ f N) (hg : Dom a b μ g M) :
    (∫ σ in a..b, q σ) ≤ C1 * N ^ 2 + C2 * M ^ 2 := by
  have key : ∀ δ : ℝ, 0 < δ → (∫ σ in a..b, q σ) ≤ C1 * (N + δ) ^ 2 + C2 * (M + δ) ^ 2 := by
    intro δ hδ
    obtain ⟨g1, hi1, hp1, hI1⟩ := hf (N + δ) (by linarith)
    obtain ⟨g2, hi2, hp2, hI2⟩ := hg (M + δ) (by linarith)
    have hG : IntervalIntegrable (fun σ => C1 * g1 σ + C2 * g2 σ) volume a b :=
      (hi1.const_mul _).add (hi2.const_mul _)
    refine (integral_le_of_nonneg_le hab hG fun σ hσ => ⟨(hq σ hσ).1, ?_⟩).trans ?_
    · exact (hq σ hσ).2.trans (add_le_add (mul_le_mul_of_nonneg_left (hp1 σ hσ) hC1)
        (mul_le_mul_of_nonneg_left (hp2 σ hσ) hC2))
    · rw [intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hI1 hC1) (mul_le_mul_of_nonneg_left hI2 hC2)
  have hcont : Continuous fun δ : ℝ => C1 * (N + δ) ^ 2 + C2 * (M + δ) ^ 2 := by fun_prop
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ hδ => key δ hδ)
  simpa using this

/-- **Integral against a dominated weight**: `∫ ν f² ≤ C N²` if `0 ≤ ν ≤ Cμ` on `(a, b]` and `‖f‖_μ ≤ N`. -/
theorem integral_le_of_dom_weight {a b : ℝ} (hab : a ≤ b) {μ ν f : ℝ → ℝ} {N C : ℝ} (hC : 0 ≤ C)
    (hν : ∀ σ ∈ Ioc a b, 0 ≤ ν σ ∧ ν σ ≤ C * μ σ) (hf : Dom a b μ f N) :
    (∫ σ in a..b, ν σ * f σ ^ 2) ≤ C * N ^ 2 := by
  have h := integral_le_of_dom_lin (q := fun σ => ν σ * f σ ^ 2) (C2 := 0) hab hC le_rfl
    (fun σ hσ => ⟨mul_nonneg (hν σ hσ).1 (sq_nonneg _), by
      have := mul_le_mul_of_nonneg_right (hν σ hσ).2 (sq_nonneg (f σ)); simp only [zero_mul, add_zero]; linarith⟩)
    hf (dom_zero a b μ)
  simpa using h

/-! ### The constants of the chain's Φ in Lean form -/

/-- `1 + κ = (1 + ε_c)(1 + e/13)⁵`: reverse weight transfer factor. -/
def kapP : ℝ := (1 + epsR) * (1 + eR / 13) ^ 5 - 1
/-- Lower bound of the length of `[ln σ_a, ln σ_b]`. -/
def ellLo : ℝ := 6931471803 / 10 ^ 10 - 3 * eR / (28 - eR)
/-- Lower bound of `εω` on the chart range below `28 + e`. -/
def mLo : ℝ := NumD1.epsOmY (28 + eR)

theorem eR_pos : 0 < eR := by unfold eR; norm_num
theorem epsR_pos : 0 < epsR := by unfold epsR; norm_num
theorem kapP_nonneg : 0 ≤ kapP := by unfold kapP epsR eR; norm_num
theorem ellLo_pos : 0 < ellLo := by unfold ellLo eR; norm_num
theorem mLo_pos : 0 < mLo := by unfold mLo NumD1.epsOmY eR; norm_num

/-- **Reverse weight transfer**: `εω(σ)/σ ≤ (1+κ) εω(Y)Y′/Y` from `|Y − σ| ≤ e`, `Y/(σY′) ≤ 1 + ε_c`, `σ ≥ 13`. -/
theorem rev_transfer {σ Y dY : ℝ} (hσ : 13 ≤ σ) (hY : |Y - σ| ≤ eR) (hdY : 0 < dY) (hYp : 0 < Y)
    (he : |Y / (σ * dY) - 1| ≤ epsR) :
    NumD1.epsOmY σ / σ ≤ (1 + kapP) * (NumD1.epsOmY Y * dY / Y) := by
  have hσ0 : 0 < σ := by linarith
  have h1 : Y ≤ (1 + epsR) * (σ * dY) := by
    have hp : 0 < σ * dY := mul_pos hσ0 hdY
    have := (abs_le.mp he).2
    have h' : Y / (σ * dY) ≤ 1 + epsR := by linarith
    rwa [div_le_iff₀ hp] at h'
  have h2 : Y ≤ σ * (1 + eR / 13) := by
    have := (abs_le.mp hY).2
    have : eR ≤ σ * (eR / 13) := by
      have := eR_pos; rw [show σ * (eR / 13) = eR * (σ / 13) by ring]
      exact le_mul_of_one_le_right this.le (by rw [le_div_iff₀ (by norm_num)]; linarith)
    linarith
  have hk : 1 + kapP = (1 + epsR) * (1 + eR / 13) ^ 5 := by unfold kapP; ring
  rw [hk]
  unfold NumD1.epsOmY
  have hq : 0 < 1 + eR / 13 := by have := eR_pos; positivity
  have h5 : Y ^ 5 ≤ (σ * (1 + eR / 13)) ^ 5 := pow_le_pow_left₀ hYp.le h2 5
  have h6 : Y ^ 6 ≤ (1 + epsR) * (1 + eR / 13) ^ 5 * σ ^ 6 * dY := by
    calc Y ^ 6 = Y ^ 5 * Y := by ring
      _ ≤ (σ * (1 + eR / 13)) ^ 5 * ((1 + epsR) * (σ * dY)) :=
          mul_le_mul h5 h1 hYp.le (by positivity)
      _ = (1 + epsR) * (1 + eR / 13) ^ 5 * σ ^ 6 * dY := by ring
  have hσ6 : 0 < σ ^ 6 := by positivity
  have hY6 : 0 < Y ^ 6 := by positivity
  have lhs : (σ ^ 4)⁻¹ * (28 / σ) / σ = 28 / σ ^ 6 := by field_simp
  have rhs : (1 + epsR) * (1 + eR / 13) ^ 5 * ((Y ^ 4)⁻¹ * (28 / Y) * dY / Y)
      = 28 * ((1 + epsR) * (1 + eR / 13) ^ 5 * dY) / Y ^ 6 := by field_simp
  rw [lhs, rhs, div_le_div_iff₀ hσ6 hY6]
  nlinarith [h6]

/-- `εω(e^s) ≥ εω(28 + e)` for `e^s ≤ 28 + e`. -/
theorem epsOm_ge {y : ℝ} (hy0 : 0 < y) (hy : y ≤ 28 + eR) : mLo ≤ NumD1.epsOmY y := by
  unfold mLo NumD1.epsOmY
  have h1 : 0 < 28 + eR := by have := eR_pos; linarith
  have e1 : ((28 + eR) ^ 4)⁻¹ * (28 / (28 + eR)) = 28 / (28 + eR) ^ 5 := by field_simp
  have e2 : (y ^ 4)⁻¹ * (28 / y) = 28 / y ^ 5 := by field_simp
  rw [e1, e2]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hy0.le hy 5)

/-- **Length of the `ln σ` interval**: `ln σ_b − ln σ_a ≥ ℓ_lo` for `σ_a ≤ 14 + e`, `σ_b ≥ 28 − e`. -/
theorem ell_ge {σa σb : ℝ} (ha0 : 0 < σa) (ha : σa ≤ 14 + eR) (hb : 28 - eR ≤ σb) :
    ellLo ≤ Real.log σb - Real.log σa := by
  have he := eR_pos
  have hb0 : 0 < 28 - eR := by unfold eR; norm_num
  have h1 : Real.log ((28 - eR) / (14 + eR)) ≤ Real.log σb - Real.log σa := by
    rw [← Real.log_div (by linarith) ha0.ne']
    exact Real.log_le_log (by positivity) (div_le_div₀ (by linarith) hb ha0 ha)
  have h2 : (28 - eR) / (14 + eR) = 2 * ((28 - eR) / (28 + 2 * eR)) := by field_simp; ring
  have h3 : Real.log ((28 - eR) / (14 + eR)) = Real.log 2 + Real.log ((28 - eR) / (28 + 2 * eR)) := by
    rw [h2, Real.log_mul (by norm_num) (by positivity)]
  have h4 : 1 - (28 + 2 * eR) / (28 - eR) ≤ Real.log ((28 - eR) / (28 + 2 * eR)) := by
    have := Real.one_sub_inv_le_log_of_pos (show 0 < (28 - eR) / (28 + 2 * eR) by positivity)
    rwa [inv_div] at this
  have h5 : 1 - (28 + 2 * eR) / (28 - eR) = -(3 * eR / (28 - eR)) := by field_simp; ring
  have h6 := Real.log_two_gt_d9
  unfold ellLo
  linarith

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.D2.cube_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cube_split
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.D2.rev_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rev_transfer
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.D2.ell_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ell_ge
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.D2.integral_le_of_dom_lin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms integral_le_of_dom_lin

end CWFlow.Hairclip.Step3.SA.D1.PW2.D2
