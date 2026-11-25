import CWFlow.Hairclip.LemmaO.Smoothstep

/-!
# Lemma O: the `L²` norm of a cutoff's derivative (WP-1)

`‖ζ′_{ρ,ω}‖²_{L²(−X,X)} = 2S₁₁/ω` when `ρ + ω ≤ X`; for `θ = ζ_p = ζ_{1,w}` this is `‖θ′‖ = √(2S₁₁/w)`
(`writeup/lemmaO/lemmaO.tex` l.136, used in the weak bound, Lemma 4).
-/

open Set Real MeasureTheory

noncomputable section

namespace CWFlow.Hairclip.LemmaO

private lemma sstep1_of_nonpos {σ : ℝ} (h : σ ≤ 0) : sstep1 σ = 0 := by
  simp [sstep1, clamp01_of_nonpos h, sPoly1]

private lemma sstep1_of_one_le {σ : ℝ} (h : 1 ≤ σ) : sstep1 σ = 0 := by
  simp [sstep1, clamp01_of_one_le h, sPoly1]

/-- `∫_a^d S′² = S₁₁` whenever `a ≤ 0` and `1 ≤ d` (`S′ = 0` off `[0,1]`). -/
theorem integral_sstep1_sq_of {a d : ℝ} (ha : a ≤ 0) (hd : 1 ≤ d) : ∫ σ in a..d, sstep1 σ ^ 2 = S11 := by
  have hc : Continuous (fun σ => sstep1 σ ^ 2) := continuous_sstep1.pow 2
  have i : ∀ p q : ℝ, IntervalIntegrable (fun σ => sstep1 σ ^ 2) volume p q :=
    fun p q => hc.intervalIntegrable p q
  rw [← intervalIntegral.integral_add_adjacent_intervals (i a 0) (i 0 d),
    ← intervalIntegral.integral_add_adjacent_intervals (i 0 1) (i 1 d), integral_sstep1_sq]
  have z1 : ∫ σ in a..0, sstep1 σ ^ 2 = 0 := by
    have e : EqOn (fun σ => sstep1 σ ^ 2) (fun _ => (0 : ℝ)) (uIcc a 0) := by
      intro σ hσ; rw [uIcc_of_le ha] at hσ; simp [sstep1_of_nonpos hσ.2]
    rw [intervalIntegral.integral_congr e]; simp
  have z2 : ∫ σ in (1 : ℝ)..d, sstep1 σ ^ 2 = 0 := by
    have e : EqOn (fun σ => sstep1 σ ^ 2) (fun _ => (0 : ℝ)) (uIcc 1 d) := by
      intro σ hσ; rw [uIcc_of_le hd] at hσ; simp [sstep1_of_one_le hσ.1]
    rw [intervalIntegral.integral_congr e]; simp
  rw [z1, z2]; ring

/-- `∫_{−X}^{X} ζ′_{ρ,ω}² = 2S₁₁/ω` for `ρ, ω > 0`, `ρ + ω ≤ X`. -/
theorem integral_cutoff1_sq {ρ wd X : ℝ} (hw : 0 < wd) (hX : ρ + wd ≤ X) (hρ : 0 ≤ ρ) :
    ∫ x in (-X)..X, cutoff1 ρ wd x ^ 2 = 2 * S11 / wd := by
  set k : ℝ → ℝ := fun x => sstep1 ((ρ + wd - |x|) / wd) ^ 2 / wd ^ 2 with hkdef
  have hk : ∀ x, cutoff1 ρ wd x ^ 2 = k x := by
    intro x; simp only [cutoff1, k]; split_ifs <;> ring
  simp_rw [hk]
  have hkc : Continuous k := by
    simp only [k]; exact ((continuous_sstep1.comp (by fun_prop)).pow 2).div_const _
  have i : ∀ p q : ℝ, IntervalIntegrable k volume p q := fun p q => hkc.intervalIntegrable p q
  rw [← intervalIntegral.integral_add_adjacent_intervals (i (-X) 0) (i 0 X)]
  have hneg : ∫ x in (-X)..0, k x = ∫ x in (0 : ℝ)..X, k x := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := X) k
    simp only [neg_zero] at h
    rw [← h]; congr 1; funext x; simp [k, abs_neg]
  have hpos : ∫ x in (0 : ℝ)..X, k x = S11 / wd := by
    have hsub := intervalIntegral.integral_comp_sub_div (a := 0) (b := X) (fun σ => sstep1 σ ^ 2) hw.ne'
      ((ρ + wd) / wd)
    have e : EqOn k (fun x => (wd ^ 2)⁻¹ * sstep1 ((ρ + wd) / wd - x / wd) ^ 2) (uIcc 0 X) := by
      intro x hx
      rw [uIcc_of_le (by linarith)] at hx
      simp only [k, abs_of_nonneg hx.1]
      rw [show (ρ + wd) / wd - x / wd = (ρ + wd - x) / wd by ring]; ring
    rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul, hsub, smul_eq_mul,
      integral_sstep1_sq_of]
    · field_simp
    · rw [← sub_div]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
    · rw [zero_div, sub_zero, le_div_iff₀ hw]; linarith
  rw [hneg, hpos]; ring

/-- `‖ζ_p′‖²_{L²(−X,X)} = 2S₁₁/w` (l.136) when `1 + w ≤ X`. -/
theorem integral_zetaP_deriv_sq {X w : ℝ} (hw : 0 < w) (hX : 1 + w ≤ X) :
    ∫ x in (-X)..X, cutoff1 1 w x ^ 2 = 2 * S11 / w :=
  integral_cutoff1_sq hw hX zero_le_one

end CWFlow.Hairclip.LemmaO
