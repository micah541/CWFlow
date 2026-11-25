import CWFlow.Hairclip.LemmaO.E3L2
import CWFlow.Hairclip.LemmaO.Coef
import CWFlow.Hairclip.LemmaO.Smoothstep

/-!
# Lemma O, level 3 (WP-3): one-dimensional calculus for Step 1

Tools for Step 1 of Proposition 3 (`writeup/lemmaO/lemmaO.tex` l.115): derivatives within `[α, β]` of a function
smooth on `[α, β]` form `C1On` chains; the double integration by parts `∫ φ G⁗ = ∫ φ″ G″` when `φ, φ′` vanish at
the ends; the cutoffs `ζ_{ρ,ω}` are `C1On` with derivatives `cutoff1`, `cutoff2`; the coefficients are smooth.
-/

open Set Real MeasureTheory intervalIntegral
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.LemmaO

variable {α β : ℝ}

private lemma nat_lt_infty (k : ℕ) : ((k : ℕ∞) : WithTop ℕ∞) < ∞ := by exact_mod_cast ENat.natCast_lt_top k

/-- The derivative within `[α, β]` of the `k`-th derivative within `[α, β]` of a smooth function. -/
theorem hasDerivWithinAt_iteratedDerivWithin (hab : α < β) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc α β))
    (k : ℕ) {x : ℝ} (hx : x ∈ Icc α β) :
    HasDerivWithinAt (iteratedDerivWithin k f (Icc α β)) (iteratedDerivWithin (k + 1) f (Icc α β) x)
      (Icc α β) x := by
  have hd := hf.differentiableOn_iteratedDerivWithin (m := k) (nat_lt_infty k) (uniqueDiffOn_Icc hab) x hx
  rw [iteratedDerivWithin_succ]
  exact hd.hasDerivWithinAt

/-- `C1On` chain for the derivatives within `[α, β]` of a smooth function. -/
theorem c1On_iteratedDerivWithin (hab : α < β) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc α β)) (k : ℕ) :
    C1On α β (iteratedDerivWithin k f (Icc α β)) (iteratedDerivWithin (k + 1) f (Icc α β)) where
  cont := hf.continuousOn_iteratedDerivWithin (nat_lt_infty k).le (uniqueDiffOn_Icc hab)
  hasDeriv _ hx :=
    (hasDerivWithinAt_iteratedDerivWithin hab hf k (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  cont' := hf.continuousOn_iteratedDerivWithin (nat_lt_infty (k + 1)).le (uniqueDiffOn_Icc hab)

/-- Double integration by parts: if `φ, φ′` vanish at `α, β`, then `∫ φ G⁗ = ∫ φ″ G″`. -/
theorem integral_ibp2 (hab : α ≤ β) {φ φ1 φ2 G2 G3 G4 : ℝ → ℝ} (hφ : C1On α β φ φ1) (hφ1 : C1On α β φ1 φ2)
    (hG2 : C1On α β G2 G3) (hG3 : C1On α β G3 G4) (h0 : φ α = 0) (h1 : φ β = 0) (h2 : φ1 α = 0)
    (h3 : φ1 β = 0) : ∫ x in α..β, φ x * G4 x = ∫ x in α..β, φ2 x * G2 x := by
  have hI : ∀ x ∈ Ioo (min α β) (max α β), x ∈ Ioo α β := fun x hx => by
    rwa [min_eq_left hab, max_eq_right hab] at hx
  have e1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (u := φ) (v := G3) (u' := φ1)
    (v' := G4) (a := α) (b := β) (by rw [uIcc_of_le hab]; exact hφ.cont) (by rw [uIcc_of_le hab]; exact hG3.cont)
    (fun x hx => hφ.hasDeriv x (hI x hx)) (fun x hx => hG3.hasDeriv x (hI x hx))
    (hφ.cont'.intervalIntegrable_of_Icc hab) (hG3.cont'.intervalIntegrable_of_Icc hab)
  have e2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (u := φ1) (v := G2) (u' := φ2)
    (v' := G3) (a := α) (b := β) (by rw [uIcc_of_le hab]; exact hφ1.cont) (by rw [uIcc_of_le hab]; exact hG2.cont)
    (fun x hx => hφ1.hasDeriv x (hI x hx)) (fun x hx => hG2.hasDeriv x (hI x hx))
    (hφ1.cont'.intervalIntegrable_of_Icc hab) (hG2.cont'.intervalIntegrable_of_Icc hab)
  rw [e1, e2, h0, h1, h2, h3]; ring

/-- `ζ_{ρ,ω}` is `C1On` with derivative `cutoff1`. -/
theorem c1On_cutoff {ρ wd : ℝ} (hρ : 0 < ρ) (hw : 0 < wd) : C1On α β (cutoff ρ wd) (cutoff1 ρ wd) where
  cont := (contDiff_cutoff hρ hw).continuous.continuousOn
  hasDeriv _ _ := hasDerivAt_cutoff hρ hw _
  cont' := (continuous_cutoff1 hρ hw).continuousOn

/-- `ζ′_{ρ,ω}` is `C1On` with derivative `cutoff2`. -/
theorem c1On_cutoff1 {ρ wd : ℝ} (hρ : 0 < ρ) (hw : 0 < wd) : C1On α β (cutoff1 ρ wd) (cutoff2 ρ wd) where
  cont := (continuous_cutoff1 hρ hw).continuousOn
  hasDeriv _ _ := hasDerivAt_cutoff1 hρ hw _
  cont' := continuous_cutoff2.continuousOn

/-! ## Smoothness of the coefficients -/

private lemma s_ne (k : ℕ) (p : ℝ) : (1 + p ^ 2) ^ k ≠ 0 := by positivity

private lemma contDiff_invpow (k : ℕ) : ContDiff ℝ ∞ fun p : ℝ => ((1 + p ^ 2) ^ k)⁻¹ :=
  ((contDiff_const.add (contDiff_id.pow 2)).pow k).inv (s_ne k)

theorem contDiff_coefA : ContDiff ℝ ∞ coefA := contDiff_invpow 2
theorem contDiff_coefB : ContDiff ℝ ∞ coefB := (contDiff_const.mul contDiff_id).mul (contDiff_invpow 3)

theorem continuous_coefA : Continuous coefA := contDiff_coefA.continuous
theorem continuous_coefC1 : Continuous coefC1 :=
  ((contDiff_const.mul contDiff_id).mul (contDiff_invpow 3)).continuous
theorem continuous_coefC2 : Continuous coefC2 :=
  ((contDiff_const.mul contDiff_id).mul (contDiff_invpow 3)).continuous
theorem continuous_coefC3 : Continuous coefC3 :=
  ((contDiff_const.mul (contDiff_const.mul (contDiff_id.pow 2) |>.sub contDiff_const)).mul
    (contDiff_invpow 4)).continuous
theorem continuous_coefC4 : Continuous coefC4 :=
  (((contDiff_const.mul contDiff_id).mul (contDiff_const.mul (contDiff_id.pow 2) |>.sub contDiff_const)).mul
    (contDiff_invpow 5)).continuous

end CWFlow.Hairclip.LemmaO
