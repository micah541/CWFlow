import CWFlow.Hairclip.Shrinker

/-!
# WP-8 (Definitions I): cutoffs and weights of step 3

`writeup/lean_plan/PLAN.md`, WP-8. Design record: `writeup/lean_wp/WP8/DEFS_DESIGN.md`.
Text paths are relative to `/home/claude/s1spec/writeup/`; `v44/` abbreviates `lemmaU/bulk/fix27_texts_v44/`.

Sources.

* `step3_proof_v32/step3_proof_v32.tex:59`: `χ₃₂` equals `1` for `σ ≤ 29`, `S((32 − σ)/3)` on `[29, 32]` with the `C³`
  smoothstep `S(u) = u⁴(35 − 84u + 70u² − 20u³)`, and `0` for `σ ≥ 32`.
* `v44/ei_lemma_v4c_v44.tex:36–40`: `ζ = 0 (x ≤ 10.25)`, `1 − S₇((16.25 − x)/6)` on `IR = [10.25, 16.25]`, `1` on
  `Z₁ = [16.25, 57]`, `S₇((60 − x)/3)` on `OR = [57, 60]`; `W = e^{−ψ}`, `ψ′ = (1 − s)·4x/(1 + x²) + s φ′`,
  `s = S₇((x − 30.25)/8)`, `φ = ¼(1 + x²)^{2/3}`, `ρ = e^{−φ}`.
* `step3_proof_v32/step3_proof_v32.tex:52` (`ρ`), `:68` (`W = (1 + x²)^{−2}` for `x ≤ 30.25`).
* Code read for the conventions the texts leave open (`/home/claude/s1spec/`): `step4/p2/t9h/h1.py:98–109` (`smooth`:
  the polynomial clipped to `[0, 1]`), `:160` (`χ` evaluated at `σ = x + σ_tip`), `:167`
  (`ζ = S((x − 10.25)/6)·S((60 − x)/3)`); `step3nl_v4c/agent_sob/sob_constants_P2.py:186–210, 259`
  (`ψ = 2 log(1 + x²)` for `x ≤ 30.25`, continued by `∫ ψ′`).

Everything here is explicit; no hypothesis is hidden. The sanity lemmas check the definitions against the values and
piecewise forms printed in the texts.
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip

namespace Step3

/-! ### Region constants (as rationals; the decimal forms are lemmas) -/

/-- Left end of the inner ramp `IR = [10.25, 16.25]` (`ei_lemma_v4c_v44.tex:38`). -/
def xIR0 : ℝ := 41 / 4
/-- Right end of `IR`, left end of `Z₁ = [16.25, 57]` (`ei_lemma_v4c_v44.tex:38`). -/
def xIR1 : ℝ := 65 / 4
/-- Left end of the outer ramp `OR = [57, 60]` (`ei_lemma_v4c_v44.tex:38`). -/
def xOR0 : ℝ := 57
/-- Right end of `OR`; also `X_S = 60`, the range of (GS) (`U1_regularity_v44.tex:125`). -/
def xOR1 : ℝ := 60
/-- Start of the blend of the weight `W` (`ei_lemma_v4c_v44.tex:40`, `s = S₇((x − 30.25)/8)`). -/
def xW0 : ℝ := 121 / 4
/-- End of the blend of the weight `W`: `30.25 + 8`. -/
def xW1 : ℝ := 153 / 4

theorem xIR0_eq : xIR0 = 10.25 := by norm_num [xIR0]
theorem xIR1_eq : xIR1 = 16.25 := by norm_num [xIR1]
theorem xW0_eq : xW0 = 30.25 := by norm_num [xW0]
theorem xW1_eq : xW1 = 38.25 := by norm_num [xW1]
theorem xIR_length : xIR1 - xIR0 = 6 := by norm_num [xIR0, xIR1]
theorem xOR_length : xOR1 - xOR0 = 3 := by norm_num [xOR0, xOR1]
theorem xW_length : xW1 - xW0 = 8 := by norm_num [xW0, xW1]

/-! ### The smoothstep `S₇` -/

/-- The polynomial `u⁴(35 − 84u + 70u² − 20u³)` (`step3_proof_v32.tex:59`; `ei_lemma_v4c_v44.tex:40`). -/
def smooth7Poly (t : ℝ) : ℝ := t ^ 4 * (35 - 84 * t + 70 * t ^ 2 - 20 * t ^ 3)

/-- The `C³` smoothstep `S = S₇`: the polynomial on `[0, 1]`, extended by `0` below and `1` above
(`step3_proof_v32.tex:59`; `ei_lemma_v4c_v44.tex:40`; clipping as in `step4/p2/t9h/h1.py:98–109`). -/
def smooth7 (t : ℝ) : ℝ := smooth7Poly (max 0 (min t 1))

@[simp] theorem smooth7Poly_zero : smooth7Poly 0 = 0 := by norm_num [smooth7Poly]
@[simp] theorem smooth7Poly_one : smooth7Poly 1 = 1 := by norm_num [smooth7Poly]
theorem smooth7Poly_half : smooth7Poly (1 / 2) = 1 / 2 := by norm_num [smooth7Poly]

/-- `S(1 − t) = 1 − S(t)`: this is why `1 − S₇((16.25 − x)/6)` (text) equals `S((x − 10.25)/6)` (code). -/
theorem smooth7Poly_symm (t : ℝ) : smooth7Poly (1 - t) = 1 - smooth7Poly t := by
  unfold smooth7Poly; ring

/-- `S′(t) = 140 t³ (1 − t)³` (`step4/p2/t9h/h1.py:103`). -/
theorem hasDerivAt_smooth7Poly (t : ℝ) : HasDerivAt smooth7Poly (140 * t ^ 3 * (1 - t) ^ 3) t := by
  have h := ((((hasDerivAt_pow 4 t).const_mul 35).sub ((hasDerivAt_pow 5 t).const_mul 84)).add
    ((hasDerivAt_pow 6 t).const_mul 70)).sub ((hasDerivAt_pow 7 t).const_mul 20)
  have hf : smooth7Poly = fun x : ℝ => 35 * x ^ 4 - 84 * x ^ 5 + 70 * x ^ 6 - 20 * x ^ 7 := by
    funext x; unfold smooth7Poly; ring
  rw [hf]
  refine h.congr_deriv ?_
  simp only [Nat.reduceSub, Nat.cast_ofNat]
  ring

theorem smooth7Poly_nonneg {t : ℝ} (h1 : t ≤ 1) : 0 ≤ smooth7Poly t := by
  have h : 35 - 84 * t + 70 * t ^ 2 - 20 * t ^ 3 = 1 + (1 - t) * (20 * (t - 5 / 4) ^ 2 + 11 / 4) := by ring
  have h2 : 0 ≤ (1 - t) * (20 * (t - 5 / 4) ^ 2 + 11 / 4) := mul_nonneg (by linarith) (by positivity)
  unfold smooth7Poly
  rw [h]
  exact mul_nonneg (by positivity) (by linarith)

theorem smooth7Poly_le_one {t : ℝ} (h0 : 0 ≤ t) : smooth7Poly t ≤ 1 := by
  have h := smooth7Poly_nonneg (t := 1 - t) (by linarith)
  rw [smooth7Poly_symm] at h
  linarith

theorem smooth7_of_nonpos {t : ℝ} (h : t ≤ 0) : smooth7 t = 0 := by
  have : max 0 (min t 1) = 0 := max_eq_left ((min_le_left _ _).trans h)
  simp [smooth7, this]

theorem smooth7_of_one_le {t : ℝ} (h : 1 ≤ t) : smooth7 t = 1 := by
  have : max 0 (min t 1) = 1 := by rw [min_eq_right h]; exact max_eq_right zero_le_one
  simp [smooth7, this]

theorem smooth7_of_mem {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : smooth7 t = smooth7Poly t := by
  have : max 0 (min t 1) = t := by rw [min_eq_left h.2]; exact max_eq_right h.1
  simp [smooth7, this]

@[simp] theorem smooth7_zero : smooth7 0 = 0 := smooth7_of_nonpos le_rfl
@[simp] theorem smooth7_one : smooth7 1 = 1 := smooth7_of_one_le le_rfl

theorem smooth7_symm (t : ℝ) : smooth7 (1 - t) = 1 - smooth7 t := by
  rcases le_total t 0 with h | h
  · rw [smooth7_of_nonpos h, smooth7_of_one_le (by linarith)]; ring
  rcases le_total 1 t with h1 | h1
  · rw [smooth7_of_one_le h1, smooth7_of_nonpos (by linarith)]; ring
  · rw [smooth7_of_mem ⟨h, h1⟩, smooth7_of_mem ⟨by linarith, by linarith⟩, smooth7Poly_symm]

theorem smooth7_nonneg (t : ℝ) : 0 ≤ smooth7 t :=
  smooth7Poly_nonneg (max_le zero_le_one (min_le_right _ _))

theorem smooth7_le_one (t : ℝ) : smooth7 t ≤ 1 := smooth7Poly_le_one (le_max_left _ _)

theorem continuous_smooth7Poly : Continuous smooth7Poly := by
  unfold smooth7Poly; fun_prop

theorem continuous_smooth7 : Continuous smooth7 := by
  unfold smooth7
  exact continuous_smooth7Poly.comp (continuous_const.max (continuous_id.min continuous_const))

/-! ### The cutoff `χ₃₂` -/

/-- `χ₃₂` as a function of the CAPD arclength `σ`: `1` for `σ ≤ 29`, `S((32 − σ)/3)` on `[29, 32]`, `0` for `σ ≥ 32`
(`step3_proof_v32.tex:59`; `step3nl_v4c/BOOTSTRAP.md:4` "`chi = chi_32(sigma)`"). -/
def chi32 (σ : ℝ) : ℝ := smooth7 ((32 - σ) / 3)

theorem chi32_of_le {σ : ℝ} (h : σ ≤ 29) : chi32 σ = 1 := smooth7_of_one_le (by linarith)
theorem chi32_of_ge {σ : ℝ} (h : 32 ≤ σ) : chi32 σ = 0 := smooth7_of_nonpos (by linarith)
theorem chi32_nonneg (σ : ℝ) : 0 ≤ chi32 σ := smooth7_nonneg _
theorem chi32_le_one (σ : ℝ) : chi32 σ ≤ 1 := smooth7_le_one _

end Step3

namespace Shrinker

open Step3

variable (S : Shrinker)

/-- `χ = χ₃₂` in the variable `x` (arclength from the tip): `χ(x) = χ₃₂(x + σ_tip)`
(`step4/p2/t9h/h1.py:160`, `sig = Xs + sig_tip`). `w̃ = χ w` (`step3_proof_v32.tex:59`). -/
def chi (x : ℝ) : ℝ := chi32 (S.sigma x)

/-- `χ = 1` for `x ≤ 29 − σ_tip` (the text's "`x ≤ 31.25`", which is this value rounded up by `9·10⁻⁴`). -/
def xChi0 : ℝ := 29 - S.sigmaTip

/-- `χ = 0` for `x ≥ 32 − σ_tip` (the text's "`x ≥ 34.25`"). -/
def xChi1 : ℝ := 32 - S.sigmaTip

theorem chi_of_le {x : ℝ} (h : x ≤ S.xChi0) : S.chi x = 1 :=
  chi32_of_le (by unfold sigma; unfold xChi0 at h; linarith)

theorem chi_of_ge {x : ℝ} (h : S.xChi1 ≤ x) : S.chi x = 0 :=
  chi32_of_ge (by unfold sigma; unfold xChi1 at h; linarith)

/-- The support statement of the texts, "`χ = 0` for `x ≥ 34.25`", holds as soon as `σ_tip ≥ −2.25`. -/
theorem chi_of_ge_34 (hσ : -2.25 ≤ S.sigmaTip) {x : ℝ} (h : 34.25 ≤ x) : S.chi x = 0 :=
  S.chi_of_ge (by unfold xChi1; linarith)

/-- With `σ_tip ≤ −2.249` (certified: `σ_tip ≤ −2.2490776505754`), `χ = 1` for `x ≤ 31.249`. The texts' "`χ = 1` for
`x ≤ 31.25`" would need `σ_tip ≤ −2.25`, which is false; see `DEFS_DESIGN.md`, ambiguity A1. -/
theorem chi_of_le_31 (hσ : S.sigmaTip ≤ -2.249) {x : ℝ} (h : x ≤ 31.249) : S.chi x = 1 :=
  S.chi_of_le (by unfold xChi0; linarith)

end Shrinker

namespace Step3

/-! ### The cutoff `ζ` -/

/-- `ζ`, rising `0 → 1` on `IR = [10.25, 16.25]` and falling `1 → 0` on `OR = [57, 60]`
(`ei_lemma_v4c_v44.tex:36–40`; `step3_proof_v32.tex:68`). Defined in the product form of
`step4/p2/t9h/h1.py:167`, `S((x − 10.25)/6)·S((60 − x)/3)`; the piecewise form of the text is
`zeta_of_le`, `zeta_IR`, `zeta_Z1`, `zeta_OR`, `zeta_of_ge`. -/
def zeta (x : ℝ) : ℝ := smooth7 ((x - xIR0) / 6) * smooth7 ((xOR1 - x) / 3)

theorem zeta_of_le {x : ℝ} (h : x ≤ 10.25) : zeta x = 0 := by
  unfold zeta xIR0
  rw [smooth7_of_nonpos (by linarith), zero_mul]

theorem zeta_of_ge {x : ℝ} (h : 60 ≤ x) : zeta x = 0 := by
  unfold zeta xOR1
  rw [smooth7_of_nonpos (t := (60 - x) / 3) (by linarith), mul_zero]

/-- On `IR = [10.25, 16.25]`: `ζ = 1 − S₇((16.25 − x)/6)` (`ei_lemma_v4c_v44.tex:38`). -/
theorem zeta_IR {x : ℝ} (h : x ∈ Icc (10.25 : ℝ) 16.25) : zeta x = 1 - smooth7 ((16.25 - x) / 6) := by
  obtain ⟨h1, h2⟩ := h
  unfold zeta xIR0 xOR1
  rw [smooth7_of_one_le (t := (60 - x) / 3) (by linarith), mul_one, ← smooth7_symm]
  congr 1; ring

/-- On `Z₁ = [16.25, 57]`: `ζ = 1` (`ei_lemma_v4c_v44.tex:38`). -/
theorem zeta_Z1 {x : ℝ} (h : x ∈ Icc (16.25 : ℝ) 57) : zeta x = 1 := by
  obtain ⟨h1, h2⟩ := h
  unfold zeta xIR0 xOR1
  rw [smooth7_of_one_le (by linarith), smooth7_of_one_le (by linarith), mul_one]

/-- On `OR = [57, 60]`: `ζ = S₇((60 − x)/3)` (`ei_lemma_v4c_v44.tex:38`). -/
theorem zeta_OR {x : ℝ} (h : x ∈ Icc (57 : ℝ) 60) : zeta x = smooth7 ((60 - x) / 3) := by
  obtain ⟨h1, h2⟩ := h
  unfold zeta xIR0 xOR1
  rw [smooth7_of_one_le (by linarith), one_mul]

theorem zeta_nonneg (x : ℝ) : 0 ≤ zeta x := mul_nonneg (smooth7_nonneg _) (smooth7_nonneg _)

theorem zeta_le_one (x : ℝ) : zeta x ≤ 1 := by
  have h := mul_le_mul (smooth7_le_one ((x - xIR0) / 6)) (smooth7_le_one ((xOR1 - x) / 3))
    (smooth7_nonneg _) zero_le_one
  simpa [zeta] using h

/-- Midpoint of the inner ramp: `ζ(13.25) = ½`. -/
theorem zeta_mid_IR : zeta 13.25 = 1 / 2 := by
  rw [zeta_IR ⟨by norm_num, by norm_num⟩, smooth7_of_mem ⟨by norm_num, by norm_num⟩]
  norm_num [smooth7Poly]

/-! ### The weights `ρ` and `W` -/

/-- `φ = ¼(1 + x²)^{2/3}` (`step3_proof_v32.tex:52`; `ei_lemma_v4c_v44.tex:40`). -/
def phi (x : ℝ) : ℝ := (1 + x ^ 2) ^ (2 / 3 : ℝ) / 4

/-- `φ′ = (x/3)(1 + x²)^{−1/3}` (derivative of `phi`: `hasDerivAt_phi`). -/
def dphi (x : ℝ) : ℝ := x / 3 * (1 + x ^ 2) ^ (-(1 / 3) : ℝ)

/-- The weight `ρ = e^{−φ} = exp(−¼(1 + x²)^{2/3})` (`step3_proof_v32.tex:52`). -/
def rho (x : ℝ) : ℝ := Real.exp (-phi x)

/-- The blend `s = S₇((x − 30.25)/8)` of the weight `W` (`ei_lemma_v4c_v44.tex:40`). -/
def blendW (x : ℝ) : ℝ := smooth7 ((x - xW0) / 8)

/-- `ψ′ = (1 − s)·4x/(1 + x²) + s φ′` (`ei_lemma_v4c_v44.tex:40`). -/
def dpsi (x : ℝ) : ℝ := (1 - blendW x) * (4 * x / (1 + x ^ 2)) + blendW x * dphi x

/-- `ψ`, normalised by `ψ(0) = 0`, i.e. `ψ = 2 log(1 + x²)` for `0 ≤ x ≤ 30.25` (`psi_eq_log`; the normalisation
`W = (1 + x²)^{−2}` for `x ≤ 30.25` is `step3_proof_v32.tex:68`, `step3nl_v4c/ASSEMBLY.md:14`,
`agent_sob/sob_constants_P2.py:259`). -/
def psi (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, dpsi t

/-- The weight `W = e^{−ψ}` of the intermediate energy (`ei_lemma_v4c_v44.tex:40`). -/
def wW (x : ℝ) : ℝ := Real.exp (-psi x)

theorem hasDerivAt_phi (x : ℝ) : HasDerivAt phi (dphi x) x := by
  have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have h1 : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
    have := (hasDerivAt_pow 2 x).const_add 1
    simpa using this
  have h2 := (h1.rpow_const (p := (2 / 3 : ℝ)) (Or.inl hpos.ne')).div_const 4
  have hf : phi = fun y : ℝ => (1 + y ^ 2) ^ (2 / 3 : ℝ) / 4 := rfl
  rw [hf]
  refine h2.congr_deriv ?_
  have he : (2 / 3 : ℝ) - 1 = -(1 / 3) := by norm_num
  rw [he, dphi]
  ring

@[simp] theorem phi_zero : phi 0 = 1 / 4 := by simp [phi]
theorem rho_zero : rho 0 = Real.exp (-(1 / 4)) := by simp [rho]
theorem rho_pos (x : ℝ) : 0 < rho x := Real.exp_pos _
theorem wW_pos (x : ℝ) : 0 < wW x := Real.exp_pos _
@[simp] theorem psi_zero : psi 0 = 0 := by simp [psi]
@[simp] theorem wW_zero : wW 0 = 1 := by simp [wW]

theorem blendW_of_le {x : ℝ} (h : x ≤ 30.25) : blendW x = 0 := by
  unfold blendW xW0
  exact smooth7_of_nonpos (by linarith)

theorem blendW_of_ge {x : ℝ} (h : 38.25 ≤ x) : blendW x = 1 := by
  unfold blendW xW0
  exact smooth7_of_one_le (by linarith)

theorem dpsi_of_le {x : ℝ} (h : x ≤ 30.25) : dpsi x = 4 * x / (1 + x ^ 2) := by
  simp [dpsi, blendW_of_le h]

theorem dpsi_of_ge {x : ℝ} (h : 38.25 ≤ x) : dpsi x = dphi x := by
  simp [dpsi, blendW_of_ge h]

/-- `ψ = 2 log(1 + x²)` for `0 ≤ x ≤ 30.25`. -/
theorem psi_eq_log {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 30.25) : psi x = 2 * Real.log (1 + x ^ 2) := by
  have hcongr : ∫ t in (0 : ℝ)..x, dpsi t = ∫ t in (0 : ℝ)..x, 4 * t / (1 + t ^ 2) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le h0] at ht
    exact dpsi_of_le (ht.2.trans h1)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) x,
      HasDerivAt (fun y : ℝ => 2 * Real.log (1 + y ^ 2)) (4 * t / (1 + t ^ 2)) t := by
    intro t _
    have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
    have h1 : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * t) t := by
      have := (hasDerivAt_pow 2 t).const_add 1
      simpa using this
    have h2 := (h1.log hpos.ne').const_mul 2
    refine h2.congr_deriv ?_
    ring
  have hcont : Continuous fun t : ℝ => 4 * t / (1 + t ^ 2) :=
    (continuous_const.mul continuous_id).div (continuous_const.add (continuous_pow 2))
      (fun t => by positivity)
  unfold psi
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp

/-- `W = (1 + x²)^{−2}` for `0 ≤ x ≤ 30.25` (`step3_proof_v32.tex:68`). -/
theorem wW_eq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 30.25) : wW x = ((1 + x ^ 2) ^ 2)⁻¹ := by
  have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
  unfold wW
  rw [psi_eq_log h0 h1, Real.exp_neg]
  congr 1
  have : (2 : ℝ) * Real.log (1 + x ^ 2) = Real.log ((1 + x ^ 2) ^ 2) := by
    rw [Real.log_pow]; norm_num
  rw [this, Real.exp_log (by positivity)]

end Step3

end CWFlow.Hairclip
