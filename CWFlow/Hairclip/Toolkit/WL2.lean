import CWFlow.Hairclip.K6.EIStatement

/-!
# Toolkit I (WP-18a), part 1: weighted `L²` norms, Cauchy–Schwarz with jumps, Minkowski, Young

`writeup/lean_plan/PLAN_CORE_v2.md` WP-18a ("promote `K6/IBP`"). This file *reuses* `K6/IBP.lean` (the flux identity
`K6.integral_eq_of_flux`, the FTC off a finite set `K6.integral_eq_sub_off_finite`, the norm `K6.wl2`, the
continuous weighted Cauchy–Schwarz `K6.integral_W_abs_mul_le`) and adds what the later `E_I` packages (21a, 21b, 21d)
need for functions of the class of Theorem U-1, whose top derivative `v⁗` has jumps (`ei_lemma_v4c_v44.tex:129`,
`Jet4`): every lemma below assumes only *interval integrability* of the weighted squares, never continuity of the
functions.

Contents (`‖f‖_W = wl2 W a b f = (∫_a^b W f²)^{1/2}`, `W ≥ 0` on `[a, b]`):

* Young: `ab ≤ (ε/2)a² + b²/(2ε)`.
* Cauchy–Schwarz: `∫ W|fg| ≤ ‖f‖_W‖g‖_W` and `|∫ W f g| ≤ ‖f‖_W‖g‖_W` from integrability alone; with a coefficient,
  `∫ W κ f g ≤ K‖f‖_W‖g‖_W` for `|κ| ≤ K`.
* Norm calculus: `‖f‖_W ≤ C` from `∫ W f² ≤ C²`; pointwise domination `|f| ≤ K|g| ⟹ ‖f‖_W ≤ K‖g‖_W`;
  Minkowski `‖f + g‖_W ≤ ‖f‖_W + ‖g‖_W`; monotonicity in the interval (`‖1_Z f‖_W ≤ ‖f‖_W` for a zone `Z`);
  change of weight `W ≤ r²ρ ⟹ ‖f‖_W ≤ r‖f‖_ρ` (`ei:77`, the factor `r_{Wρ}` = key `RWR`); additivity of `‖·‖²_W`
  over adjacent zones (the zone rule `∫_IR + ∫_{Z₁} + ∫_OR`, `ei:77`).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Toolkit

open CWFlow.Hairclip.K6

/-! ### Young's inequality -/

/-- **Young**: `ab ≤ (ε/2)a² + b²/(2ε)` for `ε > 0`. -/
theorem mul_le_young (a b : ℝ) {ε : ℝ} (hε : 0 < ε) : a * b ≤ ε / 2 * a ^ 2 + 1 / (2 * ε) * b ^ 2 := by
  have h0 : 0 ≤ (ε * a - b) ^ 2 / (2 * ε) := div_nonneg (sq_nonneg _) (by linarith)
  have e : (ε * a - b) ^ 2 / (2 * ε) = ε / 2 * a ^ 2 - a * b + 1 / (2 * ε) * b ^ 2 := by
    field_simp; ring
  linarith

/-- **Young**, absolute form: `|a||b| ≤ (ε/2)a² + b²/(2ε)`. -/
theorem abs_mul_abs_le_young (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    |a| * |b| ≤ ε / 2 * a ^ 2 + 1 / (2 * ε) * b ^ 2 := by
  have := mul_le_young |a| |b| hε
  rwa [sq_abs, sq_abs] at this

/-- `2ab ≤ a² + b²`. -/
theorem two_mul_le_add_sq' (a b : ℝ) : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]

/-! ### Cauchy–Schwarz from integrability only -/

/-- **Weighted Cauchy–Schwarz with integrability hypotheses only** (no continuity; for `v⁗` with jumps):
`∫_a^b W|fg| ≤ ‖f‖_W ‖g‖_W` if `W ≥ 0` on `[a, b]` and `W f²`, `W g²`, `W|fg|` are interval integrable. -/
theorem integral_W_abs_mul_le_of_ii {W f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hW : ∀ x ∈ Icc a b, 0 ≤ W x)
    (hf : IntervalIntegrable (fun x => W x * f x ^ 2) volume a b)
    (hg : IntervalIntegrable (fun x => W x * g x ^ 2) volume a b)
    (hfg : IntervalIntegrable (fun x => W x * |f x * g x|) volume a b) :
    ∫ x in a..b, W x * |f x * g x| ≤ wl2 W a b f * wl2 W a b g := by
  set A := ∫ x in a..b, W x * f x ^ 2
  set C := ∫ x in a..b, W x * g x ^ 2
  set I := ∫ x in a..b, W x * |f x * g x|
  have hA : 0 ≤ A := integral_W_sq_nonneg hab hW f
  have hquad : ∀ t : ℝ, 0 ≤ A * (t * t) + (-2 * I) * t + C := by
    intro t
    have h1 : 0 ≤ ∫ x in a..b, W x * (t * |f x| - |g x|) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun x hx => mul_nonneg (hW x hx) (sq_nonneg _)
    have e : ∀ x, W x * (t * |f x| - |g x|) ^ 2
        = (t * t) * (W x * f x ^ 2) - (2 * t) * (W x * |f x * g x|) + W x * g x ^ 2 := by
      intro x; rw [abs_mul, ← sq_abs (f x), ← sq_abs (g x)]; ring
    simp_rw [e] at h1
    have i1 : IntervalIntegrable (fun x => (t * t) * (W x * f x ^ 2)) volume a b := hf.const_mul _
    have i2 : IntervalIntegrable (fun x => (2 * t) * (W x * |f x * g x|)) volume a b := hfg.const_mul _
    rw [intervalIntegral.integral_add (i1.sub i2) hg, intervalIntegral.integral_sub i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
    linarith
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  have hI2 : I ^ 2 ≤ A * C := by linarith
  calc I ≤ |I| := le_abs_self I
    _ ≤ √(A * C) := Real.abs_le_sqrt hI2
    _ = wl2 W a b f * wl2 W a b g := by rw [Real.sqrt_mul hA]; rfl

/-- `W|fg|` is integrable on `[a, b]` when `W f g` is and `W ≥ 0` there. -/
theorem ii_W_abs_mul {W f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hW : ∀ x ∈ Icc a b, 0 ≤ W x)
    (hfg : IntervalIntegrable (fun x => W x * f x * g x) volume a b) :
    IntervalIntegrable (fun x => W x * |f x * g x|) volume a b := by
  refine (intervalIntegrable_congr ?_).mp hfg.abs
  intro x hx
  have hx' : x ∈ Icc a b := by
    rw [uIoc_of_le hab] at hx; exact Ioc_subset_Icc_self hx
  simp only [abs_mul, mul_assoc, abs_of_nonneg (hW x hx')]

/-- **Signed weighted Cauchy–Schwarz**: `|∫_a^b W f g| ≤ ‖f‖_W ‖g‖_W` (integrability hypotheses only). -/
theorem abs_integral_W_mul_le {W f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hW : ∀ x ∈ Icc a b, 0 ≤ W x)
    (hf : IntervalIntegrable (fun x => W x * f x ^ 2) volume a b)
    (hg : IntervalIntegrable (fun x => W x * g x ^ 2) volume a b)
    (hfg : IntervalIntegrable (fun x => W x * f x * g x) volume a b) :
    |∫ x in a..b, W x * f x * g x| ≤ wl2 W a b f * wl2 W a b g := by
  have habs := ii_W_abs_mul hab hW hfg
  calc |∫ x in a..b, W x * f x * g x| ≤ ∫ x in a..b, |W x * f x * g x| :=
        intervalIntegral.abs_integral_le_integral_abs hab
    _ = ∫ x in a..b, W x * |f x * g x| := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le hab] at hx
        simp only [abs_mul, mul_assoc, abs_of_nonneg (hW x hx)]
    _ ≤ wl2 W a b f * wl2 W a b g := integral_W_abs_mul_le_of_ii hab hW hf hg habs

/-- **Coefficient form** (integrability only): `|κ| ≤ K` on `[a, b]` gives `∫ W κ f g ≤ K ‖f‖_W ‖g‖_W`. -/
theorem integral_W_coef_mul_le_of_ii {W κ f g : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b) (hW : ∀ x ∈ Icc a b, 0 ≤ W x)
    (hκ : ∀ x ∈ Icc a b, |κ x| ≤ K)
    (hf : IntervalIntegrable (fun x => W x * f x ^ 2) volume a b)
    (hg : IntervalIntegrable (fun x => W x * g x ^ 2) volume a b)
    (hfg : IntervalIntegrable (fun x => W x * |f x * g x|) volume a b)
    (hkfg : IntervalIntegrable (fun x => W x * κ x * f x * g x) volume a b) :
    ∫ x in a..b, W x * κ x * f x * g x ≤ K * (wl2 W a b f * wl2 W a b g) := by
  calc ∫ x in a..b, W x * κ x * f x * g x ≤ ∫ x in a..b, K * (W x * |f x * g x|) := by
        refine intervalIntegral.integral_mono_on hab hkfg (hfg.const_mul K) fun x hx => ?_
        calc W x * κ x * f x * g x = W x * (κ x * (f x * g x)) := by ring
          _ ≤ W x * (|κ x| * |f x * g x|) := by
              refine mul_le_mul_of_nonneg_left ?_ (hW x hx)
              rw [← abs_mul]; exact le_abs_self _
          _ ≤ W x * (K * |f x * g x|) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hκ x hx) (abs_nonneg _)) (hW x hx)
          _ = K * (W x * |f x * g x|) := by ring
    _ = K * ∫ x in a..b, W x * |f x * g x| := intervalIntegral.integral_const_mul _ _
    _ ≤ K * (wl2 W a b f * wl2 W a b g) := by
        have hK : 0 ≤ K := (abs_nonneg _).trans (hκ a ⟨le_rfl, hab⟩)
        exact mul_le_mul_of_nonneg_left (integral_W_abs_mul_le_of_ii hab hW hf hg hfg) hK

/-! ### Norm calculus -/

/-- `‖f‖_W ≤ C` from `∫ W f² ≤ C²`, `C ≥ 0`. -/
theorem wl2_le_of_sq_le {W f : ℝ → ℝ} {a b C : ℝ} (hC : 0 ≤ C) (h : ∫ x in a..b, W x * f x ^ 2 ≤ C ^ 2) :
    wl2 W a b f ≤ C := by
  unfold wl2
  calc √(∫ x in a..b, W x * f x ^ 2) ≤ √(C ^ 2) := Real.sqrt_le_sqrt h
    _ = C := Real.sqrt_sq hC

/-- `‖f‖_W ≤ C ↔ ∫ W f² ≤ C²` (`W ≥ 0` on `[a, b]`, `C ≥ 0`). -/
theorem wl2_le_iff_sq_le {W f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (hW : ∀ x ∈ Icc a b, 0 ≤ W x) (hC : 0 ≤ C) :
    wl2 W a b f ≤ C ↔ ∫ x in a..b, W x * f x ^ 2 ≤ C ^ 2 := by
  constructor
  · intro h
    rw [← wl2_sq hab hW f]; exact pow_le_pow_left₀ (wl2_nonneg _ _ _ _) h 2
  · exact wl2_le_of_sq_le hC

/-- **Pointwise domination**: `|f| ≤ K|g|` on `[a, b]` (`K ≥ 0`) gives `‖f‖_W ≤ K‖g‖_W`. -/
theorem wl2_le_mul_of_abs_le {W f g : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b) (hW : ∀ x ∈ Icc a b, 0 ≤ W x) (hK : 0 ≤ K)
    (hfg : ∀ x ∈ Icc a b, |f x| ≤ K * |g x|)
    (hf : IntervalIntegrable (fun x => W x * f x ^ 2) volume a b)
    (hg : IntervalIntegrable (fun x => W x * g x ^ 2) volume a b) :
    wl2 W a b f ≤ K * wl2 W a b g := by
  refine wl2_le_of_sq_le (mul_nonneg hK (wl2_nonneg _ _ _ _)) ?_
  rw [mul_pow, wl2_sq hab hW, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab hf (hg.const_mul _) fun x hx => ?_
  have h1 : f x ^ 2 ≤ K ^ 2 * g x ^ 2 := by
    rw [← sq_abs (f x), ← sq_abs (g x), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hfg x hx) 2
  calc W x * f x ^ 2 ≤ W x * (K ^ 2 * g x ^ 2) := mul_le_mul_of_nonneg_left h1 (hW x hx)
    _ = K ^ 2 * (W x * g x ^ 2) := by ring

/-- **Pointwise domination**, `K = 1`: `|f| ≤ |g|` on `[a, b]` gives `‖f‖_W ≤ ‖g‖_W`. -/
theorem wl2_le_of_abs_le {W f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hW : ∀ x ∈ Icc a b, 0 ≤ W x)
    (hfg : ∀ x ∈ Icc a b, |f x| ≤ |g x|)
    (hf : IntervalIntegrable (fun x => W x * f x ^ 2) volume a b)
    (hg : IntervalIntegrable (fun x => W x * g x ^ 2) volume a b) :
    wl2 W a b f ≤ wl2 W a b g := by
  simpa using wl2_le_mul_of_abs_le hab hW zero_le_one (fun x hx => by simpa using hfg x hx) hf hg

/-- `‖c f‖_W = |c| ‖f‖_W`. -/
theorem wl2_const_mul (W f : ℝ → ℝ) (a b c : ℝ) :
    wl2 W a b (fun x => c * f x) = |c| * wl2 W a b f := by
  unfold wl2
  have e : (∫ x in a..b, W x * (c * f x) ^ 2) = c ^ 2 * ∫ x in a..b, W x * f x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext x; ring
  rw [e, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- **Minkowski** for `‖·‖_W`: `‖f + g‖_W ≤ ‖f‖_W + ‖g‖_W` (integrability of `W f²`, `W g²`, `W f g`). -/
theorem wl2_add_le {W f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hW : ∀ x ∈ Icc a b, 0 ≤ W x)
    (hf : IntervalIntegrable (fun x => W x * f x ^ 2) volume a b)
    (hg : IntervalIntegrable (fun x => W x * g x ^ 2) volume a b)
    (hfg : IntervalIntegrable (fun x => W x * f x * g x) volume a b) :
    wl2 W a b (fun x => f x + g x) ≤ wl2 W a b f + wl2 W a b g := by
  refine wl2_le_of_sq_le (add_nonneg (wl2_nonneg _ _ _ _) (wl2_nonneg _ _ _ _)) ?_
  have e : (∫ x in a..b, W x * (f x + g x) ^ 2)
      = (∫ x in a..b, W x * f x ^ 2) + 2 * (∫ x in a..b, W x * f x * g x) + ∫ x in a..b, W x * g x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hf (hfg.const_mul 2),
      ← intervalIntegral.integral_add (hf.add (hfg.const_mul 2)) hg]
    congr 1; funext x; ring
  have hcs := (le_abs_self _).trans (abs_integral_W_mul_le hab hW hf hg hfg)
  rw [e, add_sq, wl2_sq hab hW, wl2_sq hab hW]
  linarith

/-- **Interval monotonicity** (`‖1_Z f‖_W ≤ ‖f‖_W` for a zone `Z = [a, b] ⊆ [c, d]`). -/
theorem wl2_mono_interval {W f : ℝ → ℝ} {a b c d : ℝ} (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d)
    (hW : ∀ x ∈ Icc c d, 0 ≤ W x) (hf : IntervalIntegrable (fun x => W x * f x ^ 2) volume c d) :
    wl2 W a b f ≤ wl2 W c d f := by
  unfold wl2
  refine Real.sqrt_le_sqrt (intervalIntegral.integral_mono_interval hca hab hbd ?_ hf)
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun x hx => ?_)
  exact mul_nonneg (hW x (Ioc_subset_Icc_self hx)) (sq_nonneg _)

/-- `W f²` integrable on `[c, d]` restricts to `[a, b] ⊆ [c, d]`. -/
theorem ii_mono {F : ℝ → ℝ} {a b c d : ℝ} (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d)
    (hF : IntervalIntegrable F volume c d) : IntervalIntegrable F volume a b :=
  hF.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le (hca.trans (hab.trans hbd))]; exact Icc_subset_Icc hca hbd)

/-- **Change of weight** (`ei:77`, `‖1_IR f‖_W ≤ r_{Wρ}‖f‖_ρ`, key `RWR = sup_IR (W/ρ)^{1/2}`):
`W ≤ r²ρ` on `[a, b]`, `r ≥ 0`, gives `‖f‖_W ≤ r ‖f‖_ρ`. -/
theorem wl2_le_ratio {W ρ f : ℝ → ℝ} {a b r : ℝ} (hab : a ≤ b) (hρ : ∀ x ∈ Icc a b, 0 ≤ ρ x) (hr : 0 ≤ r)
    (hWρ : ∀ x ∈ Icc a b, W x ≤ r ^ 2 * ρ x)
    (hfW : IntervalIntegrable (fun x => W x * f x ^ 2) volume a b)
    (hfρ : IntervalIntegrable (fun x => ρ x * f x ^ 2) volume a b) :
    wl2 W a b f ≤ r * wl2 ρ a b f := by
  refine wl2_le_of_sq_le (mul_nonneg hr (wl2_nonneg _ _ _ _)) ?_
  rw [mul_pow, wl2_sq hab hρ, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab hfW (hfρ.const_mul _) fun x hx => ?_
  calc W x * f x ^ 2 ≤ (r ^ 2 * ρ x) * f x ^ 2 := mul_le_mul_of_nonneg_right (hWρ x hx) (sq_nonneg _)
    _ = r ^ 2 * (ρ x * f x ^ 2) := by ring

/-- **Zone additivity** of `‖·‖²_W` over adjacent intervals `[a, b] ∪ [b, c]`. -/
theorem wl2_sq_add_adjacent {W f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hW : ∀ x ∈ Icc a c, 0 ≤ W x)
    (hf : IntervalIntegrable (fun x => W x * f x ^ 2) volume a c) :
    wl2 W a c f ^ 2 = wl2 W a b f ^ 2 + wl2 W b c f ^ 2 := by
  have hW1 : ∀ x ∈ Icc a b, 0 ≤ W x := fun x hx => hW x ⟨hx.1, hx.2.trans hbc⟩
  have hW2 : ∀ x ∈ Icc b c, 0 ≤ W x := fun x hx => hW x ⟨hab.trans hx.1, hx.2⟩
  rw [wl2_sq (hab.trans hbc) hW, wl2_sq hab hW1, wl2_sq hbc hW2,
    intervalIntegral.integral_add_adjacent_intervals (ii_mono le_rfl hab hbc hf) (ii_mono hab hbc le_rfl hf)]

/-- A continuous `f` on `[a, b]` and a continuous `W` give an integrable `W f²` (the usual source of the
integrability hypotheses above). -/
theorem ii_W_sq_of_continuousOn {W f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hWc : ContinuousOn W (Icc a b))
    (hf : ContinuousOn f (Icc a b)) : IntervalIntegrable (fun x => W x * f x ^ 2) volume a b :=
  ContinuousOn.intervalIntegrable_of_Icc hab (by fun_prop)

/-- `W f g` integrable when `W f` is continuous and `g` is only integrable (jump functions: `v⁗`). -/
theorem ii_W_mul_of_continuousOn_of_ii {W f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hWc : ContinuousOn W (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun x => W x * f x * g x) volume a b :=
  hg.continuousOn_mul (by rw [uIcc_of_le hab]; fun_prop)

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Toolkit.integral_W_abs_mul_le_of_ii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms integral_W_abs_mul_le_of_ii
/-- info: 'CWFlow.Hairclip.Toolkit.abs_integral_W_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abs_integral_W_mul_le
/-- info: 'CWFlow.Hairclip.Toolkit.integral_W_coef_mul_le_of_ii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms integral_W_coef_mul_le_of_ii
/-- info: 'CWFlow.Hairclip.Toolkit.wl2_le_mul_of_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wl2_le_mul_of_abs_le
/-- info: 'CWFlow.Hairclip.Toolkit.wl2_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wl2_add_le
/-- info: 'CWFlow.Hairclip.Toolkit.wl2_mono_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wl2_mono_interval
/-- info: 'CWFlow.Hairclip.Toolkit.wl2_le_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wl2_le_ratio
/-- info: 'CWFlow.Hairclip.Toolkit.wl2_sq_add_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wl2_sq_add_adjacent
/-- info: 'CWFlow.Hairclip.Toolkit.mul_le_young' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mul_le_young

end CWFlow.Hairclip.Toolkit
