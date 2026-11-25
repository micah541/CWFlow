import CWFlow.Hairclip.LemmaO.Annulus
import CWFlow.Hairclip.LemmaO.Coef
import CWFlow.Hairclip.LemmaO.Smoothstep

/-!
# Lemma O level 1: the one-dimensional estimate at a fixed time (WP-2)

`lemmaO.tex` Prop. 2, proof l.91–103 (v2 l.26–28 for the cylinder `[-X, X]`). At a fixed time, with
`g_j` the jets of `g = h − h₀` and `G_x = a g₄ + r₁`:
`½ E₁′ = ∫ (ζ² g₁)_x G_x ≤ −a_min σ² + β₁ σ + γ₁ ≤ β₁²/(4a_min) + γ₁`, `σ = ‖ζ g₃‖`.

The cutoff `ζ` is abstract here (`ζ, ζ′, ζ″` with the properties of `l.63`), and the constants are real
numbers; `E1_core` is instantiated in `E1.lean` with `ζ = ζ_E`, `r = r_E = 1 + 2w`, `m = 2(X − r_E) = 2w_E`.
The time derivative of `g₁` is `−G_xx`; here it appears as `−γ₂` with `γ = G_x`, `γ′ = γ₂`.

Structure: `E1_identity` (two integrations by parts: `½E₁′ = −∫ ζ²a g₃² + ∫ R`), `E1C.rest_pt` (pointwise
bound of the remainder `R`, scalar arithmetic), `E1_restInt` (integrated bound of `R` via the annulus lemmas),
`E1_core` (assembly and the quadratic step).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.LemmaO

section C1

variable {α β : ℝ} {f f' g g' : ℝ → ℝ}

theorem C1On.of_hasDerivAt (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') : C1On α β f f' :=
  ⟨fun x _ => (hd x).continuousAt.continuousWithinAt, fun x _ => hd x, hc.continuousOn⟩

/-- Integration by parts with `u(α) = u(β) = 0`: `∫ u v′ = −∫ u′ v`. -/
theorem integral_mul_deriv_eq_neg (hab : α ≤ β) (hu : C1On α β f f') (hv : C1On α β g g') (hα : f α = 0)
    (hβ : f β = 0) : ∫ x in α..β, f x * g' x = -∫ x in α..β, f' x * g x := by
  have hU : ∀ x ∈ Ioo (min α β) (max α β), HasDerivAt f (f' x) x := by
    intro x hx; rw [min_eq_left hab, max_eq_right hab] at hx; exact hu.hasDeriv x hx
  have hV : ∀ x ∈ Ioo (min α β) (max α β), HasDerivAt g (g' x) x := by
    intro x hx; rw [min_eq_left hab, max_eq_right hab] at hx; exact hv.hasDeriv x hx
  have cu := hu.cont; have cu' := hu.cont'; have cv := hv.cont; have cv' := hv.cont'
  rw [← uIcc_of_le hab] at cu cu' cv cv'
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt cu cv hU hV cu'.intervalIntegrable
    cv'.intervalIntegrable, hα, hβ]
  simp

end C1

theorem continuous_coefA : Continuous coefA :=
  continuous_iff_continuousAt.2 fun p => (hasDerivAt_coefA p).continuousAt
theorem continuous_coefA1 : Continuous coefA1 :=
  continuous_iff_continuousAt.2 fun p => (hasDerivAt_coefA1 p).continuousAt
theorem continuous_coefB1 : Continuous coefB1 :=
  continuous_iff_continuousAt.2 fun p => (hasDerivAt_coefB1 p).continuousAt
theorem continuous_coefC2 : Continuous coefC2 :=
  continuous_iff_continuousAt.2 fun p => (hasDerivAt_coefC2 p).continuousAt

namespace E1C

/-! ## Scalar pieces of the remainder -/

/-- `V = (ζ² g₁)_x = 2ζζ′g₁ + ζ²g₂`. -/
def eV (z z1 g1 g2 : ℝ) : ℝ := 2 * z * z1 * g1 + z ^ 2 * g2
/-- `r₁ = a h₀⁗ + c₂ h_xx h_xxx + b′ h_xx³`. -/
def er1 (a c2 b1 q4 p1 p2 : ℝ) : ℝ := a * q4 + c2 * p1 * p2 + b1 * p1 ^ 3
/-- coefficient of `g₃` in the annulus: `(2ζ′² + 2ζζ″) a g₁`. -/
def ekA (z z1 z2 a g1 : ℝ) : ℝ := (2 * z1 ^ 2 + 2 * z * z2) * a * g1
/-- coefficient of `ζg₃` in the annulus: `4ζ′a g₂ + 2ζ′a′h_xx g₁`. -/
def ek1 (z1 a a1 p1 g1 g2 : ℝ) : ℝ := 4 * z1 * a * g2 + 2 * z1 * a1 * p1 * g1
/-- `2ζ′g₁`. -/
def ekr (z1 g1 : ℝ) : ℝ := 2 * z1 * g1
/-- The remainder `R = V r₁ − (k_A g₃ + k₁ (ζg₃) + ζ (a′ h_xx g₂)(ζg₃))`. -/
def eRest (z z1 z2 a a1 c2 b1 q4 p1 p2 g1 g2 g3 : ℝ) : ℝ :=
  eV z z1 g1 g2 * er1 a c2 b1 q4 p1 p2 -
    (ekA z z1 z2 a g1 * g3 + ek1 z1 a a1 p1 g1 g2 * (z * g3) + z * (a1 * p1 * g2) * (z * g3))

theorem abs_mul3_le {x y z X Y Z : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) (hz : |z| ≤ Z) :
    |x * y * z| ≤ X * Y * Z := by
  rw [abs_mul, abs_mul]
  have hX : 0 ≤ X := (abs_nonneg _).trans hx
  have hY : 0 ≤ Y := (abs_nonneg _).trans hy
  exact mul_le_mul (mul_le_mul hx hy (abs_nonneg _) hX) hz (abs_nonneg _) (mul_nonneg hX hY)

theorem cC2 : 0 ≤ CC2 := by unfold CC2 rr; positivity
theorem cA1 : 0 ≤ A1 := by unfold A1 rr; positivity
theorem cB1 : (0 : ℝ) ≤ B1 := by unfold B1; norm_num

/-- The quadratic step: `2(−aσ² + βσ) ≤ β²/(2a)` for `a > 0`. -/
theorem quad_le {a σ β : ℝ} (ha : 0 < a) : 2 * (-(a * σ ^ 2) + β * σ) ≤ β ^ 2 / (2 * a) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (2 * a * σ - β)]

/-- `|r₁| ≤ ρ₀ + C₂′K₂|g₃|` (l.97). -/
theorem er1_le {a c2 b1 q3 q4 p1 p2 g3 M K2 : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hc2 : |c2| ≤ CC2)
    (hb1 : |b1| ≤ B1) (hp1 : |p1| ≤ K2) (hq3 : |q3| ≤ M) (hq4 : |q4| ≤ M) (hg3 : g3 = p2 - q3) :
    |er1 a c2 b1 q4 p1 p2| ≤ (M * (1 + CC2 * K2) + B1 * K2 ^ 3) + CC2 * K2 * |g3| := by
  have hp2 : |p2| ≤ M + |g3| := by
    rw [show p2 = q3 + g3 by rw [hg3]; ring]
    exact (abs_add_le _ _).trans (by linarith)
  have t1 : |a * q4| ≤ M := by
    rw [abs_mul, abs_of_pos ha0]
    calc a * |q4| ≤ 1 * |q4| := mul_le_mul_of_nonneg_right ha1 (abs_nonneg _)
      _ ≤ M := by linarith
  have t2 : |c2 * p1 * p2| ≤ CC2 * K2 * (M + |g3|) := abs_mul3_le hc2 hp1 hp2
  have t3 : |b1 * p1 ^ 3| ≤ B1 * K2 ^ 3 := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul hb1 (pow_le_pow_left₀ (abs_nonneg _) hp1 3) (by positivity) cB1
  have t0 := abs_add_le (a * q4) (c2 * p1 * p2)
  have t00 := abs_add_le (a * q4 + c2 * p1 * p2) (b1 * p1 ^ 3)
  unfold er1
  linarith

/-- Pointwise bound of the remainder (the five pieces of l.95–98). -/
theorem rest_pt {z z1 z2 a a1 c2 b1 q3 q4 p1 p2 g1 g2 g3 M K2 kc : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hA1 : |a1| ≤ A1) (hc2 : |c2| ≤ CC2) (hb1 : |b1| ≤ B1) (hp1 : |p1| ≤ K2)
    (hg2 : |g2| ≤ kc) (hq3 : |q3| ≤ M) (hq4 : |q4| ≤ M) (hg3 : g3 = p2 - q3) :
    |eRest z z1 z2 a a1 c2 b1 q4 p1 p2 g1 g2 g3| ≤
      (|ek1 z1 a a1 p1 g1 g2| + CC2 * K2 * |ekr z1 g1|) * |z * g3| + |ekA z z1 z2 a g1 * p2|
        + |ekA z z1 z2 a g1 * q3| + (A1 * K2 * kc + kc * CC2 * K2) * |z * (z * g3)|
        + (M * (1 + CC2 * K2) + B1 * K2 ^ 3) * |ekr z1 g1|
        + kc * (M * (1 + CC2 * K2) + B1 * K2 ^ 3) * z ^ 2 := by
  set ρ0 := M * (1 + CC2 * K2) + B1 * K2 ^ 3
  set r1 := er1 a c2 b1 q4 p1 p2
  set kr := ekr z1 g1
  set kA := ekA z z1 z2 a g1
  set k1 := ek1 z1 a a1 p1 g1 g2
  set f := z * g3 with hf
  have hr1 : |r1| ≤ ρ0 + CC2 * K2 * |g3| := er1_le ha0 ha1 hc2 hb1 hp1 hq3 hq4 hg3
  have hfabs : |f| = z * |g3| := by rw [hf, abs_mul, abs_of_nonneg hz0]
  have hzf : |z * f| = z * |f| := by rw [abs_mul, abs_of_nonneg hz0]
  have hkc : 0 ≤ kc := (abs_nonneg _).trans hg2
  have hρ0 : 0 ≤ ρ0 := by
    have := (abs_nonneg _).trans hq3; have := (abs_nonneg _).trans hp1; have := cC2; have := cB1
    positivity
  have t1 : |kr * (z * r1)| ≤ ρ0 * |kr| + CC2 * K2 * |kr| * |f| := by
    rw [abs_mul kr, abs_mul z, abs_of_nonneg hz0]
    have h1 : z * |r1| ≤ ρ0 + CC2 * K2 * |f| := by
      rw [hfabs]
      have h2 := mul_le_mul_of_nonneg_left hr1 hz0
      have h3 : z * ρ0 ≤ ρ0 := by nlinarith
      linarith
    have := mul_le_mul_of_nonneg_left h1 (abs_nonneg kr)
    linarith
  have t2 : |z ^ 2 * g2 * r1| ≤ kc * ρ0 * z ^ 2 + kc * CC2 * K2 * |z * f| := by
    rw [abs_mul (z ^ 2 * g2), abs_mul (z ^ 2), abs_of_nonneg (sq_nonneg z), hzf, hfabs]
    have h2 : |g2| * |r1| ≤ kc * (ρ0 + CC2 * K2 * |g3|) := mul_le_mul hg2 hr1 (abs_nonneg _) hkc
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg z)
    have e1 : z ^ 2 * |g2| * |r1| = z ^ 2 * (|g2| * |r1|) := by ring
    have e2 : kc * ρ0 * z ^ 2 + kc * CC2 * K2 * (z * (z * |g3|)) = z ^ 2 * (kc * (ρ0 + CC2 * K2 * |g3|)) := by
      ring
    rw [e1, e2]; exact h3
  have t3 : |kA * g3| ≤ |kA * p2| + |kA * q3| := by rw [hg3, mul_sub]; exact abs_sub _ _
  have t4 : |k1 * f| = |k1| * |f| := abs_mul k1 f
  have t5 : |z * (a1 * p1 * g2) * f| ≤ A1 * K2 * kc * |z * f| := by
    rw [show z * (a1 * p1 * g2) * f = (a1 * p1 * g2) * (z * f) by ring, abs_mul (a1 * p1 * g2)]
    exact mul_le_mul_of_nonneg_right (abs_mul3_le hA1 hp1 hg2) (abs_nonneg _)
  have eR : eRest z z1 z2 a a1 c2 b1 q4 p1 p2 g1 g2 g3 =
      kr * (z * r1) + z ^ 2 * g2 * r1 - kA * g3 - k1 * f - z * (a1 * p1 * g2) * f := by
    simp only [eRest, eV, kr, ekr, r1, kA, k1, hf]; ring
  rw [eR]
  have s1 := abs_sub (kr * (z * r1) + z ^ 2 * g2 * r1 - kA * g3 - k1 * f) (z * (a1 * p1 * g2) * f)
  have s2 := abs_sub (kr * (z * r1) + z ^ 2 * g2 * r1 - kA * g3) (k1 * f)
  have s3 := abs_sub (kr * (z * r1) + z ^ 2 * g2 * r1) (kA * g3)
  have s4 := abs_add_le (kr * (z * r1)) (z ^ 2 * g2 * r1)
  linarith

theorem ek1_le {z1 a a1 p1 g1 g2 Z K2 pc kc : ℝ} (hz1 : |z1| ≤ Z) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hA1 : |a1| ≤ A1) (hp1 : |p1| ≤ K2) (hg1 : |g1| ≤ pc) (hg2 : |g2| ≤ kc) :
    |ek1 z1 a a1 p1 g1 g2| ≤ 4 * Z * kc + 2 * Z * A1 * K2 * pc := by
  have h4 : |4 * z1| ≤ 4 * Z := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
  have e1 : |4 * z1 * a * g2| ≤ 4 * Z * 1 * kc :=
    abs_mul3_le h4 (show |a| ≤ 1 by rw [abs_of_pos ha0]; exact ha1) hg2
  have e2 : |2 * z1 * a1 * p1 * g1| ≤ 2 * Z * A1 * K2 * pc :=
    abs_mul3_le (abs_mul3_le (le_of_eq abs_two) hz1 hA1) hp1 hg1
  unfold ek1
  have := abs_add_le (4 * z1 * a * g2) (2 * z1 * a1 * p1 * g1)
  linarith

theorem ekr_le {z1 g1 Z pc : ℝ} (hz1 : |z1| ≤ Z) (hg1 : |g1| ≤ pc) : |ekr z1 g1| ≤ 2 * Z * pc := by
  have h : |(2 : ℝ) * z1 * g1| ≤ 2 * Z * pc := abs_mul3_le (le_of_eq abs_two) hz1 hg1
  exact h

theorem ekA_le {z z1 z2 a g1 Z Z2 pc : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hZ1 : |z1| ≤ Z) (hZ2 : |z2| ≤ Z2)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hg1 : |g1| ≤ pc) : |ekA z z1 z2 a g1| ≤ 2 * (Z ^ 2 + Z2) * 1 * pc := by
  have h1 : |2 * z1 ^ 2 + 2 * z * z2| ≤ 2 * (Z ^ 2 + Z2) := by
    have e1 : z1 ^ 2 ≤ Z ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hZ1 2
    have e2 : |z * z2| ≤ Z2 := by
      rw [abs_mul, abs_of_nonneg hz0]
      calc z * |z2| ≤ 1 * |z2| := mul_le_mul_of_nonneg_right hz1 (abs_nonneg _)
        _ ≤ Z2 := by linarith
    have := abs_add_le (2 * z1 ^ 2) (2 * z * z2)
    rw [abs_of_nonneg (by positivity : 0 ≤ 2 * z1 ^ 2),
      show 2 * z * z2 = 2 * (z * z2) by ring, abs_mul, abs_two] at this
    rw [show 2 * z * z2 = 2 * (z * z2) by ring]
    linarith
  exact abs_mul3_le h1 (show |a| ≤ 1 by rw [abs_of_pos ha0]; exact ha1) hg1

end E1C

open E1C

/-- **Two integrations by parts** (l.92–94): `∫ ζ² · 2g₁ · (−γ₂) = 2(−∫ ζ² a g₃² + ∫ R)`. -/
theorem E1_identity {X : ℝ} (hX : 0 ≤ X) {ζ ζ1 ζ2 p p1 p2 q4 g1 g2 g3 g4 γ γ2 : ℝ → ℝ}
    (hζd : ∀ x, HasDerivAt ζ (ζ1 x) x) (hζ1d : ∀ x, HasDerivAt ζ1 (ζ2 x) x) (hζ2c : Continuous ζ2)
    (hζX : ζ X = 0) (hζmX : ζ (-X) = 0)
    (hp : C1On (-X) X p p1) (hg1 : C1On (-X) X g1 g2) (hg2 : C1On (-X) X g2 g3)
    (hg3 : C1On (-X) X g3 g4) (hγ : C1On (-X) X γ γ2)
    (hp2c : ContinuousOn p2 (Icc (-X) X)) (hq4c : ContinuousOn q4 (Icc (-X) X))
    (hγe : ∀ x ∈ Icc (-X) X,
      γ x = coefA (p x) * (q4 x + g4 x) + coefC2 (p x) * p1 x * p2 x + coefB1 (p x) * p1 x ^ 3) :
    ∫ x in (-X)..X, ζ x ^ 2 * (2 * g1 x * -γ2 x) =
      2 * (-(∫ x in (-X)..X, ζ x ^ 2 * coefA (p x) * g3 x ^ 2) +
        ∫ x in (-X)..X, eRest (ζ x) (ζ1 x) (ζ2 x) (coefA (p x)) (coefA1 (p x)) (coefC2 (p x))
          (coefB1 (p x)) (q4 x) (p1 x) (p2 x) (g1 x) (g2 x) (g3 x)) := by
  have hab : -X ≤ X := by linarith
  have hζc : Continuous ζ := continuous_iff_continuousAt.2 fun x => (hζd x).continuousAt
  have hζ1c : Continuous ζ1 := continuous_iff_continuousAt.2 fun x => (hζ1d x).continuousAt
  have cp := hp.cont; have cp1 := hp.cont'; have cg1 := hg1.cont; have cg2 := hg1.cont'
  have cg3 := hg2.cont'; have cg4 := hg3.cont'; have cγ := hγ.cont
  have cAp : ContinuousOn (fun x => coefA (p x)) (Icc (-X) X) := continuous_coefA.comp_continuousOn cp
  have cA1p : ContinuousOn (fun x => coefA1 (p x)) (Icc (-X) X) := continuous_coefA1.comp_continuousOn cp
  have cB1p : ContinuousOn (fun x => coefB1 (p x)) (Icc (-X) X) := continuous_coefB1.comp_continuousOn cp
  have cC2p : ContinuousOn (fun x => coefC2 (p x)) (Icc (-X) X) := continuous_coefC2.comp_continuousOn cp
  have cζ : ContinuousOn ζ (Icc (-X) X) := hζc.continuousOn
  have cζ1 : ContinuousOn ζ1 (Icc (-X) X) := hζ1c.continuousOn
  have cζ2 : ContinuousOn ζ2 (Icc (-X) X) := hζ2c.continuousOn
  have iI : ∀ {F : ℝ → ℝ}, ContinuousOn F (Icc (-X) X) → IntervalIntegrable F volume (-X) X :=
    fun hF => hF.intervalIntegrable_of_Icc hab
  -- first integration by parts
  have hu1 : C1On (-X) X (fun x => ζ x ^ 2 * g1 x) (fun x => eV (ζ x) (ζ1 x) (g1 x) (g2 x)) := by
    refine ⟨by fun_prop, fun x hx => ?_, by unfold eV; fun_prop⟩
    have := ((hζd x).pow 2).mul (hg1.hasDeriv x hx)
    exact this.congr_deriv (by simp only [Pi.pow_apply, eV]; push_cast; ring)
  have ibp1 := integral_mul_deriv_eq_neg hab hu1 hγ (by simp [hζmX]) (by simp [hζX])
  -- second integration by parts, on `∫ (V a) g₄`
  have cV : ContinuousOn (fun x => eV (ζ x) (ζ1 x) (g1 x) (g2 x)) (Icc (-X) X) := by unfold eV; fun_prop
  set U' : ℝ → ℝ := fun x => (2 * ζ1 x ^ 2 * g1 x + 2 * ζ x * ζ2 x * g1 x + 4 * ζ x * ζ1 x * g2 x
      + ζ x ^ 2 * g3 x) * coefA (p x) + eV (ζ x) (ζ1 x) (g1 x) (g2 x) * (coefA1 (p x) * p1 x) with hU'
  have cU' : ContinuousOn U' (Icc (-X) X) := by rw [hU']; unfold eV; fun_prop
  have hU : C1On (-X) X (fun x => eV (ζ x) (ζ1 x) (g1 x) (g2 x) * coefA (p x)) U' := by
    refine ⟨cV.mul cAp, fun x hx => ?_, cU'⟩
    have hVd : HasDerivAt (fun y => eV (ζ y) (ζ1 y) (g1 y) (g2 y))
        (2 * ζ1 x ^ 2 * g1 x + 2 * ζ x * ζ2 x * g1 x + 4 * ζ x * ζ1 x * g2 x + ζ x ^ 2 * g3 x) x := by
      have := ((((hζd x).const_mul 2).mul (hζ1d x)).mul (hg1.hasDeriv x hx)).add
        (((hζd x).pow 2).mul (hg2.hasDeriv x hx))
      unfold eV
      exact this.congr_deriv (by simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply]; push_cast; ring)
    have hAd : HasDerivAt (fun y => coefA (p y)) (coefA1 (p x) * p1 x) x :=
      (hasDerivAt_coefA (p x)).comp x (hp.hasDeriv x hx)
    exact hVd.mul hAd
  have ibp2 := integral_mul_deriv_eq_neg hab hU hg3 (by simp [eV, hζmX]) (by simp [eV, hζX])
  -- assemble
  set R : ℝ → ℝ := fun x => eRest (ζ x) (ζ1 x) (ζ2 x) (coefA (p x)) (coefA1 (p x)) (coefC2 (p x))
    (coefB1 (p x)) (q4 x) (p1 x) (p2 x) (g1 x) (g2 x) (g3 x) with hR
  have cR : ContinuousOn R (Icc (-X) X) := by
    rw [hR]; unfold eRest eV er1 ekA ek1; fun_prop
  have cer1 : ContinuousOn (fun x => eV (ζ x) (ζ1 x) (g1 x) (g2 x) *
      er1 (coefA (p x)) (coefC2 (p x)) (coefB1 (p x)) (q4 x) (p1 x) (p2 x)) (Icc (-X) X) := by
    unfold er1; exact cV.mul (by fun_prop)
  have e1 : ∫ x in (-X)..X, eV (ζ x) (ζ1 x) (g1 x) (g2 x) * γ x =
      ∫ x in (-X)..X, (eV (ζ x) (ζ1 x) (g1 x) (g2 x) * coefA (p x) * g4 x
        + eV (ζ x) (ζ1 x) (g1 x) (g2 x) *
          er1 (coefA (p x)) (coefC2 (p x)) (coefB1 (p x)) (q4 x) (p1 x) (p2 x)) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    simp only [hγe x hx, er1]; ring
  have e2 : ∫ x in (-X)..X, (eV (ζ x) (ζ1 x) (g1 x) (g2 x) *
        er1 (coefA (p x)) (coefC2 (p x)) (coefB1 (p x)) (q4 x) (p1 x) (p2 x) - U' x * g3 x) =
      ∫ x in (-X)..X, (-(ζ x ^ 2 * coefA (p x) * g3 x ^ 2) + R x) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [hR, hU', eRest, ekA, ek1, eV]; ring
  have hVγ : ∫ x in (-X)..X, eV (ζ x) (ζ1 x) (g1 x) (g2 x) * γ x =
      -(∫ x in (-X)..X, ζ x ^ 2 * coefA (p x) * g3 x ^ 2) + ∫ x in (-X)..X, R x := by
    have h1 := intervalIntegral.integral_add
      (iI (F := fun x => eV (ζ x) (ζ1 x) (g1 x) (g2 x) * coefA (p x) * g4 x) ((cV.mul cAp).mul cg4)) (iI cer1)
    have h2 := intervalIntegral.integral_sub (iI cer1) (iI (F := fun x => U' x * g3 x) (cU'.mul cg3))
    have h3 := intervalIntegral.integral_add
      (iI (by fun_prop : ContinuousOn (fun x => -(ζ x ^ 2 * coefA (p x) * g3 x ^ 2)) (Icc (-X) X))) (iI cR)
    rw [intervalIntegral.integral_neg] at h3
    rw [e1, h1, ibp2, ← h3, ← e2, h2]
    ring
  have hLHS : ∫ x in (-X)..X, ζ x ^ 2 * (2 * g1 x * -γ2 x) =
      -2 * ∫ x in (-X)..X, ζ x ^ 2 * g1 x * γ2 x := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext x; ring
  rw [hLHS, ibp1, hVγ]
  ring

/-- **Integrated bound of the remainder** (l.95–98). -/
theorem E1_restInt {X r Z Z2 M K2 K3 pc kc : ℝ} {ζ ζ1 ζ2 p p1 p2 q3 q4 g1 g2 g3 : ℝ → ℝ}
    (hr : 0 ≤ r) (hrX : r ≤ X)
    (hζc : Continuous ζ) (hζ1c : Continuous ζ1) (hζ2c : Continuous ζ2)
    (hζ0 : ∀ x, 0 ≤ ζ x) (hζ1 : ∀ x, ζ x ≤ 1) (hζ1b : ∀ x, |ζ1 x| ≤ Z) (hζ2b : ∀ x, |ζ2 x| ≤ Z2)
    (hζ1z : ∀ x, |x| ≤ r → ζ1 x = 0) (hζ2z : ∀ x, |x| ≤ r → ζ2 x = 0)
    (cp : ContinuousOn p (Icc (-X) X)) (cp1 : ContinuousOn p1 (Icc (-X) X))
    (hp2c : ContinuousOn p2 (Icc (-X) X)) (hq3c : ContinuousOn q3 (Icc (-X) X))
    (hq4c : ContinuousOn q4 (Icc (-X) X)) (cg1 : ContinuousOn g1 (Icc (-X) X))
    (cg2 : ContinuousOn g2 (Icc (-X) X)) (cg3 : ContinuousOn g3 (Icc (-X) X))
    (hg3e : ∀ x ∈ Icc (-X) X, g3 x = p2 x - q3 x)
    (hpb : ∀ x ∈ Icc (-X) X, |p x| ≤ 1 / 4) (hp1b : ∀ x ∈ Icc (-X) X, |p1 x| ≤ K2)
    (hg1b : ∀ x ∈ Icc (-X) X, |g1 x| ≤ pc) (hg2b : ∀ x ∈ Icc (-X) X, |g2 x| ≤ kc)
    (hq3b : ∀ x ∈ Icc (-X) X, |q3 x| ≤ M) (hq4b : ∀ x ∈ Icc (-X) X, |q4 x| ≤ M)
    (hl2p2 : l2 (-X) X p2 ≤ K3) (hl2q3 : l2 (-X) X q3 ≤ min (√(2 * X) * M) K3) :
    ∫ x in (-X)..X, eRest (ζ x) (ζ1 x) (ζ2 x) (coefA (p x)) (coefA1 (p x)) (coefC2 (p x))
          (coefB1 (p x)) (q4 x) (p1 x) (p2 x) (g1 x) (g2 x) (g3 x) ≤
      (4 * Z * kc + 2 * Z * A1 * K2 * pc + CC2 * K2 * (2 * Z * pc)) * √(2 * (X - r))
          * l2 (-X) X (fun x => ζ x * g3 x)
        + 2 * (Z ^ 2 + Z2) * 1 * pc * √(2 * (X - r)) * (K3 + min (√(2 * X) * M) K3)
        + (A1 * K2 * kc + kc * CC2 * K2) * (√(2 * X) * l2 (-X) X (fun x => ζ x * g3 x))
        + (M * (1 + CC2 * K2) + B1 * K2 ^ 3) * (2 * Z * pc * (2 * (X - r)))
        + kc * (M * (1 + CC2 * K2) + B1 * K2 ^ 3) * (2 * X) := by
  have hX : 0 ≤ X := hr.trans hrX
  have hab : -X ≤ X := by linarith
  have iI : ∀ {F : ℝ → ℝ}, ContinuousOn F (Icc (-X) X) → IntervalIntegrable F volume (-X) X :=
    fun hF => hF.intervalIntegrable_of_Icc hab
  have hM : 0 ≤ M := (abs_nonneg _).trans (hq3b X ⟨hab, le_rfl⟩)
  have hK2 : 0 ≤ K2 := (abs_nonneg _).trans (hp1b X ⟨hab, le_rfl⟩)
  have hkc : 0 ≤ kc := (abs_nonneg _).trans (hg2b X ⟨hab, le_rfl⟩)
  have hρ0 : 0 ≤ M * (1 + CC2 * K2) + B1 * K2 ^ 3 := by have := cC2; have := cB1; positivity
  have hc0 : 0 ≤ A1 * K2 * kc + kc * CC2 * K2 := by have := cC2; have := cA1; positivity
  have hZ : 0 ≤ Z := (abs_nonneg _).trans (hζ1b 0)
  have hZ2 : 0 ≤ Z2 := (abs_nonneg _).trans (hζ2b 0)
  have hpc : 0 ≤ pc := (abs_nonneg _).trans (hg1b X ⟨hab, le_rfl⟩)
  have cAp : ContinuousOn (fun x => coefA (p x)) (Icc (-X) X) := continuous_coefA.comp_continuousOn cp
  have cA1p : ContinuousOn (fun x => coefA1 (p x)) (Icc (-X) X) := continuous_coefA1.comp_continuousOn cp
  have cB1p : ContinuousOn (fun x => coefB1 (p x)) (Icc (-X) X) := continuous_coefB1.comp_continuousOn cp
  have cC2p : ContinuousOn (fun x => coefC2 (p x)) (Icc (-X) X) := continuous_coefC2.comp_continuousOn cp
  have cζ : ContinuousOn ζ (Icc (-X) X) := hζc.continuousOn
  have cζ1 : ContinuousOn ζ1 (Icc (-X) X) := hζ1c.continuousOn
  have cζ2 : ContinuousOn ζ2 (Icc (-X) X) := hζ2c.continuousOn
  set kσ : ℝ → ℝ := fun x => |ek1 (ζ1 x) (coefA (p x)) (coefA1 (p x)) (p1 x) (g1 x) (g2 x)|
    + CC2 * K2 * |ekr (ζ1 x) (g1 x)| with hkσ
  set kA : ℝ → ℝ := fun x => ekA (ζ x) (ζ1 x) (ζ2 x) (coefA (p x)) (g1 x) with hkA
  set kr : ℝ → ℝ := fun x => ekr (ζ1 x) (g1 x) with hkr
  set f : ℝ → ℝ := fun x => ζ x * g3 x with hf
  have cf : ContinuousOn f (Icc (-X) X) := by rw [hf]; fun_prop
  have ckσ : ContinuousOn kσ (Icc (-X) X) := by rw [hkσ]; unfold ek1 ekr; fun_prop
  have ckA : ContinuousOn kA (Icc (-X) X) := by rw [hkA]; unfold ekA; fun_prop
  have ckr : ContinuousOn kr (Icc (-X) X) := by rw [hkr]; unfold ekr; fun_prop
  have cR : ContinuousOn (fun x => eRest (ζ x) (ζ1 x) (ζ2 x) (coefA (p x)) (coefA1 (p x)) (coefC2 (p x))
      (coefB1 (p x)) (q4 x) (p1 x) (p2 x) (g1 x) (g2 x) (g3 x)) (Icc (-X) X) := by
    unfold eRest eV er1 ekA ek1; fun_prop
  set c := A1 * K2 * kc + kc * CC2 * K2 with hc
  set ρ0 := M * (1 + CC2 * K2) + B1 * K2 ^ 3 with hρ0d
  -- pointwise bound
  have hpt : ∀ x ∈ Icc (-X) X, eRest (ζ x) (ζ1 x) (ζ2 x) (coefA (p x)) (coefA1 (p x)) (coefC2 (p x))
      (coefB1 (p x)) (q4 x) (p1 x) (p2 x) (g1 x) (g2 x) (g3 x) ≤
      |kσ x * f x| + |kA x * p2 x| + |kA x * q3 x| + c * |ζ x * f x| + ρ0 * |kr x| + kc * ρ0 * ζ x ^ 2 := by
    intro x hx
    have h := rest_pt (z1 := ζ1 x) (z2 := ζ2 x) (g1 := g1 x) (a := coefA (p x)) (hζ0 x) (hζ1 x) (coefA_pos (p := p x)) (coefA_le_one (p := p x))
      (abs_coefA1_le (hpb x hx)) (abs_coefC2_le (hpb x hx)) (abs_coefB1_le (hpb x hx)) (hp1b x hx)
      (hg2b x hx) (hq3b x hx) (hq4b x hx) (hg3e x hx)
    have hk : |kσ x * f x| = kσ x * |f x| := by
      rw [abs_mul (kσ x), abs_of_nonneg (by simp only [hkσ]; have := cC2; positivity)]
    rw [hk]
    exact (le_abs_self _).trans h
  -- coefficient bounds and vanishing in the core
  have hkσb : ∀ x ∈ Icc (-X) X, |kσ x| ≤ 4 * Z * kc + 2 * Z * A1 * K2 * pc + CC2 * K2 * (2 * Z * pc) := by
    intro x hx
    have h1 := ek1_le (hζ1b x) (coefA_pos (p := p x)) (coefA_le_one (p := p x)) (abs_coefA1_le (hpb x hx)) (hp1b x hx) (hg1b x hx)
      (hg2b x hx)
    have h2 := ekr_le (hζ1b x) (hg1b x hx)
    have h3 := mul_le_mul_of_nonneg_left h2 (by have := cC2; positivity : 0 ≤ CC2 * K2)
    simp only [hkσ]
    rw [abs_of_nonneg (by have := cC2; positivity)]
    linarith
  have hkAb : ∀ x ∈ Icc (-X) X, |kA x| ≤ 2 * (Z ^ 2 + Z2) * 1 * pc := fun x hx =>
    ekA_le (hζ0 x) (hζ1 x) (hζ1b x) (hζ2b x) (coefA_pos (p := p x)) (coefA_le_one (p := p x)) (hg1b x hx)
  have hkrb : ∀ x ∈ Icc (-X) X, |kr x| ≤ 2 * Z * pc := fun x hx => ekr_le (hζ1b x) (hg1b x hx)
  have zσ : ∀ x, |x| ≤ r → kσ x = 0 := fun x hx => by simp [hkσ, ek1, ekr, hζ1z x hx]
  have zA : ∀ x, |x| ≤ r → kA x = 0 := fun x hx => by simp [hkA, ekA, hζ1z x hx, hζ2z x hx]
  have zr : ∀ x, |x| ≤ r → kr x = 0 := fun x hx => by simp [hkr, ekr, hζ1z x hx]
  have J1 := integral_abs_mul_le_annulus hr hrX ckσ cf zσ hkσb
  have J2 := integral_abs_mul_le_annulus hr hrX ckA hp2c zA hkAb
  have J3 := integral_abs_mul_le_annulus hr hrX ckA hq3c zA hkAb
  have J4 := integral_abs_mul_le_lam hX cζ cf (fun x _ => by rw [abs_of_nonneg (hζ0 x)]; exact hζ1 x)
  have J5 := integral_abs_le_annulus hr hrX ckr zr hkrb
  have J6 := integral_le_two_mul hX (by fun_prop : ContinuousOn (fun x => ζ x ^ 2) (Icc (-X) X))
    (fun x _ => by nlinarith [hζ0 x, hζ1 x])
  have i1 : IntervalIntegrable (fun x => |kσ x * f x|) volume (-X) X := iI (by fun_prop)
  have i2 : IntervalIntegrable (fun x => |kA x * p2 x|) volume (-X) X := iI (by fun_prop)
  have i3 : IntervalIntegrable (fun x => |kA x * q3 x|) volume (-X) X := iI (by fun_prop)
  have i4 : IntervalIntegrable (fun x => c * |ζ x * f x|) volume (-X) X := iI (by fun_prop)
  have i5 : IntervalIntegrable (fun x => ρ0 * |kr x|) volume (-X) X := iI (by fun_prop)
  have i6 : IntervalIntegrable (fun x => kc * ρ0 * ζ x ^ 2) volume (-X) X := iI (by fun_prop)
  have hle := intervalIntegral.integral_mono_on hab (iI cR) (((((i1.add i2).add i3).add i4).add i5).add i6) hpt
  rw [intervalIntegral.integral_add ((((i1.add i2).add i3).add i4).add i5) i6,
    intervalIntegral.integral_add (((i1.add i2).add i3).add i4) i5,
    intervalIntegral.integral_add ((i1.add i2).add i3) i4,
    intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hle
  have hsm := Real.sqrt_nonneg (2 * (X - r))
  have e2 : 2 * (Z ^ 2 + Z2) * 1 * pc * √(2 * (X - r)) * l2 (-X) X p2
      + 2 * (Z ^ 2 + Z2) * 1 * pc * √(2 * (X - r)) * l2 (-X) X q3
      ≤ 2 * (Z ^ 2 + Z2) * 1 * pc * √(2 * (X - r)) * (K3 + min (√(2 * X) * M) K3) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (add_le_add hl2p2 hl2q3) (by positivity)
  have e4 := mul_le_mul_of_nonneg_left J4 hc0
  have e5 := mul_le_mul_of_nonneg_left J5 hρ0
  have e6 := mul_le_mul_of_nonneg_left J6 (mul_nonneg hkc hρ0)
  linarith only [hle, J1, J2, J3, e2, e4, e5, e6]

/-- **Level-1 estimate at a fixed time**, abstract form (Prop. 2, l.91–103). -/
theorem E1_core {X r Z Z2 M K2 K3 pc kc : ℝ} {ζ ζ1 ζ2 p p1 p2 q3 q4 g1 g2 g3 g4 γ γ2 : ℝ → ℝ}
    (hr : 0 ≤ r) (hrX : r ≤ X)
    (hζd : ∀ x, HasDerivAt ζ (ζ1 x) x) (hζ1d : ∀ x, HasDerivAt ζ1 (ζ2 x) x) (hζ2c : Continuous ζ2)
    (hζ0 : ∀ x, 0 ≤ ζ x) (hζ1 : ∀ x, ζ x ≤ 1) (hζ1b : ∀ x, |ζ1 x| ≤ Z) (hζ2b : ∀ x, |ζ2 x| ≤ Z2)
    (hζ1z : ∀ x, |x| ≤ r → ζ1 x = 0) (hζ2z : ∀ x, |x| ≤ r → ζ2 x = 0) (hζX : ζ X = 0) (hζmX : ζ (-X) = 0)
    (hp : C1On (-X) X p p1) (hg1 : C1On (-X) X g1 g2) (hg2 : C1On (-X) X g2 g3)
    (hg3 : C1On (-X) X g3 g4) (hγ : C1On (-X) X γ γ2)
    (hp2c : ContinuousOn p2 (Icc (-X) X)) (hq3c : ContinuousOn q3 (Icc (-X) X))
    (hq4c : ContinuousOn q4 (Icc (-X) X))
    (hg3e : ∀ x ∈ Icc (-X) X, g3 x = p2 x - q3 x)
    (hγe : ∀ x ∈ Icc (-X) X,
      γ x = coefA (p x) * (q4 x + g4 x) + coefC2 (p x) * p1 x * p2 x + coefB1 (p x) * p1 x ^ 3)
    (hpb : ∀ x ∈ Icc (-X) X, |p x| ≤ 1 / 4) (hp1b : ∀ x ∈ Icc (-X) X, |p1 x| ≤ K2)
    (hg1b : ∀ x ∈ Icc (-X) X, |g1 x| ≤ pc) (hg2b : ∀ x ∈ Icc (-X) X, |g2 x| ≤ kc)
    (hq3b : ∀ x ∈ Icc (-X) X, |q3 x| ≤ M) (hq4b : ∀ x ∈ Icc (-X) X, |q4 x| ≤ M)
    (hK3 : 0 ≤ K3)
    (hp2l : ∫ x in (-X)..X, p2 x ^ 2 ≤ K3 ^ 2) (hq3l : ∫ x in (-X)..X, q3 x ^ 2 ≤ K3 ^ 2) :
    ∫ x in (-X)..X, ζ x ^ 2 * (2 * g1 x * -γ2 x) ≤
      (4 * Z * kc * √(2 * (X - r)) + √(2 * X) * A1 * K2 * kc + 2 * Z * A1 * K2 * pc * √(2 * (X - r))
          + √(2 * X) * CC2 * K2 * kc + 2 * Z * pc * CC2 * K2 * √(2 * (X - r))) ^ 2 / (2 * aMin)
        + 2 * (2 * (Z ^ 2 + Z2) * pc * √(2 * (X - r)) * (K3 + min (√(2 * X) * M) K3)
          + 2 * X * kc * (M * (1 + CC2 * K2) + B1 * K2 ^ 3)
          + 2 * Z * pc * (M * (1 + CC2 * K2) + B1 * K2 ^ 3) * (2 * (X - r))) := by
  have hX : 0 ≤ X := hr.trans hrX
  have hab : -X ≤ X := by linarith
  have hM : 0 ≤ M := (abs_nonneg _).trans (hq3b X ⟨hab, le_rfl⟩)
  have haMin : 0 < aMin := by unfold aMin; positivity
  have hζc : Continuous ζ := continuous_iff_continuousAt.2 fun x => (hζd x).continuousAt
  have hζ1c : Continuous ζ1 := continuous_iff_continuousAt.2 fun x => (hζ1d x).continuousAt
  -- L² bounds of `p₂` (`≤ K₃`) and `q₃` (`≤ min(λM, K₃)`)
  have hl2p2 : l2 (-X) X p2 ≤ K3 := by
    unfold l2; rw [← Real.sqrt_sq hK3]; exact Real.sqrt_le_sqrt hp2l
  have hl2q3 : l2 (-X) X q3 ≤ min (√(2 * X) * M) K3 := by
    refine le_min ?_ (by unfold l2; rw [← Real.sqrt_sq hK3]; exact Real.sqrt_le_sqrt hq3l)
    have h1 : ∫ x in (-X)..X, q3 x ^ 2 ≤ (2 * X) * M ^ 2 := by
      have := intervalIntegral.integral_mono_on (f := fun x => q3 x ^ 2) hab ((hq3c.pow 2).intervalIntegrable_of_Icc hab)
        (intervalIntegrable_const (μ := volume) (c := M ^ 2))
        (fun x hx => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hq3b x hx) 2)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    unfold l2
    rw [← Real.sqrt_sq hM, ← Real.sqrt_mul (by linarith)]
    exact Real.sqrt_le_sqrt h1
  have hid := E1_identity hX hζd hζ1d hζ2c hζX hζmX hp hg1 hg2 hg3 hγ hp2c hq4c hγe
  have hR := E1_restInt (Z := Z) (Z2 := Z2) (M := M) (K2 := K2) (K3 := K3) (pc := pc) (kc := kc) hr hrX
    hζc hζ1c hζ2c hζ0 hζ1 hζ1b hζ2b hζ1z hζ2z hp.cont hp.cont' hp2c hq3c hq4c hg1.cont hg1.cont'
    hg2.cont' hg3e hpb hp1b hg1b hg2b hq3b hq4b hl2p2 hl2q3
  -- the coercive term
  have hcoer : aMin * l2 (-X) X (fun x => ζ x * g3 x) ^ 2 ≤
      ∫ x in (-X)..X, ζ x ^ 2 * coefA (p x) * g3 x ^ 2 := by
    have cAp : ContinuousOn (fun x => coefA (p x)) (Icc (-X) X) :=
      continuous_coefA.comp_continuousOn hp.cont
    have cg3 := hg2.cont'
    have cζ : ContinuousOn ζ (Icc (-X) X) := hζc.continuousOn
    rw [l2_sq hab, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab
      ((by fun_prop : ContinuousOn (fun x => aMin * (ζ x * g3 x) ^ 2) (Icc (-X) X)).intervalIntegrable_of_Icc hab)
      ((by fun_prop : ContinuousOn (fun x => ζ x ^ 2 * coefA (p x) * g3 x ^ 2) (Icc (-X) X)).intervalIntegrable_of_Icc
        hab) fun x hx => ?_
    have h1 := aMin_le_coefA (hpb x hx)
    have h0 : 0 ≤ ζ x ^ 2 * g3 x ^ 2 := by positivity
    calc aMin * (ζ x * g3 x) ^ 2 = aMin * (ζ x ^ 2 * g3 x ^ 2) := by ring
      _ ≤ coefA (p x) * (ζ x ^ 2 * g3 x ^ 2) := mul_le_mul_of_nonneg_right h1 h0
      _ = ζ x ^ 2 * coefA (p x) * g3 x ^ 2 := by ring
  have hq := quad_le (σ := l2 (-X) X (fun x => ζ x * g3 x))
    (β := 4 * Z * kc * √(2 * (X - r)) + √(2 * X) * A1 * K2 * kc + 2 * Z * A1 * K2 * pc * √(2 * (X - r))
      + √(2 * X) * CC2 * K2 * kc + 2 * Z * pc * CC2 * K2 * √(2 * (X - r))) haMin
  rw [hid]
  linarith only [hR, hcoer, hq]

/-- info: 'CWFlow.Hairclip.LemmaO.E1_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms E1_core

end CWFlow.Hairclip.LemmaO
