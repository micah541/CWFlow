import CWFlow.Hairclip.Prelude

/-!
# Toolkit II (WP-18b), part 1: integrating differential inequalities

`writeup/lean_plan/PLAN_CORE_v2.md`, WP-18b. Pure analysis, no constants. Text paths are relative to
`/home/claude/s1spec/writeup/`; `LU:` = `lemmaU/bulk/fix27_texts_v44/lemmaU_v44.tex`,
`SA:` = `lemmaU/bulk/fix27_texts_v44/lemmaS_A_v44.tex`.

* `sub_le_integral_of_deriv_le`: FTC-2 in inequality form (`L′ ≤ g` on `(a, b)` ⇒ `L b − L a ≤ ∫ g`), with
  `L` continuous on `[a, b]`, differentiable inside, `L′` integrable.
* `window_integral_le`: **H-J-W integration / Lemma D core** (`LU:167`, `LU:186` proof; `SA:183`): from
  `L′ + c x ≤ g` on a window, `L(b) ≥ 0`, `L(a) ≤ L̄`: `∫ x ≤ (L̄ + ∫ g)/c`.
* `le_damped_of_deriv`: **variation of constants** (`SA:306` proof): `E′ + γE ≤ g` ⇒
  `E(b) ≤ e^{−γ(b−a)}E(a) + ∫_a^b e^{−γ(b−σ)} g(σ) dσ`.
* `integral_exp_decay_le`: `∫_a^b e^{−γ(b−σ)} dσ ≤ 1/γ`.
* `le_of_le_add_two_mul_sqrt`: the quadratic step of (R-sup) (`SA:306`): `M ≤ A + 2b√M` ⇒
  `M ≤ A + 2b² + 2b√(A + b²)`.
* `rsup_bound`: **Lemma A:lem:int (R-sup)** in generic form (`SA:300–308`).

Regularity: the derivative is required at every interior point (`HasDerivAt` on `Ioo`) and to be interval
integrable; the right-hand sides need only be interval integrable (no continuity).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Toolkit2

/-- **FTC-2 as an inequality.** -/
theorem sub_le_integral_of_deriv_le {L L' g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn L (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt L (L' t) t)
    (hi : IntervalIntegrable L' volume a b) (hg : IntervalIntegrable g volume a b)
    (hle : ∀ t ∈ Ioo a b, L' t ≤ g t) : L b - L a ≤ ∫ t in a..b, g t := by
  rw [← integral_eq_sub_of_hasDerivAt_of_le hab hc hd hi]
  exact integral_mono_on_of_le_Ioo hab hi hg hle

/-- **Window integration** (H-J-W, `LU:167`; the integration step of Lemma D, `LU:186`): if `L′ + c x ≤ g` on
`(a, b)`, `c > 0`, `L(b) ≥ 0` and `L(a) ≤ L̄`, then `∫_a^b x ≤ (L̄ + ∫_a^b g)/c`. -/
theorem window_integral_le {L L' x g : ℝ → ℝ} {a b c Lmax : ℝ} (hab : a ≤ b) (hcpos : 0 < c)
    (hc : ContinuousOn L (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt L (L' t) t)
    (hi : IntervalIntegrable L' volume a b) (hx : IntervalIntegrable x volume a b)
    (hg : IntervalIntegrable g volume a b) (hle : ∀ t ∈ Ioo a b, L' t + c * x t ≤ g t)
    (hLb : 0 ≤ L b) (hLa : L a ≤ Lmax) :
    (∫ t in a..b, x t) ≤ (Lmax + ∫ t in a..b, g t) / c := by
  have hgx : IntervalIntegrable (fun t => g t - c * x t) volume a b := hg.sub (hx.const_mul c)
  have h1 := sub_le_integral_of_deriv_le hab hc hd hi hgx (fun t ht => by linarith [hle t ht])
  rw [intervalIntegral.integral_sub hg (hx.const_mul c), intervalIntegral.integral_const_mul] at h1
  rw [le_div_iff₀ hcpos]
  linarith

/-- `∫_a^b e^{−γ(b−σ)} dσ = (1 − e^{−γ(b−a)})/γ`. -/
theorem integral_exp_decay {a b γ : ℝ} (hγ : 0 < γ) :
    (∫ σ in a..b, Real.exp (-(γ * (b - σ)))) = (1 - Real.exp (-(γ * (b - a)))) / γ := by
  have hd : ∀ σ ∈ uIcc a b, HasDerivAt (fun σ => Real.exp (-(γ * (b - σ))) / γ)
      (Real.exp (-(γ * (b - σ)))) σ := by
    intro σ _
    have h0 : (fun σ => -(γ * (b - σ))) = fun σ => γ * σ + -(γ * b) := by funext x; ring
    have h1 : HasDerivAt (fun σ => -(γ * (b - σ))) γ σ := by
      rw [h0]
      exact (((hasDerivAt_id σ).const_mul γ).add_const (-(γ * b))).congr_deriv (by simp)
    exact ((h1.exp).div_const γ).congr_deriv (mul_div_cancel_right₀ _ hγ.ne')
  rw [integral_eq_sub_of_hasDerivAt hd (by
    apply Continuous.intervalIntegrable; fun_prop)]
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero]
  ring

/-- `∫_a^b e^{−γ(b−σ)} dσ ≤ 1/γ` for `a ≤ b`. -/
theorem integral_exp_decay_le {a b γ : ℝ} (hγ : 0 < γ) :
    (∫ σ in a..b, Real.exp (-(γ * (b - σ)))) ≤ 1 / γ := by
  rw [integral_exp_decay hγ]
  exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(γ * (b - a)))]) hγ.le

/-- **Variation of constants** (`SA:306`): `E′ + γE ≤ g` on `(a, b)` gives
`E(b) ≤ e^{−γ(b−a)} E(a) + ∫_a^b e^{−γ(b−σ)} g(σ) dσ`. -/
theorem le_damped_of_deriv {E E' g : ℝ → ℝ} {a b γ : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn E (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt E (E' t) t)
    (hi : IntervalIntegrable E' volume a b) (hg : IntervalIntegrable g volume a b)
    (hle : ∀ t ∈ Ioo a b, E' t + γ * E t ≤ g t) :
    E b ≤ Real.exp (-(γ * (b - a))) * E a + ∫ σ in a..b, Real.exp (-(γ * (b - σ))) * g σ := by
  set F : ℝ → ℝ := fun t => Real.exp (γ * t) * E t
  set F' : ℝ → ℝ := fun t => Real.exp (γ * t) * E' t + γ * (Real.exp (γ * t) * E t)
  have hexpc : ContinuousOn (fun t => Real.exp (γ * t)) (uIcc a b) := by fun_prop
  have hFc : ContinuousOn F (Icc a b) := by
    exact (Continuous.continuousOn (by fun_prop)).mul hc
  have hFd : ∀ t ∈ Ioo a b, HasDerivAt F (F' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun t => Real.exp (γ * t)) (Real.exp (γ * t) * γ) t := by
      simpa using ((hasDerivAt_id t).const_mul γ).exp
    exact (h1.mul (hd t ht)).congr_deriv (by simp only [F']; ring)
  have hEi : IntervalIntegrable (fun t => Real.exp (γ * t) * E t) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab ((Continuous.continuousOn (by fun_prop)).mul hc)
  have hFi : IntervalIntegrable F' volume a b := (hi.continuousOn_mul hexpc).add (hEi.const_mul γ)
  have hgi : IntervalIntegrable (fun t => Real.exp (γ * t) * g t) volume a b := hg.continuousOn_mul hexpc
  have h1 := sub_le_integral_of_deriv_le hab hFc hFd hFi hgi (fun t ht => by
    have := hle t ht
    have hp := Real.exp_pos (γ * t)
    simp only [F']
    nlinarith)
  simp only [F] at h1
  have hmul : Real.exp (-(γ * b)) * (Real.exp (γ * b) * E b)
      ≤ Real.exp (-(γ * b)) * (Real.exp (γ * a) * E a + ∫ t in a..b, Real.exp (γ * t) * g t) :=
    mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have e1 : Real.exp (-(γ * b)) * (Real.exp (γ * b) * E b) = E b := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  have e2 : Real.exp (-(γ * b)) * (Real.exp (γ * a) * E a) = Real.exp (-(γ * (b - a))) * E a := by
    rw [← mul_assoc, ← Real.exp_add]; ring_nf
  have e3 : Real.exp (-(γ * b)) * (∫ t in a..b, Real.exp (γ * t) * g t)
      = ∫ σ in a..b, Real.exp (-(γ * (b - σ))) * g σ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun σ _ => ?_
    rw [← mul_assoc, ← Real.exp_add]; ring_nf
  rw [mul_add, e1, e2, e3] at hmul
  exact hmul

/-- **The quadratic step of (R-sup)** (`SA:306`): for `M, b ≥ 0`, `M ≤ A + 2b√M` implies
`M ≤ A + 2b² + 2b√(A + b²)`. -/
theorem le_of_le_add_two_mul_sqrt {M A b : ℝ} (hM : 0 ≤ M) (hb : 0 ≤ b) (h : M ≤ A + 2 * b * √M) :
    M ≤ A + 2 * b ^ 2 + 2 * b * √(A + b ^ 2) := by
  set x := √M with hx
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hxx : x ^ 2 = M := Real.sq_sqrt hM
  have hq : (x - b) ^ 2 ≤ A + b ^ 2 := by nlinarith
  have hAb : 0 ≤ A + b ^ 2 := le_trans (sq_nonneg _) hq
  set r := √(A + b ^ 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrr : r ^ 2 = A + b ^ 2 := Real.sq_sqrt hAb
  have hxr : x ≤ b + r := by nlinarith
  nlinarith

/-- `∫_a^t e^{−γ(t−σ)}(s(σ) + K) ≤ ∫_a^t e^{−γ(t−σ)} s(σ) + K/γ` for `K ≥ 0`. -/
theorem integral_damped_add_const_le {s : ℝ → ℝ} {a t γ K : ℝ} (_hat : a ≤ t) (hγ : 0 < γ) (hK : 0 ≤ K)
    (hs : IntervalIntegrable s volume a t) :
    (∫ σ in a..t, Real.exp (-(γ * (t - σ))) * (s σ + K))
      ≤ (∫ σ in a..t, Real.exp (-(γ * (t - σ))) * s σ) + K / γ := by
  have hec : ContinuousOn (fun σ => Real.exp (-(γ * (t - σ)))) (uIcc a t) := by fun_prop
  have i1 : IntervalIntegrable (fun σ => Real.exp (-(γ * (t - σ))) * s σ) volume a t := hs.continuousOn_mul hec
  have i2 : IntervalIntegrable (fun σ => Real.exp (-(γ * (t - σ))) * K) volume a t :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have : (fun σ => Real.exp (-(γ * (t - σ))) * (s σ + K))
      = fun σ => Real.exp (-(γ * (t - σ))) * s σ + Real.exp (-(γ * (t - σ))) * K := by
    funext σ; ring
  rw [this, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_mul_const]
  have := integral_exp_decay_le (a := a) (b := t) hγ
  have h2 : (∫ σ in a..t, Real.exp (-(γ * (t - σ)))) * K ≤ 1 / γ * K := mul_le_mul_of_nonneg_right this hK
  have h3 : 1 / γ * K = K / γ := by ring
  linarith

/-- **Lemma A:lem:int, rule (R-sup), generic form** (`SA:300–308`). On `[a, b]`, `E ≥ 0` continuous,
differentiable inside with integrable derivative, `E′ + γE ≤ s + 2√E F + q`, `q ≤ c` (`c ≥ 0`), the damped bound
`∫_a^t e^{−γ(t−σ)} s ≤ D`, `E(a) ≤ E₀`: with `A = E₀ + D + c/γ` and `β = F/γ`,
`E ≤ A + 2β² + 2β√(A + β²)` on `[a, b]`. -/
theorem rsup_bound {E E' s q : ℝ → ℝ} {a b γ F c D E0 : ℝ} (hab : a ≤ b) (hγ : 0 < γ) (hF : 0 ≤ F)
    (hc0 : 0 ≤ c) (hc : ContinuousOn E (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt E (E' t) t)
    (hi : IntervalIntegrable E' volume a b) (hE0 : ∀ t ∈ Icc a b, 0 ≤ E t)
    (hs : IntervalIntegrable s volume a b) (_hq : IntervalIntegrable q volume a b)
    (hle : ∀ t ∈ Ioo a b, E' t + γ * E t ≤ s t + 2 * √(E t) * F + q t)
    (hqc : ∀ t ∈ Icc a b, q t ≤ c)
    (hD : ∀ t ∈ Icc a b, (∫ σ in a..t, Real.exp (-(γ * (t - σ))) * s σ) ≤ D) (hEa : E a ≤ E0) :
    ∀ t ∈ Icc a b, E t ≤ (E0 + D + c / γ) + 2 * (F / γ) ^ 2 + 2 * (F / γ) * √((E0 + D + c / γ) + (F / γ) ^ 2) := by
  obtain ⟨tm, htm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc
  set M := E tm
  have hM0 : 0 ≤ M := hE0 tm htm
  have hEM : ∀ t ∈ Icc a b, E t ≤ M := fun t ht => hmax ht
  -- each `E t ≤ E₀ + D + (2√M F + c)/γ`
  have key : ∀ t ∈ Icc a b, E t ≤ E0 + D + c / γ + 2 * (F / γ) * √M := by
    intro t ht
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
    set K := 2 * √M * F + c
    have hK : 0 ≤ K := by positivity
    have hsi : IntervalIntegrable s volume a t := hs.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le ht.1]; exact hsub)
    have h1 := le_damped_of_deriv (E := E) (E' := E') (g := fun σ => s σ + K) (γ := γ) ht.1 (hc.mono hsub)
      (fun σ hσ => hd σ ⟨hσ.1, hσ.2.trans_le ht.2⟩)
      (hi.mono_set (by rw [uIcc_of_le hab, uIcc_of_le ht.1]; exact hsub))
      (hsi.add intervalIntegrable_const) (fun σ hσ => by
        have hσ' : σ ∈ Ioo a b := ⟨hσ.1, hσ.2.trans_le ht.2⟩
        have hσc : σ ∈ Icc a b := Ioo_subset_Icc_self hσ'
        have h2 := hle σ hσ'
        have h3 : √(E σ) ≤ √M := Real.sqrt_le_sqrt (hEM σ hσc)
        have h4 := hqc σ hσc
        have h5 : √(E σ) * F ≤ √M * F := mul_le_mul_of_nonneg_right h3 hF
        simp only [K]; linarith)
    have h2 := integral_damped_add_const_le ht.1 hγ hK hsi
    have h3 := hD t ht
    have h4 : Real.exp (-(γ * (t - a))) * E a ≤ E0 := by
      have he : Real.exp (-(γ * (t - a))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
      have hEa0 := hE0 a (left_mem_Icc.mpr hab)
      nlinarith [Real.exp_pos (-(γ * (t - a)))]
    have h5 : K / γ = c / γ + 2 * (F / γ) * √M := by simp only [K]; field_simp; ring
    linarith
  have hMb := key tm htm
  have hfin := le_of_le_add_two_mul_sqrt (A := E0 + D + c / γ) hM0 (div_nonneg hF hγ.le) (by linarith)
  intro t ht
  exact (hEM t ht).trans hfin

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Toolkit2.sub_le_integral_of_deriv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sub_le_integral_of_deriv_le
/-- info: 'CWFlow.Hairclip.Toolkit2.window_integral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms window_integral_le
/-- info: 'CWFlow.Hairclip.Toolkit2.le_damped_of_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms le_damped_of_deriv
/-- info: 'CWFlow.Hairclip.Toolkit2.integral_exp_decay_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms integral_exp_decay_le
/-- info: 'CWFlow.Hairclip.Toolkit2.le_of_le_add_two_mul_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms le_of_le_add_two_mul_sqrt
/-- info: 'CWFlow.Hairclip.Toolkit2.rsup_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rsup_bound

end CWFlow.Hairclip.Toolkit2
