import CWFlow.Hairclip.Prelude

/-!
# K6 toolkit: fundamental theorem of calculus off a finite set, flux identities, weighted Cauchy–Schwarz

K6 gate (`writeup/lean_wp/K5_VERDICT/K5_VERDICT.md` §5 C3). The energy identities of the `E_I` lemma
(`writeup/lemmaU/bulk/fix27_texts_v44/ei_lemma_v4c_v44.tex:72–77`, `:129–131`) are used for functions of the class of
Theorem U-1 (`U1_regularity_v44.tex`): `v ∈ C³` with `v‴` differentiable off a finite set `B` and `v⁗` bounded with
jumps there. So the basic tool here is the FTC with a finite exceptional set (`integral_eq_sub_off_finite`), and every
integration by parts is done once, as a *flux identity* (`integral_eq_of_flux`): if `R(a) = R(b) = 0` and
`R′ = f − g` off `B`, then `∫ f = ∫ g`. The fluxes of the three identities are checked in sympy in
`writeup/lean_wp/K6/tools/flux_check.py`.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.K6

/-- **FTC with a finite exceptional set.** `f` continuous on `[a, b]`, `f′` its derivative at every point of `(a, b)`
outside the finite set `B`, `f′` integrable: `∫_a^b f′ = f b − f a`. -/
theorem integral_eq_sub_off_finite {f f' : ℝ → ℝ} (B : Finset ℝ) :
    ∀ {a b : ℝ}, a ≤ b → ContinuousOn f (Icc a b) → (∀ x ∈ Ioo a b, x ∉ B → HasDerivAt f (f' x) x) →
      IntervalIntegrable f' volume a b → ∫ x in a..b, f' x = f b - f a := by
  induction B using Finset.induction_on with
  | empty =>
    intro a b hab hc hd hi
    exact integral_eq_sub_of_hasDerivAt_of_le hab hc (fun x hx => hd x hx (Finset.notMem_empty x)) hi
  | insert c s hcs ih =>
    intro a b hab hcont hd hi
    by_cases hc : c ∈ Ioo a b
    · have hac : a ≤ c := hc.1.le
      have hcb : c ≤ b := hc.2.le
      have i1 : IntervalIntegrable f' volume a c :=
        hi.mono_set (by rw [uIcc_of_le hac, uIcc_of_le hab]; exact Icc_subset_Icc_right hcb)
      have i2 : IntervalIntegrable f' volume c b :=
        hi.mono_set (by rw [uIcc_of_le hcb, uIcc_of_le hab]; exact Icc_subset_Icc_left hac)
      rw [← integral_add_adjacent_intervals i1 i2,
        ih hac (hcont.mono (Icc_subset_Icc_right hcb)) (fun x hx hxs => hd x ⟨hx.1, hx.2.trans_le hcb⟩
          (by simp [hxs, hx.2.ne])) i1,
        ih hcb (hcont.mono (Icc_subset_Icc_left hac)) (fun x hx hxs => hd x ⟨hac.trans_lt hx.1, hx.2⟩
          (by simp [hxs, hx.1.ne'])) i2]
      ring
    · exact ih hab hcont (fun x hx hxs => hd x hx (by
        simp only [Finset.mem_insert, not_or]; exact ⟨fun h => hc (h ▸ hx), hxs⟩)) hi

/-- **Flux identity.** If `R` is continuous on `[a, b]`, vanishes at both ends, and `R′ = f − g` at every point of
`(a, b)` outside a finite set, with `f, g` integrable, then `∫_a^b f = ∫_a^b g`. -/
theorem integral_eq_of_flux {f g R : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (B : Finset ℝ)
    (hR : ContinuousOn R (Icc a b)) (hRa : R a = 0) (hRb : R b = 0)
    (hd : ∀ x ∈ Ioo a b, x ∉ B → HasDerivAt R (f x - g x) x)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) :
    ∫ x in a..b, f x = ∫ x in a..b, g x := by
  have h := integral_eq_sub_off_finite (f' := fun x => f x - g x) B hab hR hd (hf.sub hg)
  rw [intervalIntegral.integral_sub hf hg, hRa, hRb, sub_zero] at h
  linarith

/-! ### Weighted `L²` norms and Cauchy–Schwarz -/

/-- `‖f‖_{W} = (∫_a^b W f²)^{1/2}`. -/
def wl2 (W : ℝ → ℝ) (a b : ℝ) (f : ℝ → ℝ) : ℝ := √(∫ x in a..b, W x * f x ^ 2)

theorem wl2_nonneg (W : ℝ → ℝ) (a b : ℝ) (f : ℝ → ℝ) : 0 ≤ wl2 W a b f := Real.sqrt_nonneg _

theorem integral_W_sq_nonneg {W : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hW : ∀ x ∈ Icc a b, 0 ≤ W x) (f : ℝ → ℝ) :
    0 ≤ ∫ x in a..b, W x * f x ^ 2 :=
  intervalIntegral.integral_nonneg hab fun x hx => mul_nonneg (hW x hx) (sq_nonneg _)

theorem wl2_sq {W : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hW : ∀ x ∈ Icc a b, 0 ≤ W x) (f : ℝ → ℝ) :
    wl2 W a b f ^ 2 = ∫ x in a..b, W x * f x ^ 2 :=
  Real.sq_sqrt (integral_W_sq_nonneg hab hW f)

/-- **Weighted Cauchy–Schwarz**: `∫_a^b W |f g| ≤ ‖f‖_W ‖g‖_W` for `W ≥ 0`, all three continuous on `[a, b]`. -/
theorem integral_W_abs_mul_le {W f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hW : ∀ x ∈ Icc a b, 0 ≤ W x)
    (hWc : ContinuousOn W (Icc a b)) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    ∫ x in a..b, W x * |f x * g x| ≤ wl2 W a b f * wl2 W a b g := by
  set A := ∫ x in a..b, W x * f x ^ 2
  set C := ∫ x in a..b, W x * g x ^ 2
  set I := ∫ x in a..b, W x * |f x * g x|
  have hA : 0 ≤ A := integral_W_sq_nonneg hab hW f
  have ii : ∀ {h : ℝ → ℝ}, ContinuousOn h (Icc a b) → IntervalIntegrable h volume a b :=
    fun hh => hh.intervalIntegrable_of_Icc hab
  have hquad : ∀ t : ℝ, 0 ≤ A * (t * t) + (-2 * I) * t + C := by
    intro t
    have h1 : 0 ≤ ∫ x in a..b, W x * (t * |f x| - |g x|) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun x hx => mul_nonneg (hW x hx) (sq_nonneg _)
    have e : ∀ x, W x * (t * |f x| - |g x|) ^ 2
        = (t * t) * (W x * f x ^ 2) - (2 * t) * (W x * |f x * g x|) + W x * g x ^ 2 := by
      intro x; rw [abs_mul, ← sq_abs (f x), ← sq_abs (g x)]; ring
    simp_rw [e] at h1
    have i1 : IntervalIntegrable (fun x => (t * t) * (W x * f x ^ 2)) volume a b := ii (by fun_prop)
    have i2 : IntervalIntegrable (fun x => (2 * t) * (W x * |f x * g x|)) volume a b := ii (by fun_prop)
    have i3 : IntervalIntegrable (fun x => W x * g x ^ 2) volume a b := ii (by fun_prop)
    rw [intervalIntegral.integral_add (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
    linarith
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  have hI2 : I ^ 2 ≤ A * C := by linarith
  calc I ≤ |I| := le_abs_self I
    _ ≤ √(A * C) := Real.abs_le_sqrt hI2
    _ = wl2 W a b f * wl2 W a b g := by rw [Real.sqrt_mul hA]; rfl

/-- A pointwise coefficient bound `|κ| ≤ K` turns a weighted cross term into `K ‖f‖_W ‖g‖_W`. -/
theorem integral_W_coef_mul_le {W κ f g : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b) (hW : ∀ x ∈ Icc a b, 0 ≤ W x)
    (hWc : ContinuousOn W (Icc a b)) (hκc : ContinuousOn κ (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hκ : ∀ x ∈ Icc a b, |κ x| ≤ K) :
    ∫ x in a..b, W x * κ x * f x * g x ≤ K * (wl2 W a b f * wl2 W a b g) := by
  have ii : ∀ {h : ℝ → ℝ}, ContinuousOn h (Icc a b) → IntervalIntegrable h volume a b :=
    fun hh => hh.intervalIntegrable_of_Icc hab
  calc ∫ x in a..b, W x * κ x * f x * g x ≤ ∫ x in a..b, K * (W x * |f x * g x|) := by
        refine intervalIntegral.integral_mono_on hab (ii (by fun_prop)) (ii (by fun_prop)) fun x hx => ?_
        have h1 : W x * κ x * f x * g x ≤ W x * |κ x| * |f x * g x| := by
          rw [mul_assoc (W x * κ x), mul_assoc (W x), mul_assoc (W x)]
          refine mul_le_mul_of_nonneg_left ?_ (hW x hx)
          rw [← abs_mul]; exact le_abs_self _
        calc W x * κ x * f x * g x ≤ W x * |κ x| * |f x * g x| := h1
          _ ≤ W x * K * |f x * g x| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hκ x hx) (hW x hx)) (abs_nonneg _)
          _ = K * (W x * |f x * g x|) := by ring
    _ = K * ∫ x in a..b, W x * |f x * g x| := intervalIntegral.integral_const_mul _ _
    _ ≤ K * (wl2 W a b f * wl2 W a b g) := by
        have hK : 0 ≤ K := (abs_nonneg _).trans (hκ a ⟨le_rfl, hab⟩)
        exact mul_le_mul_of_nonneg_left (integral_W_abs_mul_le hab hW hWc hf hg) hK

end CWFlow.Hairclip.K6
