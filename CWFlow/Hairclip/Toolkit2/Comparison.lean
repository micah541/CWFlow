import CWFlow.Hairclip.Prelude

/-!
# Toolkit II (WP-18b), part 2: the comparison lemma

`writeup/lean_plan/PLAN_CORE_v2.md`, WP-18b; Lemma "comparison" (`lemmaU_v44.tex:235`, label `lem:cmp`):

Let `y ≥ 0` on `[τ₀, τ]`, `h, σ, φ ≥ 0` with `y′ + h ≤ σ + 2φ√y`. Then
`y(τ) + ∫_{τ₀}^τ h ≤ (√(y(τ₀) + ∫_{τ₀}^τ σ) + ∫_{τ₀}^τ φ)²`.

Proof: the text's first-touch argument with `M_ε = (√(y(τ₀) + ε + ∫σ) + ∫φ)²`, then `ε → 0`.

**Regularity (deviation from the text, recorded in `WP18b_REPORT.md`).** The text assumes `y` absolutely continuous
and `h, σ, φ` integrable. Here `y` is continuous on `[τ₀, τ]` and differentiable at every interior point, and
`h, σ, φ` are continuous on `[τ₀, τ]` (so that `∫h, ∫σ, ∫φ` are differentiable inside and the first-touch argument
runs pointwise). This is the case in Lemma U, where the densities are integrals of the smooth flow (U-1).
-/

open Set Real MeasureTheory intervalIntegral Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Toolkit2

/-- `t ↦ ∫_a^t f` has derivative `f t` at interior points when `f` is continuous on `[a, b]`. -/
theorem hasDerivAt_primitive_of_continuousOn {f : ℝ → ℝ} {a b t : ℝ} (hf : ContinuousOn f (Icc a b))
    (ht : t ∈ Ioo a b) : HasDerivAt (fun u => ∫ x in a..u, f x) (f t) t := by
  have hcont : ContinuousAt f t := hf.continuousAt (Icc_mem_nhds ht.1 ht.2)
  refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ hcont
  · exact (hf.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le
  · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hf.mono Ioo_subset_Icc_self) t ht

/-- `t ↦ ∫_a^t f` is continuous on `[a, b]` when `f` is continuous there. -/
theorem continuousOn_primitive_of_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) : ContinuousOn (fun u => ∫ x in a..u, f x) (Icc a b) := by
  have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := a) (b := b) (f := f)
    (by rw [uIcc_of_le hab]; exact hf.integrableOn_Icc)
  rwa [uIcc_of_le hab] at this

theorem primitive_nonneg {f : ℝ → ℝ} {a b t : ℝ} (ht : t ∈ Icc a b) (hf0 : ∀ x ∈ Icc a b, 0 ≤ f x) :
    0 ≤ ∫ x in a..t, f x :=
  intervalIntegral.integral_nonneg ht.1 fun x hx => hf0 x ⟨hx.1, hx.2.trans ht.2⟩

/-- **The strict comparison for `ε > 0`** (first touch). -/
theorem cmp_eps {y y' h σ φ : ℝ → ℝ} {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    (hy : ContinuousOn y (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hy0 : ∀ t ∈ Icc a b, 0 ≤ y t)
    (hh : ContinuousOn h (Icc a b)) (hσ : ContinuousOn σ (Icc a b)) (hφ : ContinuousOn φ (Icc a b))
    (hh0 : ∀ t ∈ Icc a b, 0 ≤ h t) (hσ0 : ∀ t ∈ Icc a b, 0 ≤ σ t) (hφ0 : ∀ t ∈ Icc a b, 0 ≤ φ t)
    (hle : ∀ t ∈ Ioo a b, y' t + h t ≤ σ t + 2 * φ t * √(y t)) :
    ∀ t ∈ Icc a b, y t + (∫ x in a..t, h x)
      < (√(y a + ε + ∫ x in a..t, σ x) + ∫ x in a..t, φ x) ^ 2 := by
  set Y : ℝ → ℝ := fun t => y t + ∫ x in a..t, h x
  set A : ℝ → ℝ := fun t => y a + ε + ∫ x in a..t, σ x
  set P : ℝ → ℝ := fun t => ∫ x in a..t, φ x
  set Dd : ℝ → ℝ := fun t => Y t - (√(A t) + P t) ^ 2
  have hA0 : ∀ t ∈ Icc a b, ε ≤ A t := fun t ht => by
    have := primitive_nonneg ht hσ0; have := hy0 a (left_mem_Icc.mpr hab); simp only [A]; linarith
  have hP0 : ∀ t ∈ Icc a b, 0 ≤ P t := fun t ht => primitive_nonneg ht hφ0
  have cH := continuousOn_primitive_of_continuousOn hab hh
  have cS := continuousOn_primitive_of_continuousOn hab hσ
  have cP := continuousOn_primitive_of_continuousOn hab hφ
  have cD : ContinuousOn Dd (Icc a b) := by
    simp only [Dd, Y, A, P]
    exact (hy.add cH).sub (((((continuousOn_const.add continuousOn_const).add cS).sqrt).add cP).pow 2)
  have hDa : Dd a = -ε := by
    simp only [Dd, Y, A, P, intervalIntegral.integral_same, add_zero]
    rw [Real.sq_sqrt (by linarith [hy0 a (left_mem_Icc.mpr hab)])]; ring
  -- derivative of `Dd` inside
  have hDd : ∀ t ∈ Ioo a b, HasDerivAt Dd
      (y' t + h t - 2 * (√(A t) + P t) * (σ t / (2 * √(A t)) + φ t)) t := by
    intro t ht
    have htc : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hAt : A t ≠ 0 := (lt_of_lt_of_le hε (hA0 t htc)).ne'
    have dA : HasDerivAt A (σ t) t := by
      have := (hasDerivAt_primitive_of_continuousOn hσ ht).const_add (y a + ε)
      simpa [A] using this
    have dP : HasDerivAt P (φ t) t := hasDerivAt_primitive_of_continuousOn hφ ht
    have dY : HasDerivAt Y (y' t + h t) t := (hd t ht).add (hasDerivAt_primitive_of_continuousOn hh ht)
    have dM := ((dA.sqrt hAt).add dP).pow 2
    have hr : √(A t) ≠ 0 := (Real.sqrt_pos.mpr (lt_of_lt_of_le hε (hA0 t htc))).ne'
    refine (dY.sub dM).congr_deriv ?_
    simp only [Pi.add_apply, Nat.cast_ofNat]
    field_simp
    ring
  by_contra hcon
  push Not at hcon
  obtain ⟨t0, ht0, hbad⟩ := hcon
  set S := {t ∈ Icc a b | 0 ≤ Dd t}
  have hSne : S.Nonempty := ⟨t0, ht0, by simp only [Dd, Y, A, P]; linarith⟩
  have hSc : IsClosed S := cD.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSb : BddBelow S := ⟨a, fun t ht => ht.1.1⟩
  set ts := sInf S
  have hts : ts ∈ S := hSc.csInf_mem hSne hSb
  have hneg : ∀ t ∈ Icc a b, t < ts → Dd t < 0 := by
    intro t ht htlt
    by_contra hc; push Not at hc
    exact absurd (csInf_le hSb ⟨ht, hc⟩) (not_le.mpr htlt)
  have hats : a < ts := by
    rcases eq_or_lt_of_le hts.1.1 with h | h
    · exfalso; have := hts.2; rw [← h, hDa] at this; linarith
    · exact h
  -- `Dd` is antitone on `[a, ts]`
  have hanti : AntitoneOn Dd (Icc a ts) := by
    have hsub : Icc a ts ⊆ Icc a b := Icc_subset_Icc le_rfl hts.1.2
    refine antitoneOn_of_deriv_nonpos (convex_Icc a ts) (cD.mono hsub) ?_ ?_
    · rw [interior_Icc]
      intro t ht
      exact (hDd t ⟨ht.1, ht.2.trans_le hts.1.2⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have htb : t ∈ Ioo a b := ⟨ht.1, ht.2.trans_le hts.1.2⟩
      have htc : t ∈ Icc a b := Ioo_subset_Icc_self htb
      rw [(hDd t htb).deriv]
      have hDt := hneg t htc ht.2
      have hAt := lt_of_lt_of_le hε (hA0 t htc)
      have hr : 0 < √(A t) := Real.sqrt_pos.mpr hAt
      have hPt := hP0 t htc
      have hYM : Y t ≤ (√(A t) + P t) ^ 2 := by simp only [Dd] at hDt; linarith
      have hyY : y t ≤ Y t := by simp only [Y]; linarith [primitive_nonneg htc hh0]
      have hsq : √(y t) ≤ √(A t) + P t := by
        calc √(y t) ≤ √((√(A t) + P t) ^ 2) := Real.sqrt_le_sqrt (hyY.trans hYM)
          _ = √(A t) + P t := Real.sqrt_sq (by positivity)
      have h1 := hle t htb
      have hφt := hφ0 t htc
      have hσt := hσ0 t htc
      have h2 : 2 * φ t * √(y t) ≤ 2 * φ t * (√(A t) + P t) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      have h3 : 2 * (√(A t) + P t) * (σ t / (2 * √(A t)) + φ t)
          = σ t + σ t * P t / √(A t) + 2 * φ t * (√(A t) + P t) := by
        field_simp
        try ring
      have h4 : 0 ≤ σ t * P t / √(A t) := div_nonneg (mul_nonneg hσt hPt) hr.le
      rw [h3]; linarith
  have := hanti (left_mem_Icc.mpr hats.le) (right_mem_Icc.mpr hats.le) hats.le
  rw [hDa] at this
  linarith [hts.2]

/-- **Lemma "comparison"** (`lemmaU_v44.tex:235`, `lem:cmp`), with continuous densities (module doc). -/
theorem cmp {y y' h σ φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hy : ContinuousOn y (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hy0 : ∀ t ∈ Icc a b, 0 ≤ y t)
    (hh : ContinuousOn h (Icc a b)) (hσ : ContinuousOn σ (Icc a b)) (hφ : ContinuousOn φ (Icc a b))
    (hh0 : ∀ t ∈ Icc a b, 0 ≤ h t) (hσ0 : ∀ t ∈ Icc a b, 0 ≤ σ t) (hφ0 : ∀ t ∈ Icc a b, 0 ≤ φ t)
    (hle : ∀ t ∈ Ioo a b, y' t + h t ≤ σ t + 2 * φ t * √(y t)) :
    y b + (∫ x in a..b, h x) ≤ (√(y a + ∫ x in a..b, σ x) + ∫ x in a..b, φ x) ^ 2 := by
  set c := y a + ∫ x in a..b, σ x
  set P := ∫ x in a..b, φ x
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
  have key : ∀ ε > 0, y b + (∫ x in a..b, h x) < (√(c + ε) + P) ^ 2 := by
    intro ε hε
    have := cmp_eps hab hε hy hd hy0 hh hσ hφ hh0 hσ0 hφ0 hle b hb
    have e : y a + ε + ∫ x in a..b, σ x = c + ε := by simp only [c]; ring
    rwa [e] at this
  have hcont : Continuous fun ε : ℝ => (√(c + ε) + P) ^ 2 := by fun_prop
  have ht : Tendsto (fun ε : ℝ => (√(c + ε) + P) ^ 2) (𝓝[>] 0) (𝓝 ((√(c + 0) + P) ^ 2)) :=
    (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [add_zero] at ht
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε hε => (key ε hε).le)

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Toolkit2.cmp_eps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cmp_eps
/-- info: 'CWFlow.Hairclip.Toolkit2.cmp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cmp

end CWFlow.Hairclip.Toolkit2
