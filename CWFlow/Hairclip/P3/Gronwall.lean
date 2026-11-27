import CWFlow.Hairclip.Prelude

/-!
# WP-27: Grönwall with an integrable coefficient (Step 6, l.105; Steps 4–5, l.76, l.84)

`Y′ + D ≤ A Y + B` on `(0, t₁)`, `A, B, D ≥ 0` continuous, `Y ≥ 0` continuous on `[0, t₁]`, `∫₀^{t₁} A ≤ I_A`,
`∫₀^{t₁} B ≤ I_B` ⟹ `Y ≤ (Y(0) + I_B) e^{I_A}` on `[0, t₁]` and `∫₀^{t₁} D ≤ Y(0) + I_B + I_A (Y(0) + I_B) e^{I_A}`.
-/

open Set Real Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.P3

private theorem prim_hasDerivAt {f : ℝ → ℝ} {t₁ : ℝ} (hf : ContinuousOn f (Icc 0 t₁)) {t : ℝ} (ht : t ∈ Ioo 0 t₁) :
    HasDerivAt (fun s => ∫ r in (0 : ℝ)..s, f r) (f t) t := by
  apply integral_hasDerivAt_right
  · exact (hf.mono (by rw [uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right ht.2.le)).intervalIntegrable
  · exact (hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo _ ht
  · exact hf.continuousAt (Icc_mem_nhds ht.1 ht.2)

private theorem prim_cont {f : ℝ → ℝ} {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hf : ContinuousOn f (Icc 0 t₁)) :
    ContinuousOn (fun s => ∫ r in (0 : ℝ)..s, f r) (Icc 0 t₁) := by
  have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := t₁) (f := f)
    (by rw [uIcc_of_le ht₁]; exact hf.integrableOn_Icc)
  rwa [uIcc_of_le ht₁] at this

private theorem prim_le {f : ℝ → ℝ} {t₁ : ℝ} (hf : ContinuousOn f (Icc 0 t₁)) (hf0 : ∀ t ∈ Icc 0 t₁, 0 ≤ f t)
    {t : ℝ} (ht : t ∈ Icc 0 t₁) : ∫ r in (0 : ℝ)..t, f r ≤ ∫ r in (0 : ℝ)..t₁, f r := by
  apply intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hf0 r ⟨hr.1.le, hr.2⟩
  · exact (hf.mono (by rw [uIcc_of_le (ht.1.trans ht.2)])).intervalIntegrable

private theorem prim_nonneg {f : ℝ → ℝ} {t₁ : ℝ} (hf0 : ∀ t ∈ Icc 0 t₁, 0 ≤ f t) {t : ℝ} (ht : t ∈ Icc 0 t₁) :
    0 ≤ ∫ r in (0 : ℝ)..t, f r :=
  intervalIntegral.integral_nonneg ht.1 fun r hr => hf0 r ⟨hr.1, hr.2.trans ht.2⟩

private theorem antitone_of_hasDeriv {t₁ : ℝ} {f f' : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 t₁))
    (hd : ∀ s ∈ Ioo 0 t₁, HasDerivAt f (f' s) s) (hn : ∀ s ∈ Ioo 0 t₁, f' s ≤ 0) : AntitoneOn f (Icc 0 t₁) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t₁) hc
  · rw [interior_Icc]; intro s hs; exact (hd s hs).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]; intro s hs; rw [(hd s hs).deriv]; exact hn s hs

/-- **Grönwall with integrable coefficients.** -/
theorem gronwall_D {t₁ : ℝ} (ht₁ : 0 < t₁) {Y Yd D A B : ℝ → ℝ} (hY : ContinuousOn Y (Icc 0 t₁))
    (hYd : ∀ t ∈ Ioo 0 t₁, HasDerivAt Y (Yd t) t) (hD : ContinuousOn D (Icc 0 t₁))
    (hA : ContinuousOn A (Icc 0 t₁)) (hB : ContinuousOn B (Icc 0 t₁))
    (hY0 : ∀ t ∈ Icc 0 t₁, 0 ≤ Y t) (hD0 : ∀ t ∈ Icc 0 t₁, 0 ≤ D t) (hA0 : ∀ t ∈ Icc 0 t₁, 0 ≤ A t)
    (hB0 : ∀ t ∈ Icc 0 t₁, 0 ≤ B t) (hineq : ∀ t ∈ Ioo 0 t₁, Yd t + D t ≤ A t * Y t + B t)
    {IA IB : ℝ} (hIA : ∫ r in (0 : ℝ)..t₁, A r ≤ IA) (hIB : ∫ r in (0 : ℝ)..t₁, B r ≤ IB) :
    (∀ t ∈ Icc 0 t₁, Y t ≤ (Y 0 + IB) * exp IA) ∧
      ∫ r in (0 : ℝ)..t₁, D r ≤ Y 0 + IB + IA * ((Y 0 + IB) * exp IA) := by
  have h0 : (0 : ℝ) ∈ Icc 0 t₁ := ⟨le_rfl, ht₁.le⟩
  set I : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, A r
  set EB : ℝ → ℝ := fun s => exp (-I s) * B s
  have hIc : ContinuousOn I (Icc 0 t₁) := prim_cont ht₁.le hA
  have hEBc : ContinuousOn EB (Icc 0 t₁) := ((hIc.neg).rexp).mul hB
  -- part 1
  set F : ℝ → ℝ := fun s => exp (-I s) * Y s - ∫ r in (0 : ℝ)..s, EB r
  have hF : AntitoneOn F (Icc 0 t₁) := by
    refine antitone_of_hasDeriv (f' := fun s => (exp (-I s) * (-A s)) * Y s + exp (-I s) * Yd s - EB s)
      (((hIc.neg).rexp.mul hY).sub (prim_cont ht₁.le hEBc)) (fun s hs => ?_) (fun s hs => ?_)
    · have := (((prim_hasDerivAt hA hs).neg).exp.mul (hYd s hs)).sub (prim_hasDerivAt hEBc hs)
      exact this
    · have := hineq s hs
      have hd := hD0 s ⟨hs.1.le, hs.2.le⟩
      have he := exp_pos (-I s)
      simp only [EB]
      nlinarith [mul_le_mul_of_nonneg_left this he.le, mul_nonneg he.le hd]
  have hIle : ∀ t ∈ Icc 0 t₁, I t ≤ IA := fun t ht => (prim_le hA hA0 ht).trans hIA
  have hI0 : ∀ t ∈ Icc 0 t₁, 0 ≤ I t := fun t ht => prim_nonneg hA0 ht
  have hYb : ∀ t ∈ Icc 0 t₁, Y t ≤ (Y 0 + IB) * exp IA := by
    intro t ht
    have h1 := hF h0 ht ht.1
    simp only [F, I, intervalIntegral.integral_same, neg_zero, exp_zero, one_mul, sub_zero] at h1
    have hEB : ∫ r in (0 : ℝ)..t, EB r ≤ IB := by
      have hEBle : ∀ r ∈ Icc 0 t₁, EB r ≤ B r := fun r hr => by
        simp only [EB]
        have := exp_le_one_iff.2 (neg_nonpos.2 (hI0 r hr))
        nlinarith [hB0 r hr, exp_pos (-I r)]
      calc ∫ r in (0 : ℝ)..t, EB r ≤ ∫ r in (0 : ℝ)..t, B r := by
            apply intervalIntegral.integral_mono_on ht.1
            · exact (hEBc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
            · exact (hB.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
            · intro r hr; exact hEBle r ⟨hr.1, hr.2.trans ht.2⟩
        _ ≤ ∫ r in (0 : ℝ)..t₁, B r := prim_le hB hB0 ht
        _ ≤ IB := hIB
    have hY0' := hY0 0 h0
    have hIB0 : 0 ≤ IB := (prim_nonneg hB0 ⟨ht₁.le, le_rfl⟩).trans hIB
    have key : exp (-I t) * Y t ≤ Y 0 + IB := by linarith
    have hexp : Y t = exp (I t) * (exp (-I t) * Y t) := by
      rw [← mul_assoc, ← exp_add]; simp
    rw [hexp]
    calc exp (I t) * (exp (-I t) * Y t) ≤ exp (I t) * (Y 0 + IB) :=
          mul_le_mul_of_nonneg_left key (exp_pos _).le
      _ ≤ exp IA * (Y 0 + IB) := mul_le_mul_of_nonneg_right (exp_le_exp.2 (hIle t ht)) (by linarith)
      _ = (Y 0 + IB) * exp IA := mul_comm _ _
  refine ⟨hYb, ?_⟩
  -- part 2
  set M := (Y 0 + IB) * exp IA
  have hAY : ContinuousOn (fun s => A s * Y s + B s) (Icc 0 t₁) := (hA.mul hY).add hB
  set G : ℝ → ℝ := fun s => Y s + (∫ r in (0 : ℝ)..s, D r) - ∫ r in (0 : ℝ)..s, (A r * Y r + B r)
  have hG : AntitoneOn G (Icc 0 t₁) := by
    refine antitone_of_hasDeriv (f' := fun s => Yd s + D s - (A s * Y s + B s))
      ((hY.add (prim_cont ht₁.le hD)).sub (prim_cont ht₁.le hAY)) (fun s hs => ?_) (fun s hs => ?_)
    · exact ((hYd s hs).add (prim_hasDerivAt hD hs)).sub (prim_hasDerivAt hAY hs)
    · linarith [hineq s hs]
  have h1 := hG h0 ⟨ht₁.le, le_rfl⟩ ht₁.le
  simp only [G, intervalIntegral.integral_same, add_zero, sub_zero] at h1
  have hYt := hY0 t₁ ⟨ht₁.le, le_rfl⟩
  have hint : ∫ r in (0 : ℝ)..t₁, (A r * Y r + B r) ≤ IA * M + IB := by
    have iA : IntervalIntegrable (fun r => A r * Y r) volume 0 t₁ := (hA.mul hY).intervalIntegrable_of_Icc ht₁.le
    have iB : IntervalIntegrable B volume 0 t₁ := hB.intervalIntegrable_of_Icc ht₁.le
    rw [intervalIntegral.integral_add iA iB]
    have : ∫ r in (0 : ℝ)..t₁, A r * Y r ≤ ∫ r in (0 : ℝ)..t₁, A r * M := by
      apply intervalIntegral.integral_mono_on ht₁.le iA ((hA.mul (continuousOn_const (c := M))).intervalIntegrable_of_Icc (μ := volume) ht₁.le)
      intro r hr; exact mul_le_mul_of_nonneg_left (hYb r hr) (hA0 r hr)
    rw [intervalIntegral.integral_mul_const] at this
    have hM : 0 ≤ M := by
      have := hY0 0 h0
      have hIB0 : 0 ≤ IB := (prim_nonneg hB0 ⟨ht₁.le, le_rfl⟩).trans hIB
      positivity
    nlinarith [mul_le_mul_of_nonneg_right hIA hM]
  linarith

/-- info: 'CWFlow.Hairclip.P3.gronwall_D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gronwall_D

end CWFlow.Hairclip.P3
