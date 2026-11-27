import CWFlow.Hairclip.Toolkit2.SupFree

/-!
# WP-23a: Lemma A:lem:Phi (time-integrated sup-free cubic bound), proved in generic form

Text `lemmaU/bulk/fix27_texts_v44/lemmaS_A_v44.tex:189–197` (Lemma A:lem:Phi, from Lemma "sup-free cubic"
`lemmaU_v44.tex:239–245`). At each time `σ`, with `F(σ) ≥ ‖G‖²`, `G₁(σ) ≥ ‖G′‖²` on the ramp `I` (`ℓ = ln 2`),
`Toolkit2.cubic_le_text` gives `q(σ) := ∫_I Ξ|z₂|³ ≤ m^{−1/2}(F^{3/2}/√ℓ + √2 F·(F G₁)^{1/4})`. Then, with
`F ≤ F_max`, `∫ e F ≤ J_F`, `∫ e G₁ ≤ J_G` (`e = e^{−γ″(τ−σ)}`),

`∫ e q ≤ m^{−1/2} √F_max (J_F/√ℓ + √2 J_F^{3/4} J_G^{1/4}) = Φ`

(`phi_le`; `J_F^{3/4}J_G^{1/4}` is written `√J_F √(√J_F √J_G)`). The step `∫ e F^{3/4}G₁^{1/4} ≤ J_F^{3/4}J_G^{1/4}`
(Hölder with exponents `4/3, 4`) is done by the pointwise AM–GM `u³v ≤ ¾λu⁴ + ¼λ^{−3}v⁴` with `λ = (J_G/J_F)^{1/4}`
(`amgm_31`), so `J_F, J_G > 0` is assumed. Integrability of the time integrands is a hypothesis.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA

/-- `u³v ≤ ¾λu⁴ + ¼λ^{−3}v⁴` for `u, v ≥ 0`, `λ > 0`. -/
theorem amgm_31 {u v l : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hl : 0 < l) :
    u ^ 3 * v ≤ 3 / 4 * l * u ^ 4 + 1 / 4 * (l ^ 3)⁻¹ * v ^ 4 := by
  have hl3 : 0 < l ^ 3 := by positivity
  set w := l * u
  have hw : 0 ≤ w := mul_nonneg hl.le hu
  have key : 0 ≤ (w - v) ^ 2 * (3 * w ^ 2 + 2 * w * v + v ^ 2) := by positivity
  have e : 3 / 4 * l * u ^ 4 + 1 / 4 * (l ^ 3)⁻¹ * v ^ 4 - u ^ 3 * v
      = (l ^ 3)⁻¹ / 4 * ((w - v) ^ 2 * (3 * w ^ 2 + 2 * w * v + v ^ 2)) := by
    simp only [w]; field_simp; ring
  have : 0 ≤ (l ^ 3)⁻¹ / 4 * ((w - v) ^ 2 * (3 * w ^ 2 + 2 * w * v + v ^ 2)) := by positivity
  linarith

/-- `√F √(√F √G) ≤ ¾λF + ¼λ^{−3}G` (the integrand `F^{3/4}G^{1/4}`). -/
theorem mix_le {F G l : ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G) (hl : 0 < l) :
    √F * √(√F * √G) ≤ 3 / 4 * l * F + 1 / 4 * (l ^ 3)⁻¹ * G := by
  set u := √√F; set v := √√G
  have hu : 0 ≤ u := Real.sqrt_nonneg _; have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hF' : √F = u ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
  have hG' : √G = v ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
  have hF4 : F = u ^ 4 := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, ← hF', Real.sq_sqrt hF]
  have hG4 : G = v ^ 4 := by rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, ← hG', Real.sq_sqrt hG]
  have e : √F * √(√F * √G) = u ^ 3 * v := by
    rw [hF', hG', show u ^ 2 * v ^ 2 = (u * v) ^ 2 by ring, Real.sqrt_sq (mul_nonneg hu hv)]; ring
  rw [e, hF4, hG4]
  exact amgm_31 hu hv hl

/-- `¾λJ_F + ¼λ^{−3}J_G = J_F^{3/4}J_G^{1/4}` at `λ = (J_G/J_F)^{1/4}`. -/
theorem mix_opt {JF JG : ℝ} (hF : 0 < JF) (hG : 0 < JG) :
    3 / 4 * (√√JG / √√JF) * JF + 1 / 4 * ((√√JG / √√JF) ^ 3)⁻¹ * JG = √JF * √(√JF * √JG) := by
  set u := √√JF; set v := √√JG
  have hu : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hF)
  have hv : 0 < v := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hG)
  have hF' : √JF = u ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
  have hG' : √JG = v ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
  have hF4 : JF = u ^ 4 := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, ← hF', Real.sq_sqrt hF.le]
  have hG4 : JG = v ^ 4 := by rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, ← hG', Real.sq_sqrt hG.le]
  have e : √JF * √(√JF * √JG) = u ^ 3 * v := by
    rw [hF', hG', show u ^ 2 * v ^ 2 = (u * v) ^ 2 by ring, Real.sqrt_sq (mul_nonneg hu.le hv.le)]; ring
  rw [e]
  conv_lhs => rw [hF4, hG4]
  field_simp
  ring

/-- **Lemma A:lem:Phi** (`SA:189–197`), generic: time integration of the pointwise sup-free cubic bound. -/
theorem phi_le {q F G e : ℝ → ℝ} {a b m ℓ Fmax JF JG : ℝ} (hab : a ≤ b) (hm : 0 < m) (hℓ : 0 < ℓ)
    (hJF : 0 < JF) (hJG : 0 < JG)
    (hq : ∀ σ ∈ Icc a b, q σ ≤ (√(F σ) ^ 3 / √ℓ + √2 * (√(F σ) ^ 2 * √(√(F σ) * √(G σ)))) / √m)
    (hF0 : ∀ σ ∈ Icc a b, 0 ≤ F σ) (hFm : ∀ σ ∈ Icc a b, F σ ≤ Fmax) (hG0 : ∀ σ ∈ Icc a b, 0 ≤ G σ)
    (he0 : ∀ σ ∈ Icc a b, 0 ≤ e σ)
    (iq : IntervalIntegrable (fun σ => e σ * q σ) volume a b)
    (iF : IntervalIntegrable (fun σ => e σ * F σ) volume a b)
    (iG : IntervalIntegrable (fun σ => e σ * G σ) volume a b)
    (iM : IntervalIntegrable (fun σ => e σ * (√(F σ) * √(√(F σ) * √(G σ)))) volume a b)
    (hJFb : (∫ σ in a..b, e σ * F σ) ≤ JF) (hJGb : (∫ σ in a..b, e σ * G σ) ≤ JG) :
    (∫ σ in a..b, e σ * q σ) ≤ √Fmax * (JF / √ℓ + √2 * (√JF * √(√JF * √JG))) / √m := by
  have hFm0 : 0 ≤ Fmax := (hF0 a (left_mem_Icc.mpr hab)).trans (hFm a (left_mem_Icc.mpr hab))
  set l := √√JG / √√JF
  have hl : 0 < l := div_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hJG)) (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hJF))
  set c1 := √Fmax / √ℓ / √m
  set c2 := √Fmax * √2 / √m
  have hc1 : 0 ≤ c1 := by positivity
  have hc2 : 0 ≤ c2 := by positivity
  -- pointwise: `e q ≤ c1 (e F) + c2 (e √F√(√F√G))`
  have hpt : ∀ σ ∈ Icc a b, e σ * q σ ≤ c1 * (e σ * F σ) + c2 * (e σ * (√(F σ) * √(√(F σ) * √(G σ)))) := by
    intro σ hσ
    have hF := hF0 σ hσ
    have hs : √(F σ) ≤ √Fmax := Real.sqrt_le_sqrt (hFm σ hσ)
    have h3 : √(F σ) ^ 3 = √(F σ) * F σ := by rw [pow_succ, Real.sq_sqrt hF]; ring
    have h2 : √(F σ) ^ 2 = F σ := Real.sq_sqrt hF
    have hmix : 0 ≤ √(F σ) * √(√(F σ) * √(G σ)) := by positivity
    have hb : q σ ≤ c1 * F σ + c2 * (√(F σ) * √(√(F σ) * √(G σ))) := by
      refine (hq σ hσ).trans ?_
      rw [h3, h2]
      have k1 : √(F σ) * F σ / √ℓ ≤ √Fmax * F σ / √ℓ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs hF) (Real.sqrt_nonneg _)
      have k2 : √2 * (F σ * √(√(F σ) * √(G σ))) ≤ √2 * √Fmax * (√(F σ) * √(√(F σ) * √(G σ))) := by
        have : F σ * √(√(F σ) * √(G σ)) = √(F σ) * (√(F σ) * √(√(F σ) * √(G σ))) := by
          rw [← mul_assoc, Real.mul_self_sqrt hF]
        rw [this]
        have h2' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hmix) (Real.sqrt_nonneg 2)
        exact h2'.trans_eq (by ring)
      have : (√(F σ) * F σ / √ℓ + √2 * (F σ * √(√(F σ) * √(G σ)))) / √m
          ≤ (√Fmax * F σ / √ℓ + √2 * √Fmax * (√(F σ) * √(√(F σ) * √(G σ)))) / √m :=
        div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      refine this.trans (le_of_eq ?_)
      simp only [c1, c2]; ring
    have := mul_le_mul_of_nonneg_left hb (he0 σ hσ)
    linarith
  have i2 : IntervalIntegrable (fun σ => c1 * (e σ * F σ) + c2 * (e σ * (√(F σ) * √(√(F σ) * √(G σ))))) volume a b :=
    (iF.const_mul c1).add (iM.const_mul c2)
  have h1 := intervalIntegral.integral_mono_on hab iq i2 hpt
  rw [intervalIntegral.integral_add (iF.const_mul c1) (iM.const_mul c2), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h1
  -- the mixed term
  have hM : (∫ σ in a..b, e σ * (√(F σ) * √(√(F σ) * √(G σ)))) ≤ √JF * √(√JF * √JG) := by
    have hpt2 : ∀ σ ∈ Icc a b, e σ * (√(F σ) * √(√(F σ) * √(G σ)))
        ≤ 3 / 4 * l * (e σ * F σ) + 1 / 4 * (l ^ 3)⁻¹ * (e σ * G σ) := by
      intro σ hσ
      have := mul_le_mul_of_nonneg_left (mix_le (hF0 σ hσ) (hG0 σ hσ) hl) (he0 σ hσ)
      linarith
    have i3 : IntervalIntegrable (fun σ => 3 / 4 * l * (e σ * F σ) + 1 / 4 * (l ^ 3)⁻¹ * (e σ * G σ)) volume a b :=
      (iF.const_mul _).add (iG.const_mul _)
    have h := intervalIntegral.integral_mono_on hab iM i3 hpt2
    rw [intervalIntegral.integral_add (iF.const_mul _) (iG.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at h
    have hl3 : 0 ≤ 1 / 4 * (l ^ 3)⁻¹ := by positivity
    have k1 := mul_le_mul_of_nonneg_left hJFb (show 0 ≤ 3 / 4 * l by positivity)
    have k2 := mul_le_mul_of_nonneg_left hJGb hl3
    have := mix_opt hJF hJG
    linarith
  have k1 := mul_le_mul_of_nonneg_left hJFb hc1
  have k2 := mul_le_mul_of_nonneg_left hM hc2
  have e : √Fmax * (JF / √ℓ + √2 * (√JF * √(√JF * √JG))) / √m = c1 * JF + c2 * (√JF * √(√JF * √JG)) := by
    simp only [c1, c2]; ring
  rw [e]; linarith

/-- info: 'CWFlow.Hairclip.Step3.SA.phi_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms phi_le

end CWFlow.Hairclip.Step3.SA
