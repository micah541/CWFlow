import CWFlow.Hairclip.K6.LemmaDStatement
import CWFlow.Hairclip.K6.NumericsK6

/-!
# K6: proof of Lemma D (window form) and its level-0 constants

Proof as in `lemmaU_v44.tex:190`: `2√E F ≤ (γ′/2)E + 2F²/γ′`; integrate (D1) over the window; drop `E(τa + T) ≥ 0` and
`(γ′/2)∫E ≥ 0`; use (D2) with `D^c ≤ D^src` and (D3) at `τa`.

`lemmaD0_constants`: with the certified level-0 data (`NumK6.LemmaD0`), `r₀ = 1249/1000`, `a_c = (1 + 0.11²)^{−2}`:
`C0₀ ≤ 1.1328·10⁻⁶`, `C1₀ ≤ 1.5226·10⁻⁹` (`numbers_A_v44.tex` `\CzeroV`, `\ConeV`, first components;
`U_cert_v36_pass2.json` `supersolution.C0[0] = 1.13274…e-6`, `supersolution.C1[0] = 1.52255…e-9`).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.K6

theorem lemmaD : LemmaD_statement := by
  intro τ₁ τ' E E' x s γ r ac F coup oh Dc Ds Dsrc Eh hτ hγ hr hac hEc hEd hE'i hE0 hxi hsi hD1 hD2 hDc hD3
    τa T h1 hT h2
  set b := τa + T with hb
  have hab : τa ≤ b := by linarith
  have hsub : Icc τa b ⊆ Icc τ₁ τ' := Icc_subset_Icc h1 h2
  have hsub' : uIcc τa b ⊆ uIcc τ₁ τ' := by rw [uIcc_of_le hab, uIcc_of_le hτ]; exact hsub
  have iE' : IntervalIntegrable E' volume τa b := hE'i.mono_set hsub'
  have ix : IntervalIntegrable x volume τa b := hxi.mono_set hsub'
  have is : IntervalIntegrable s volume τa b := hsi.mono_set hsub'
  have cE : ContinuousOn E (Icc τa b) := hEc.mono hsub
  have iE : IntervalIntegrable E volume τa b := cE.intervalIntegrable_of_Icc hab
  have cS : ContinuousOn (fun τ => √(E τ)) (Icc τa b) := cE.sqrt
  have iS : IntervalIntegrable (fun τ => 2 * √(E τ) * F) volume τa b :=
    ((continuousOn_const.mul cS).mul continuousOn_const).intervalIntegrable_of_Icc hab
  -- FTC
  have hftc : ∫ τ in τa..b, E' τ = E b - E τa :=
    integral_eq_sub_of_hasDerivAt_of_le hab cE
      (fun τ hτ' => hEd τ ⟨h1.trans_lt hτ'.1, hτ'.2.trans_le h2⟩) iE'
  -- integrate (D1)
  have hL : IntervalIntegrable (fun τ => E' τ + γ * E τ + r * ac * x τ) volume τa b :=
    (iE'.add (iE.const_mul γ)).add (ix.const_mul (r * ac))
  have hR : IntervalIntegrable (fun τ => s τ + 2 * √(E τ) * F + (coup + oh)) volume τa b :=
    (is.add iS).add intervalIntegrable_const
  have hae : (fun τ => E' τ + γ * E τ + r * ac * x τ) ≤ᵐ[volume.restrict (Icc τa b)]
      fun τ => s τ + 2 * √(E τ) * F + (coup + oh) := by
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hD1, compl_mem_ae_iff.mpr (measure_singleton τ₁),
      compl_mem_ae_iff.mpr (measure_singleton τ')] with τ hτ1 hn1 hn2 hτ2
    have hm := hsub hτ2
    exact hτ1 ⟨lt_of_le_of_ne hm.1 (fun h => hn1 (h ▸ rfl)), lt_of_le_of_ne hm.2 (fun h => hn2 (h ▸ rfl))⟩
  have hint := intervalIntegral.integral_mono_ae_restrict hab hL hR hae
  rw [intervalIntegral.integral_add (iE'.add (iE.const_mul γ)) (ix.const_mul (r * ac)), intervalIntegral.integral_add iE' (iE.const_mul γ),
    intervalIntegral.integral_add (is.add iS) intervalIntegrable_const, intervalIntegral.integral_add is iS, hftc, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hint
  -- Young
  have hY : ∫ τ in τa..b, 2 * √(E τ) * F ≤ ∫ τ in τa..b, (γ / 2 * E τ + 2 * F ^ 2 / γ) := by
    refine intervalIntegral.integral_mono_on hab iS ((iE.const_mul _).add intervalIntegrable_const) fun τ hτ' => ?_
    have hE := hE0 τ (hsub hτ')
    have hsq : √(E τ) ^ 2 = E τ := Real.sq_sqrt hE
    have key : 0 ≤ (γ / 2) * (√(E τ) - 2 * F / γ) ^ 2 := by positivity
    have e : (γ / 2) * (√(E τ) - 2 * F / γ) ^ 2 = γ / 2 * √(E τ) ^ 2 - 2 * √(E τ) * F + 2 * F ^ 2 / γ := by
      field_simp; ring
    rw [e, hsq] at key
    linarith
  rw [intervalIntegral.integral_add (iE.const_mul _) intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul] at hY
  have hEint : 0 ≤ ∫ τ in τa..b, E τ := intervalIntegral.integral_nonneg hab fun τ hτ' => hE0 τ (hsub hτ')
  have hEb : 0 ≤ E b := hE0 b (hsub ⟨hab, le_rfl⟩)
  have hEa : E τa ≤ Eh := hD3 τa (hsub ⟨le_rfl, hab⟩)
  have hs := hD2 τa T h1 hT h2
  have hbT : b - τa = T := by rw [hb]; ring
  rw [hbT] at hint hY
  have hrac : 0 < r * ac := mul_pos hr hac
  have hγE : 0 ≤ γ * ∫ τ in τa..b, E τ := mul_nonneg hγ.le hEint
  have main : r * ac * ∫ τ in τa..b, x τ ≤ Eh + Dsrc + (2 * F ^ 2 / γ + coup + oh + Ds) * T := by
    nlinarith
  calc ∫ τ in τa..b, x τ ≤ (Eh + Dsrc + (2 * F ^ 2 / γ + coup + oh + Ds) * T) / (r * ac) := by
        rw [le_div_iff₀ hrac, mul_comm]; exact main
    _ = (Eh + Dsrc) / (r * ac) + (2 * F ^ 2 / γ + coup + oh + Ds) / (r * ac) * T := by ring

/-- info: 'CWFlow.Hairclip.K6.lemmaD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lemmaD

/-! ### Level 0: the certified constants -/

/-- **Lemma D at level `k = 0` with the certified constants** (`lemmaU_v44.tex:191`; `lemmaS_A_v44.tex:330`):
`r₀ = 1249/1000`, `a_c = (1 + 0.11²)^{−2}`, and the (A)-chain bounds of `NumK6.LemmaD0` give
`C0₀ = (Ê₀ + D₀^src)/(r₀a_c) ≤ 1.1328·10⁻⁶` and `C1₀ = (2F₀²/γ′₀ + coup₀ + oh₀ + D₀^s)/(r₀a_c) ≤ 1.5226·10⁻⁹`. -/
theorem lemmaD0_constants {Eh Dsrc F2 gp coup oh Ds : ℝ} (N : NumK6.LemmaD0 Eh Dsrc F2 gp coup oh Ds) :
    (Eh + Dsrc) / (1249 / 1000 * ((1 + 0.11 ^ 2) ^ 2)⁻¹) ≤ 1.1328e-6 ∧
      (2 * F2 / gp + coup + oh + Ds) / (1249 / 1000 * ((1 + 0.11 ^ 2) ^ 2)⁻¹) ≤ 1.5226e-9 := by
  have hrac : (0 : ℝ) < 1249 / 1000 * ((1 + 0.11 ^ 2) ^ 2)⁻¹ := by norm_num
  have k0 : (1.3812e-6 : ℝ) ≤ 1.1328e-6 * (1249 / 1000 * ((1 + 0.11 ^ 2) ^ 2)⁻¹) := by norm_num
  have k1 : (1.8565e-9 : ℝ) ≤ 1.5226e-9 * (1249 / 1000 * ((1 + 0.11 ^ 2) ^ 2)⁻¹) := by norm_num
  have hgp : 0 < gp := lt_of_lt_of_le (by norm_num) N.gp_ge
  have hF : 2 * F2 / gp ≤ 2.9583e-12 := by
    rw [div_le_iff₀ hgp]
    have h1 := N.F2_le; have h2 := N.gp_ge
    have : (2.9583e-12 : ℝ) * 0.242926424882121 ≤ 2.9583e-12 * gp := by
      exact mul_le_mul_of_nonneg_left h2 (by norm_num)
    have : (2 : ℝ) * 3.593123915417e-13 ≤ 2.9583e-12 * 0.242926424882121 := by norm_num
    linarith
  have hoh := N.oh_le.trans NumK6.oh0_const
  have hc : coup ≤ 1e-20 := N.coup_le
  have hE := N.Eh_le; have hD := N.Dsrc_le; have hDs := N.Ds_le
  constructor
  · rw [div_le_iff₀ hrac]
    have : Eh + Dsrc ≤ (1.3812e-6 : ℝ) := by linarith
    linarith
  · rw [div_le_iff₀ hrac]
    have : 2 * F2 / gp + coup + oh + Ds ≤ (1.8565e-9 : ℝ) := by
      have : (2.9583e-12 : ℝ) + 1e-20 + 9.797e-10 + 8.738272649190335e-10 ≤ 1.8565e-9 := by norm_num
      linarith
    linarith

/-- **Lemma D, level 0, with the certified constants**: under (D1)–(D3) at `k = 0` with `r₀ = 1249/1000`,
`a_c = (1 + 0.11²)^{−2}` and constants satisfying `NumK6.LemmaD0`, every window satisfies
`∫_{τa}^{τa+T} X₀′ ≤ 1.1328·10⁻⁶ + 1.5226·10⁻⁹·T` (`lemmaU_v44.tex:191`, `C0 ≤ (1.1328e-6, …)`,
`C1 ≤ (1.5226e-9, …)`). -/
theorem lemmaD_level0 (τ₁ τ' : ℝ) (E E' x s : ℝ → ℝ) {F Eh Dsrc Dc gp coup oh Ds : ℝ}
    (N : NumK6.LemmaD0 Eh Dsrc (F ^ 2) gp coup oh Ds) (hτ : τ₁ ≤ τ')
    (hEc : ContinuousOn E (Icc τ₁ τ')) (hEd : ∀ τ ∈ Ioo τ₁ τ', HasDerivAt E (E' τ) τ)
    (hE'i : IntervalIntegrable E' volume τ₁ τ') (hE0 : ∀ τ ∈ Icc τ₁ τ', 0 ≤ E τ)
    (hxi : IntervalIntegrable x volume τ₁ τ') (hsi : IntervalIntegrable s volume τ₁ τ')
    (hD1 : ∀ᵐ τ ∂volume, τ ∈ Ioo τ₁ τ' →
      E' τ + gp * E τ + 1249 / 1000 * ((1 + 0.11 ^ 2) ^ 2)⁻¹ * x τ ≤ s τ + 2 * √(E τ) * F + (coup + oh))
    (hD2 : ∀ τa T, τ₁ ≤ τa → 0 ≤ T → τa + T ≤ τ' → ∫ τ in τa..τa + T, s τ ≤ Dc + Ds * T) (hDc : Dc ≤ Dsrc)
    (hD3 : ∀ τ ∈ Icc τ₁ τ', E τ ≤ Eh) (τa T : ℝ) (h1 : τ₁ ≤ τa) (hT : 0 ≤ T) (h2 : τa + T ≤ τ') :
    ∫ τ in τa..τa + T, x τ ≤ 1.1328e-6 + 1.5226e-9 * T := by
  have hgp : 0 < gp := lt_of_lt_of_le (by norm_num) N.gp_ge
  have h := lemmaD τ₁ τ' E E' x s gp (1249 / 1000) (((1 + 0.11 ^ 2) ^ 2)⁻¹) F coup oh Dc Ds Dsrc Eh hτ hgp
    (by norm_num) (by norm_num) hEc hEd hE'i hE0 hxi hsi hD1 hD2 hDc hD3 τa T h1 hT h2
  obtain ⟨c0, c1⟩ := lemmaD0_constants N
  calc _ ≤ _ := h
    _ ≤ 1.1328e-6 + 1.5226e-9 * T := add_le_add c0 (mul_le_mul_of_nonneg_right c1 hT)

/-- info: 'CWFlow.Hairclip.K6.lemmaD_level0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lemmaD_level0

end CWFlow.Hairclip.K6
