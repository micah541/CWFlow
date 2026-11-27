import CWFlow.Hairclip.SA.Defs
import CWFlow.Hairclip.Toolkit2.Integrate
import CWFlow.Hairclip.K6.IBP

/-!
# WP-23a unit U11 (generic part): the chain's `Tr` algebra for the source terms

Design `writeup/lean_wp/WP23a_DESIGN/DESIGN_D1.md` §2.8 ("The chain's `Tr` algebra (`trq`, `trp`) becomes three
small generic lemmas"). Chain `C/rigor/assembly_rep.py:100–116` (`C/ = lemmaU/bulk/fix13_v37chain/t2_A/`):
a source term is a triple `Tr(d, c, s)` = (damped value, window constant, window slope), i.e.
`damped γ src τ₁ τ ≤ d` on `[τ₁, τ′]` and `∫_{τa}^{τa+T} src ≤ c + sT` on every window. Proved here, with no
constants (`Num`-free):

* `tr_quad` (chain `trq`): `src ≤ (1+e)w + (1+e⁻¹)t_d` pointwise, `Tr(t_w, t_w, ρt_w)` for `w` ⇒
  `Tr((1+e)t_w + (1+e⁻¹)t_d/γ, (1+e)t_w, (1+e)ρt_w + (1+e⁻¹)t_d)` for `src` (any `e > 0`; the chain's point value
  `e = (t_d/(γt_w))^{1/2}` is one admissible choice, `SA:186`);
* `tr_prod` (chain `trp`): `src ≤ √(XY)` pointwise, `Tr(X_d, X_c, X_s)`, `Tr(Y_d, Y_c, Y_s)` ⇒
  `Tr(√(X_dY_d), (lX_c + Y_c/l)/2, (lX_s + Y_s/l)/2)` (weighted Cauchy–Schwarz for the damped value, AM–GM with any
  `l > 0` on windows);
* `tr_add` (chain `Tr.__add__`): sums.

`damped γ g τ₁ τ = ∫_{τ₁}^{τ} e^{−γ(τ−σ)} g(σ) dσ` (`SA/Defs.lean`), `Window τ₁ τ′ τa T` as in `SA/Defs.lean`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.Time

/-- A source triple: `damped γ g τ₁ τ ≤ d` on `[τ₁, τ′]`, `∫_window g ≤ c + sT`. -/
def TrBound (γ : ℝ) (g : ℝ → ℝ) (τ₁ τ' d c s : ℝ) : Prop :=
  (∀ τ ∈ Icc τ₁ τ', damped γ g τ₁ τ ≤ d) ∧
    ∀ τa T : ℝ, Window τ₁ τ' τa T → (∫ τ in τa..(τa + T), g τ) ≤ c + s * T

theorem window_sub {τ₁ τ' τa T : ℝ} (hW : Window τ₁ τ' τa T) : Icc τa (τa + T) ⊆ Icc τ₁ τ' := by
  obtain ⟨h1, h2, h3⟩ := hW
  exact Icc_subset_Icc h1 h3

theorem ii_mono {g : ℝ → ℝ} {a b c d : ℝ} (hg : IntervalIntegrable g volume a b) (hab : a ≤ b) (hcd : c ≤ d)
    (h : Icc c d ⊆ Icc a b) : IntervalIntegrable g volume c d :=
  hg.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hcd]; exact h)

/-- **Chain `trq`.** -/
theorem tr_quad {src w : ℝ → ℝ} {τ₁ τ' tw td γ ρ e : ℝ} (hle : τ₁ ≤ τ') (hγ : 0 < γ) (he : 0 < e) (htd : 0 ≤ td)
    (hwi : IntervalIntegrable w volume τ₁ τ') (hsi : IntervalIntegrable src volume τ₁ τ')
    (hpt : ∀ σ ∈ Icc τ₁ τ', src σ ≤ (1 + e) * w σ + (1 + e⁻¹) * td)
    (hw : TrBound γ w τ₁ τ' tw tw (ρ * tw)) :
    TrBound γ src τ₁ τ' ((1 + e) * tw + (1 + e⁻¹) * td / γ) ((1 + e) * tw) ((1 + e) * ρ * tw + (1 + e⁻¹) * td) := by
  have he1 : 0 ≤ 1 + e := by linarith
  have hK : 0 ≤ (1 + e⁻¹) * td := mul_nonneg (by have := inv_pos.2 he; linarith) htd
  refine ⟨fun τ hτ => ?_, fun τa T hW => ?_⟩
  · have hsub : Icc τ₁ τ ⊆ Icc τ₁ τ' := Icc_subset_Icc le_rfl hτ.2
    have hwi' := ii_mono hwi hle hτ.1 hsub
    have hsi' := ii_mono hsi hle hτ.1 hsub
    have hec : ContinuousOn (fun σ => Real.exp (-(γ * (τ - σ)))) (uIcc τ₁ τ) := by fun_prop
    have i1 : IntervalIntegrable (fun σ => Real.exp (-(γ * (τ - σ))) * src σ) volume τ₁ τ :=
      hsi'.continuousOn_mul hec
    have i2 : IntervalIntegrable (fun σ => Real.exp (-(γ * (τ - σ))) * ((1 + e) * w σ + (1 + e⁻¹) * td))
        volume τ₁ τ := (((hwi'.const_mul (1 + e)).add intervalIntegrable_const)).continuousOn_mul hec
    have m := intervalIntegral.integral_mono_on hτ.1 i1 i2 fun σ hσ =>
      mul_le_mul_of_nonneg_left (hpt σ (hsub hσ)) (Real.exp_pos _).le
    have a := Toolkit2.integral_damped_add_const_le (s := fun σ => (1 + e) * w σ) hτ.1 hγ hK
      (hwi'.const_mul (1 + e))
    have e2 : (∫ σ in τ₁..τ, Real.exp (-(γ * (τ - σ))) * ((1 + e) * w σ))
        = (1 + e) * damped γ w τ₁ τ := by
      unfold damped
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext σ; ring
    have hd := hw.1 τ hτ
    have : (1 + e) * damped γ w τ₁ τ ≤ (1 + e) * tw := mul_le_mul_of_nonneg_left hd he1
    unfold damped
    have h3 : (1 + e⁻¹) * td / γ = (1 + e⁻¹) * td / γ := rfl
    linarith
  · have hsub := window_sub hW
    have hT : τa ≤ τa + T := by linarith [hW.2.1]
    have hwi' := ii_mono hwi hle hT hsub
    have hsi' := ii_mono hsi hle hT hsub
    have i2 : IntervalIntegrable (fun σ => (1 + e) * w σ + (1 + e⁻¹) * td) volume τa (τa + T) :=
      (hwi'.const_mul (1 + e)).add intervalIntegrable_const
    have m := intervalIntegral.integral_mono_on hT hsi' i2 fun σ hσ => hpt σ (hsub hσ)
    rw [intervalIntegral.integral_add (hwi'.const_mul (1 + e)) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at m
    simp only [smul_eq_mul, add_sub_cancel_left] at m
    have hw2 := mul_le_mul_of_nonneg_left (hw.2 τa T hW) he1
    nlinarith

/-- **Chain `trp`** (Cauchy–Schwarz product). -/
theorem tr_prod {src X Y : ℝ → ℝ} {τ₁ τ' Xd Xc Xs Yd Yc Ys γ l : ℝ} (hle : τ₁ ≤ τ') (hl : 0 < l)
    (hXc : ContinuousOn X (Icc τ₁ τ')) (hYc : ContinuousOn Y (Icc τ₁ τ'))
    (hX0 : ∀ σ ∈ Icc τ₁ τ', 0 ≤ X σ) (hY0 : ∀ σ ∈ Icc τ₁ τ', 0 ≤ Y σ)
    (hsi : IntervalIntegrable src volume τ₁ τ')
    (hpt : ∀ σ ∈ Icc τ₁ τ', src σ ≤ √(X σ * Y σ))
    (hX : TrBound γ X τ₁ τ' Xd Xc Xs) (hY : TrBound γ Y τ₁ τ' Yd Yc Ys) :
    TrBound γ src τ₁ τ' √(Xd * Yd) ((l * Xc + Yc / l) / 2) ((l * Xs + Ys / l) / 2) := by
  refine ⟨fun τ hτ => ?_, fun τa T hW => ?_⟩
  · have hsub : Icc τ₁ τ ⊆ Icc τ₁ τ' := Icc_subset_Icc le_rfl hτ.2
    have hsi' := ii_mono hsi hle hτ.1 hsub
    have hec : ContinuousOn (fun σ => Real.exp (-(γ * (τ - σ)))) (Icc τ₁ τ) := by fun_prop
    have hsX : ContinuousOn (fun σ => √(X σ)) (Icc τ₁ τ) := (hXc.mono hsub).sqrt
    have hsY : ContinuousOn (fun σ => √(Y σ)) (Icc τ₁ τ) := (hYc.mono hsub).sqrt
    have CS := K6.integral_W_abs_mul_le hτ.1 (fun σ _ => (Real.exp_pos _).le) hec hsX hsY
    have i1 : IntervalIntegrable (fun σ => Real.exp (-(γ * (τ - σ))) * src σ) volume τ₁ τ :=
      hsi'.continuousOn_mul (by fun_prop)
    have i2 : IntervalIntegrable (fun σ => Real.exp (-(γ * (τ - σ))) * |√(X σ) * √(Y σ)|) volume τ₁ τ :=
      (hec.mul (hsX.mul hsY).abs).intervalIntegrable_of_Icc hτ.1
    have m := intervalIntegral.integral_mono_on hτ.1 i1 i2 fun σ hσ => by
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
        ← Real.sqrt_mul (hX0 σ (hsub hσ))]
      exact hpt σ (hsub hσ)
    have eX : K6.wl2 (fun σ => Real.exp (-(γ * (τ - σ)))) τ₁ τ (fun σ => √(X σ)) = √(damped γ X τ₁ τ) := by
      unfold K6.wl2 damped
      congr 1
      refine intervalIntegral.integral_congr fun σ hσ => ?_
      rw [uIcc_of_le hτ.1] at hσ
      simp only [Real.sq_sqrt (hX0 σ (hsub hσ))]
    have eY : K6.wl2 (fun σ => Real.exp (-(γ * (τ - σ)))) τ₁ τ (fun σ => √(Y σ)) = √(damped γ Y τ₁ τ) := by
      unfold K6.wl2 damped
      congr 1
      refine intervalIntegral.integral_congr fun σ hσ => ?_
      rw [uIcc_of_le hτ.1] at hσ
      simp only [Real.sq_sqrt (hY0 σ (hsub hσ))]
    rw [eX, eY, ← Real.sqrt_mul' _ (by
      unfold damped
      exact intervalIntegral.integral_nonneg hτ.1 fun σ hσ =>
        mul_nonneg (Real.exp_pos _).le (hY0 σ (hsub hσ)))] at CS
    have hXd : 0 ≤ damped γ X τ₁ τ := by
      unfold damped
      exact intervalIntegral.integral_nonneg hτ.1 fun σ hσ => mul_nonneg (Real.exp_pos _).le (hX0 σ (hsub hσ))
    have hYd : 0 ≤ damped γ Y τ₁ τ := by
      unfold damped
      exact intervalIntegral.integral_nonneg hτ.1 fun σ hσ => mul_nonneg (Real.exp_pos _).le (hY0 σ (hsub hσ))
    have hmono : √(damped γ X τ₁ τ * damped γ Y τ₁ τ) ≤ √(Xd * Yd) :=
      Real.sqrt_le_sqrt (mul_le_mul (hX.1 τ hτ) (hY.1 τ hτ) hYd (hXd.trans (hX.1 τ hτ)))
    unfold damped
    linarith
  · have hsub := window_sub hW
    have hT : τa ≤ τa + T := by linarith [hW.2.1]
    have hsi' := ii_mono hsi hle hT hsub
    have iX : IntervalIntegrable X volume τa (τa + T) := (hXc.mono hsub).intervalIntegrable_of_Icc hT
    have iY : IntervalIntegrable Y volume τa (τa + T) := (hYc.mono hsub).intervalIntegrable_of_Icc hT
    have i2 : IntervalIntegrable (fun σ => (l * X σ + Y σ / l) / 2) volume τa (τa + T) :=
      ((iX.const_mul l).add (iY.div_const l)).div_const 2
    have m := intervalIntegral.integral_mono_on hT hsi' i2 fun σ hσ => by
      have hx := hX0 σ (hsub hσ); have hy := hY0 σ (hsub hσ)
      refine (hpt σ (hsub hσ)).trans ?_
      -- √(XY) ≤ (lX + Y/l)/2
      have h1 : √(X σ * Y σ) = √(l * X σ) * √(Y σ / l) := by
        rw [← Real.sqrt_mul (mul_nonneg hl.le hx)]
        congr 1; field_simp
      rw [h1]
      have := two_mul_le_add_sq (√(l * X σ)) (√(Y σ / l))
      rw [Real.sq_sqrt (mul_nonneg hl.le hx), Real.sq_sqrt (div_nonneg hy hl.le)] at this
      linarith
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add (iX.const_mul l) (iY.div_const l),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_div] at m
    have hx := mul_le_mul_of_nonneg_left (hX.2 τa T hW) hl.le
    have hy := div_le_div_of_nonneg_right (hY.2 τa T hW) hl.le
    have e : (l * Xc + Yc / l) / 2 + (l * Xs + Ys / l) / 2 * T = (l * (Xc + Xs * T) + (Yc + Ys * T) / l) / 2 := by
      field_simp; ring
    rw [e]
    linarith

/-- **Chain `Tr.__add__`.** -/
theorem tr_add {f g : ℝ → ℝ} {γ τ₁ τ' d c s d' c' s' : ℝ} (hle : τ₁ ≤ τ')
    (hfi : IntervalIntegrable f volume τ₁ τ') (hgi : IntervalIntegrable g volume τ₁ τ')
    (hf : TrBound γ f τ₁ τ' d c s) (hg : TrBound γ g τ₁ τ' d' c' s') :
    TrBound γ (fun τ => f τ + g τ) τ₁ τ' (d + d') (c + c') (s + s') := by
  refine ⟨fun τ hτ => ?_, fun τa T hW => ?_⟩
  · have hsub : Icc τ₁ τ ⊆ Icc τ₁ τ' := Icc_subset_Icc le_rfl hτ.2
    have hec : ContinuousOn (fun σ => Real.exp (-(γ * (τ - σ)))) (uIcc τ₁ τ) := by fun_prop
    have i1 := (ii_mono hfi hle hτ.1 hsub).continuousOn_mul hec
    have i2 := (ii_mono hgi hle hτ.1 hsub).continuousOn_mul hec
    have e : damped γ (fun τ => f τ + g τ) τ₁ τ = damped γ f τ₁ τ + damped γ g τ₁ τ := by
      unfold damped
      rw [← intervalIntegral.integral_add i1 i2]
      congr 1; funext σ; ring
    rw [e]; linarith [hf.1 τ hτ, hg.1 τ hτ]
  · have hsub := window_sub hW
    have hT : τa ≤ τa + T := by linarith [hW.2.1]
    rw [intervalIntegral.integral_add (ii_mono hfi hle hT hsub) (ii_mono hgi hle hT hsub)]
    linarith [hf.2 τa T hW, hg.2 τa T hW]

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Time.tr_quad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tr_quad
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Time.tr_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tr_prod
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Time.tr_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tr_add

end CWFlow.Hairclip.Step3.SA.D1.Time
