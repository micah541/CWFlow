import CWFlow.Hairclip.Toolkit2.Integrate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Toolkit II (WP-18b), part 5: layer cake (window bounds against a decreasing weight)

`writeup/lean_plan/PLAN_CORE_v2.md`, WP-18b. Sources: Corollary "layer cake" (`lemmaU_v44.tex:195`, `cor:abel`) and
Corollary A:cor:exp (`lemmaS_A_v44.tex:184–188`), both in `lemmaU/bulk/fix27_texts_v44/`.

* `layer_cake`: if `∫_0^T x ≤ C₀ + C₁T` for every `T ∈ [0, T*]`, and `m ≥ 0` is absolutely continuous on
  `[0, T*]` with `m′ ≤ 0` inside, then `∫_0^{T*} m x ≤ m(0)C₀ + C₁∫_0^{T*} m`.
* `layer_cake_shift`: the same for windows starting at `τ_a`.
* `exp_window_le` (Corollary A:cor:exp): if `∫_{τa}^{τa+T} V ≤ J + sT` on every window in `[a, b]`, `s ≥ 0`, then
  `∫_a^b e^{−γ(b−σ)} V(σ) dσ ≤ J + s/γ` (the windows `[b − T, b]`, read backwards).

**Proof and regularity (deviation from the text, recorded in `WP18b_REPORT.md`).** The text proves `cor:abel` by
Tonelli for every nonincreasing `m ≥ 0` and `x ≥ 0`. Here the proof is two integrations by parts for absolutely
continuous functions (Mathlib `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`), so `m` is assumed
absolutely continuous with `m′ ≤ 0` at the interior points; neither `x ≥ 0` nor `C₁ ≥ 0` is needed. The consumers
`m = e^{−γT}` (A:cor:exp) satisfy this; the sweep weights `m̄_{y_c}(c⁻T)` of Lemma U (`LU:222`) must be checked
when WP-25 uses it.
-/

open Set Real MeasureTheory intervalIntegral NNReal

noncomputable section

namespace CWFlow.Hairclip.Toolkit2

/-- **Layer cake / Abel summation** (`LU:195`, `cor:abel`; regularity as in the module doc). -/
theorem layer_cake {x m : ℝ → ℝ} {Ts C0 C1 : ℝ} (hTs : 0 ≤ Ts) (hx : IntervalIntegrable x volume 0 Ts)
    (hwin : ∀ T ∈ Icc 0 Ts, (∫ t in (0 : ℝ)..T, x t) ≤ C0 + C1 * T)
    (hm0 : ∀ T ∈ Icc 0 Ts, 0 ≤ m T) (hmac : AbsolutelyContinuousOnInterval m 0 Ts)
    (hmd : ∀ T ∈ Ioo 0 Ts, deriv m T ≤ 0) :
    (∫ T in (0 : ℝ)..Ts, m T * x T) ≤ m 0 * C0 + C1 * ∫ T in (0 : ℝ)..Ts, m T := by
  set X : ℝ → ℝ := fun T => ∫ t in (0 : ℝ)..T, x t
  have hXac : AbsolutelyContinuousOnInterval X 0 Ts :=
    hx.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have hXc : ContinuousOn X (uIcc 0 Ts) := hXac.continuousOn
  -- `∫ m X′ = ∫ m x`
  have hL : (∫ T in (0 : ℝ)..Ts, m T * deriv X T) = ∫ T in (0 : ℝ)..Ts, m T * x T := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hx.ae_hasDerivAt_integral] with t ht htI
    have htU : t ∈ uIcc 0 Ts := uIoc_subset_uIcc htI
    rw [(ht htU 0 left_mem_uIcc).deriv]
  have hIBP := hmac.integral_mul_deriv_eq_deriv_mul hXac
  rw [hL] at hIBP
  have hX0 : X 0 = 0 := intervalIntegral.integral_same
  rw [hX0, mul_zero, sub_zero] at hIBP
  -- `∫ m′ X ≥ ∫ m′ (C₀ + C₁ T)`
  have hdi : IntervalIntegrable (deriv m) volume 0 Ts := hmac.intervalIntegrable_deriv
  have i1 : IntervalIntegrable (fun T => deriv m T * X T) volume 0 Ts := hdi.mul_continuousOn hXc
  have i2 : IntervalIntegrable (fun T => deriv m T * (C0 + C1 * T)) volume 0 Ts :=
    hdi.mul_continuousOn (by fun_prop)
  have hmono : (∫ T in (0 : ℝ)..Ts, deriv m T * (C0 + C1 * T)) ≤ ∫ T in (0 : ℝ)..Ts, deriv m T * X T := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hTs i2 i1 fun T hT => ?_
    have h1 := hwin T (Ioo_subset_Icc_self hT)
    exact mul_le_mul_of_nonpos_left h1 (hmd T hT)
  -- `∫ m′ (C₀ + C₁T) = C₀(m(T*) − m(0)) + C₁(m(T*)T* − ∫ m)`
  have hid : AbsolutelyContinuousOnInterval (fun T : ℝ => T) 0 Ts :=
    (LipschitzWith.id.lipschitzOnWith (s := uIcc 0 Ts)).absolutelyContinuousOnInterval
  have hIBP2 := hmac.integral_mul_deriv_eq_deriv_mul hid
  have hderid : ∀ T : ℝ, deriv (fun T : ℝ => T) T = 1 := fun T => deriv_id T
  simp only [hderid, mul_one, mul_zero, sub_zero] at hIBP2
  have hsplit : (∫ T in (0 : ℝ)..Ts, deriv m T * (C0 + C1 * T))
      = C0 * (∫ T in (0 : ℝ)..Ts, deriv m T) + C1 * ∫ T in (0 : ℝ)..Ts, deriv m T * T := by
    have e : (fun T => deriv m T * (C0 + C1 * T)) = fun T => C0 * deriv m T + C1 * (deriv m T * T) := by
      funext T; ring
    rw [e, intervalIntegral.integral_add (hdi.const_mul C0) ((hdi.mul_continuousOn (by fun_prop)).const_mul C1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hFTC := hmac.integral_deriv_eq_sub
  have hmT := hm0 Ts (right_mem_Icc.mpr hTs)
  have hXT : X Ts ≤ C0 + C1 * Ts := hwin Ts (right_mem_Icc.mpr hTs)
  have hmX : m Ts * X Ts ≤ m Ts * (C0 + C1 * Ts) := mul_le_mul_of_nonneg_left hXT hmT
  have e3 : (∫ T in (0 : ℝ)..Ts, deriv m T * T) = m Ts * Ts - ∫ T in (0 : ℝ)..Ts, m T := by linarith
  rw [hsplit, hFTC, e3] at hmono
  rw [hIBP]
  nlinarith

/-- **Layer cake, shifted windows**: windows `[τ_a, τ_a + T]`, `T ∈ [0, T*]`. -/
theorem layer_cake_shift {x m : ℝ → ℝ} {τa Ts C0 C1 : ℝ} (hTs : 0 ≤ Ts)
    (hx : IntervalIntegrable x volume τa (τa + Ts))
    (hwin : ∀ T ∈ Icc 0 Ts, (∫ t in τa..τa + T, x t) ≤ C0 + C1 * T)
    (hm0 : ∀ T ∈ Icc 0 Ts, 0 ≤ m T) (hmac : AbsolutelyContinuousOnInterval m 0 Ts)
    (hmd : ∀ T ∈ Ioo 0 Ts, deriv m T ≤ 0) :
    (∫ T in (0 : ℝ)..Ts, m T * x (τa + T)) ≤ m 0 * C0 + C1 * ∫ T in (0 : ℝ)..Ts, m T := by
  have hx' : IntervalIntegrable (fun t => x (τa + t)) volume 0 Ts := by
    have := hx.comp_add_left τa
    simpa using this
  refine layer_cake hTs hx' (fun T hT => ?_) hm0 hmac hmd
  have := hwin T hT
  rwa [intervalIntegral.integral_comp_add_left (fun t => x t) τa, add_zero]

/-- `T ↦ e^{−γT}` is absolutely continuous on every interval (it is `C¹`). -/
theorem expDecay_ac (γ a b : ℝ) : AbsolutelyContinuousOnInterval (fun T => Real.exp (-(γ * T))) a b :=
  ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)

/-- **Corollary A:cor:exp** (`SA:184–188`): window bounds `∫_{τa}^{τa+T} V ≤ J + sT` on every window in `[a, b]`
and `s ≥ 0` give `∫_a^b e^{−γ(b−σ)} V(σ) dσ ≤ J + s/γ`. -/
theorem exp_window_le {V : ℝ → ℝ} {a b γ J s : ℝ} (hab : a ≤ b) (hγ : 0 < γ) (hs : 0 ≤ s)
    (hV : IntervalIntegrable V volume a b)
    (hwin : ∀ τa T : ℝ, a ≤ τa → 0 ≤ T → τa + T ≤ b → (∫ τ in τa..τa + T, V τ) ≤ J + s * T) :
    (∫ σ in a..b, Real.exp (-(γ * (b - σ))) * V σ) ≤ J + s / γ := by
  set Ts := b - a
  have hTs : 0 ≤ Ts := sub_nonneg.mpr hab
  set x : ℝ → ℝ := fun T => V (b - T)
  have hx : IntervalIntegrable x volume 0 Ts := by
    have := hV.comp_sub_left b
    simp only [sub_self] at this
    exact this.symm
  have hwin' : ∀ T ∈ Icc 0 Ts, (∫ t in (0 : ℝ)..T, x t) ≤ J + s * T := by
    intro T hT
    have e : (∫ t in (0 : ℝ)..T, x t) = ∫ τ in (b - T)..b, V τ := by
      simp only [x]; rw [intervalIntegral.integral_comp_sub_left (fun t => V t) b, sub_zero]
    rw [e]
    have := hwin (b - T) T (by simp only [Ts] at hT; linarith [hT.2]) hT.1 (by linarith)
    rwa [sub_add_cancel] at this
  have hm0 : ∀ T ∈ Icc 0 Ts, 0 ≤ Real.exp (-(γ * T)) := fun _ _ => (Real.exp_pos _).le
  have hmd : ∀ T ∈ Ioo 0 Ts, deriv (fun T => Real.exp (-(γ * T))) T ≤ 0 := by
    intro T _
    have h : HasDerivAt (fun T => Real.exp (-(γ * T))) (Real.exp (-(γ * T)) * (-γ)) T := by
      have h1 : HasDerivAt (fun T => -(γ * T)) (-γ) T := by
        rw [show (fun T => -(γ * T)) = fun T => -γ * id T by funext x; simp only [id]; ring]
        exact ((hasDerivAt_id T).const_mul (-γ)).congr_deriv (mul_one _)
      exact h1.exp
    rw [h.deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hlc := layer_cake hTs hx hwin' hm0 (expDecay_ac γ 0 Ts) hmd
  have e1 : (∫ T in (0 : ℝ)..Ts, Real.exp (-(γ * T)) * x T) = ∫ σ in a..b, Real.exp (-(γ * (b - σ))) * V σ := by
    calc (∫ T in (0 : ℝ)..Ts, Real.exp (-(γ * T)) * x T)
        = ∫ T in (0 : ℝ)..Ts, Real.exp (-(γ * (b - (b - T)))) * V (b - T) :=
          intervalIntegral.integral_congr fun T _ => by simp only [x, sub_sub_cancel]
      _ = ∫ σ in (b - Ts)..(b - 0), Real.exp (-(γ * (b - σ))) * V σ :=
          intervalIntegral.integral_comp_sub_left (fun σ => Real.exp (-(γ * (b - σ))) * V σ) b
      _ = ∫ σ in a..b, Real.exp (-(γ * (b - σ))) * V σ := by simp only [Ts, sub_sub_cancel, sub_zero]
  have e2 : (∫ T in (0 : ℝ)..Ts, Real.exp (-(γ * T))) ≤ 1 / γ := by
    have := integral_exp_decay_le (a := 0) (b := Ts) hγ
    have e : (∫ σ in (0 : ℝ)..Ts, Real.exp (-(γ * (Ts - σ)))) = ∫ T in (0 : ℝ)..Ts, Real.exp (-(γ * T)) := by
      have := intervalIntegral.integral_comp_sub_left (fun T => Real.exp (-(γ * T))) Ts (a := 0) (b := Ts)
      simp only [sub_self, sub_zero] at this
      exact this
    rwa [e] at this
  rw [← e1]
  simp only [Real.exp_zero, neg_zero, mul_zero, one_mul] at hlc
  have h3 : s * (∫ T in (0 : ℝ)..Ts, Real.exp (-(γ * T))) ≤ s * (1 / γ) := mul_le_mul_of_nonneg_left e2 hs
  have h4 : s * (1 / γ) = s / γ := by ring
  linarith

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Toolkit2.layer_cake' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms layer_cake
/-- info: 'CWFlow.Hairclip.Toolkit2.layer_cake_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms layer_cake_shift
/-- info: 'CWFlow.Hairclip.Toolkit2.exp_window_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exp_window_le

end CWFlow.Hairclip.Toolkit2
