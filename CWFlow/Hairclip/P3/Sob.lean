import CWFlow.Hairclip.P3.EIInt
import CWFlow.Hairclip.LemmaO.OneD

/-!
# WP-27, Step 2 of Proposition 1 (l.64–66): one-dimensional Sobolev on the window

`An i t = ∫_α^β φ_i(t, ·)²`. For `x ∈ [α, β]`: `φ_l² ≤ (β − α)⁻¹ An_l + v̄ (An_l + An_{l+1})` (`sob_pt`, (sob) with
`2√(An_l)√(An_{l+1}) ≤ An_l + An_{l+1}`), and for the compactly supported `g = η²φ_2`:
`g(x)² ≤ ‖g‖ ‖g′‖`, `‖g‖² ≤ An_2`, `‖g′‖² ≤ 2(4M₁² An_2 + v̄² D_1)` (`sob_cpt`, Step 5, l.82).
-/

open Set Real Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.P3

open CWFlow.Hairclip.LemmaO

variable {t₁ a b : ℝ} {h : ℝ × ℝ → ℝ}

/-- `An_i(t) = ∫_α^β φ_i(t, x)² dx`. -/
def An (t₁ a b : ℝ) (h : ℝ × ℝ → ℝ) (α β : ℝ) (i : ℕ) (t : ℝ) : ℝ := ∫ x in α..β, Phi t₁ a b h i (t, x) ^ 2

theorem An_nonneg {α β : ℝ} (hαβ : α ≤ β) (i : ℕ) (t : ℝ) : 0 ≤ An t₁ a b h α β i t :=
  intervalIntegral.integral_nonneg hαβ fun _ _ => sq_nonneg _

theorem l2_sq_An {α β : ℝ} (hαβ : α ≤ β) (i : ℕ) (t : ℝ) :
    l2 α β (fun x => Phi t₁ a b h i (t, x)) ^ 2 = An t₁ a b h α β i t := l2_sq hαβ _

section
variable (ht : 0 < t₁) (hab : a < b) (hh : Sm t₁ a b h) {α β : ℝ} (hα : a ≤ α) (hαβ : α < β) (hβ : β ≤ b)
include ht hab hh hα hαβ hβ

theorem c1On_Phi (l : ℕ) {t : ℝ} (htI : t ∈ Icc 0 t₁) :
    C1On α β (fun x => Phi t₁ a b h l (t, x)) (fun x => Vf t₁ a b h (t, x) * Phi t₁ a b h (l + 1) (t, x)) where
  cont := slice_cont (sm_Phi ht hab hh l) htI hα hβ
  hasDeriv := fun x hx => by
    have hxab : x ∈ Ioo a b := ⟨hα.trans_lt hx.1, hx.2.trans_le hβ⟩
    have := slice_hasDerivAt (sm_Phi ht hab hh l) htI hxab
    rwa [pdx_Phi l ⟨htI, hxab.1.le, hxab.2.le⟩] at this
  cont' := (slice_cont (sm_V ht hab hh) htI hα hβ).mul (slice_cont (sm_Phi ht hab hh (l + 1)) htI hα hβ)

/-- `‖V f‖ ≤ v̄ ‖f‖` for `0 ≤ V ≤ v̄`. -/
theorem l2_V_mul_le {vb : ℝ} (hvb : 0 ≤ vb) {t : ℝ} (htI : t ∈ Icc 0 t₁)
    (hV : ∀ x ∈ Icc α β, Vf t₁ a b h (t, x) ≤ vb) (l : ℕ) :
    l2 α β (fun x => Vf t₁ a b h (t, x) * Phi t₁ a b h l (t, x)) ≤ vb * l2 α β (fun x => Phi t₁ a b h l (t, x)) := by
  have cV := slice_cont (sm_V ht hab hh) htI hα hβ
  have cF := slice_cont (sm_Phi ht hab hh l) htI hα hβ
  rw [show vb * l2 α β (fun x => Phi t₁ a b h l (t, x)) = √(vb ^ 2 * ∫ x in α..β, Phi t₁ a b h l (t, x) ^ 2) by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hvb]; rfl]
  apply Real.sqrt_le_sqrt
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hαβ.le ((cV.mul cF).pow 2 |>.intervalIntegrable_of_Icc hαβ.le)
    ((continuousOn_const.mul (cF.pow 2)).intervalIntegrable_of_Icc hαβ.le)
  intro x hx
  have h1 : 0 ≤ Vf t₁ a b h (t, x) := (Vf_pos _).le
  have h2 : Vf t₁ a b h (t, x) ^ 2 ≤ vb ^ 2 := pow_le_pow_left₀ h1 (hV x hx) 2
  rw [mul_pow]; exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)

/-- **(sob)** (l.65), linearised: `φ_l² ≤ (β − α)⁻¹ An_l + v̄ (An_l + An_{l+1})` on `[α, β]`. -/
theorem sob_pt {vb : ℝ} (hvb : 0 ≤ vb) {t : ℝ} (htI : t ∈ Icc 0 t₁)
    (hV : ∀ x ∈ Icc α β, Vf t₁ a b h (t, x) ≤ vb) (l : ℕ) {x : ℝ} (hx : x ∈ Icc α β) :
    Phi t₁ a b h l (t, x) ^ 2 ≤ (β - α)⁻¹ * An t₁ a b h α β l t +
      vb * (An t₁ a b h α β l t + An t₁ a b h α β (l + 1) t) := by
  have h1 := sq_le_avg hαβ (c1On_Phi ht hab hh hα hαβ hβ l htI) hx
  have h2 := l2_V_mul_le ht hab hh hα hαβ hβ hvb htI hV (l + 1)
  rw [l2_sq_An hαβ.le] at h1
  rw [← l2_sq_An (h := h) (t₁ := t₁) hαβ.le l t, ← l2_sq_An (h := h) (t₁ := t₁) hαβ.le (l + 1) t]
  set u := l2 α β (fun x => Phi t₁ a b h l (t, x))
  set w := l2 α β (fun x => Phi t₁ a b h (l + 1) (t, x))
  have hu : 0 ≤ u := l2_nonneg _
  have hw : 0 ≤ w := l2_nonneg _
  have h3 : 2 * u * l2 α β (fun x => Vf t₁ a b h (t, x) * Phi t₁ a b h (l + 1) (t, x)) ≤ 2 * u * (vb * w) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [← l2_sq_An (h := h) (t₁ := t₁) hαβ.le l t] at h1
  nlinarith [sq_nonneg (u - w), mul_nonneg hvb (sq_nonneg (u - w))]

/-- **Step 5's sup bound** (l.82): `g = η²φ_2` vanishes at `α, β`, so `g² ≤ ‖g‖ ‖g′‖`; with
`‖g‖² ≤ An_2` and `‖g′‖² ≤ 2(4M₁² An_2 + v̄² D_1)`, `D_1 = ∫ η⁴ φ_3²`. -/
theorem sob_cpt {M₁ M₂ vb : ℝ} {η η₁ η₂ : ℝ → ℝ} (hc : Cut α β M₁ M₂ η η₁ η₂) (hvb : 0 ≤ vb) {t : ℝ}
    (htI : t ∈ Icc 0 t₁) (hV : ∀ x ∈ Icc α β, Vf t₁ a b h (t, x) ≤ vb) :
    ∃ G Z : ℝ, 0 ≤ G ∧ 0 ≤ Z ∧
      (∀ x ∈ Icc α β, (η x ^ 2 * Phi t₁ a b h 2 (t, x)) ^ 2 ≤ G * Z) ∧ G ^ 2 ≤ An t₁ a b h α β 2 t ∧
      Z ^ 2 ≤ 2 * (4 * M₁ ^ 2 * An t₁ a b h α β 2 t +
        vb ^ 2 * ∫ x in α..β, η x ^ 4 * Phi t₁ a b h 3 (t, x) ^ 2) := by
  have cF2 := slice_cont (sm_Phi ht hab hh 2) htI hα hβ
  have cF3 := slice_cont (sm_Phi ht hab hh 3) htI hα hβ
  have cV := slice_cont (sm_V ht hab hh) htI hα hβ
  have c0 := hc.cont0.continuousOn (s := Icc α β)
  have c1 := hc.cont1.continuousOn (s := Icc α β)
  set g : ℝ → ℝ := fun x => η x ^ 2 * Phi t₁ a b h 2 (t, x)
  set g' : ℝ → ℝ := fun x => 2 * η x * η₁ x * Phi t₁ a b h 2 (t, x) +
    η x ^ 2 * (Vf t₁ a b h (t, x) * Phi t₁ a b h 3 (t, x))
  have hg : C1On α β g g' := by
    refine ⟨(c0.pow 2).mul cF2, fun x hx => ?_, ((continuousOn_const.mul c0).mul c1 |>.mul cF2).add
      ((c0.pow 2).mul (cV.mul cF3))⟩
    have hP := (c1On_Phi ht hab hh hα hαβ hβ 2 htI).hasDeriv x hx
    exact (((hc.d0 x).pow 2).mul hP).congr_deriv (by
      simp only [g', Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]; try ring)
  refine ⟨l2 α β g, l2 α β g', l2_nonneg _, l2_nonneg _, fun x hx => sq_le_l2_mul_l2 hαβ.le hg
    (by simp [g, hc.ea]) (by simp [g, hc.eb]) hx, ?_, ?_⟩
  · rw [l2_sq hαβ.le, An]
    apply intervalIntegral.integral_mono_on hαβ.le (((c0.pow 2).mul cF2).pow 2 |>.intervalIntegrable_of_Icc hαβ.le)
      ((cF2.pow 2).intervalIntegrable_of_Icc hαβ.le)
    intro x hx
    have e0 := hc.nonneg x; have e1 := hc.le_one x
    have : (η x ^ 2) ^ 2 ≤ 1 := by rw [← pow_mul]; exact pow_le_one₀ e0 e1
    show (η x ^ 2 * Phi t₁ a b h 2 (t, x)) ^ 2 ≤ Phi t₁ a b h 2 (t, x) ^ 2
    rw [mul_pow]; nlinarith [sq_nonneg (Phi t₁ a b h 2 (t, x))]
  · rw [l2_sq hαβ.le, An]
    have i2 : IntervalIntegrable (fun x => Phi t₁ a b h 2 (t, x) ^ 2) volume α β :=
      (cF2.pow 2).intervalIntegrable_of_Icc hαβ.le
    have i3 : IntervalIntegrable (fun x => η x ^ 4 * Phi t₁ a b h 3 (t, x) ^ 2) volume α β :=
      ((c0.pow 4).mul (cF3.pow 2)).intervalIntegrable_of_Icc hαβ.le
    have hR : ∫ x in α..β, 2 * (4 * M₁ ^ 2 * Phi t₁ a b h 2 (t, x) ^ 2 +
        vb ^ 2 * (η x ^ 4 * Phi t₁ a b h 3 (t, x) ^ 2)) = 2 * (4 * M₁ ^ 2 * (∫ x in α..β, Phi t₁ a b h 2 (t, x) ^ 2) +
        vb ^ 2 * ∫ x in α..β, η x ^ 4 * Phi t₁ a b h 3 (t, x) ^ 2) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (i2.const_mul _) (i3.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [← hR]
    apply intervalIntegral.integral_mono_on hαβ.le (hg.cont'.pow 2 |>.intervalIntegrable_of_Icc hαβ.le)
      (((i2.const_mul _).add (i3.const_mul _)).const_mul _)
    intro x hx
    have e0 := hc.nonneg x; have e1 := hc.le_one x
    have hb1 := hc.b1 x
    have hv := hV x hx
    have hv0 : 0 ≤ Vf t₁ a b h (t, x) := (Vf_pos _).le
    set F2 := Phi t₁ a b h 2 (t, x); set F3 := Phi t₁ a b h 3 (t, x)
    set e := η x; set d := η₁ x; set V := Vf t₁ a b h (t, x)
    have q1 : (2 * e * d * F2) ^ 2 ≤ 4 * M₁ ^ 2 * F2 ^ 2 := by
      have : d ^ 2 ≤ M₁ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb1 2
      have : e ^ 2 ≤ 1 := pow_le_one₀ e0 e1
      have : (2 * e * d * F2) ^ 2 = 4 * (e ^ 2 * (d ^ 2 * F2 ^ 2)) := by ring
      rw [this]
      have := mul_le_mul (show e ^ 2 ≤ 1 by assumption) (mul_le_mul_of_nonneg_right
        (show d ^ 2 ≤ M₁ ^ 2 by assumption) (sq_nonneg F2)) (by positivity) zero_le_one
      linarith
    have q2 : (e ^ 2 * (V * F3)) ^ 2 ≤ vb ^ 2 * (e ^ 4 * F3 ^ 2) := by
      have : V ^ 2 ≤ vb ^ 2 := pow_le_pow_left₀ hv0 hv 2
      have : (e ^ 2 * (V * F3)) ^ 2 = V ^ 2 * (e ^ 4 * F3 ^ 2) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by assumption) (by positivity)
    have q3 : ∀ p r : ℝ, (p + r) ^ 2 ≤ 2 * (p ^ 2 + r ^ 2) := fun p r => by nlinarith [sq_nonneg (p - r)]
    have := q3 (2 * e * d * F2) (e ^ 2 * (V * F3))
    show (2 * e * d * F2 + e ^ 2 * (V * F3)) ^ 2 ≤ 2 * (4 * M₁ ^ 2 * F2 ^ 2 + vb ^ 2 * (e ^ 4 * F3 ^ 2))
    linarith

end

end CWFlow.Hairclip.P3
