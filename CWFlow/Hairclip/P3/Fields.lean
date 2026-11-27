import CWFlow.Hairclip.LemmaO.Partials

/-!
# WP-27: the fields `h_x, v, v⁻¹, κ, φ_j` on a closed rectangle, and their `x`-derivatives

On `R = [0, t₁] × [a, b]`, for `h` smooth on `R`, with the partial derivatives `pdx`, `pdt` of
`LemmaO/Partials.lean`: `P = h_x`, `V = √(1 + P²)`, `W = V⁻¹`, `κ = P_x W³`, `Φ_0 = κ`, `Φ_{j+1} = W ∂_x Φ_j`
(`author_items.tex` l.48). Proved: smoothness on `R`, and on `R`
`∂_x P = κ V³`, `∂_x V = P κ V²`, `∂_x W = −P κ`, `∂_x Φ_j = V Φ_{j+1}` (Step 1, last sentence, l.62).
-/

open Set Real Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.P3

open CWFlow.Hairclip.LemmaO

variable {t₁ a b : ℝ}

/-- `u` is smooth on the rectangle `[0, t₁] × [a, b]`. -/
def Sm (t₁ a b : ℝ) (u : ℝ × ℝ → ℝ) : Prop := ContDiffOn ℝ ∞ u (rect t₁ a b)

section calc1
variable {u w : ℝ × ℝ → ℝ}

theorem hx_of (hu : Sm t₁ a b u) {t x : ℝ} (hq : (t, x) ∈ rect t₁ a b) :
    HasDerivWithinAt (fun y => u (t, y)) (pdx t₁ a b u (t, x)) (Icc a b) x :=
  hasDerivWithinAt_pdx hu hq

theorem ht_of (hu : Sm t₁ a b u) {t x : ℝ} (hq : (t, x) ∈ rect t₁ a b) :
    HasDerivWithinAt (fun s => u (s, x)) (pdt t₁ a b u (t, x)) (Icc 0 t₁) t :=
  hasDerivWithinAt_pdt hu hq

theorem pdx_eq (hab : a < b) (hu : Sm t₁ a b u) {t x D : ℝ} (hq : (t, x) ∈ rect t₁ a b)
    (h : HasDerivWithinAt (fun y => u (t, y)) D (Icc a b) x) : pdx t₁ a b u (t, x) = D := by
  rw [← derivWithin_eq_pdx hu hab hq]; exact h.derivWithin (uniqueDiffOn_Icc hab x hq.2)

theorem pdt_eq (ht : 0 < t₁) (hu : Sm t₁ a b u) {t x D : ℝ} (hq : (t, x) ∈ rect t₁ a b)
    (h : HasDerivWithinAt (fun s => u (s, x)) D (Icc 0 t₁) t) : pdt t₁ a b u (t, x) = D := by
  rw [← derivWithin_eq_pdt hu ht hq]; exact h.derivWithin (uniqueDiffOn_Icc ht t hq.1)

theorem Sm.pdx (hu : Sm t₁ a b u) (ht : 0 < t₁) (hab : a < b) : Sm t₁ a b (pdx t₁ a b u) :=
  contDiffOn_pdx hu ht hab

theorem Sm.pdt (hu : Sm t₁ a b u) (ht : 0 < t₁) (hab : a < b) : Sm t₁ a b (pdt t₁ a b u) :=
  contDiffOn_pdt hu ht hab

theorem pdx_congr' (h : EqOn u w (rect t₁ a b)) {q : ℝ × ℝ} (hq : q ∈ rect t₁ a b) :
    pdx t₁ a b u q = pdx t₁ a b w q := pdx_congr h hq

end calc1

/-! ## The fields -/

section fields
variable (t₁ a b : ℝ) (h : ℝ × ℝ → ℝ)

/-- `P = h_x`. -/
def Pf : ℝ × ℝ → ℝ := pdx t₁ a b h
/-- `V = √(1 + h_x²)`. -/
def Vf (q : ℝ × ℝ) : ℝ := √(1 + Pf t₁ a b h q ^ 2)
/-- `W = V⁻¹`. -/
def Wf (q : ℝ × ℝ) : ℝ := (Vf t₁ a b h q)⁻¹
/-- `κ = h_xx V⁻³`. -/
def Kf (q : ℝ × ℝ) : ℝ := pdx t₁ a b (Pf t₁ a b h) q * Wf t₁ a b h q ^ 3
/-- `Φ_j = ∂_s^j κ`. -/
def Phi : ℕ → ℝ × ℝ → ℝ
  | 0 => Kf t₁ a b h
  | j + 1 => fun q => Wf t₁ a b h q * pdx t₁ a b (Phi j) q

end fields

variable {h : ℝ × ℝ → ℝ}

theorem one_add_sq_pos (p : ℝ) : 0 < 1 + p ^ 2 := by positivity

theorem Vf_pos (q : ℝ × ℝ) : 0 < Vf t₁ a b h q := Real.sqrt_pos.2 (one_add_sq_pos _)

theorem Vf_sq (q : ℝ × ℝ) : Vf t₁ a b h q ^ 2 = 1 + Pf t₁ a b h q ^ 2 :=
  Real.sq_sqrt (one_add_sq_pos _).le

theorem Wf_mul_Vf (q : ℝ × ℝ) : Wf t₁ a b h q * Vf t₁ a b h q = 1 :=
  inv_mul_cancel₀ (Vf_pos q).ne'

theorem Wf_pos (q : ℝ × ℝ) : 0 < Wf t₁ a b h q := inv_pos.2 (Vf_pos q)

theorem one_le_Vf (q : ℝ × ℝ) : 1 ≤ Vf t₁ a b h q := by
  have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + Pf t₁ a b h q ^ 2 by nlinarith [sq_nonneg (Pf t₁ a b h q)])
  simpa [Vf] using this

theorem Wf_le_one (q : ℝ × ℝ) : Wf t₁ a b h q ≤ 1 := inv_le_one_of_one_le₀ (one_le_Vf q)

theorem Vf_le (q : ℝ × ℝ) {S : ℝ} (hS : |Pf t₁ a b h q| ≤ S) : Vf t₁ a b h q ≤ √(1 + S ^ 2) := by
  apply Real.sqrt_le_sqrt
  have : Pf t₁ a b h q ^ 2 ≤ S ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hS 2
  linarith

section smooth
variable (ht : 0 < t₁) (hab : a < b) (hh : Sm t₁ a b h)
include ht hab hh

theorem sm_P : Sm t₁ a b (Pf t₁ a b h) := hh.pdx ht hab

theorem sm_V : Sm t₁ a b (Vf t₁ a b h) := by
  have hP := sm_P ht hab hh
  exact ((contDiffOn_const.add (hP.pow 2))).sqrt fun q _ => (one_add_sq_pos _).ne'

theorem sm_W : Sm t₁ a b (Wf t₁ a b h) :=
  (sm_V ht hab hh).inv fun q _ => (Vf_pos q).ne'

theorem sm_K : Sm t₁ a b (Kf t₁ a b h) :=
  ((sm_P ht hab hh).pdx ht hab).mul ((sm_W ht hab hh).pow 3)

theorem sm_Phi (j : ℕ) : Sm t₁ a b (Phi t₁ a b h j) := by
  induction j with
  | zero => exact sm_K ht hab hh
  | succ j ih => exact (sm_W ht hab hh).mul (ih.pdx ht hab)

end smooth

/-! ## `x`-derivatives (Step 1, l.62) -/

section xder
variable (ht : 0 < t₁) (hab : a < b) (hh : Sm t₁ a b h)
include ht hab hh

omit ht hab hh in
theorem pdx_P {q : ℝ × ℝ} (_hq : q ∈ rect t₁ a b) :
    pdx t₁ a b (Pf t₁ a b h) q = Kf t₁ a b h q * Vf t₁ a b h q ^ 3 := by
  simp only [Kf]
  have e := Wf_mul_Vf (t₁ := t₁) (a := a) (b := b) (h := h) q
  have : (Wf t₁ a b h q * Vf t₁ a b h q) ^ 3 = 1 := by rw [e]; norm_num
  linear_combination (-(pdx t₁ a b (Pf t₁ a b h) q)) * this

omit ht hab hh in
theorem pdx_Phi (j : ℕ) {q : ℝ × ℝ} (_hq : q ∈ rect t₁ a b) :
    pdx t₁ a b (Phi t₁ a b h j) q = Vf t₁ a b h q * Phi t₁ a b h (j + 1) q := by
  simp only [Phi]
  have e := Wf_mul_Vf (t₁ := t₁) (a := a) (b := b) (h := h) q
  linear_combination (-(pdx t₁ a b (Phi t₁ a b h j) q)) * e

theorem pdx_V {t x : ℝ} (hq : (t, x) ∈ rect t₁ a b) :
    pdx t₁ a b (Vf t₁ a b h) (t, x) = Pf t₁ a b h (t, x) * Kf t₁ a b h (t, x) * Vf t₁ a b h (t, x) ^ 2 := by
  have hP := sm_P ht hab hh
  have d1 := ((hasDerivWithinAt_const x (Icc a b) (1 : ℝ)).add ((hx_of hP hq).pow 2)).sqrt
    (one_add_sq_pos (Pf t₁ a b h (t, x))).ne'
  rw [pdx_eq hab (sm_V ht hab hh) hq d1, pdx_P hq]
  have hv := (Vf_pos (t₁ := t₁) (a := a) (b := b) (h := h) (t, x)).ne'
  simp only [Vf, Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] at hv ⊢
  field_simp
  ring

theorem pdx_W {t x : ℝ} (hq : (t, x) ∈ rect t₁ a b) :
    pdx t₁ a b (Wf t₁ a b h) (t, x) = -(Pf t₁ a b h (t, x) * Kf t₁ a b h (t, x)) := by
  have hV := sm_V ht hab hh
  have d1 := (hx_of hV hq).inv (Vf_pos (t, x)).ne'
  rw [pdx_eq hab (sm_W ht hab hh) hq d1, pdx_V ht hab hh hq]
  have hv := Vf_pos (t₁ := t₁) (a := a) (b := b) (h := h) (t, x)
  field_simp

end xder

end CWFlow.Hairclip.P3
