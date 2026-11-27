import CWFlow.Hairclip.P3.Evolution
import CWFlow.Hairclip.LemmaO.CutoffEnergy
import CWFlow.Hairclip.K6.IBP

/-!
# WP-27, Step 3 of Proposition 1 (`author_items.tex` l.67–73): the cutoff energy inequality

`Y_j = ∫ η⁴ φ_j² dx`, `D_j = ∫ η⁴ φ_{j+2}² dx` on a subinterval `[α, β] ⊆ [a, b]`, `η ∈ C²`, `0 ≤ η ≤ 1`,
`η(α) = η(β) = 0` (the note takes `η ∈ C_c^∞(int J)`; `C²` and vanishing at the ends is all the proof uses).
Two integrations by parts are one flux identity (`flux_identity`; `R = χφ_jφ_{j+3} − (χ_s φ_j + χφ_{j+1})φ_{j+2}`,
`χ = η⁴/v`, in `x`-form). Then, pointwise with Young, the integrand of `Y_j′` is bounded by
`−(3/2) η⁴ φ_{j+2}² + 16c₁² φ_{j+1}² + 4c₂² φ_j² + 2Σ η⁴ |φ_1 φ_j φ_{j+2}| + 2Σ η⁴ |φ_2 φ_j φ_{j+1}| + 2η⁴ φ_j Q_j`
with `c₁ = 4M₁ + ΣK`, `c₂ = 12M₁² + 4M₂ + 12M₁ΣK + K²` (`EI_integral`): this is (EI), l.71–72, written as one
integral of a pointwise expression.
-/

open Set Real Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.P3

open CWFlow.Hairclip.LemmaO CWFlow.Hairclip.K6

/-- A `C²` cutoff on `[α, β]`: `0 ≤ η ≤ 1`, `|η′| ≤ M₁`, `|η″| ≤ M₂`, `η(α) = η(β) = 0`. -/
structure Cut (α β M₁ M₂ : ℝ) (η η₁ η₂ : ℝ → ℝ) : Prop where
  d0 : ∀ x, HasDerivAt η (η₁ x) x
  d1 : ∀ x, HasDerivAt η₁ (η₂ x) x
  c2 : Continuous η₂
  nonneg : ∀ x, 0 ≤ η x
  le_one : ∀ x, η x ≤ 1
  b1 : ∀ x, |η₁ x| ≤ M₁
  b2 : ∀ x, |η₂ x| ≤ M₂
  ea : η α = 0
  eb : η β = 0

theorem Cut.cont0 {α β M₁ M₂ : ℝ} {η η₁ η₂ : ℝ → ℝ} (hc : Cut α β M₁ M₂ η η₁ η₂) : Continuous η :=
  continuous_iff_continuousAt.2 fun x => (hc.d0 x).continuousAt

theorem Cut.cont1 {α β M₁ M₂ : ℝ} {η η₁ η₂ : ℝ → ℝ} (hc : Cut α β M₁ M₂ η η₁ η₂) : Continuous η₁ :=
  continuous_iff_continuousAt.2 fun x => (hc.d1 x).continuousAt

variable {t₁ a b : ℝ} {h : ℝ × ℝ → ℝ}

theorem slice_cont {u : ℝ × ℝ → ℝ} (hu : Sm t₁ a b u) {t : ℝ} (ht : t ∈ Icc 0 t₁) {α β : ℝ} (hα : a ≤ α)
    (hβ : β ≤ b) : ContinuousOn (fun y => u (t, y)) (Icc α β) :=
  hu.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun y hy => ⟨ht, hα.trans hy.1, hy.2.trans hβ⟩)

theorem slice_hasDerivAt {u : ℝ × ℝ → ℝ} (hu : Sm t₁ a b u) {t x : ℝ} (ht : t ∈ Icc 0 t₁) (hx : x ∈ Ioo a b) :
    HasDerivAt (fun y => u (t, y)) (pdx t₁ a b u (t, x)) x :=
  (hx_of hu ⟨ht, hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-- `χ_s v = χ′ = 4η³η′W − η⁴Pκ` (`χ = η⁴W`). -/
def chiP (t₁ a b : ℝ) (h : ℝ × ℝ → ℝ) (η η₁ : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  4 * η q.2 ^ 3 * η₁ q.2 * Wf t₁ a b h q - η q.2 ^ 4 * Pf t₁ a b h q * Kf t₁ a b h q

/-- `χ_ss v = (Wχ′)′ = 12η²η′²W² + 4η³η″W² − 12η³η′WPκ − η⁴κ² − η⁴Pφ_1`. -/
def gP (t₁ a b : ℝ) (h : ℝ × ℝ → ℝ) (η η₁ η₂ : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  12 * η q.2 ^ 2 * η₁ q.2 ^ 2 * Wf t₁ a b h q ^ 2 + 4 * η q.2 ^ 3 * η₂ q.2 * Wf t₁ a b h q ^ 2 -
    12 * η q.2 ^ 3 * η₁ q.2 * Wf t₁ a b h q * Pf t₁ a b h q * Kf t₁ a b h q -
    η q.2 ^ 4 * Kf t₁ a b h q ^ 2 - η q.2 ^ 4 * Pf t₁ a b h q * Phi t₁ a b h 1 q

section energy
variable (ht : 0 < t₁) (hab : a < b) (hh : Sm t₁ a b h)
  {α β M₁ M₂ : ℝ} {η η₁ η₂ : ℝ → ℝ} (hα : a ≤ α) (hαβ : α ≤ β) (hβ : β ≤ b) (hc : Cut α β M₁ M₂ η η₁ η₂)
include ht hab hh hα hαβ hβ hc

/-- **Two integrations by parts** (l.68), as one flux identity:
`∫ η⁴ φ_j φ_{j+4} = ∫ (η⁴ φ_{j+2}² + 2χ′ φ_{j+1} φ_{j+2} + (Wχ′)′ φ_j φ_{j+2})`. -/
theorem flux_identity (j : ℕ) {t : ℝ} (htI : t ∈ Icc 0 t₁) :
    ∫ x in α..β, η x ^ 4 * (Phi t₁ a b h j (t, x) * Phi t₁ a b h (j + 4) (t, x)) =
      ∫ x in α..β, (η x ^ 4 * Phi t₁ a b h (j + 2) (t, x) ^ 2 +
        2 * chiP t₁ a b h η η₁ (t, x) * Phi t₁ a b h (j + 1) (t, x) * Phi t₁ a b h (j + 2) (t, x) +
        gP t₁ a b h η η₁ η₂ (t, x) * Phi t₁ a b h j (t, x) * Phi t₁ a b h (j + 2) (t, x)) := by
  have hF : ∀ i, Sm t₁ a b (Phi t₁ a b h i) := sm_Phi ht hab hh
  have hW := sm_W ht hab hh
  have hP := sm_P ht hab hh
  have hK := sm_K ht hab hh
  have c0 := hc.cont0; have c1 := hc.cont1; have c2 := hc.c2
  have sc : ∀ {u : ℝ × ℝ → ℝ}, Sm t₁ a b u → ContinuousOn (fun y => u (t, y)) (Icc α β) :=
    fun hu => slice_cont hu htI hα hβ
  have cF := fun i => sc (hF i)
  have cW := sc hW; have cP := sc hP; have cK := sc hK
  set R : ℝ → ℝ := fun y => η y ^ 4 * Wf t₁ a b h (t, y) * Phi t₁ a b h j (t, y) * Phi t₁ a b h (j + 3) (t, y) -
    ((4 * η y ^ 3 * η₁ y * Wf t₁ a b h (t, y) ^ 2 - η y ^ 4 * Wf t₁ a b h (t, y) * Pf t₁ a b h (t, y) *
      Kf t₁ a b h (t, y)) * Phi t₁ a b h j (t, y) + η y ^ 4 * Wf t₁ a b h (t, y) * Phi t₁ a b h (j + 1) (t, y)) *
      Phi t₁ a b h (j + 2) (t, y) with hRdef
  refine integral_eq_of_flux (R := R) hαβ ∅ ?_ (by simp [R, hc.ea]) (by simp [R, hc.eb]) ?_ ?_ ?_
  · rw [hRdef]
    have := c0.continuousOn (s := Icc α β); have := c1.continuousOn (s := Icc α β)
    have := cF j; have := cF (j + 1); have := cF (j + 2); have := cF (j + 3)
    fun_prop
  · intro x hx _
    have hxab : x ∈ Ioo a b := ⟨hα.trans_lt hx.1, hx.2.trans_le hβ⟩
    have dd : ∀ {u : ℝ × ℝ → ℝ}, Sm t₁ a b u → HasDerivAt (fun y => u (t, y)) (pdx t₁ a b u (t, x)) x :=
      fun hu => slice_hasDerivAt hu htI hxab
    have hq : (t, x) ∈ rect t₁ a b := ⟨htI, hxab.1.le, hxab.2.le⟩
    have dW := dd hW; rw [pdx_W ht hab hh hq] at dW
    have dP := dd hP; rw [pdx_P hq] at dP
    have dK := dd hK; rw [show pdx t₁ a b (Kf t₁ a b h) (t, x) = pdx t₁ a b (Phi t₁ a b h 0) (t, x) from rfl,
      pdx_Phi 0 hq] at dK
    have dF : ∀ i, HasDerivAt (fun y => Phi t₁ a b h i (t, y)) (Vf t₁ a b h (t, x) * Phi t₁ a b h (i + 1) (t, x)) x :=
      fun i => by have := dd (hF i); rwa [pdx_Phi i hq] at this
    have de0 := hc.d0 x; have de1 := hc.d1 x
    have hR := (((((de0.pow 4).mul dW).mul (dF j)).mul (dF (j + 3))).sub
      ((((((((hasDerivAt_const x (4 : ℝ)).mul (de0.pow 3)).mul de1).mul (dW.pow 2)).sub
        ((((de0.pow 4).mul dW).mul dP).mul dK)).mul (dF j)).add (((de0.pow 4).mul dW).mul (dF (j + 1)))).mul
          (dF (j + 2))))
    refine hR.congr_deriv ?_
    simp only [chiP, gP, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply,
      Pi.add_apply]
    have eWV := Wf_mul_Vf (t₁ := t₁) (a := a) (b := b) (h := h) (t, x)
    have eV2 := Vf_sq (t₁ := t₁) (a := a) (b := b) (h := h) (t, x)
    set P := Pf t₁ a b h (t, x)
    set V := Vf t₁ a b h (t, x)
    set W := Wf t₁ a b h (t, x)
    set K := Kf t₁ a b h (t, x)
    set F1 := Phi t₁ a b h 1 (t, x)
    set f0 := Phi t₁ a b h j (t, x)
    set f1 := Phi t₁ a b h (j + 1) (t, x)
    set f2 := Phi t₁ a b h (j + 2) (t, x)
    set f3 := Phi t₁ a b h (j + 3) (t, x)
    set f4 := Phi t₁ a b h (j + 4) (t, x)
    have i1 : Phi t₁ a b h (j + 1 + 1) (t, x) = f2 := rfl
    have i2 : Phi t₁ a b h (j + 2 + 1) (t, x) = f3 := rfl
    have i3 : Phi t₁ a b h (j + 3 + 1) (t, x) = f4 := rfl
    have i4 : Phi t₁ a b h (0 + 1) (t, x) = F1 := rfl
    try simp only [i1, i2, i3, i4]
    set e := η x; set e1 := η₁ x; set e2 := η₂ x
    push_cast
    linear_combination (e^3*(F1*P*e*f0*f2 + K^2*V^2*e*f0*f2 + K*P*e*f0*f3 + K*P*e*f1*f2 - 4*W*e1*f0*f3 -
      4*W*e1*f1*f2 + e*f0*f4 - e*f2^2)) * eWV + (K^2*e^4*f0*f2) * eV2
  · have := c0.continuousOn (s := Icc α β)
    exact ((this.pow 4).mul ((cF j).mul (cF (j + 4)))).intervalIntegrable_of_Icc hαβ
  · have := c0.continuousOn (s := Icc α β); have := c1.continuousOn (s := Icc α β)
    have := c2.continuousOn (s := Icc α β)
    have := cF 1; have := cF j; have := cF (j + 1); have := cF (j + 2)
    refine ContinuousOn.intervalIntegrable_of_Icc hαβ ?_
    simp only [chiP, gP]
    fun_prop

/-- `d/dt Y_j = ∫ η⁴ · 2φ_j ∂_tφ_j` at interior times. -/
theorem energy_hasDerivAt (j : ℕ) {t : ℝ} (htI : t ∈ Ioo 0 t₁) :
    HasDerivAt (fun s => ∫ x in α..β, η x ^ 4 * Phi t₁ a b h j (s, x) ^ 2)
      (∫ x in α..β, η x ^ 4 * (2 * Phi t₁ a b h j (t, x) * pdt t₁ a b (Phi t₁ a b h j) (t, x))) t := by
  have hF := sm_Phi ht hab hh j
  have hsub : Icc 0 t₁ ×ˢ Icc α β ⊆ rect t₁ a b := prod_mono le_rfl (Icc_subset_Icc hα hβ)
  exact cutoffEnergy_hasDerivAt (u := Phi t₁ a b h j) hαβ ((hc.cont0.pow 4).continuousOn)
    (hF.continuousOn.mono hsub) ((hF.pdt ht hab).continuousOn.mono hsub)
    (fun s hs x hx => hasDerivAt_pdt hF hs ⟨hα.trans hx.1, hx.2.trans hβ⟩) htI

end energy

/-! ## The pointwise inequality behind (EI) -/

theorem young4 (c X Y : ℝ) : 4 * c * X * Y ≤ X ^ 2 / 4 + 16 * c ^ 2 * Y ^ 2 := by
  nlinarith [sq_nonneg (X / 2 - 4 * c * Y)]

theorem young2 (c X Y : ℝ) : 2 * c * X * Y ≤ X ^ 2 / 4 + 4 * c ^ 2 * Y ^ 2 := by
  nlinarith [sq_nonneg (X / 2 - 2 * c * Y)]

/-- Pointwise (EI): the integrand of `Y_j′` after the flux identity, against the (EI) integrand. -/
theorem ei_pointwise {e e1 e2 P K W F1 F2 f0 f1 f2 Q M₁ M₂ Sg Kb : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (h1 : |e1| ≤ M₁) (h2 : |e2| ≤ M₂) (hP : |P| ≤ Sg) (hK : |K| ≤ Kb) (hW0 : 0 ≤ W) (hW1 : W ≤ 1) :
    -2 * (e ^ 4 * f2 ^ 2 + 2 * (4 * e ^ 3 * e1 * W - e ^ 4 * P * K) * f1 * f2 +
        (12 * e ^ 2 * e1 ^ 2 * W ^ 2 + 4 * e ^ 3 * e2 * W ^ 2 - 12 * e ^ 3 * e1 * W * P * K - e ^ 4 * K ^ 2 -
          e ^ 4 * P * F1) * f0 * f2) + (2 * e ^ 4 * f0 * Q + 2 * e ^ 4 * (-(P * F2)) * f0 * f1) ≤
      -(3 / 2) * e ^ 4 * f2 ^ 2 + 16 * (4 * M₁ + Sg * Kb) ^ 2 * f1 ^ 2 +
        4 * (12 * M₁ ^ 2 + 4 * M₂ + 12 * M₁ * Sg * Kb + Kb ^ 2) ^ 2 * f0 ^ 2 +
        2 * Sg * e ^ 4 * |F1 * f0 * f2| + 2 * Sg * e ^ 4 * |F2 * f0 * f1| + 2 * e ^ 4 * f0 * Q := by
  have hM1 : 0 ≤ M₁ := (abs_nonneg _).trans h1
  have hM2 : 0 ≤ M₂ := (abs_nonneg _).trans h2
  have hSg : 0 ≤ Sg := (abs_nonneg _).trans hP
  have hKb : 0 ≤ Kb := (abs_nonneg _).trans hK
  have e2le : e ^ 2 ≤ 1 := pow_le_one₀ he0 he1
  have e3le : e ^ 3 ≤ e ^ 2 := pow_le_pow_of_le_one he0 he1 (by norm_num)
  have e4le : e ^ 4 ≤ e ^ 3 := pow_le_pow_of_le_one he0 he1 (by norm_num)
  have hPK : |P * K| ≤ Sg * Kb := by rw [abs_mul]; exact mul_le_mul hP hK (abs_nonneg _) hSg
  have hW2 : W ^ 2 ≤ 1 := pow_le_one₀ hW0 hW1
  -- |χ′| ≤ c₁ e³
  set c1 := 4 * M₁ + Sg * Kb
  have hchi : |4 * e ^ 3 * e1 * W - e ^ 4 * P * K| ≤ c1 * e ^ 3 := by
    have a1 : |4 * e ^ 3 * e1 * W| ≤ 4 * M₁ * e ^ 3 := by
      rw [show 4 * e ^ 3 * e1 * W = (4 * e ^ 3) * (e1 * W) by ring, abs_mul, abs_of_nonneg (by positivity),
        abs_mul, abs_of_nonneg hW0]
      nlinarith [mul_le_mul h1 hW1 hW0 hM1, pow_nonneg he0 3]
    have a2 : |e ^ 4 * P * K| ≤ Sg * Kb * e ^ 3 := by
      rw [mul_assoc, abs_mul, abs_of_nonneg (by positivity)]
      nlinarith [abs_nonneg (P * K), pow_nonneg he0 3, pow_nonneg he0 4]
    calc _ ≤ |4 * e ^ 3 * e1 * W| + |e ^ 4 * P * K| := abs_sub _ _
      _ ≤ _ := by nlinarith
  -- |(Wχ′)′ + e⁴PF1| ≤ c₂ e²
  set c2 := 12 * M₁ ^ 2 + 4 * M₂ + 12 * M₁ * Sg * Kb + Kb ^ 2
  have hg : |12 * e ^ 2 * e1 ^ 2 * W ^ 2 + 4 * e ^ 3 * e2 * W ^ 2 - 12 * e ^ 3 * e1 * W * P * K - e ^ 4 * K ^ 2|
      ≤ c2 * e ^ 2 := by
    have b1 : |12 * e ^ 2 * e1 ^ 2 * W ^ 2| ≤ 12 * M₁ ^ 2 * e ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      have : e1 ^ 2 ≤ M₁ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      nlinarith [mul_le_mul this hW2 (sq_nonneg W) (sq_nonneg M₁), sq_nonneg e]
    have b2 : |4 * e ^ 3 * e2 * W ^ 2| ≤ 4 * M₂ * e ^ 2 := by
      rw [show 4 * e ^ 3 * e2 * W ^ 2 = (4 * e ^ 3 * W ^ 2) * e2 by ring, abs_mul, abs_of_nonneg (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * e ^ 3 * W ^ 2 by positivity),
        mul_le_mul e3le hW2 (sq_nonneg W) (sq_nonneg e)]
    have b3 : |12 * e ^ 3 * e1 * W * P * K| ≤ 12 * M₁ * Sg * Kb * e ^ 2 := by
      rw [show 12 * e ^ 3 * e1 * W * P * K = (12 * e ^ 3 * W) * (e1 * (P * K)) by ring, abs_mul,
        abs_of_nonneg (by positivity), abs_mul]
      have q1 : |e1| * |P * K| ≤ M₁ * (Sg * Kb) := mul_le_mul h1 hPK (abs_nonneg _) hM1
      have q2 : 12 * e ^ 3 * W ≤ 12 * e ^ 2 := by nlinarith [pow_nonneg he0 3]
      calc 12 * e ^ 3 * W * (|e1| * |P * K|) ≤ 12 * e ^ 2 * (M₁ * (Sg * Kb)) :=
            mul_le_mul q2 q1 (by positivity) (by positivity)
        _ = 12 * M₁ * Sg * Kb * e ^ 2 := by ring
    have b4 : |e ^ 4 * K ^ 2| ≤ Kb ^ 2 * e ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      have : K ^ 2 ≤ Kb ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hK 2
      nlinarith [mul_le_mul (e4le.trans e3le) this (sq_nonneg K) (sq_nonneg e), pow_nonneg he0 4]
    have := abs_sub (12 * e ^ 2 * e1 ^ 2 * W ^ 2 + 4 * e ^ 3 * e2 * W ^ 2 - 12 * e ^ 3 * e1 * W * P * K)
      (e ^ 4 * K ^ 2)
    have := abs_sub (12 * e ^ 2 * e1 ^ 2 * W ^ 2 + 4 * e ^ 3 * e2 * W ^ 2) (12 * e ^ 3 * e1 * W * P * K)
    have := abs_add_le (12 * e ^ 2 * e1 ^ 2 * W ^ 2) (4 * e ^ 3 * e2 * W ^ 2)
    nlinarith
  -- the four terms
  set X1 := 4 * e ^ 3 * e1 * W - e ^ 4 * P * K
  set G := 12 * e ^ 2 * e1 ^ 2 * W ^ 2 + 4 * e ^ 3 * e2 * W ^ 2 - 12 * e ^ 3 * e1 * W * P * K - e ^ 4 * K ^ 2
  have t1 : -(4 * X1 * f1 * f2) ≤ e ^ 4 * f2 ^ 2 / 4 + 16 * c1 ^ 2 * f1 ^ 2 := by
    have s1 : -(4 * X1 * f1 * f2) ≤ 4 * |X1| * |f1| * |f2| := by
      have := neg_abs_le (X1 * f1 * f2); rw [abs_mul, abs_mul] at this; linarith
    have s2 : 4 * |X1| * |f1| * |f2| ≤ 4 * c1 * (e ^ 2 * |f2|) * (e * |f1|) := by
      have := mul_le_mul_of_nonneg_right hchi (mul_nonneg (abs_nonneg f1) (abs_nonneg f2))
      calc 4 * |X1| * |f1| * |f2| = 4 * (|X1| * (|f1| * |f2|)) := by ring
        _ ≤ 4 * (c1 * e ^ 3 * (|f1| * |f2|)) := by linarith
        _ = _ := by ring
    have s3 := young4 c1 (e ^ 2 * |f2|) (e * |f1|)
    have s4 : 16 * c1 ^ 2 * (e * |f1|) ^ 2 ≤ 16 * c1 ^ 2 * f1 ^ 2 := by
      rw [mul_pow, sq_abs]; nlinarith [sq_nonneg c1, sq_nonneg f1, mul_nonneg (sq_nonneg c1) (sq_nonneg f1)]
    have s5 : (e ^ 2 * |f2|) ^ 2 = e ^ 4 * f2 ^ 2 := by rw [mul_pow, sq_abs]; ring
    linarith
  have t2 : -(2 * G * f0 * f2) ≤ e ^ 4 * f2 ^ 2 / 4 + 4 * c2 ^ 2 * f0 ^ 2 := by
    have s1 : -(2 * G * f0 * f2) ≤ 2 * |G| * |f0| * |f2| := by
      have := neg_abs_le (G * f0 * f2); rw [abs_mul, abs_mul] at this; linarith
    have s2 : 2 * |G| * |f0| * |f2| ≤ 2 * c2 * (e ^ 2 * |f2|) * |f0| := by
      have := mul_le_mul_of_nonneg_right hg (mul_nonneg (abs_nonneg f0) (abs_nonneg f2))
      calc 2 * |G| * |f0| * |f2| = 2 * (|G| * (|f0| * |f2|)) := by ring
        _ ≤ 2 * (c2 * e ^ 2 * (|f0| * |f2|)) := by linarith
        _ = _ := by ring
    have s3 := young2 c2 (e ^ 2 * |f2|) |f0|
    have s5 : (e ^ 2 * |f2|) ^ 2 = e ^ 4 * f2 ^ 2 := by rw [mul_pow, sq_abs]; ring
    rw [sq_abs] at s3
    linarith
  have t3 : 2 * (e ^ 4 * P * F1) * f0 * f2 ≤ 2 * Sg * e ^ 4 * |F1 * f0 * f2| := by
    have : P * (F1 * f0 * f2) ≤ Sg * |F1 * f0 * f2| :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hP (abs_nonneg _))
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * e ^ 4 by positivity)
    calc 2 * (e ^ 4 * P * F1) * f0 * f2 = 2 * e ^ 4 * (P * (F1 * f0 * f2)) := by ring
      _ ≤ 2 * e ^ 4 * (Sg * |F1 * f0 * f2|) := this
      _ = _ := by ring
  have t4 : 2 * e ^ 4 * (-(P * F2)) * f0 * f1 ≤ 2 * Sg * e ^ 4 * |F2 * f0 * f1| := by
    have : -(P * (F2 * f0 * f1)) ≤ Sg * |F2 * f0 * f1| :=
      (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hP (abs_nonneg _))
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * e ^ 4 by positivity)
    calc 2 * e ^ 4 * (-(P * F2)) * f0 * f1 = 2 * e ^ 4 * (-(P * (F2 * f0 * f1))) := by ring
      _ ≤ 2 * e ^ 4 * (Sg * |F2 * f0 * f1|) := this
      _ = _ := by ring
  have eG : (12 * e ^ 2 * e1 ^ 2 * W ^ 2 + 4 * e ^ 3 * e2 * W ^ 2 - 12 * e ^ 3 * e1 * W * P * K - e ^ 4 * K ^ 2 -
      e ^ 4 * P * F1) = G - e ^ 4 * P * F1 := rfl
  rw [eG]
  have key : -2 * (e ^ 4 * f2 ^ 2 + 2 * X1 * f1 * f2 + (G - e ^ 4 * P * F1) * f0 * f2) +
      (2 * e ^ 4 * f0 * Q + 2 * e ^ 4 * (-(P * F2)) * f0 * f1) = -2 * e ^ 4 * f2 ^ 2 + -(4 * X1 * f1 * f2) +
      -(2 * G * f0 * f2) + 2 * (e ^ 4 * P * F1) * f0 * f2 + 2 * e ^ 4 * f0 * Q +
      2 * e ^ 4 * (-(P * F2)) * f0 * f1 := by ring
  rw [key]
  linarith

end CWFlow.Hairclip.P3
