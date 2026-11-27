import CWFlow.Hairclip.EI2.NlowD

/-!
# WP-21c: tools for `T₅` at level 2

* `pair_le_sumE`: `∫ W h F ≤ ‖h‖_W Σₖ‖Gₖ‖_W` for `|F| ≤ Σₖ Gₖ` off a finite set `E` (`F = ζN_low′` is a derivative
  only off `B`), `Gₖ ≥ 0` with `W Gₖ²` integrable (no cross terms); `pairD2_sumE` with `h = D₂v`;
  `pairD2_rhoE`: the `ρ`-majorant version off `E`.
* `abs_NlowD_core`: the monomial-by-monomial majorant of the 12-monomial form (`ei:133`).
* `I8`: `‖v″²‖_W ≤ sup|v′|·(3V₃ + Ψ₁V₂)` (`ei:133`, identity (I8): `∫Wv″⁴ = ∫Wv″²(ψ′v″v′ − 3v‴v′)`, flux `W v″³v′`).
-/

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval

noncomputable section

namespace CWFlow.Hairclip.EI2

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.Toolkit

/-! ### Pairing with a finite sum of `L²` majorants, off a finite set -/

theorem pair_le_sumE {a b : ℝ} (hab : a ≤ b) {W h F : ℝ → ℝ} {n : ℕ} (G : Fin n → ℝ → ℝ) (E : Finset ℝ)
    (hWc : ContinuousOn W (Icc a b)) (hW : ∀ x ∈ Icc a b, 0 < W x)
    (hh : IntervalIntegrable (fun x => W x * h x ^ 2) volume a b)
    (hG : ∀ k, IntervalIntegrable (fun x => W x * G k x ^ 2) volume a b)
    (hG0 : ∀ k, ∀ x ∈ Icc a b, 0 ≤ G k x)
    (hpt : ∀ x ∈ Icc a b, x ∉ E → |F x| ≤ ∑ k, G k x) :
    ∫ x in a..b, W x * h x * F x ≤ wl2 W a b h * ∑ k, wl2 W a b (G k) := by
  have hW0 : ∀ x ∈ Icc a b, 0 ≤ W x := fun x hx => (hW x hx).le
  have hs : Ι a b ⊆ Icc a b := by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self
  have hR : 0 ≤ wl2 W a b h * ∑ k, wl2 W a b (G k) :=
    mul_nonneg (wl2_nonneg _ _ _ _) (Finset.sum_nonneg fun k _ => wl2_nonneg _ _ _ _)
  by_cases hi : IntervalIntegrable (fun x => W x * h x * F x) volume a b
  swap
  · rw [intervalIntegral.integral_undef hi]; exact hR
  have mh := EI.aesm_abs_of_ii hab hWc hW hh
  have mW : AEStronglyMeasurable W (volume.restrict (Ι a b)) :=
    (hWc.mono hs).aestronglyMeasurable measurableSet_uIoc
  have iH : ∀ k, IntervalIntegrable (fun x => W x * |h x * G k x|) volume a b := by
    intro k
    have mG := EI.aesm_abs_of_ii hab hWc hW (hG k)
    have hdom : IntervalIntegrable (fun x => (W x * h x ^ 2 + W x * G k x ^ 2) / 2) volume a b :=
      (hh.add (hG k)).div_const 2
    refine (intervalIntegrable_iff.2 ?_)
    refine Integrable.mono' (intervalIntegrable_iff.1 hdom) ?_ ?_
    · refine ((mW.mul mh).mul mG).congr ((ae_restrict_mem measurableSet_uIoc).mono fun x _ => ?_)
      simp only [Pi.mul_apply, abs_mul]; ring
    · refine (ae_restrict_mem measurableSet_uIoc).mono fun x hx => ?_
      have hWx := hW0 x (hs hx)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hWx (abs_nonneg _))]
      have key : |h x * G k x| ≤ (h x ^ 2 + G k x ^ 2) / 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|h x| - |G k x|), sq_abs (h x), sq_abs (G k x)]
      calc W x * |h x * G k x| ≤ W x * ((h x ^ 2 + G k x ^ 2) / 2) := mul_le_mul_of_nonneg_left key hWx
        _ = (W x * h x ^ 2 + W x * G k x ^ 2) / 2 := by ring
  have iS : IntervalIntegrable (fun x => ∑ k, W x * |h x * G k x|) volume a b := by
    have := IntervalIntegrable.sum Finset.univ fun k _ => iH k
    simpa only [Finset.sum_fn] using this
  have hE : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ (E : Set ℝ) := E.finite_toSet.countable.ae_notMem volume
  calc ∫ x in a..b, W x * h x * F x ≤ |∫ x in a..b, W x * h x * F x| := le_abs_self _
    _ ≤ ∫ x in a..b, |W x * h x * F x| := abs_integral_le_integral_abs hab
    _ ≤ ∫ x in a..b, ∑ k, W x * |h x * G k x| := by
        refine intervalIntegral.integral_mono_ae_restrict hab hi.abs iS ?_
        refine (ae_restrict_iff' measurableSet_Icc).2 ?_
        filter_upwards [hE] with x hxE hx
        have hWx := hW0 x hx
        rw [abs_mul, abs_mul, abs_of_nonneg hWx]
        have h1 : |F x| ≤ ∑ k, G k x := hpt x hx hxE
        calc W x * |h x| * |F x| ≤ W x * |h x| * ∑ k, G k x :=
              mul_le_mul_of_nonneg_left h1 (mul_nonneg hWx (abs_nonneg _))
          _ = ∑ k, W x * |h x * G k x| := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [abs_mul, abs_of_nonneg (hG0 k x hx)]; ring
    _ = ∑ k, ∫ x in a..b, W x * |h x * G k x| := intervalIntegral.integral_finsetSum fun k _ => iH k
    _ ≤ ∑ k, wl2 W a b h * wl2 W a b (G k) :=
        Finset.sum_le_sum fun k _ => integral_W_abs_mul_le_of_ii hab hW0 hh (hG k) (iH k)
    _ = wl2 W a b h * ∑ k, wl2 W a b (G k) := (Finset.mul_sum _ _ _).symm

section D2

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : EIC} {w : ℝ → ℝ}

theorem pairD2_sumE (hW : NumEIW S C) (hA : EIArith C) (hr : EIReg D B w) {p q : ℝ} (hp : xIR0 ≤ p)
    (hpq : p ≤ q) (hq : q ≤ xOR1) {F : ℝ → ℝ} {n : ℕ} (G : Fin n → ℝ → ℝ) (E : Finset ℝ)
    (hG : ∀ k, IntervalIntegrable (fun x => wW x * G k x ^ 2) volume p q)
    (hG0 : ∀ k, ∀ x ∈ Icc p q, 0 ≤ G k x) (hpt : ∀ x ∈ Icc p q, x ∉ E → |F x| ≤ ∑ k, G k x) :
    ∫ x in p..q, wW x * D2v w x * F x ≤ DV C (normsOf S w) * ∑ k, wl2 wW p q (G k) := by
  have h := pair_le_sumE hpq G E continuous_wW.continuousOn (fun x _ => wW_pos x) (ii_D2v_sq_zone hr hp hpq hq)
    hG hG0 hpt
  have hz : wl2 wW p q (D2v w) ≤ wl2 wW xIR0 xOR1 (D2v w) :=
    wl2_mono_interval hp hpq hq EI.wW_nonneg' (ii_D2v_sq hr)
  exact h.trans (mul_le_mul_of_nonneg_right (hz.trans (wl2_D2v_le hW hA hr))
    (Finset.sum_nonneg fun k _ => wl2_nonneg _ _ _ _))

theorem pairD2_rhoE (hW : NumEIW S C) (hA : EIArith C) (hr : EIReg D B w) {p q : ℝ} (hp : xIR0 ≤ p)
    (hpq : p ≤ q) (hq : q ≤ xOR1) {F G : ℝ → ℝ} (E : Finset ℝ) (hGc : ContinuousOn G (Icc p q))
    (hG0 : ∀ x ∈ Icc p q, 0 ≤ G x) (hpt : ∀ x ∈ Icc p q, x ∉ E → √(wW x) * |F x| ≤ √(rho x) * G x) :
    ∫ x in p..q, wW x * D2v w x * F x ≤ DV C (normsOf S w) * wl2 rho p q G := by
  set G' : ℝ → ℝ := fun x => √(rho x) * G x / √(wW x) with hG'
  have hsW : ∀ x, 0 < √(wW x) := fun x => Real.sqrt_pos.2 (wW_pos x)
  have e2 : ∀ x, wW x * G' x ^ 2 = rho x * G x ^ 2 := by
    intro x
    simp only [hG']
    rw [div_pow, mul_pow, Real.sq_sqrt (wW_pos x).le, Real.sq_sqrt (rho_pos x).le]
    field_simp [(wW_pos x).ne']
  have cG' : ContinuousOn G' (Icc p q) :=
    ((EI.continuous_rhoL0.continuousOn.sqrt).mul hGc).div continuous_wW.continuousOn.sqrt
      (fun x _ => (hsW x).ne')
  have h := pairD2_sumE hW hA hr hp hpq hq (n := 1) (F := F) (fun _ => G') E
    (fun _ => ii_W_sq_of_continuousOn hpq continuous_wW.continuousOn cG')
    (fun _ x hx => div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hG0 x hx)) (hsW x).le)
    (fun x hx hxE => by
      simp only [Finset.univ_unique, Finset.sum_singleton, hG']
      rw [le_div_iff₀ (hsW x), mul_comm]; exact hpt x hx hxE)
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  have e : wl2 wW p q G' = wl2 rho p q G := by
    unfold wl2; congr 1
    exact intervalIntegral.integral_congr fun x _ => e2 x
  rwa [e] at h

end D2

/-! ### The majorant of the 12-monomial form -/

theorem abs_lin_le {a b w2 Da Db s : ℝ} (ha : |a| ≤ Da) (hb : |b| ≤ Db) (hs : |w2| ≤ s) :
    |a + b * w2| ≤ Da + Db * s := by
  have hDb : 0 ≤ Db := (abs_nonneg _).trans hb
  calc |a + b * w2| ≤ |a| + |b| * |w2| := by rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ Da + Db * s := add_le_add ha (mul_le_mul hb hs (abs_nonneg _) hDb)

theorem abs_NlowD_core {w0 w1 w2 w3 w4 c1 a1 b1 c2 a2 b2 c3 a3 b3 c4 a4 b4 c5 a5 b5 A E : ℝ}
    {D1 Da1 Db1 D2 Da2 Db2 D3 Da3 Db3 D4 Da4 Db4 D5 Da5 Db5 Ab B0b B1b s : ℝ}
    (h1 : |c1| ≤ D1) (h1a : |a1| ≤ Da1) (h1b : |b1| ≤ Db1) (h2 : |c2| ≤ D2) (h2a : |a2| ≤ Da2) (h2b : |b2| ≤ Db2)
    (h3 : |c3| ≤ D3) (h3a : |a3| ≤ Da3) (h3b : |b3| ≤ Db3) (h4 : |c4| ≤ D4) (h4a : |a4| ≤ Da4) (h4b : |b4| ≤ Db4)
    (h5 : |c5| ≤ D5) (h5a : |a5| ≤ Da5) (h5b : |b5| ≤ Db5) (hA : |A| ≤ Ab)
    (hE : |E| ≤ B0b * |w0| + B1b * |w1|) (hs : |w2| ≤ s) :
    |(a1 + b1 * w2) * w3 + c1 * w4 + ((a2 + b2 * w2) * w2 + c2 * w3)
        + ((a3 + b3 * w2) * w2 ^ 2 + c3 * (2 * w2 * w3))
        + ((a4 + b4 * w2) * (w2 * w3) + c4 * (w3 * w3 + w2 * w4))
        + ((a5 + b5 * w2) * w2 ^ 3 + c5 * (3 * w2 ^ 2 * w3)) + (A * w2 + E)|
      ≤ D1 * |w4| + (Da1 + Db1 * s + D2) * |w3| + (Da2 + Db2 * s) * |w2| + 2 * D3 * s * |w3|
        + (Da3 + Db3 * s) * s * |w2| + (Da4 + Db4 * s) * s * |w3| + 3 * D5 * s ^ 2 * |w3|
        + (Da5 + Db5 * s) * s ^ 2 * |w2| + Ab * |w2| + (B0b * |w0| + B1b * |w1|)
        + D4 * (|w3| * |w3| + |w2| * |w4|) := by
  have s0 : 0 ≤ s := (abs_nonneg _).trans hs
  have e2 := abs_nonneg w2; have e3 := abs_nonneg w3; have e4 := abs_nonneg w4
  have l1 := abs_lin_le h1a h1b hs; have l2 := abs_lin_le h2a h2b hs; have l3 := abs_lin_le h3a h3b hs
  have l4 := abs_lin_le h4a h4b hs; have l5 := abs_lin_le h5a h5b hs
  have q2 : |w2| * |w2| ≤ s * |w2| := mul_le_mul_of_nonneg_right hs e2
  have q22 : |w2| * |w2| ≤ s ^ 2 := by
    have := mul_le_mul hs hs e2 s0; rw [sq]; exact this
  have q3 : |w2| * |w2| * |w2| ≤ s ^ 2 * |w2| := mul_le_mul_of_nonneg_right q22 e2
  have L1 : 0 ≤ Da1 + Db1 * s := (abs_nonneg _).trans l1
  have L3 : 0 ≤ Da3 + Db3 * s := (abs_nonneg _).trans l3
  have L4 : 0 ≤ Da4 + Db4 * s := (abs_nonneg _).trans l4
  have L5 : 0 ≤ Da5 + Db5 * s := (abs_nonneg _).trans l5
  have D10 : 0 ≤ D1 := (abs_nonneg _).trans h1
  have D20 : 0 ≤ D2 := (abs_nonneg _).trans h2
  have D30 : 0 ≤ D3 := (abs_nonneg _).trans h3
  have D40 : 0 ≤ D4 := (abs_nonneg _).trans h4
  have D50 : 0 ≤ D5 := (abs_nonneg _).trans h5
  have X1 : |(a1 + b1 * w2) * w3 + c1 * w4| ≤ (Da1 + Db1 * s) * |w3| + D1 * |w4| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · exact mul_le_mul_of_nonneg_right l1 e3
    · exact mul_le_mul_of_nonneg_right h1 e4
  have X2 : |(a2 + b2 * w2) * w2 + c2 * w3| ≤ (Da2 + Db2 * s) * |w2| + D2 * |w3| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · exact mul_le_mul_of_nonneg_right l2 e2
    · exact mul_le_mul_of_nonneg_right h2 e3
  have X3 : |(a3 + b3 * w2) * w2 ^ 2 + c3 * (2 * w2 * w3)| ≤ (Da3 + Db3 * s) * s * |w2| + 2 * D3 * s * |w3| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_pow, sq, mul_assoc]
      exact mul_le_mul l3 q2 (mul_nonneg e2 e2) L3
    · rw [abs_mul, abs_mul, abs_mul, abs_two]
      calc |c3| * (2 * |w2| * |w3|) ≤ D3 * (2 * s * |w3|) := by
            refine mul_le_mul h3 ?_ (by positivity) D30
            have := mul_le_mul_of_nonneg_right hs e3
            linarith
        _ = 2 * D3 * s * |w3| := by ring
  have X4 : |(a4 + b4 * w2) * (w2 * w3) + c4 * (w3 * w3 + w2 * w4)|
      ≤ (Da4 + Db4 * s) * s * |w3| + D4 * (|w3| * |w3| + |w2| * |w4|) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, mul_assoc]
      exact mul_le_mul l4 (mul_le_mul_of_nonneg_right hs e3) (mul_nonneg e2 e3) L4
    · rw [abs_mul]
      refine mul_le_mul h4 ?_ (abs_nonneg _) D40
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
  have X5 : |(a5 + b5 * w2) * w2 ^ 3 + c5 * (3 * w2 ^ 2 * w3)| ≤ (Da5 + Db5 * s) * s ^ 2 * |w2| + 3 * D5 * s ^ 2 * |w3| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_pow, mul_assoc]
      have : |w2| ^ 3 ≤ s ^ 2 * |w2| := by
        calc |w2| ^ 3 = |w2| * |w2| * |w2| := by ring
          _ ≤ s ^ 2 * |w2| := q3
      exact mul_le_mul l5 this (by positivity) L5
    · rw [abs_mul, abs_mul, abs_mul, abs_pow]
      have h3' : |(3 : ℝ)| = 3 := abs_of_pos (by norm_num)
      rw [h3']
      calc |c5| * (3 * |w2| ^ 2 * |w3|) ≤ D5 * (3 * s ^ 2 * |w3|) := by
            refine mul_le_mul h5 ?_ (by positivity) D50
            have : |w2| ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ e2 hs 2
            have := mul_le_mul_of_nonneg_right this e3
            linarith
        _ = 3 * D5 * s ^ 2 * |w3| := by ring
  have X6 : |A * w2 + E| ≤ Ab * |w2| + (B0b * |w0| + B1b * |w1|) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ hE)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hA e2
  have tri := EI.abs_add6 ((a1 + b1 * w2) * w3 + c1 * w4) ((a2 + b2 * w2) * w2 + c2 * w3)
    ((a3 + b3 * w2) * w2 ^ 2 + c3 * (2 * w2 * w3)) ((a4 + b4 * w2) * (w2 * w3) + c4 * (w3 * w3 + w2 * w4))
    ((a5 + b5 * w2) * w2 ^ 3 + c5 * (3 * w2 ^ 2 * w3)) (A * w2 + E)
  linarith

/-! ### (I8) -/

/-- **(I8)** (`ei:133`): `‖v″²‖_W ≤ σ(3‖v‴‖_W + Ψ₁‖v″‖_W)` for `|v′| ≤ σ`, `0 ≤ ψ′ ≤ Ψ₁`, `v″ = 0` at both ends. -/
theorem I8 {a b σ Ψ1 : ℝ} (hab : a ≤ b) {W P1 P2 v1 v2 v3 : ℝ → ℝ} (hW : WJet2 a b W P1 P2)
    (c1 : ContinuousOn v1 (Icc a b)) (c2 : ContinuousOn v2 (Icc a b)) (c3 : ContinuousOn v3 (Icc a b))
    (d1 : ∀ x ∈ Ioo a b, HasDerivAt v1 (v2 x) x) (d2 : ∀ x ∈ Ioo a b, HasDerivAt v2 (v3 x) x)
    (h2a : v2 a = 0) (h2b : v2 b = 0) (hσ : ∀ x ∈ Icc a b, |v1 x| ≤ σ)
    (hP : ∀ x ∈ Icc a b, 0 ≤ P1 x ∧ P1 x ≤ Ψ1) :
    wl2 W a b (fun x => v2 x ^ 2) ≤ σ * (3 * wl2 W a b v3 + Ψ1 * wl2 W a b v2) := by
  have cW := hW.cW; have cP := hW.p1.c
  have hW0 : ∀ x ∈ Icc a b, 0 ≤ W x := fun x hx => (hW.pos x hx).le
  have σ0 : 0 ≤ σ := (abs_nonneg _).trans (hσ a ⟨le_rfl, hab⟩)
  have Ψ0 : 0 ≤ Ψ1 := (hP a ⟨le_rfl, hab⟩).1.trans (hP a ⟨le_rfl, hab⟩).2
  have ii : ∀ {h : ℝ → ℝ}, ContinuousOn h (Icc a b) → IntervalIntegrable h volume a b :=
    fun hh => hh.intervalIntegrable_of_Icc hab
  -- the identity
  have hid : ∫ x in a..b, W x * v2 x ^ 4
      = ∫ x in a..b, W x * v2 x ^ 2 * (P1 x * v2 x * v1 x - 3 * v3 x * v1 x) := by
    refine integral_eq_of_flux hab ∅ (R := fun x => W x * v2 x ^ 3 * v1 x) (by fun_prop)
      (by simp [h2a]) (by simp [h2b]) ?_ (ii (by fun_prop)) (ii (by fun_prop))
    intro x hx _
    refine (((hW.dW x hx).mul ((d2 x hx).pow 3)).mul (d1 x hx)).congr_deriv ?_
    simp only [Pi.pow_apply, Pi.mul_apply, Nat.cast_ofNat]
    ring
  set X := wl2 W a b (fun x => v2 x ^ 2)
  have hX0 : 0 ≤ X := wl2_nonneg _ _ _ _
  have hX2 : X ^ 2 = ∫ x in a..b, W x * v2 x ^ 4 := by
    rw [wl2_sq hab hW0]; congr 1; funext x; ring
  -- the right side
  have hRHS : ∫ x in a..b, W x * v2 x ^ 2 * (P1 x * v2 x * v1 x - 3 * v3 x * v1 x)
      ≤ σ * (3 * (X * wl2 W a b v3) + Ψ1 * (X * wl2 W a b v2)) := by
    have k1 := integral_W_coef_mul_le (κ := fun x => P1 x * v1 x) (f := fun x => v2 x ^ 2) (g := v2) hab hW0 cW
      (cP.mul c1) (c2.pow 2) c2 (K := Ψ1 * σ) (fun x hx => by
        rw [abs_mul, abs_of_nonneg (hP x hx).1]
        exact mul_le_mul (hP x hx).2 (hσ x hx) (abs_nonneg _) Ψ0)
    have k2 := integral_W_coef_mul_le (κ := fun x => -(3 * v1 x)) (f := fun x => v2 x ^ 2) (g := v3) hab hW0 cW
      ((c1.const_smul (3 : ℝ)).neg) (c2.pow 2) c3 (K := 3 * σ) (fun x hx => by
        rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        exact mul_le_mul_of_nonneg_left (hσ x hx) (by norm_num))
    have e : (∫ x in a..b, W x * v2 x ^ 2 * (P1 x * v2 x * v1 x - 3 * v3 x * v1 x))
        = (∫ x in a..b, W x * (P1 x * v1 x) * v2 x ^ 2 * v2 x)
          + ∫ x in a..b, W x * (-(3 * v1 x)) * v2 x ^ 2 * v3 x := by
      rw [← intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop))]
      refine intervalIntegral.integral_congr fun x _ => ?_
      ring
    rw [e]
    have : (Ψ1 * σ) * (X * wl2 W a b v2) + (3 * σ) * (X * wl2 W a b v3)
        = σ * (3 * (X * wl2 W a b v3) + Ψ1 * (X * wl2 W a b v2)) := by ring
    linarith
  rw [hid] at hX2
  have hRHS' : X ^ 2 ≤ X * (σ * (3 * wl2 W a b v3 + Ψ1 * wl2 W a b v2)) := by
    rw [hX2]; refine hRHS.trans (le_of_eq ?_); ring
  rcases eq_or_lt_of_le hX0 with h0 | hpos
  · rw [← h0]
    exact mul_nonneg σ0 (add_nonneg (mul_nonneg (by norm_num) (wl2_nonneg _ _ _ _))
      (mul_nonneg Ψ0 (wl2_nonneg _ _ _ _)))
  · have := le_of_mul_le_mul_left (by nlinarith : X * X ≤ X * (σ * (3 * wl2 W a b v3 + Ψ1 * wl2 W a b v2))) hpos
    exact this

/-- info: 'CWFlow.Hairclip.EI2.pair_le_sumE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pair_le_sumE
/-- info: 'CWFlow.Hairclip.EI2.abs_NlowD_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abs_NlowD_core
/-- info: 'CWFlow.Hairclip.EI2.I8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms I8

end CWFlow.Hairclip.EI2
