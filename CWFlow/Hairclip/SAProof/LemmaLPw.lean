import CWFlow.Hairclip.Prelude

/-!
# D1_PW0 (G2 F-1): Lemma A:lem:L (ii) with a **piecewise-constant** Young parameter

Records `writeup/lean_wp/D1_PW0/`. New file; `SAProof/LemmaL.lean` (one constant `c`) is unchanged.

Text `lemmaU/bulk/fix27_texts_v44/lemmaS_A_v44.tex:165–171`. Review `lean_wp/G2_D1/REVIEW_G2.md` F-1: the level-0
proof needs a region-dependent `c(s)` (`3/2·a_r` on the ramp, `11/20·a_c` on the core, the segment and `O` values),
the flux identity being the same.

* `lemmaL_flux`: for `Ξ, Ỹ` with `ΞỸ`, `(ΞỸ)′` vanishing at both ends,
  `∫ ΞỸ z₁² = ∫ (−ΞỸ z₀z₂ + ½(ΞỸ)″ z₀²)` (exact; the flux `R = ΞỸz₀z₁ − ½(ΞỸ)′z₀²`).
* `lemmaL_piece`: on one piece `[p, q]`, Young with a constant `c > 0`:
  `∫ (−ΞỸz₀z₂ + ½(ΞỸ)″z₀²) ≤ c ∫ Ξz₂² + ∫ K_c z₀²`, `K_c = ΞỸ²/(4c) + Ỹ|Ξ″|/2 + |Ỹ′||Ξ′| + Ξ|Ỹ″|/2`.
* `lemmaL_interp_pw`: a partition `P 0 ≤ P 1 ≤ … ≤ P n` of `[a, b]` with constants `c k > 0` on `[P k, P (k+1)]`:
  `∫_a^b ΞỸz₁² ≤ Σ_k (c k ∫_{P k}^{P (k+1)} Ξz₂² + ∫_{P k}^{P (k+1)} K_{c k} z₀²)`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA

/-- The Lemma L(ii) weight of `z₀²` with Young constant `c` (multiplied-out form). -/
def lemmaLK (c : ℝ) (Ξ Ξ1 Ξ2 Y Y1 Y2 : ℝ → ℝ) (x : ℝ) : ℝ :=
  Ξ x * Y x ^ 2 / (4 * c) + Y x * |Ξ2 x| / 2 + |Y1 x| * |Ξ1 x| + Ξ x * |Y2 x| / 2

/-- The flux integrand `−ΞỸz₀z₂ + ½(ΞỸ)″z₀²`. -/
def lemmaLR (Ξ Ξ1 Ξ2 Y Y1 Y2 z0 z2 : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(Ξ x * Y x * z0 x * z2 x) + 1 / 2 * (Ξ2 x * Y x + 2 * (Ξ1 x * Y1 x) + Ξ x * Y2 x) * z0 x ^ 2

theorem lemmaLR_continuousOn {Ξ Ξ1 Ξ2 Y Y1 Y2 z0 z2 : ℝ → ℝ} {I : Set ℝ}
    (cΞ : ContinuousOn Ξ I) (cΞ1 : ContinuousOn Ξ1 I) (cΞ2 : ContinuousOn Ξ2 I)
    (cY : ContinuousOn Y I) (cY1 : ContinuousOn Y1 I) (cY2 : ContinuousOn Y2 I)
    (cz0 : ContinuousOn z0 I) (cz2 : ContinuousOn z2 I) :
    ContinuousOn (lemmaLR Ξ Ξ1 Ξ2 Y Y1 Y2 z0 z2) I := by
  unfold lemmaLR
  exact ((((cΞ.mul cY).mul cz0).mul cz2).neg).add
    ((continuousOn_const.mul (((cΞ2.mul cY).add (continuousOn_const.mul (cΞ1.mul cY1))).add (cΞ.mul cY2))).mul
      (cz0.pow 2))

/-- **The flux identity of Lemma L(ii)** (no Young step). -/
theorem lemmaL_flux {Ξ Ξ1 Ξ2 Y Y1 Y2 z0 z1 z2 : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (cΞ : ContinuousOn Ξ (Icc a b)) (cΞ1 : ContinuousOn Ξ1 (Icc a b)) (cΞ2 : ContinuousOn Ξ2 (Icc a b))
    (cY : ContinuousOn Y (Icc a b)) (cY1 : ContinuousOn Y1 (Icc a b)) (cY2 : ContinuousOn Y2 (Icc a b))
    (cz0 : ContinuousOn z0 (Icc a b)) (cz1 : ContinuousOn z1 (Icc a b)) (cz2 : ContinuousOn z2 (Icc a b))
    (dΞ : ∀ x ∈ Ioo a b, HasDerivAt Ξ (Ξ1 x) x) (dΞ1 : ∀ x ∈ Ioo a b, HasDerivAt Ξ1 (Ξ2 x) x)
    (dY : ∀ x ∈ Ioo a b, HasDerivAt Y (Y1 x) x) (dY1 : ∀ x ∈ Ioo a b, HasDerivAt Y1 (Y2 x) x)
    (dz0 : ∀ x ∈ Ioo a b, HasDerivAt z0 (z1 x) x) (dz1 : ∀ x ∈ Ioo a b, HasDerivAt z1 (z2 x) x)
    (hPa : Ξ a * Y a = 0) (hPb : Ξ b * Y b = 0)
    (hQa : Ξ1 a * Y a + Ξ a * Y1 a = 0) (hQb : Ξ1 b * Y b + Ξ b * Y1 b = 0) :
    (∫ x in a..b, Ξ x * Y x * z1 x ^ 2) = ∫ x in a..b, lemmaLR Ξ Ξ1 Ξ2 Y Y1 Y2 z0 z2 x := by
  set R : ℝ → ℝ := fun x => Ξ x * Y x * z0 x * z1 x - 1 / 2 * (Ξ1 x * Y x + Ξ x * Y1 x) * z0 x ^ 2
  set R' : ℝ → ℝ := fun x => Ξ x * Y x * z1 x ^ 2 + Ξ x * Y x * z0 x * z2 x
    - 1 / 2 * (Ξ2 x * Y x + 2 * (Ξ1 x * Y1 x) + Ξ x * Y2 x) * z0 x ^ 2
  have hRd : ∀ x ∈ Ioo a b, HasDerivAt R (R' x) x := by
    intro x hx
    have h := ((((dΞ x hx).mul (dY x hx)).mul (dz0 x hx)).mul (dz1 x hx)).sub
      ((((dΞ1 x hx).mul (dY x hx)).add ((dΞ x hx).mul (dY1 x hx))).const_mul (1 / 2) |>.mul ((dz0 x hx).pow 2))
    refine h.congr_deriv ?_
    simp only [R', Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hRc : ContinuousOn R (Icc a b) := by
    simp only [R]; exact (((cΞ.mul cY).mul cz0).mul cz1).sub
      ((continuousOn_const.mul ((cΞ1.mul cY).add (cΞ.mul cY1))).mul (cz0.pow 2))
  have hR'c : ContinuousOn R' (Icc a b) := by
    simp only [R']
    exact (((cΞ.mul cY).mul (cz1.pow 2)).add (((cΞ.mul cY).mul cz0).mul cz2)).sub
      ((continuousOn_const.mul (((cΞ2.mul cY).add (continuousOn_const.mul (cΞ1.mul cY1))).add (cΞ.mul cY2))).mul
        (cz0.pow 2))
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le hab hRc hRd (hR'c.intervalIntegrable_of_Icc hab)
  have hR0 : R b - R a = 0 := by
    simp only [R]
    rw [hPa, hPb, hQa, hQb]; ring
  rw [hR0] at hFTC
  have i1 : IntervalIntegrable (fun x => Ξ x * Y x * z1 x ^ 2) volume a b :=
    ((cΞ.mul cY).mul (cz1.pow 2)).intervalIntegrable_of_Icc hab
  have iL : IntervalIntegrable (lemmaLR Ξ Ξ1 Ξ2 Y Y1 Y2 z0 z2) volume a b :=
    (lemmaLR_continuousOn cΞ cΞ1 cΞ2 cY cY1 cY2 cz0 cz2).intervalIntegrable_of_Icc hab
  have e : R' = fun x => Ξ x * Y x * z1 x ^ 2 - lemmaLR Ξ Ξ1 Ξ2 Y Y1 Y2 z0 z2 x := by
    funext x; simp only [R', lemmaLR]; ring
  rw [e, intervalIntegral.integral_sub i1 iL] at hFTC
  linarith

/-- **Lemma L(ii), one piece** (pointwise Young with the constant `c` of that piece). -/
theorem lemmaL_piece {Ξ Ξ1 Ξ2 Y Y1 Y2 z0 z2 : ℝ → ℝ} {p q c : ℝ} (hpq : p ≤ q) (hc : 0 < c)
    (cΞ : ContinuousOn Ξ (Icc p q)) (cΞ1 : ContinuousOn Ξ1 (Icc p q)) (cΞ2 : ContinuousOn Ξ2 (Icc p q))
    (cY : ContinuousOn Y (Icc p q)) (cY1 : ContinuousOn Y1 (Icc p q)) (cY2 : ContinuousOn Y2 (Icc p q))
    (cz0 : ContinuousOn z0 (Icc p q)) (cz2 : ContinuousOn z2 (Icc p q))
    (hΞ0 : ∀ x ∈ Icc p q, 0 ≤ Ξ x) (hY0 : ∀ x ∈ Icc p q, 0 ≤ Y x) :
    (∫ x in p..q, lemmaLR Ξ Ξ1 Ξ2 Y Y1 Y2 z0 z2 x)
      ≤ c * (∫ x in p..q, Ξ x * z2 x ^ 2) + ∫ x in p..q, lemmaLK c Ξ Ξ1 Ξ2 Y Y1 Y2 x * z0 x ^ 2 := by
  have hKc : ContinuousOn (lemmaLK c Ξ Ξ1 Ξ2 Y Y1 Y2) (Icc p q) := by
    unfold lemmaLK
    exact (((((cΞ.mul (cY.pow 2)).div_const _)).add ((cY.mul cΞ2.abs).div_const _)).add
      (cY1.abs.mul cΞ1.abs)).add ((cΞ.mul cY2.abs).div_const _)
  have hpt : ∀ x ∈ Icc p q, lemmaLR Ξ Ξ1 Ξ2 Y Y1 Y2 z0 z2 x
      ≤ c * (Ξ x * z2 x ^ 2) + lemmaLK c Ξ Ξ1 Ξ2 Y Y1 Y2 x * z0 x ^ 2 := by
    intro x hx
    have hΞ := hΞ0 x hx; have hY := hY0 x hx
    have hy : -(Ξ x * Y x * z0 x * z2 x) ≤ c * (Ξ x * z2 x ^ 2) + Ξ x * Y x ^ 2 / (4 * c) * z0 x ^ 2 := by
      have h1 : 0 ≤ Ξ x * (2 * c * z2 x + Y x * z0 x) ^ 2 / (4 * c) := by positivity
      have e : c * (Ξ x * z2 x ^ 2) + Ξ x * Y x ^ 2 / (4 * c) * z0 x ^ 2 + Ξ x * Y x * z0 x * z2 x
          = Ξ x * (2 * c * z2 x + Y x * z0 x) ^ 2 / (4 * c) := by field_simp; ring
      linarith
    have hp : 1 / 2 * (Ξ2 x * Y x + 2 * (Ξ1 x * Y1 x) + Ξ x * Y2 x)
        ≤ Y x * |Ξ2 x| / 2 + |Y1 x| * |Ξ1 x| + Ξ x * |Y2 x| / 2 := by
      have k1 : Ξ2 x * Y x ≤ Y x * |Ξ2 x| := by nlinarith [le_abs_self (Ξ2 x)]
      have k2 : Ξ1 x * Y1 x ≤ |Y1 x| * |Ξ1 x| := by
        rw [← abs_mul, mul_comm]; exact le_abs_self _
      have k3 : Ξ x * Y2 x ≤ Ξ x * |Y2 x| := mul_le_mul_of_nonneg_left (le_abs_self _) hΞ
      linarith
    have hp2 := mul_le_mul_of_nonneg_right hp (sq_nonneg (z0 x))
    simp only [lemmaLR, lemmaLK]
    nlinarith
  have iL : IntervalIntegrable (lemmaLR Ξ Ξ1 Ξ2 Y Y1 Y2 z0 z2) volume p q :=
    (lemmaLR_continuousOn cΞ cΞ1 cΞ2 cY cY1 cY2 cz0 cz2).intervalIntegrable_of_Icc hpq
  have iA : IntervalIntegrable (fun x => c * (Ξ x * z2 x ^ 2)) volume p q :=
    ((continuousOn_const.mul (cΞ.mul (cz2.pow 2)))).intervalIntegrable_of_Icc hpq
  have iB : IntervalIntegrable (fun x => lemmaLK c Ξ Ξ1 Ξ2 Y Y1 Y2 x * z0 x ^ 2) volume p q :=
    (hKc.mul (cz0.pow 2)).intervalIntegrable_of_Icc hpq
  have h := intervalIntegral.integral_mono_on hpq iL (iA.add iB) hpt
  rw [intervalIntegral.integral_add iA iB, intervalIntegral.integral_const_mul] at h
  exact h

/-- **Lemma L(ii) with a piecewise-constant Young parameter** (G2 F-1). `P : ℕ → ℝ` is a monotone partition of
`[a, b] = [P 0, P n]`; on `[P k, P (k+1)]` the Young constant is `c k > 0`. -/
theorem lemmaL_interp_pw {Ξ Ξ1 Ξ2 Y Y1 Y2 z0 z1 z2 : ℝ → ℝ} {P c : ℕ → ℝ} {n : ℕ}
    (hP : ∀ k < n, P k ≤ P (k + 1)) (hc : ∀ k < n, 0 < c k)
    (cΞ : ContinuousOn Ξ (Icc (P 0) (P n))) (cΞ1 : ContinuousOn Ξ1 (Icc (P 0) (P n)))
    (cΞ2 : ContinuousOn Ξ2 (Icc (P 0) (P n)))
    (cY : ContinuousOn Y (Icc (P 0) (P n))) (cY1 : ContinuousOn Y1 (Icc (P 0) (P n)))
    (cY2 : ContinuousOn Y2 (Icc (P 0) (P n)))
    (cz0 : ContinuousOn z0 (Icc (P 0) (P n))) (cz1 : ContinuousOn z1 (Icc (P 0) (P n)))
    (cz2 : ContinuousOn z2 (Icc (P 0) (P n)))
    (dΞ : ∀ x ∈ Ioo (P 0) (P n), HasDerivAt Ξ (Ξ1 x) x) (dΞ1 : ∀ x ∈ Ioo (P 0) (P n), HasDerivAt Ξ1 (Ξ2 x) x)
    (dY : ∀ x ∈ Ioo (P 0) (P n), HasDerivAt Y (Y1 x) x) (dY1 : ∀ x ∈ Ioo (P 0) (P n), HasDerivAt Y1 (Y2 x) x)
    (dz0 : ∀ x ∈ Ioo (P 0) (P n), HasDerivAt z0 (z1 x) x) (dz1 : ∀ x ∈ Ioo (P 0) (P n), HasDerivAt z1 (z2 x) x)
    (hΞ0 : ∀ x ∈ Icc (P 0) (P n), 0 ≤ Ξ x) (hY0 : ∀ x ∈ Icc (P 0) (P n), 0 ≤ Y x)
    (hPa : Ξ (P 0) * Y (P 0) = 0) (hPb : Ξ (P n) * Y (P n) = 0)
    (hQa : Ξ1 (P 0) * Y (P 0) + Ξ (P 0) * Y1 (P 0) = 0) (hQb : Ξ1 (P n) * Y (P n) + Ξ (P n) * Y1 (P n) = 0) :
    (∫ x in P 0..P n, Ξ x * Y x * z1 x ^ 2)
      ≤ ∑ k ∈ Finset.range n, (c k * (∫ x in P k..P (k + 1), Ξ x * z2 x ^ 2)
        + ∫ x in P k..P (k + 1), lemmaLK (c k) Ξ Ξ1 Ξ2 Y Y1 Y2 x * z0 x ^ 2) := by
  have hmono : ∀ i j, i ≤ j → j ≤ n → P i ≤ P j := by
    intro i j hij hjn
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact (ih (by omega)).trans (hP m (by omega))
  have hab : P 0 ≤ P n := hmono 0 n (Nat.zero_le n) le_rfl
  have hsub : ∀ k < n, Icc (P k) (P (k + 1)) ⊆ Icc (P 0) (P n) := fun k hk =>
    Icc_subset_Icc (hmono 0 k (Nat.zero_le k) hk.le) (hmono (k + 1) n (by omega) le_rfl)
  rw [lemmaL_flux hab cΞ cΞ1 cΞ2 cY cY1 cY2 cz0 cz1 cz2 dΞ dΞ1 dY dY1 dz0 dz1 hPa hPb hQa hQb]
  have hcL := lemmaLR_continuousOn cΞ cΞ1 cΞ2 cY cY1 cY2 cz0 cz2
  rw [← intervalIntegral.sum_integral_adjacent_intervals (fun k hk =>
    (hcL.mono (hsub k hk)).intervalIntegrable_of_Icc (hP k hk))]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  have hs := hsub k hk'
  exact lemmaL_piece (hP k hk') (hc k hk') (cΞ.mono hs) (cΞ1.mono hs) (cΞ2.mono hs) (cY.mono hs) (cY1.mono hs)
    (cY2.mono hs) (cz0.mono hs) (cz2.mono hs) (fun x hx => hΞ0 x (hs hx)) (fun x hx => hY0 x (hs hx))

/-- info: 'CWFlow.Hairclip.Step3.SA.lemmaL_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lemmaL_flux
/-- info: 'CWFlow.Hairclip.Step3.SA.lemmaL_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lemmaL_piece
/-- info: 'CWFlow.Hairclip.Step3.SA.lemmaL_interp_pw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lemmaL_interp_pw

end CWFlow.Hairclip.Step3.SA
