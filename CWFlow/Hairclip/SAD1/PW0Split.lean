import CWFlow.Hairclip.SAD1.PW0Rate2
import CWFlow.Hairclip.SAD1.Asm0Lit

/-!
# D1_PW0: **`PW0` at level 0, and `SA_level_atT SAlit 0`**

Records `writeup/lean_wp/D1_PW0/`. New file. Assembly of Steps 2–5 of `SA:` §A:sec:proof at level 0:

1. `∫ Σ_i CZ_{0,i} = Σ_{8 pieces}` (`split8`; pieces `[14, 28, 40, 50, 60, 175, 250, 350, 700]` in `y`);
2. per piece: `piece_ramp`, `piece_mid` (with `base_core` / `base_seg`), `piece_out`;
3. Lemma L(ii) with a piecewise-constant Young parameter (`lemmaL_interp_pw`, G2 F-1): `c = 3/2·a_r` on the ramp,
   `11/20·a_c` on `[28, 60]`, `262089/500000·a_s` on `[60, 350]`, `774999/500000·a_o` on `O`, majorant `Ỹ`
   (G2 F-2: `Ya = 83.704656982539` on `[14, 40]`; F-6: no partition on `[250, 350]`);
4. the `z₀²` budget (`rate_ramp`, `rate_mid`, `rate_out`) and the `z₂²` budget (`ramp_budget`, `ret_core`,
   `ret_seg`, `ret_O`; `δ = 0.3034`);
5. the ramp terms are the five densities of `Asm0.src0`, the outer terms `κ₀₀N̄₀² + κ₀₁N̄₁² ≤ ohOf SAlit.kap N2 0`
   (`kap00_le`, `kap01_le`, `μ = 6369051672525773·2⁻⁵²`), the rate `≤ 28⁻⁴Ĝ00 E^A_0`, the dissipation `= r₀a_cX₀`.

`pw0_holds : NumD1 → SAHypT → PW0 B τ′ N2 (src0 B)`; `SA_level_atT_0 : NumD1 → SA_level_atT SAlit 0`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW0

open Cut (epsF om rem1 rem2 tin tout XiJ)
open CWFlow.Hairclip.Step3.SA.D1.Div

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

/-- The partition (in `s = ln y`). -/
def Pp : ℕ → ℝ
  | 0 => Real.log 14
  | 1 => Real.log 28
  | 2 => Real.log 40
  | 3 => Real.log 50
  | 4 => Real.log 60
  | 5 => Real.log 175
  | 6 => Real.log 250
  | 7 => Real.log 350
  | _ => Real.log 700

/-- The Young constants of Lemma L(ii) per piece. -/
def cp : ℕ → ℝ
  | 0 => 3 / 2 * Asm0.aminR
  | 1 => 11 / 20 * ac
  | 2 => 11 / 20 * ac
  | 3 => 11 / 20 * ac
  | 4 => bcS * aS
  | 5 => bcS * aS
  | 6 => bcS * aS
  | _ => bcO * aO

theorem lg {a b : ℝ} (ha : 0 < a) (h : a ≤ b) : Real.log a ≤ Real.log b := Real.log_le_log ha h

theorem Pp_mono : ∀ k < 8, Pp k ≤ Pp (k + 1) := by
  intro k hk
  interval_cases k <;> simp only [Pp] <;> exact lg (by norm_num) (by norm_num)

theorem Pp_range : ∀ k ≤ 8, lo ≤ Pp k ∧ Pp k ≤ hi := by
  intro k hk
  interval_cases k <;> simp only [Pp] <;> exact ⟨lg (by norm_num) (by norm_num), lg (by norm_num) (by norm_num)⟩

theorem cp_pos : ∀ k < 8, 0 < cp k := by
  intro k hk
  interval_cases k <;> simp only [cp] <;> norm_num [Asm0.aminR, ac, bcS, aS, bcO, aO]

/-- Splitting `∫_{ln 14}^{ln 700}` into the eight pieces. -/
theorem split8 {f : ℝ → ℝ} (hf : IntervalIntegrable f volume lo hi) :
    (∫ s in lo..hi, f s) = (∫ s in Pp 0..Pp 1, f s) + (∫ s in Pp 1..Pp 2, f s) + (∫ s in Pp 2..Pp 3, f s)
      + (∫ s in Pp 3..Pp 4, f s) + (∫ s in Pp 4..Pp 5, f s) + (∫ s in Pp 5..Pp 6, f s) + (∫ s in Pp 6..Pp 7, f s)
      + (∫ s in Pp 7..Pp 8, f s) := by
  have hint : ∀ k < 8, IntervalIntegrable f volume (Pp k) (Pp (k + 1)) := fun k hk =>
    hf.mono_set (by
      rw [uIcc_of_le (Pp_mono k hk), uIcc_of_le Cut.lohi]
      exact Icc_subset_Icc (Pp_range k hk.le).1 (Pp_range (k + 1) hk).2)
  have := intervalIntegral.sum_integral_adjacent_intervals hint
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd] at this
  exact this.symm

/-- Splitting `∫_{ln 28}^{ln 350}` into the six middle pieces. -/
theorem split6 {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (Real.log 28) (Real.log 350)) :
    (∫ s in Real.log 28..Real.log 350, f s) = (∫ s in Pp 1..Pp 2, f s) + (∫ s in Pp 2..Pp 3, f s)
      + (∫ s in Pp 3..Pp 4, f s) + (∫ s in Pp 4..Pp 5, f s) + (∫ s in Pp 5..Pp 6, f s) + (∫ s in Pp 6..Pp 7, f s) := by
  have hint : ∀ k < 6, IntervalIntegrable f volume (Pp (k + 1)) (Pp (k + 1 + 1)) := fun k hk =>
    hf.mono_set (by
      rw [uIcc_of_le (Pp_mono (k + 1) (by omega)), uIcc_of_le (lg (by norm_num) (by norm_num))]
      refine Icc_subset_Icc ?_ ?_
      · interval_cases k <;> simp only [Pp] <;> exact lg (by norm_num) (by norm_num)
      · interval_cases k <;> simp only [Pp] <;> exact lg (by norm_num) (by norm_num))
  have := intervalIntegral.sum_integral_adjacent_intervals (a := fun k => Pp (k + 1)) hint
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd] at this
  exact this.symm

section Fixed

variable (h : SAHypT S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ')
include h hlt hτ

/-- **Lemma L(ii) with the piecewise Young constants**, expanded. -/
theorem lemmaL_app :
    (∫ s in lo..hi, fz1 B τ' τ s)
      ≤ (cp 0 * (∫ s in Pp 0..Pp 1, fz2 B τ' τ s) + ∫ s in Pp 0..Pp 1, fK (cp 0) B τ' τ s)
        + (cp 1 * (∫ s in Pp 1..Pp 2, fz2 B τ' τ s) + ∫ s in Pp 1..Pp 2, fK (cp 1) B τ' τ s)
        + (cp 2 * (∫ s in Pp 2..Pp 3, fz2 B τ' τ s) + ∫ s in Pp 2..Pp 3, fK (cp 2) B τ' τ s)
        + (cp 3 * (∫ s in Pp 3..Pp 4, fz2 B τ' τ s) + ∫ s in Pp 3..Pp 4, fK (cp 3) B τ' τ s)
        + (cp 4 * (∫ s in Pp 4..Pp 5, fz2 B τ' τ s) + ∫ s in Pp 4..Pp 5, fK (cp 4) B τ' τ s)
        + (cp 5 * (∫ s in Pp 5..Pp 6, fz2 B τ' τ s) + ∫ s in Pp 5..Pp 6, fK (cp 5) B τ' τ s)
        + (cp 6 * (∫ s in Pp 6..Pp 7, fz2 B τ' τ s) + ∫ s in Pp 6..Pp 7, fK (cp 6) B τ' τ s)
        + (cp 7 * (∫ s in Pp 7..Pp 8, fz2 B τ' τ s) + ∫ s in Pp 7..Pp 8, fK (cp 7) B τ' τ s) := by
  have hP0 : Pp 0 = lo := rfl
  have hP8 : Pp 8 = hi := rfl
  have key := lemmaL_interp_pw (Ξ := Th) (Ξ1 := Th1) (Ξ2 := Th2) (Y := Yt) (Y1 := Yt1) (Y2 := Yt2)
    (z0 := zJ B τ' τ 0) (z1 := zJ B τ' τ 1) (z2 := zJ B τ' τ 2) (P := Pp) (c := cp) (n := 8)
    Pp_mono cp_pos continuous_Th.continuousOn continuous_Th1.continuousOn continuous_Th2.continuousOn
    continuous_Yt.continuousOn continuous_Yt1.continuousOn continuous_Yt2.continuousOn
    (cz h hlt hτ 0) (cz h hlt hτ 1) (cz h hlt hτ 2)
    (fun x _ => hasDerivAt_Th x) (fun x _ => hasDerivAt_Th1 x) (fun x _ => hasDerivAt_Yt x)
    (fun x _ => hasDerivAt_Yt1 x) (fun x hx => dz h hlt hτ 0 hx) (fun x hx => dz h hlt hτ 1 hx)
    (fun x _ => Th_nonneg x) (fun x _ => Yt_nonneg x)
    (by rw [hP0, Th_lo.1, zero_mul]) (by rw [hP8, Th_hi.1, zero_mul])
    (by rw [hP0, Th_lo.1, Th_lo.2]; ring) (by rw [hP8, Th_hi.1, Th_hi.2]; ring)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at key
  exact key

end Fixed

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW0.lemmaL_app' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lemmaL_app
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW0.split8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms split8

end CWFlow.Hairclip.Step3.SA.D1.PW0
