import CWFlow.Hairclip.SAD1.PW1Ytil
import CWFlow.Hairclip.SAD1.PW1Spec

/-!
# D1_L1: Lemma L(ii) at level 1 (`z₁, z₂, z₃`) with the piecewise Young constants, and the level-1 densities

Records `writeup/lean_wp/D1_L1/`. New file.

* `cp1`: the Young constants per piece `[14, 28, 40, 50, 60, 175, 250, 350, 700]`: `3/2·a_r` (ramp), `9/20·a_c` (core,
  chain `Bc = 9/20`), `15349/40000·a_s` (segments `(60, 250]`, chain `seg.check.bc`), `bcM·a_s` on `[250, 350]`
  (`bcM = 73/200`, below the budget `2 − (U_s + U^{L4}_mix)/a_s − 1.25a_c/a_s = 0.36540…`), `724999/500000·a_o` (`O`,
  d1_tree `bc_lean_mode 1/O`).
* `lemmaL_app1`: `∫ Θ Ỹ₁ z₂² ≤ Σ_k (c_k ∫_k Θ z₃² + ∫_k K_{c_k} z₁²)` (`SAProof.lemmaL_interp_pw` with `z := z₁, z₂, z₃`).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW1

open PW0 (Pp Pp_mono Pp_range lg Th Th1 Th2 Th_nonneg continuous_Th continuous_Th1 continuous_Th2 hasDerivAt_Th
  hasDerivAt_Th1 Th_lo Th_hi aS aO cz dz)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

/-- `B_c` on `[250, 350]` at level 1. -/
def bcM : ℝ := 73 / 200
/-- `B_c` on the segments `(60, 250]` (chain `levels.1.seg.check.bc`). -/
def bcS1 : ℝ := 15349 / 40000
/-- `B_c` on `O` (d1_tree `bc_lean_mode` `1/O`). -/
def bcO1 : ℝ := 724999 / 500000

/-- The Young constants of Lemma L(ii) per piece, level 1. -/
def cp1 : ℕ → ℝ
  | 0 => 3 / 2 * Asm0.aminR
  | 1 => 9 / 20 * ac
  | 2 => 9 / 20 * ac
  | 3 => 9 / 20 * ac
  | 4 => bcS1 * aS
  | 5 => bcS1 * aS
  | 6 => bcM * aS
  | _ => bcO1 * aO

theorem cp1_pos : ∀ k < 8, 0 < cp1 k := by
  intro k hk
  interval_cases k <;> simp only [cp1] <;> norm_num [Asm0.aminR, ac, bcS1, aS, bcM, bcO1, aO]

/-- `ΘỸ₁z₂²`. -/
def fY1 (B : BSData) (τ' τ s : ℝ) : ℝ := Th s * YL s * zJ B τ' τ 2 s ^ 2
/-- `Θ z_k²`. -/
def fT (B : BSData) (τ' τ : ℝ) (k : ℕ) (s : ℝ) : ℝ := Th s * zJ B τ' τ k s ^ 2
/-- The Lemma L weight at `z₁²` (level 1). -/
def fK1 (c : ℝ) (B : BSData) (τ' τ s : ℝ) : ℝ := lemmaLK c Th Th1 Th2 YL YL1 YL2 s * zJ B τ' τ 1 s ^ 2
/-- `Ξ z_k²` (the `E^A_k` integrand). -/
def fW (B : BSData) (τ' τ : ℝ) (k : ℕ) (s : ℝ) : ℝ := wA s * zJ B τ' τ k s ^ 2

section Fixed

variable (h : SAHypT S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ')
include h hlt hτ

/-- **Lemma L(ii) at level 1 with the piecewise Young constants**, expanded. -/
theorem lemmaL_app1 :
    (∫ s in lo..hi, fY1 B τ' τ s)
      ≤ (cp1 0 * (∫ s in Pp 0..Pp 1, fT B τ' τ 3 s) + ∫ s in Pp 0..Pp 1, fK1 (cp1 0) B τ' τ s)
        + (cp1 1 * (∫ s in Pp 1..Pp 2, fT B τ' τ 3 s) + ∫ s in Pp 1..Pp 2, fK1 (cp1 1) B τ' τ s)
        + (cp1 2 * (∫ s in Pp 2..Pp 3, fT B τ' τ 3 s) + ∫ s in Pp 2..Pp 3, fK1 (cp1 2) B τ' τ s)
        + (cp1 3 * (∫ s in Pp 3..Pp 4, fT B τ' τ 3 s) + ∫ s in Pp 3..Pp 4, fK1 (cp1 3) B τ' τ s)
        + (cp1 4 * (∫ s in Pp 4..Pp 5, fT B τ' τ 3 s) + ∫ s in Pp 4..Pp 5, fK1 (cp1 4) B τ' τ s)
        + (cp1 5 * (∫ s in Pp 5..Pp 6, fT B τ' τ 3 s) + ∫ s in Pp 5..Pp 6, fK1 (cp1 5) B τ' τ s)
        + (cp1 6 * (∫ s in Pp 6..Pp 7, fT B τ' τ 3 s) + ∫ s in Pp 6..Pp 7, fK1 (cp1 6) B τ' τ s)
        + (cp1 7 * (∫ s in Pp 7..Pp 8, fT B τ' τ 3 s) + ∫ s in Pp 7..Pp 8, fK1 (cp1 7) B τ' τ s) := by
  have hP0 : Pp 0 = lo := rfl
  have hP8 : Pp 8 = hi := rfl
  have key := lemmaL_interp_pw (Ξ := Th) (Ξ1 := Th1) (Ξ2 := Th2) (Y := YL) (Y1 := YL1) (Y2 := YL2)
    (z0 := zJ B τ' τ 1) (z1 := zJ B τ' τ 2) (z2 := zJ B τ' τ 3) (P := Pp) (c := cp1) (n := 8)
    Pp_mono cp1_pos continuous_Th.continuousOn continuous_Th1.continuousOn continuous_Th2.continuousOn
    continuous_YL.continuousOn continuous_YL1.continuousOn continuous_YL2.continuousOn
    (cz h hlt hτ 1) (cz h hlt hτ 2) (cz h hlt hτ 3)
    (fun x _ => hasDerivAt_Th x) (fun x _ => hasDerivAt_Th1 x) (fun x _ => hasDerivAt_YL x)
    (fun x _ => hasDerivAt_YL1 x) (fun x hx => dz h hlt hτ 1 hx) (fun x hx => dz h hlt hτ 2 hx)
    (fun x _ => Th_nonneg x) (fun x _ => YL_nonneg x)
    (by rw [hP0, Th_lo.1, zero_mul]) (by rw [hP8, Th_hi.1, zero_mul])
    (by rw [hP0, Th_lo.1, Th_lo.2]; ring) (by rw [hP8, Th_hi.1, Th_hi.2]; ring)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at key
  exact key

theorem cont_fY1 {p q : ℝ} (hp : lo ≤ p) (hq : q ≤ hi) : ContinuousOn (fY1 B τ' τ) (Icc p q) :=
  (continuous_Th.continuousOn.mul continuous_YL.continuousOn).mul
    (((cz h hlt hτ 2).mono (Icc_subset_Icc hp hq)).pow 2)

theorem cont_fT (k : ℕ) {p q : ℝ} (hp : lo ≤ p) (hq : q ≤ hi) : ContinuousOn (fT B τ' τ k) (Icc p q) :=
  continuous_Th.continuousOn.mul (((cz h hlt hτ k).mono (Icc_subset_Icc hp hq)).pow 2)

theorem cont_fW (k : ℕ) {p q : ℝ} (hp : lo ≤ p) (hq : q ≤ hi) : ContinuousOn (fW B τ' τ k) (Icc p q) :=
  continuous_wA.continuousOn.mul (((cz h hlt hτ k).mono (Icc_subset_Icc hp hq)).pow 2)

theorem cont_fK1 (c : ℝ) {p q : ℝ} (hp : lo ≤ p) (hq : q ≤ hi) : ContinuousOn (fK1 c B τ' τ) (Icc p q) := by
  have hs : Icc p q ⊆ Icc lo hi := Icc_subset_Icc hp hq
  have c1 := (cz h hlt hτ 1).mono hs
  unfold fK1 lemmaLK
  have := continuous_Th.continuousOn (s := Icc p q); have := continuous_Th1.continuousOn (s := Icc p q)
  have := continuous_Th2.continuousOn (s := Icc p q); have := continuous_YL.continuousOn (s := Icc p q)
  have := continuous_YL1.continuousOn (s := Icc p q); have := continuous_YL2.continuousOn (s := Icc p q)
  fun_prop

end Fixed

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.lemmaL_app1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lemmaL_app1

end CWFlow.Hairclip.Step3.SA.D1.PW1
