import CWFlow.Hairclip.SAD1.PW2Ytil
import CWFlow.Hairclip.SAD1.PW1Split
import CWFlow.Hairclip.SAD1.PW2Spec

/-!
# D1_L2 (fork M): Lemma L(ii) at level 2 (`z₂, z₃, z₄`) with the piecewise Young constants

Records `writeup/lean_wp/D1_L2/` (LOG_M.md). New file. Level-2 analogue of `PW1Split.lean`.

* `cp2`: the Young constants per piece `[14, 28, 40, 50, 60, 175, 250, 350, 700]` (units `a_min` of the piece), from the
  d1_tree_L2b model: `137/100·a_r` (ramp, `bc_ramp`), `1688999/10⁶·a_c` (core `[28, 40]`, `bc_core`), `844499/500000·a_c`
  (`[40, 50]` rise zone), `382897/250000·a_c` (`[50, 60]` S33 rise zone), `1523979/10⁶·a_s` (`[60, 175]`, `bc.seg`),
  `761989/500000·a_s` (`[175, 250]`), `641731/500000·a_s` (`[250, 350]`), `724999/500000·a_o` (`O`, `bc.O`).
* `lemmaL_app2`: `∫ Θ Ỹ₂ z₃² ≤ Σ_k (c_k ∫_k Θ z₄² + ∫_k K_{c_k} z₂²)` (`SAProof.lemmaL_interp_pw` with `z := z₂, z₃, z₄`).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW2.M

open PW0 (Pp Pp_mono Pp_range lg Th Th1 Th2 Th_nonneg continuous_Th continuous_Th1 continuous_Th2 hasDerivAt_Th
  hasDerivAt_Th1 Th_lo Th_hi aS aO cz dz)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

/-- `B_c` per piece at level 2 (d1_tree_L2b `model`, `zones`). -/
def bcR : ℝ := 137 / 100
def bcC : ℝ := 1688999 / 1000000
def bc4050 : ℝ := 844499 / 500000
def bc5060 : ℝ := 382897 / 250000
def bcS : ℝ := 1523979 / 1000000
def bc175 : ℝ := 761989 / 500000
def bcM : ℝ := 641731 / 500000
def bcO : ℝ := 724999 / 500000

/-- The Young constants of Lemma L(ii) per piece, level 2. -/
def cp2 : ℕ → ℝ
  | 0 => bcR * Asm0.aminR
  | 1 => bcC * ac
  | 2 => bc4050 * ac
  | 3 => bc5060 * ac
  | 4 => bcS * aS
  | 5 => bc175 * aS
  | 6 => bcM * aS
  | _ => bcO * aO

theorem cp2_pos : ∀ k < 8, 0 < cp2 k := by
  intro k hk
  interval_cases k <;> simp only [cp2] <;>
    norm_num [Asm0.aminR, ac, bcR, bcC, bc4050, bc5060, bcS, bc175, bcM, bcO, aS, aO]

/-- `ΘỸ₂z₃²`. -/
def fY2 (B : BSData) (τ' τ s : ℝ) : ℝ := Th s * YL s * zJ B τ' τ 3 s ^ 2
/-- The Lemma L weight at `z₂²` (level 2). -/
def fK2 (c : ℝ) (B : BSData) (τ' τ s : ℝ) : ℝ := lemmaLK c Th Th1 Th2 YL YL1 YL2 s * zJ B τ' τ 2 s ^ 2

section Fixed

variable (h : SAHypT S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ')
include h hlt hτ

/-- **Lemma L(ii) at level 2 with the piecewise Young constants**, expanded. -/
theorem lemmaL_app2 :
    (∫ s in lo..hi, fY2 B τ' τ s)
      ≤ (cp2 0 * (∫ s in Pp 0..Pp 1, PW1.fT B τ' τ 4 s) + ∫ s in Pp 0..Pp 1, fK2 (cp2 0) B τ' τ s)
        + (cp2 1 * (∫ s in Pp 1..Pp 2, PW1.fT B τ' τ 4 s) + ∫ s in Pp 1..Pp 2, fK2 (cp2 1) B τ' τ s)
        + (cp2 2 * (∫ s in Pp 2..Pp 3, PW1.fT B τ' τ 4 s) + ∫ s in Pp 2..Pp 3, fK2 (cp2 2) B τ' τ s)
        + (cp2 3 * (∫ s in Pp 3..Pp 4, PW1.fT B τ' τ 4 s) + ∫ s in Pp 3..Pp 4, fK2 (cp2 3) B τ' τ s)
        + (cp2 4 * (∫ s in Pp 4..Pp 5, PW1.fT B τ' τ 4 s) + ∫ s in Pp 4..Pp 5, fK2 (cp2 4) B τ' τ s)
        + (cp2 5 * (∫ s in Pp 5..Pp 6, PW1.fT B τ' τ 4 s) + ∫ s in Pp 5..Pp 6, fK2 (cp2 5) B τ' τ s)
        + (cp2 6 * (∫ s in Pp 6..Pp 7, PW1.fT B τ' τ 4 s) + ∫ s in Pp 6..Pp 7, fK2 (cp2 6) B τ' τ s)
        + (cp2 7 * (∫ s in Pp 7..Pp 8, PW1.fT B τ' τ 4 s) + ∫ s in Pp 7..Pp 8, fK2 (cp2 7) B τ' τ s) := by
  have hP0 : Pp 0 = lo := rfl
  have hP8 : Pp 8 = hi := rfl
  have key := lemmaL_interp_pw (Ξ := Th) (Ξ1 := Th1) (Ξ2 := Th2) (Y := YL) (Y1 := YL1) (Y2 := YL2)
    (z0 := zJ B τ' τ 2) (z1 := zJ B τ' τ 3) (z2 := zJ B τ' τ 4) (P := Pp) (c := cp2) (n := 8)
    Pp_mono cp2_pos continuous_Th.continuousOn continuous_Th1.continuousOn continuous_Th2.continuousOn
    continuous_YL.continuousOn continuous_YL1.continuousOn continuous_YL2.continuousOn
    (cz h hlt hτ 2) (cz h hlt hτ 3) (cz h hlt hτ 4)
    (fun x _ => hasDerivAt_Th x) (fun x _ => hasDerivAt_Th1 x) (fun x _ => hasDerivAt_YL x)
    (fun x _ => hasDerivAt_YL1 x) (fun x hx => dz h hlt hτ 2 hx) (fun x hx => dz h hlt hτ 3 hx)
    (fun x _ => Th_nonneg x) (fun x _ => YL_nonneg x)
    (by rw [hP0, Th_lo.1, zero_mul]) (by rw [hP8, Th_hi.1, zero_mul])
    (by rw [hP0, Th_lo.1, Th_lo.2]; ring) (by rw [hP8, Th_hi.1, Th_hi.2]; ring)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at key
  exact key

theorem cont_fY2 {p q : ℝ} (hp : lo ≤ p) (hq : q ≤ hi) : ContinuousOn (fY2 B τ' τ) (Icc p q) :=
  (continuous_Th.continuousOn.mul continuous_YL.continuousOn).mul
    (((cz h hlt hτ 3).mono (Icc_subset_Icc hp hq)).pow 2)

theorem cont_fK2 (c : ℝ) {p q : ℝ} (hp : lo ≤ p) (hq : q ≤ hi) : ContinuousOn (fK2 c B τ' τ) (Icc p q) := by
  have hs : Icc p q ⊆ Icc lo hi := Icc_subset_Icc hp hq
  have c1 := (cz h hlt hτ 2).mono hs
  unfold fK2 lemmaLK
  have := continuous_Th.continuousOn (s := Icc p q); have := continuous_Th1.continuousOn (s := Icc p q)
  have := continuous_Th2.continuousOn (s := Icc p q); have := continuous_YL.continuousOn (s := Icc p q)
  have := continuous_YL1.continuousOn (s := Icc p q); have := continuous_YL2.continuousOn (s := Icc p q)
  fun_prop

end Fixed

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.M.lemmaL_app2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lemmaL_app2

end CWFlow.Hairclip.Step3.SA.D1.PW2.M
