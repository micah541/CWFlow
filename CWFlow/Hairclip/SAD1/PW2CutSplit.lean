import CWFlow.Hairclip.SAD1.PW2Coef

/-!
# D1_L2 fork D1: the top-jet splits of `A₁″` and `A₂‴` (level-2 ramp, (2,2,3) classes)

Records `writeup/lean_wp/D1_L2/` (`LOG_D1.md`). New file. In the `z₂²` slot of the level-2 ramp integrand the top jets
`𝔟(V)z₃` of `A₁″` and `𝔞′(V)z₃` of `A₂‴` are integrated by parts (`ramp_rep.top_jet`, `ibp223`); the rests are bounded here
by the chain's `At` entries without their `(3,)` jet (`weights_exact.build_At_sym` keys `(1,2)`, `(2,3)`):
* `r12_bound`: `|A₁″ − 𝔟(V)z₃| ≤ Ab12 + At12z2·|z₂|`;
* `r23_bound`: `|A₂‴ − 𝔞′(V)z₃| ≤ Ab23 + At23z2·|z₂|`.
-/

open Set Real

set_option linter.dupNamespace false

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW2.D1

open LemmaO (coefA coefB coefA1 coefA2 coefB1 coefC4)
open PW0 (Vk Uk Vk_eq abs_V0_le abs_V1_le SupsA SupsB pExp_pos)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700

variable {B : BSData} {τ' : ℝ}

theorem r23_bound (h : SAReg B τ') (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') {s : ℝ}
    (hs : s ∈ Ioo lo hi) {M0 M1 Z0 Z1 Um : ℝ} (hb : BoxAt B M0 M1 Z0 Z1 τ (Real.exp s))
    (hU : |Usl B τ s| ≤ Um) (hM1 : 0 ≤ M1) {a : ℕ → ℝ} (ha : SupsA M0 a) :
    |aJ B τ 2 3 s - coefA1 (Vsl B τ s) * zJ B τ' τ 3 s| ≤ PW2.B.Ab23 a M1 Um + PW2.B.At23z2 a M1 * |zJ B τ' τ 2 s| := by
  have hV0 := abs_V0_le hb
  have hV1 := abs_V1_le h hτ hs hb hM1
  have hV2 := Vk_eq h hlt hτ 2 hs
  have hV3 := Vk_eq h hlt hτ 3 hs
  have e0 : Vk B τ 0 s = Vsl B τ s := PW0.Vk_zero B τ s
  obtain ⟨-, ha1, ha2, ha3⟩ := ha _ hV0
  have hp := pExp_pos
  have hUm0 : 0 ≤ Um := (abs_nonneg _).trans hU
  rw [PW2.B.A2_jet3 h hτ hs]
  simp only [PW2.B.A2j3, hV2, hV3]
  rw [← e0]
  set q := Vk B τ 0 s
  set V1 := Vk B τ 1 s
  set U := Usl B τ s
  set z2 := zJ B τ' τ 2 s
  set z3 := zJ B τ' τ 3 s
  have e : Coef.coefA3 q * V1 ^ 3 + 3 * (coefA2 q * V1 * (z2 + pExp ^ 2 * U)) + coefA1 q * (z3 + pExp ^ 3 * U) - coefA1 q * z3
      = Coef.coefA3 q * V1 ^ 3 + 3 * (coefA2 q * V1 * (z2 + pExp ^ 2 * U)) + coefA1 q * (pExp ^ 3 * U) := by ring
  rw [e]
  have hkU : ∀ {k : ℝ}, 0 ≤ k → |k * U| ≤ k * Um := fun hk => by
    rw [abs_mul, abs_of_nonneg hk]; exact mul_le_mul_of_nonneg_left hU hk
  have hW2 : |z2 + pExp ^ 2 * U| ≤ |z2| + pExp ^ 2 * Um := PW2.B.ab_add le_rfl (hkU (by positivity))
  have t1 : |Coef.coefA3 q * V1 ^ 3| ≤ a 3 * M1 ^ 3 := PW2.B.ab_mul ha3 (PW2.B.ab_pow hV1 3)
  have t2 : |3 * (coefA2 q * V1 * (z2 + pExp ^ 2 * U))| ≤ 3 * (a 2 * M1 * (|z2| + pExp ^ 2 * Um)) :=
    PW2.B.ab_cmul (by norm_num) (PW2.B.ab_mul (PW2.B.ab_mul ha2 hV1) hW2)
  have t3 : |coefA1 q * (pExp ^ 3 * U)| ≤ a 1 * (pExp ^ 3 * Um) := PW2.B.ab_mul ha1 (hkU (by positivity))
  exact (PW2.B.ab_add (PW2.B.ab_add t1 t2) t3).trans (le_of_eq (by unfold PW2.B.Ab23 PW2.B.At23z2; ring))

theorem r12_bound (h : SAReg B τ') (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') {s : ℝ}
    (hs : s ∈ Ioo lo hi) {M0 M1 Z0 Z1 Um : ℝ} (hb : BoxAt B M0 M1 Z0 Z1 τ (Real.exp s))
    (hU : |Usl B τ s| ≤ Um) (hM1 : 0 ≤ M1) {a b : ℕ → ℝ} (ha : SupsA M0 a) (hbb : SupsB M0 b) :
    |aJ B τ 1 2 s - coefB (Vsl B τ s) * zJ B τ' τ 3 s|
      ≤ PW1.Ab12 a b M1 Um + PW1.At12z2 a b M1 Um * |zJ B τ' τ 2 s| := by
  have hV0 := abs_V0_le hb
  have hV1 := abs_V1_le h hτ hs hb hM1
  have hV2 : Vk B τ 2 s = zJ B τ' τ 2 s + pExp ^ 2 * Usl B τ s := Vk_eq h hlt hτ 2 hs
  have hV3 : Vk B τ 3 s = zJ B τ' τ 3 s + pExp ^ 3 * Usl B τ s := Vk_eq h hlt hτ 3 hs
  have e0 : Vk B τ 0 s = Vsl B τ s := PW0.Vk_zero B τ s
  obtain ⟨ha0, ha1, ha2, ha3⟩ := ha _ hV0
  obtain ⟨hb0, hb1, hb2, hb3⟩ := hbb _ hV0
  have hp := pExp_pos
  have hUm0 : 0 ≤ Um := (abs_nonneg _).trans hU
  have ha1' : 0 ≤ a 1 := (abs_nonneg _).trans ha1
  have ha2' : 0 ≤ a 2 := (abs_nonneg _).trans ha2
  have hb0' : 0 ≤ b 0 := (abs_nonneg _).trans hb0
  have hb1' : 0 ≤ b 1 := (abs_nonneg _).trans hb1
  have hb2' : 0 ≤ b 2 := (abs_nonneg _).trans hb2
  rw [PW1.A12_jet h hτ hs, ← e0]
  set U := Usl B τ s
  set z2 := zJ B τ' τ 2 s
  set z3 := zJ B τ' τ 3 s
  set V1 := Vk B τ 1 s
  set q := Vk B τ 0 s
  have t2 : ∀ {x y X Y : ℝ}, |x| ≤ X → |y| ≤ Y → |x + y| ≤ X + Y := fun hx hy => (abs_add_le _ _).trans (add_le_add hx hy)
  have hkU : ∀ {k : ℝ}, 0 ≤ k → |k * U| ≤ k * Um := fun hk => by
    rw [abs_mul, abs_of_nonneg hk]; exact mul_le_mul_of_nonneg_left hU hk
  have hp2 : (0 : ℝ) ≤ pExp ^ 2 := by positivity
  have hp3 : (0 : ℝ) ≤ pExp ^ 3 := by positivity
  have hW2 : |z2 + pExp ^ 2 * U| ≤ |z2| + pExp ^ 2 * Um := t2 le_rfl (hkU hp2)
  have hW2' : |z2 + pExp ^ 2 * U + pExp ^ 2 * U| ≤ |z2| + pExp ^ 2 * Um + pExp ^ 2 * Um := t2 hW2 (hkU hp2)
  have hW3 : |pExp ^ 3 * U + pExp ^ 3 * U| ≤ pExp ^ 3 * Um + pExp ^ 3 * Um := t2 (hkU hp3) (hkU hp3)
  have hV1U : |V1 + pExp * U| ≤ M1 + pExp * Um := t2 hV1 (hkU hp.le)
  have hV1sq : |V1 ^ 2| ≤ M1 ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hV1 2
  have k1 : |-(coefA2 q * V1 ^ 2 + coefA1 q * (z2 + pExp ^ 2 * U))| ≤ a 2 * M1 ^ 2 + a 1 * (|z2| + pExp ^ 2 * Um) := by
    rw [abs_neg]
    refine t2 ?_ ?_
    · rw [abs_mul]; exact mul_le_mul ha2 hV1sq (abs_nonneg _) ha2'
    · rw [abs_mul]; exact mul_le_mul ha1 hW2 (abs_nonneg _) ha1'
  have k2 : |(coefC4 q * V1 ^ 2 + coefB1 q * (z2 + pExp ^ 2 * U)) * (V1 + pExp * U)|
      ≤ (b 2 * M1 ^ 2 + b 1 * (|z2| + pExp ^ 2 * Um)) * (M1 + pExp * Um) := by
    rw [abs_mul]
    refine mul_le_mul (t2 ?_ ?_) hV1U (abs_nonneg _) (by positivity)
    · rw [abs_mul]; exact mul_le_mul hb2 hV1sq (abs_nonneg _) hb2'
    · rw [abs_mul]; exact mul_le_mul hb1 hW2 (abs_nonneg _) hb1'
  have k3 : |2 * (coefB1 q * V1) * (z2 + pExp ^ 2 * U + pExp ^ 2 * U)|
      ≤ 2 * (b 1 * M1) * (|z2| + pExp ^ 2 * Um + pExp ^ 2 * Um) := by
    rw [abs_mul, abs_mul, abs_two, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hb1 hV1 (abs_nonneg _) hb1') (by norm_num)) hW2'
      (abs_nonneg _) (by positivity)
  have k4 : |coefB q * (pExp ^ 3 * U + pExp ^ 3 * U)| ≤ b 0 * (pExp ^ 3 * Um + pExp ^ 3 * Um) := by
    rw [abs_mul]; exact mul_le_mul hb0 hW3 (abs_nonneg _) hb0'
  have e : -(coefA2 q * V1 ^ 2 + coefA1 q * (z2 + pExp ^ 2 * U))
      + (coefC4 q * V1 ^ 2 + coefB1 q * (z2 + pExp ^ 2 * U)) * (V1 + pExp * U)
      + 2 * (coefB1 q * V1) * (z2 + pExp ^ 2 * U + pExp ^ 2 * U) + coefB q * (pExp ^ 3 * U + pExp ^ 3 * U)
      = Coef.A1j (fun k => Vk B τ k s) (fun k => Uk B τ k s) 2 - coefB q * z3 := by
    simp only [Coef.A1j, Uk, pow_one, hV2, hV3]; ring
  rw [← e]
  exact (t2 (t2 (t2 k1 k2) k3) k4).trans (le_of_eq (by unfold PW1.Ab12 PW1.At12z2; ring))

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.D1.r23_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms r23_bound
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW2.D1.r12_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms r12_bound

end CWFlow.Hairclip.Step3.SA.D1.PW2.D1
