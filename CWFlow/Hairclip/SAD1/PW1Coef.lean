import CWFlow.Hairclip.SAD1.PW0Coef

/-!
# D1_L1 (unit B): the coefficient jet `A₁″` and the level-1 coefficient bounds

Records `writeup/lean_wp/D1_L1/` (`LOG_B.md`). New file.

`A₁″ = −(𝔞″V₁² + 𝔞′V₂) + (𝔟″V₁² + 𝔟′V₂)(V₁ + pU) + 2𝔟′V₁(V₂ + p²U) + 𝔟(V₃ + p³U)` (`Coef.A1j 2`), with
`V₂ = z₂ + p²U`, `V₃ = z₃ + p³U`. Under the box: `|A₁″| ≤ Ab12 + At12z2·|z₂| + At12z3·|z₃|` with the chain's
`weights_exact.build_At_sym` key `(1,2)`:
`Ab12 = 𝔞′p²U + 𝔞″M₁² + 2𝔟p³U + 5p²UM₁𝔟′ + p³U²𝔟′ + 𝔟″M₁²(M₁ + pU)` (sympy: `134453795867·fb0/1250000000000 = 2p³U·fb0`
at `U = 1/20`), `At12z2 = 𝔞′ + 𝔟′(3M₁ + pU)`, `At12z3 = 𝔟`.
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW1

open LemmaO (coefA coefB coefA1 coefA2 coefB1 coefC4)
open PW0 (Vk Uk Vk_hasDerivAt Uk_hasDerivAt aJ_eq Vk_eq abs_V0_le abs_V1_le SupsA SupsB pExp_pos)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

/-- Jet-free bound of `A₁″` (chain key `(1,2)`, `()`). -/
def Ab12 (a b : ℕ → ℝ) (M1 Um : ℝ) : ℝ :=
  a 1 * pExp ^ 2 * Um + a 2 * M1 ^ 2 + 2 * b 0 * pExp ^ 3 * Um + 5 * pExp ^ 2 * Um * M1 * b 1
    + pExp ^ 3 * Um ^ 2 * b 1 + b 2 * M1 ^ 2 * (M1 + pExp * Um)
/-- `z₂` coefficient of `A₁″` (chain key `(1,2)`, `(2,)`). -/
def At12z2 (a b : ℕ → ℝ) (M1 Um : ℝ) : ℝ := a 1 + b 1 * (3 * M1 + pExp * Um)
/-- `z₃` coefficient of `A₁″` (chain key `(1,2)`, `(3,)`). -/
def At12z3 (b : ℕ → ℝ) : ℝ := b 0

theorem A12_jet (h : SAReg B τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') {s : ℝ} (hs : s ∈ Ioo lo hi) :
    aJ B τ 1 2 s = Coef.A1j (fun k => Vk B τ k s) (fun k => Uk B τ k s) 2 := by
  have hV : ∀ x ∈ Ioo lo hi, ∀ k < 3, HasDerivAt (Vk B τ k) (Vk B τ (k + 1) x) x :=
    fun x hx k _ => Vk_hasDerivAt h hτ k hx
  have hU : ∀ x, ∀ k < 3, HasDerivAt (Uk B τ k) (Uk B τ (k + 1) x) x := fun x k _ => Uk_hasDerivAt B τ k x
  have hVsd : ∀ x ∈ Ioo lo hi, derivWithin (Vsl B τ) (Icc lo hi) x = Vk B τ 1 x := fun x hx => by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2), Vk, iteratedDeriv_one]
  have hg : ∀ x ∈ Ioo lo hi, AW B τ 1 x = Coef.A1j (fun k => Vk B τ k x) (fun k => Uk B τ k x) 0 := fun x hx => by
    simp only [AW, A1W, Coef.A1j, hVsd x hx, PW0.Vk_zero, Uk, pow_one]
  have hev : ∀ x ∈ Ioo lo hi, AW B τ 1 =ᶠ[nhds x] fun t => Coef.A1j (fun k => Vk B τ k t) (fun k => Uk B τ k t) 0 :=
    fun x hx => Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) hg
  have d0 : ∀ x ∈ Ioo lo hi, HasDerivAt (AW B τ 1) (Coef.A1j (fun k => Vk B τ k x) (fun k => Uk B τ k x) 1) x :=
    fun x hx => (Coef.hasDerivAt_A1j (V := Vk B τ) (U := Uk B τ) (hV x hx) (hU x) 0 (by norm_num)).congr_of_eventuallyEq
      (hev x hx)
  have d1 : ∀ x ∈ Ioo lo hi, HasDerivAt (fun t => Coef.A1j (fun k => Vk B τ k t) (fun k => Uk B τ k t) 1)
      (Coef.A1j (fun k => Vk B τ k x) (fun k => Uk B τ k x) 2) x :=
    fun x hx => Coef.hasDerivAt_A1j (V := Vk B τ) (U := Uk B τ) (hV x hx) (hU x) 1 (by norm_num)
  obtain ⟨-, e2⟩ := PW0.iteratedDeriv_one_two_of isOpen_Ioo d0 d1 hs
  rw [aJ_eq h hτ 1 2 hs, e2]

/-- **The level-1 coefficient bounds**: `PW0.coef_bounds` and the bound of `A₁″`. -/
theorem coef_bounds1 (h : SAReg B τ') (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') {s : ℝ}
    (hs : s ∈ Ioo lo hi) {M0 M1 Z0 Z1 Um : ℝ} (hb : BoxAt B M0 M1 Z0 Z1 τ (Real.exp s))
    (hU : |Usl B τ s| ≤ Um) (hUM0 : Um ≤ M0) (hUM1 : pExp * Um ≤ M1) (hM1 : 0 ≤ M1)
    {a b : ℕ → ℝ} (ha : SupsA M0 a) (hbb : SupsB M0 b) :
    (|aJ B τ 0 0 s| ≤ PW0.Ab00 a b Um ∧ |aJ B τ 0 1 s| ≤ PW0.Ab01 a b M1 Um ∧
      |aJ B τ 0 2 s| ≤ PW0.Ab02 a b M1 Um + PW0.At02 a b Um * |zJ B τ' τ 2 s| ∧
      |aJ B τ 1 0 s| ≤ PW0.Ab10 a b M1 Um ∧ |aJ B τ 1 1 s| ≤ PW0.Ab11 a b M1 Um + PW0.At11 b * |zJ B τ' τ 2 s| ∧
      |aJ B τ 2 0 s| ≤ PW0.Ab20 a ∧ |aJ B τ 2 1 s| ≤ PW0.Ab21 a M1 ∧
      |aJ B τ 2 2 s| ≤ PW0.Ab22 a M1 Um + PW0.At22 a * |zJ B τ' τ 2 s| ∧
      ((1 + M0 ^ 2) ^ 2)⁻¹ ≤ aJ B τ 2 0 s) ∧
    |aJ B τ 1 2 s| ≤ Ab12 a b M1 Um + At12z2 a b M1 Um * |zJ B τ' τ 2 s| + At12z3 b * |zJ B τ' τ 3 s| := by
  refine ⟨PW0.coef_bounds h hlt hτ hs hb hU hUM0 hUM1 hM1 ha hbb, ?_⟩
  have hV0 := abs_V0_le hb
  have hV1 := abs_V1_le h hτ hs hb hM1
  have hV2 : Vk B τ 2 s = zJ B τ' τ 2 s + pExp ^ 2 * Usl B τ s := Vk_eq h hlt hτ 2 hs
  have hV3 : Vk B τ 3 s = zJ B τ' τ 3 s + pExp ^ 3 * Usl B τ s := Vk_eq h hlt hτ 3 hs
  obtain ⟨ha0, ha1, ha2, ha3⟩ := ha _ hV0
  obtain ⟨hb0, hb1, hb2, hb3⟩ := hbb _ hV0
  have hp := pExp_pos
  have hUm0 : 0 ≤ Um := (abs_nonneg _).trans hU
  have ha1' : 0 ≤ a 1 := (abs_nonneg _).trans ha1
  have ha2' : 0 ≤ a 2 := (abs_nonneg _).trans ha2
  have hb0' : 0 ≤ b 0 := (abs_nonneg _).trans hb0
  have hb1' : 0 ≤ b 1 := (abs_nonneg _).trans hb1
  have hb2' : 0 ≤ b 2 := (abs_nonneg _).trans hb2
  rw [A12_jet h hτ hs]
  simp only [Coef.A1j, Uk, pow_one, hV2, hV3]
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
  have hW3 : |z3 + pExp ^ 3 * U + pExp ^ 3 * U| ≤ |z3| + pExp ^ 3 * Um + pExp ^ 3 * Um := t2 (t2 le_rfl (hkU hp3)) (hkU hp3)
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
  have k4 : |coefB q * (z3 + pExp ^ 3 * U + pExp ^ 3 * U)| ≤ b 0 * (|z3| + pExp ^ 3 * Um + pExp ^ 3 * Um) := by
    rw [abs_mul]; exact mul_le_mul hb0 hW3 (abs_nonneg _) hb0'
  exact (t2 (t2 (t2 k1 k2) k3) k4).trans (le_of_eq (by unfold Ab12 At12z2 At12z3; ring))

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW1.coef_bounds1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms coef_bounds1

end CWFlow.Hairclip.Step3.SA.D1.PW1
