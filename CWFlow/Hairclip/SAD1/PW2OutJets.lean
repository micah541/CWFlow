import CWFlow.Hairclip.SAD1.PW2OutCst
import CWFlow.Hairclip.SAD1.PW2OutFTC

/-!
# D1_L2 fork D3: the O-box jet bounds at one point, in the literal form of `fo_pt`

Records `writeup/lean_wp/D1_L2/LOG_D3.md`. New file.

* `split12`: `|A₁″ − 𝔟(V₀)z₃| ≤ Ab12 + At12z2·|z₂|` (top jet of `A₁″` split off, `Coef.A1j 2`);
* `split23`: `|A₂‴ − 𝔞′(V₀)z₃| ≤ Ab23 + At23z2·|z₂|` (top jet of `A₂‴`, `PW2.B.A2j3`);
* `jets_O`: at `s ∈ (ln 350, ln 700)` all hypotheses of `fo_pt` (jets `aJ`, splits, `𝔟, 𝔞′, 𝔟′, 𝔞″` at `V₀ = z₀ + U`, `|V₁| ≤ 1`,
  the `z₀, z₁` box), from `SAHypT.box_out`, `PW2.B.coef_bounds2`, the cst lemmas and `NumD1`/`NumD1L2` F1 fields.
-/

open Set Real

set_option linter.dupNamespace false

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW2.D3

open LemmaO (coefA coefB coefA1 coefA2 coefB1 coefC4)
open PW0 (Vk Uk Vk_eq abs_V0_le abs_V1_le SupsA SupsB pExp_pos)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700
local notation "l350" => Real.log 350

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

theorem lin1 {x A L : ℝ} (h : |x| ≤ A) (hl : A ≤ L) : |x| ≤ L := h.trans hl
theorem lin2 {x A B L M u : ℝ} (h : |x| ≤ A + B * u) (hA : A ≤ L) (hB : B ≤ M) (hu : 0 ≤ u) : |x| ≤ L + M * u :=
  h.trans (add_le_add hA (mul_le_mul_of_nonneg_right hB hu))
theorem lin3 {x A B C L M N u v : ℝ} (h : |x| ≤ A + B * u + C * v) (hA : A ≤ L) (hB : B ≤ M) (hC : C ≤ N)
    (hu : 0 ≤ u) (hv : 0 ≤ v) : |x| ≤ L + M * u + N * v :=
  h.trans (add_le_add (add_le_add hA (mul_le_mul_of_nonneg_right hB hu)) (mul_le_mul_of_nonneg_right hC hv))
theorem lin5 {x A B C D E L M N P Q u v w : ℝ} (h : |x| ≤ A + B * u + C * v + D * w + E * u ^ 2) (hA : A ≤ L)
    (hB : B ≤ M) (hC : C ≤ N) (hD : D ≤ P) (hE : E ≤ Q) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    |x| ≤ L + M * u + N * v + P * w + Q * u * u := by
  refine h.trans ?_
  have h1 := mul_le_mul_of_nonneg_right hB hu
  have h2 := mul_le_mul_of_nonneg_right hC hv
  have h3 := mul_le_mul_of_nonneg_right hD hw
  have h4 := mul_le_mul_of_nonneg_right hE (sq_nonneg u)
  have e : Q * u * u = Q * u ^ 2 := by ring
  rw [e]; linarith

/-- Top jet of `A₁″` split off. -/
theorem split12 (h : SAReg B τ') (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') {s : ℝ}
    (hs : s ∈ Ioo lo hi) {M0 M1 Z0 Z1 Um : ℝ} (hb : BoxAt B M0 M1 Z0 Z1 τ (Real.exp s))
    (hU : |Usl B τ s| ≤ Um) (hM1 : 0 ≤ M1) {a b : ℕ → ℝ} (ha : SupsA M0 a) (hbb : SupsB M0 b) :
    |aJ B τ 1 2 s - coefB (Vk B τ 0 s) * zJ B τ' τ 3 s|
      ≤ PW1.Ab12 a b M1 Um + PW1.At12z2 a b M1 Um * |zJ B τ' τ 2 s| := by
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
  rw [PW1.A12_jet h hτ hs]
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
    rw [abs_mul]; exact mul_le_mul hb0 (t2 (hkU hp3) (hkU hp3)) (abs_nonneg _) hb0'
  have e : -(coefA2 q * V1 ^ 2 + coefA1 q * (z2 + pExp ^ 2 * U))
      + (coefC4 q * V1 ^ 2 + coefB1 q * (z2 + pExp ^ 2 * U)) * (V1 + pExp * U)
      + 2 * (coefB1 q * V1) * (z2 + pExp ^ 2 * U + pExp ^ 2 * U) + coefB q * (z3 + pExp ^ 3 * U + pExp ^ 3 * U)
      - coefB q * z3
      = -(coefA2 q * V1 ^ 2 + coefA1 q * (z2 + pExp ^ 2 * U))
      + (coefC4 q * V1 ^ 2 + coefB1 q * (z2 + pExp ^ 2 * U)) * (V1 + pExp * U)
      + 2 * (coefB1 q * V1) * (z2 + pExp ^ 2 * U + pExp ^ 2 * U) + coefB q * (pExp ^ 3 * U + pExp ^ 3 * U) := by ring
  rw [e]
  exact (t2 (t2 (t2 k1 k2) k3) k4).trans (le_of_eq (by unfold PW1.Ab12 PW1.At12z2; ring))

/-- Top jet of `A₂‴` split off. -/
theorem split23 (h : SAReg B τ') (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') {s : ℝ}
    (hs : s ∈ Ioo lo hi) {M0 M1 Z0 Z1 Um : ℝ} (hb : BoxAt B M0 M1 Z0 Z1 τ (Real.exp s))
    (hU : |Usl B τ s| ≤ Um) (hM1 : 0 ≤ M1) {a : ℕ → ℝ} (ha : SupsA M0 a) :
    |aJ B τ 2 3 s - coefA1 (Vk B τ 0 s) * zJ B τ' τ 3 s| ≤ PW2.B.Ab23 a M1 Um + PW2.B.At23z2 a M1 * |zJ B τ' τ 2 s| := by
  have hV0 := abs_V0_le hb
  have hV1 := abs_V1_le h hτ hs hb hM1
  have hV2 : Vk B τ 2 s = zJ B τ' τ 2 s + pExp ^ 2 * Usl B τ s := Vk_eq h hlt hτ 2 hs
  have hV3 : Vk B τ 3 s = zJ B τ' τ 3 s + pExp ^ 3 * Usl B τ s := Vk_eq h hlt hτ 3 hs
  obtain ⟨-, ha1, ha2, ha3⟩ := ha _ hV0
  have hp := pExp_pos
  have hUm0 : 0 ≤ Um := (abs_nonneg _).trans hU
  have ha1' : 0 ≤ a 1 := (abs_nonneg _).trans ha1
  have ha2' : 0 ≤ a 2 := (abs_nonneg _).trans ha2
  have ha3' : 0 ≤ a 3 := (abs_nonneg _).trans ha3
  rw [PW2.B.A2_jet3 h hτ hs]
  simp only [PW2.B.A2j3, hV2, hV3]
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
  have hV13 : |V1 ^ 3| ≤ M1 ^ 3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hV1 3
  have k1 : |Coef.coefA3 q * V1 ^ 3| ≤ a 3 * M1 ^ 3 := by rw [abs_mul]; exact mul_le_mul ha3 hV13 (abs_nonneg _) ha3'
  have k2 : |3 * (coefA2 q * V1 * (z2 + pExp ^ 2 * U))| ≤ 3 * (a 2 * M1 * (|z2| + pExp ^ 2 * Um)) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul ha2 hV1 (abs_nonneg _) ha2') hW2 (abs_nonneg _)
      (by positivity)) (by norm_num)
  have k3 : |coefA1 q * (pExp ^ 3 * U)| ≤ a 1 * (pExp ^ 3 * Um) := by
    rw [abs_mul]; exact mul_le_mul ha1 (hkU hp3) (abs_nonneg _) ha1'
  have e : Coef.coefA3 q * V1 ^ 3 + 3 * (coefA2 q * V1 * (z2 + pExp ^ 2 * U)) + coefA1 q * (z3 + pExp ^ 3 * U)
      - coefA1 q * z3 = Coef.coefA3 q * V1 ^ 3 + 3 * (coefA2 q * V1 * (z2 + pExp ^ 2 * U)) + coefA1 q * (pExp ^ 3 * U) := by
    ring
  rw [e]
  exact (t2 (t2 k1 k2) k3).trans (le_of_eq (by unfold PW2.B.Ab23 PW2.B.At23z2; ring))

/-- **The `fo_pt` hypotheses at one point of the outer annulus.** -/
theorem jets_O (h : SAHypT S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') (hN : NumD1.NumD1)
    (hN2 : NumD1L2.NumD1L2) {s : ℝ} (hs : s ∈ Ioo l350 hi) :
    |aJ B τ 0 0 s| ≤ (86897119069373905e-18 : ℝ) ∧
    |aJ B τ 0 1 s| ≤ (43995551578618077e-17 : ℝ) ∧
    |aJ B τ 0 2 s| ≤ (29916578568528740e-16 : ℝ) + (26623313857849658e-17 : ℝ) * |zJ B τ' τ 2 s| ∧
    |aJ B τ 0 3 s| ≤ (22065952107957355e-15 : ℝ) + (61980367323024178e-16 : ℝ) * |zJ B τ' τ 2 s|
      + (26623313857849658e-17 : ℝ) * |zJ B τ' τ 3 s| ∧
    |aJ B τ 1 0 s| ≤ (19086703359393610e-16 : ℝ) ∧
    |aJ B τ 1 1 s| ≤ (48021565998615318e-16 : ℝ) + (77931310422719000e-17 : ℝ) * |zJ B τ' τ 2 s| ∧
    |aJ B τ 1 2 s - coefB (zJ B τ' τ 0 s + Uk B τ 0 s) * zJ B τ' τ 3 s|
      ≤ (17660083551978500e-15 : ℝ) + (10537158505184976e-15 : ℝ) * |zJ B τ' τ 2 s| ∧
    |aJ B τ 1 3 s| ≤ (96477242841448661e-15 : ℝ) + (75531256679932179e-15 : ℝ) * |zJ B τ' τ 2 s|
      + (13537196018574576e-15 : ℝ) * |zJ B τ' τ 3 s| + (77931310422719000e-17 : ℝ) * |zJ B τ' τ 4 s|
      + (90001125401688000e-16 : ℝ) * |zJ B τ' τ 2 s| * |zJ B τ' τ 2 s| ∧
    |aJ B τ 2 0 s| ≤ (10000027902444000e-16 : ℝ) ∧
    |aJ B τ 2 1 s| ≤ (10390841383487000e-16 : ℝ) ∧
    |aJ B τ 2 2 s| ≤ (41767654373964444e-16 : ℝ) + (10390841383487000e-16 : ℝ) * |zJ B τ' τ 2 s| ∧
    |aJ B τ 2 3 s - coefA1 (zJ B τ' τ 0 s + Uk B τ 0 s) * zJ B τ' τ 3 s|
      ≤ (14315805785338754e-15 : ℝ) + (12000150069594600e-15 : ℝ) * |zJ B τ' τ 2 s| ∧
    |coefB (zJ B τ' τ 0 s + Uk B τ 0 s)| ≤ (77931310422719000e-17 : ℝ) ∧
    |coefA1 (zJ B τ' τ 0 s + Uk B τ 0 s)| ≤ (10390841383487000e-16 : ℝ) ∧
    |coefB1 (zJ B τ' τ 0 s + Uk B τ 0 s)| ≤ (30000375133896000e-16 : ℝ) ∧
    |coefA2 (zJ B τ' τ 0 s + Uk B τ 0 s)| ≤ (40000500231982000e-16 : ℝ) ∧
    |zJ B τ' τ 1 s + Uk B τ 1 s| ≤ 1 ∧
    |zJ B τ' τ 0 s| ≤ 331 / 500 ∧ |zJ B τ' τ 1 s| ≤ 583 / 500 ∧
    (16 / 25 : ℝ) ≤ aJ B τ 2 0 s := by
  have hs' : s ∈ Ioo lo hi := ⟨lo_le_l350.trans_lt hs.1, hs.2⟩
  have hy : Real.exp s ∈ Icc (350 : ℝ) 700 := PW0.exp_mem_Icc (by norm_num) (by norm_num) ⟨hs.1.le, hs.2.le⟩
  have hR := h.toReg
  have hb := h.box_out τ hτ _ hy
  have hU : |Usl B τ s| ≤ 81 / 500 := PW0.U_le h hτ hy.2 hN.uprof.U_700 (by norm_num)
  obtain ⟨⟨⟨c00, c01, c02, c10, c11, c20, c21, c22, cmin⟩, -⟩, c03, c13, c23⟩ :=
    PW2.B.coef_bounds2 hR hlt hτ hs' hb hU (by norm_num) (by unfold pExp; norm_num) (by norm_num)
      (PW0.supsA_O hN.fab) (PW0.supsB_O hN.fab) (PW2.B.sups4_O hN2.fab)
  have s12 := split12 (τ' := τ') hR hlt hτ hs' hb hU (by norm_num) (PW0.supsA_O hN.fab) (PW0.supsB_O hN.fab)
  have s23 := split23 (τ' := τ') hR hlt hτ hs' hb hU (by norm_num) (PW0.supsA_O hN.fab)
  obtain ⟨hz0, hz1⟩ := PW0.zbox hR hlt hτ hs' hb
  have hW0 : zJ B τ' τ 0 s + Uk B τ 0 s = Vk B τ 0 s := by rw [Vk_eq hR hlt hτ 0 hs']; rfl
  have hW1 : zJ B τ' τ 1 s + Uk B τ 1 s = Vk B τ 1 s := by rw [Vk_eq hR hlt hτ 1 hs']; rfl
  have hV0 := abs_V0_le hb
  obtain ⟨-, hA1, hA2, -⟩ := PW0.supsA_O hN.fab _ hV0
  obtain ⟨hB0, hB1, -, -⟩ := PW0.supsB_O hN.fab _ hV0
  have hV1 := abs_V1_le hR hτ hs' hb (by norm_num)
  rw [hW0, hW1]
  have a2 := abs_nonneg (zJ B τ' τ 2 s); have a3 := abs_nonneg (zJ B τ' τ 3 s); have a4 := abs_nonneg (zJ B τ' τ 4 s)
  refine ⟨lin1 c00 cst_ca00_0, lin1 c01 cst_ca01_0, lin2 c02 cst_ca02_0 cst_ca02_2 a2,
    lin3 c03 cst_ca03_0 cst_ca03_2 cst_ca03_3 a2 a3, lin1 c10 cst_ca10_0, lin2 c11 cst_ca11_0 cst_ca11_2 a2,
    lin2 s12 cst_cr12_0 cst_cr12_2 a2, lin5 c13 cst_ca13_0 cst_ca13_2 cst_ca13_3 cst_ca13_4 cst_ca13_22 a2 a3 a4,
    lin1 c20 cst_ca20_0, lin1 c21 cst_ca21_0,
    lin2 c22 cst_ca22_0 cst_ca22_2 a2, lin2 s23 cst_cr23_0 cst_cr23_2 a2,
    lin1 hB0 cst_ccB_0, lin1 hA1 cst_ccA_0, lin1 hB1 cst_ccBv_0, lin1 hA2 cst_ccAv_0, hV1, hz0,
    hz1.trans (by norm_num), ?_⟩
  refine le_trans (le_of_eq ?_) cmin
  norm_num

end CWFlow.Hairclip.Step3.SA.D1.PW2.D3
