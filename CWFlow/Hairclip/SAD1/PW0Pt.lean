import CWFlow.Hairclip.SAD1.PW0Ramp

/-!
# D1_PW0: the pointwise level-0 bounds along an `SAHypT` instance, region by region

Records `writeup/lean_wp/D1_PW0/`. New file.

At a fixed time `τ ∈ [τ₁, τ′]` (`τ₁ < τ′`) and an interior point `s ∈ (ln 14, ln 700)`:

* `zbox`: `|z₀| ≤ Z₀`, `|z₁| ≤ Z₁` from the box; `U_le`: `|U| ≤ U_m` from `NumUprof` (`U` increasing in `y`);
* `base_core`, `base_seg`, `base_out`: `Θ·baseQ ≤ Θ(YC0? z₀² + YC1? z₁² − (2a_min − 2a_min/10) z₂²)` with the region
  constants of `PW0Num` (the ramp uses the core data, with `a_min = a_r` from the ramp box `|f| ≤ 1/20`);
* `cutR`: the ramp-cut coefficient bounds (box `(1/20, 9/10, U ≤ 1/20)`, as the export's `comps`);
* `cutO`: the outer coefficient bounds (box `(1/2, 1, U ≤ 81/500)`).
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW0

open Cut (epsF om rem1 rem2 tin tout)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

theorem box_mono {M0 M1 Z0 Z1 M0' M1' Z0' Z1' τ y : ℝ} (hb : BoxAt B M0 M1 Z0 Z1 τ y) (h0 : M0 ≤ M0')
    (h1 : M1 ≤ M1') (h2 : Z0 ≤ Z0') (h3 : Z1 ≤ Z1') : BoxAt B M0' M1' Z0' Z1' τ y :=
  ⟨hb.1.trans h0, hb.2.1.trans h1, hb.2.2.1.trans h2, hb.2.2.2.trans h3⟩

theorem exp_mem_Icc {s a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : s ∈ Icc (Real.log a) (Real.log b)) :
    Real.exp s ∈ Icc a b := by
  have h1 := Real.exp_le_exp.2 hs.1; have h2 := Real.exp_le_exp.2 hs.2
  rw [Real.exp_log ha] at h1; rw [Real.exp_log hb] at h2; exact ⟨h1, h2⟩

/-- `|U(α(τ), e^s)| ≤ U_m` for `e^s ≤ Y`, `U(α₁, Y) ≤ lit ≤ U_m`. -/
theorem U_le (h : SAHypT S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') {s Y lit Um : ℝ} (hY : Real.exp s ≤ Y)
    (hlit : Uprof alpha1 Y ≤ lit) (hUm : lit ≤ Um) : |Usl B τ s| ≤ Um := by
  have h1 := NumD1.Uprof_abs_le (h.alpha_le τ hτ) (Real.exp_pos s).le
  have h2 : Uprof alpha1 (Real.exp s) ≤ Uprof alpha1 Y := by
    unfold Uprof
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.exp_pos s).le hY (by unfold pExp; norm_num)) ?_
    unfold cU alpha1; norm_num
  exact h1.trans (h2.trans (hlit.trans hUm))

theorem zbox (h : SAReg B τ') (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') {s : ℝ} (hs : s ∈ Ioo lo hi)
    {M0 M1 Z0 Z1 : ℝ} (hb : BoxAt B M0 M1 Z0 Z1 τ (Real.exp s)) :
    |zJ B τ' τ 0 s| ≤ Z0 ∧ |zJ B τ' τ 1 s| ≤ Z1 := by
  have e0 : zJ B τ' τ 0 s = B.vA τ (Real.exp s) := by
    rw [zJ, ← zeta_eqR h hlt hτ 0 hs]; simp [sDer]
  have e1 : zJ B τ' τ 1 s = sDer 1 (B.vA τ) (Real.log (Real.exp s)) := by
    rw [zJ, ← zeta_eqR h hlt hτ 1 hs, Real.log_exp]
  exact ⟨e0 ▸ hb.2.2.1, e1 ▸ hb.2.2.2⟩

/-- The jet tuple of `CZ_decomp` at `s`. -/
abbrev aa (B : BSData) (τ : ℝ) (i r : ℕ) (s : ℝ) : ℝ := aJ B τ i r s

/-- **Base bound with the core data** (ramp `[14, 28]` and core `[28, 60]`); `am` is the dissipation floor
(`a_r` on the ramp, `a_c` on the core). -/
theorem base_core (h : SAHypT S D B τ' N2) (hN : NumD1.NumD1) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ')
    {s : ℝ} (hs : s ∈ Ioo lo hi) (hy : Real.exp s ∈ Icc (14 : ℝ) 60) {am : ℝ}
    (ham : am ≤ aJ B τ 2 0 s) :
    Th s * baseQ (aa B τ 0 0 s) (aa B τ 0 1 s) (aa B τ 0 2 s) (aa B τ 1 0 s) (aa B τ 1 1 s) (aa B τ 2 0 s)
        (aa B τ 2 1 s) (zJ B τ' τ 0 s) (zJ B τ' τ 1 s) (zJ B τ' τ 2 s)
      ≤ Th s * (YC0C * zJ B τ' τ 0 s ^ 2 + YC1C * zJ B τ' τ 1 s ^ 2 - (2 * am - 2 * (ac / 10)) * zJ B τ' τ 2 s ^ 2) := by
  have hR := h.toReg
  have hb : BoxAt B (11 / 100) (13 / 25) (1 / 50) (13 / 25) τ (Real.exp s) := by
    rcases le_or_gt (Real.exp s) 28 with h28 | h28
    · exact box_mono (h.box_ramp τ hτ _ ⟨hy.1, h28⟩) (by norm_num) (by norm_num) le_rfl (by norm_num)
    · exact box_mono (h.box_core τ hτ _ ⟨h28.le, hy.2⟩) le_rfl (by norm_num) le_rfl (by norm_num)
  have hU : |Usl B τ s| ≤ 1 / 20 := U_le h hτ hy.2 hN.uprof.U_60 (by norm_num)
  obtain ⟨c00, c01, c02, c10, c11, c20, c21, -, -⟩ :=
    coef_bounds hR hlt hτ hs hb hU (by norm_num) (by unfold pExp; norm_num) (by norm_num)
      (supsA_C hN.fab) (supsB_C hN.fab)
  obtain ⟨z0b, z1b⟩ := zbox hR hlt hτ hs hb
  have hd : (0 : ℝ) < ac / 10 := by unfold ac; norm_num
  have := base_pt c00 c01 c02 c10 c11 c20 c21 ham z0b z1b
    (by unfold At02; norm_num [FaC, FbC, pExp]) (by unfold At11; norm_num [FbC]) hd
  exact mul_le_mul_of_nonneg_left this (Th_nonneg s)

/-- The dissipation floor `(1 + M₀²)⁻² ≤ A₂ = 𝔞(V)` under a box. -/
theorem amin_box (h : SAReg B τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') {s : ℝ} (hs : s ∈ Ioo lo hi)
    {M0 M1 Z0 Z1 : ℝ} (hb : BoxAt B M0 M1 Z0 Z1 τ (Real.exp s)) : ((1 + M0 ^ 2) ^ 2)⁻¹ ≤ aJ B τ 2 0 s := by
  rw [(A2_jets h hτ hs).1]
  have hV0 := abs_V0_le hb
  have hq : Vk B τ 0 s ^ 2 ≤ M0 ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hV0 2
  unfold LemmaO.coefA
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)

theorem amin_ramp (h : SAHypT S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') {s : ℝ} (hs : s ∈ Ioo lo hi)
    (hy : Real.exp s ∈ Icc (14 : ℝ) 28) : Asm0.aminR ≤ aJ B τ 2 0 s := by
  have := amin_box h.toReg hτ hs (h.box_ramp τ hτ _ hy)
  refine le_trans (le_of_eq ?_) this; unfold Asm0.aminR; norm_num
theorem amin_core (h : SAHypT S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') {s : ℝ} (hs : s ∈ Ioo lo hi)
    (hy : Real.exp s ∈ Icc (28 : ℝ) 60) : ac ≤ aJ B τ 2 0 s := by
  have := amin_box h.toReg hτ hs (h.box_core τ hτ _ hy)
  refine le_trans (le_of_eq ?_) this; unfold ac; norm_num
theorem amin_seg (h : SAHypT S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') {s : ℝ} (hs : s ∈ Ioo lo hi)
    (hy : Real.exp s ∈ Icc (60 : ℝ) 350) : aS ≤ aJ B τ 2 0 s :=
  amin_box h.toReg hτ hs (h.box_seg τ hτ _ hy)
theorem amin_out (h : SAHypT S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') {s : ℝ} (hs : s ∈ Ioo lo hi)
    (hy : Real.exp s ∈ Icc (350 : ℝ) 700) : aO ≤ aJ B τ 2 0 s :=
  amin_box h.toReg hτ hs (h.box_out τ hτ _ hy)

/-- **Base bound with the segment data** (`[60, 350]`). -/
theorem base_seg (h : SAHypT S D B τ' N2) (hN : NumD1.NumD1) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ')
    {s : ℝ} (hs : s ∈ Ioo lo hi) (hy : Real.exp s ∈ Icc (60 : ℝ) 350) :
    Th s * baseQ (aa B τ 0 0 s) (aa B τ 0 1 s) (aa B τ 0 2 s) (aa B τ 1 0 s) (aa B τ 1 1 s) (aa B τ 2 0 s)
        (aa B τ 2 1 s) (zJ B τ' τ 0 s) (zJ B τ' τ 1 s) (zJ B τ' τ 2 s)
      ≤ Th s * (YC0S * zJ B τ' τ 0 s ^ 2 + YC1S * zJ B τ' τ 1 s ^ 2 - (2 * aS - 2 * (aS / 10)) * zJ B τ' τ 2 s ^ 2) := by
  have hR := h.toReg
  have hb := h.box_seg τ hτ _ hy
  have hU : |Usl B τ s| ≤ 2 / 25 := U_le h hτ hy.2 hN.uprof.U_350 (by norm_num)
  obtain ⟨c00, c01, c02, c10, c11, c20, c21, -, -⟩ :=
    coef_bounds hR hlt hτ hs hb hU (by norm_num) (by unfold pExp; norm_num) (by norm_num)
      (supsA_S hN.fab) (supsB_S hN.fab)
  obtain ⟨z0b, z1b⟩ := zbox hR hlt hτ hs hb
  have hd : (0 : ℝ) < aS / 10 := by unfold aS; norm_num
  have := base_pt c00 c01 c02 c10 c11 c20 c21 (amin_seg h hτ hs hy) z0b z1b
    (by unfold At02; norm_num [FaS, FbS, pExp]) (by unfold At11; norm_num [FbS]) hd
  exact mul_le_mul_of_nonneg_left this (Th_nonneg s)

/-- **Base bound with the outer data** (`O = [350, 700]`). -/
theorem base_out (h : SAHypT S D B τ' N2) (hN : NumD1.NumD1) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ')
    {s : ℝ} (hs : s ∈ Ioo lo hi) (hy : Real.exp s ∈ Icc (350 : ℝ) 700) :
    Th s * baseQ (aa B τ 0 0 s) (aa B τ 0 1 s) (aa B τ 0 2 s) (aa B τ 1 0 s) (aa B τ 1 1 s) (aa B τ 2 0 s)
        (aa B τ 2 1 s) (zJ B τ' τ 0 s) (zJ B τ' τ 1 s) (zJ B τ' τ 2 s)
      ≤ Th s * (YC0O * zJ B τ' τ 0 s ^ 2 + YC1O * zJ B τ' τ 1 s ^ 2 - (2 * aO - 2 * (aO / 10)) * zJ B τ' τ 2 s ^ 2) := by
  have hR := h.toReg
  have hb : BoxAt B (1 / 2) 1 (331 / 500) (583 / 500) τ (Real.exp s) :=
    box_mono (h.box_out τ hτ _ hy) le_rfl le_rfl le_rfl (by norm_num)
  have hU : |Usl B τ s| ≤ 81 / 500 := U_le h hτ hy.2 hN.uprof.U_700 (by norm_num)
  obtain ⟨c00, c01, c02, c10, c11, c20, c21, -, -⟩ :=
    coef_bounds hR hlt hτ hs hb hU (by norm_num) (by unfold pExp; norm_num) (by norm_num)
      (supsA_O hN.fab) (supsB_O hN.fab)
  obtain ⟨z0b, z1b⟩ := zbox hR hlt hτ hs hb
  have hd : (0 : ℝ) < aO / 10 := by unfold aO; norm_num
  have := base_pt c00 c01 c02 c10 c11 c20 c21 (amin_out h hτ hs hy) z0b z1b
    (by unfold At02; norm_num [FaO, FbO, pExp]) (by unfold At11; norm_num [FbO]) hd
  exact mul_le_mul_of_nonneg_left this (Th_nonneg s)

/-- **The ramp-cut coefficient bounds** (box `(1/20, 9/10)`, `U ≤ 1/20`; the export's `comps`). -/
theorem cutR (h : SAHypT S D B τ' N2) (hN : NumD1.NumD1) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ')
    {s : ℝ} (hs : s ∈ Ioo lo hi) (hy : Real.exp s ∈ Icc (14 : ℝ) 28) :
    |aJ B τ 0 0 s| ≤ rA00 ∧ |aJ B τ 0 1 s| ≤ rA01 ∧ |aJ B τ 1 0 s| ≤ rA10 ∧
      |aJ B τ 1 1 s| ≤ rA11 + At11 FbR * |zJ B τ' τ 2 s| ∧ |aJ B τ 2 0 s| ≤ rA20 ∧ |aJ B τ 2 1 s| ≤ rA21 ∧
      |aJ B τ 2 2 s| ≤ rA22 + At22 FaR * |zJ B τ' τ 2 s| ∧ |zJ B τ' τ 0 s| ≤ 1 / 50 := by
  have hR := h.toReg
  have hb0 := h.box_ramp τ hτ _ hy
  have hb : BoxAt B (1 / 20) (9 / 10) (1 / 50) (52 / 100) τ (Real.exp s) :=
    box_mono hb0 le_rfl (by norm_num) le_rfl le_rfl
  have hU : |Usl B τ s| ≤ 1 / 20 := U_le h hτ (hy.2.trans (by norm_num)) hN.uprof.U_60 (by norm_num)
  obtain ⟨c00, c01, -, c10, c11, c20, c21, c22, -⟩ :=
    coef_bounds hR hlt hτ hs hb hU (by norm_num) (by unfold pExp; norm_num) (by norm_num)
      (supsA_R hN.fab) (supsB_R hN.fab)
  exact ⟨c00, c01, c10, c11, c20, c21, c22, (zbox hR hlt hτ hs hb).1⟩

/-- **The outer coefficient bounds** (box `(1/2, 1)`, `U ≤ 81/500`). -/
theorem cutO (h : SAHypT S D B τ' N2) (hN : NumD1.NumD1) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ')
    {s : ℝ} (hs : s ∈ Ioo lo hi) (hy : Real.exp s ∈ Icc (350 : ℝ) 700) :
    |aJ B τ 0 0 s| ≤ Ab00 FaO FbO (81 / 500) ∧ |aJ B τ 1 0 s| ≤ Ab10 FaO FbO 1 (81 / 500) ∧
      |aJ B τ 2 0 s| ≤ Ab20 FaO ∧ |aJ B τ 2 1 s| ≤ Ab21 FaO 1 := by
  have hb := h.box_out τ hτ _ hy
  have hU : |Usl B τ s| ≤ 81 / 500 := U_le h hτ hy.2 hN.uprof.U_700 (by norm_num)
  obtain ⟨c00, -, -, c10, -, c20, c21, -, -⟩ :=
    coef_bounds h.toReg hlt hτ hs hb hU (by norm_num) (by unfold pExp; norm_num) (by norm_num)
      (supsA_O hN.fab) (supsB_O hN.fab)
  exact ⟨c00, c10, c20, c21⟩

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW0.base_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms base_core
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW0.cutR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cutR
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW0.base_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms base_out

end CWFlow.Hairclip.Step3.SA.D1.PW0
