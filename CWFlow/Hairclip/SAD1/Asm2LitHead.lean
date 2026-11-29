import CWFlow.Hairclip.SAD1.Asm2Src
import CWFlow.Hairclip.SAD1.Asm1Lit

/-!
# D1_L2 fork D2, level 2: generic literal bounds of the source triples at `γ′ = gp2` (head of `Asm2Lit`)

Records `writeup/lean_wp/D1_L2/LOG_D2.md`. New file. `cwV0..2`, `cwb0..2`, `trq_mono2`: `Asm1Lit`'s `cvV0..2`, `cvb0..2`
with `gp1` replaced by `gp2` (text transformation, `tools/d2_mkhead.py`); `cwV3`, `cwb3`: the `k = 3` triple; `phi_bnd`: the
Φ constants below sqrt witnesses.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.Asm2.S

open Time (TrBound)
open Conv TR
open Asm0 (rho0 rhoM dWv0 dWv1 convWg_nonneg convDg_nonneg' Je Je_nonneg Glit_nonneg tab0 tab1 tab1_one tab1_zero
  cv0 cv1 trpT rhoT_one_nonneg cbar0 cbar0_nonneg aminR convWg_zero convWg_one convBase_one)
open Asm1 (tab2 cv2 dWv2 b22R_nonneg convWg_two convBase_two)
open PW2.D2 (tab3)
open Asm2.S (Jx X3 X2 X1 X0 convWg3_comb convBase_three)

theorem gp2_pos : 0 < gp2 := by unfold gp2; norm_num

theorem Je2_0 : 0 ≤ Je gp2 0 := Je_nonneg gp2_pos (by simp)
theorem Je2_1 : 0 ≤ Je gp2 1 := Je_nonneg gp2_pos (by simp)
theorem Je2_2 : 0 ≤ Je gp2 2 := Je_nonneg gp2_pos (by simp)

def cwV0 (T e sA sB : ℝ) : ℝ × ℝ × ℝ :=
  ((1 + e) * ((1 + rhoM) * ((1 + NumD1.Glit 0) ^ 2 * (T * Je gp2 0))) + (1 + e⁻¹) * ((1 + rhoM) * (sA + sB) ^ 2) / gp2,
   (1 + e) * ((1 + rhoM) * ((1 + NumD1.Glit 0) ^ 2 * (T * Je gp2 0))),
   (1 + e) * rho0 * ((1 + rhoM) * ((1 + NumD1.Glit 0) ^ 2 * (T * Je gp2 0))) + (1 + e⁻¹) * ((1 + rhoM) * (sA + sB) ^ 2))

def cwV1 (e s1 s0 sA sB : ℝ) : ℝ × ℝ × ℝ :=
  ((1 + e) * ((1 + rhoM) * ((1 + NumD1.Glit 0) * s1 + NumD1.Glit 1 * s0) ^ 2) + (1 + e⁻¹) * ((1 + rhoM) * (sA + sB) ^ 2) / gp2,
   (1 + e) * ((1 + rhoM) * ((1 + NumD1.Glit 0) * s1 + NumD1.Glit 1 * s0) ^ 2),
   (1 + e) * rho0 * ((1 + rhoM) * ((1 + NumD1.Glit 0) * s1 + NumD1.Glit 1 * s0) ^ 2) + (1 + e⁻¹) * ((1 + rhoM) * (sA + sB) ^ 2))

def cwV2 (e s2 s1 s0 sA sB : ℝ) : ℝ × ℝ × ℝ :=
  ((1 + e) * ((1 + rhoM) * (1 + b22R) ^ 2 * ((1 + NumD1.Glit 0) * s2 + 2 * NumD1.Glit 1 * s1 + NumD1.Glit 2 * s0) ^ 2)
      + (1 + e⁻¹) * ((1 + rhoM) * (sA + sB) ^ 2) / gp2,
   (1 + e) * ((1 + rhoM) * (1 + b22R) ^ 2 * ((1 + NumD1.Glit 0) * s2 + 2 * NumD1.Glit 1 * s1 + NumD1.Glit 2 * s0) ^ 2),
   (1 + e) * rho0 * ((1 + rhoM) * (1 + b22R) ^ 2 * ((1 + NumD1.Glit 0) * s2 + 2 * NumD1.Glit 1 * s1 + NumD1.Glit 2 * s0) ^ 2)
      + (1 + e⁻¹) * ((1 + rhoM) * (sA + sB) ^ 2))

theorem trq_mono2 {tw tw' td td' e : ℝ} (he : 0 < e) (hw : tw ≤ tw') (hd : td ≤ td') :
    (1 + e) * tw + (1 + e⁻¹) * td / gp2 ≤ (1 + e) * tw' + (1 + e⁻¹) * td' / gp2 ∧ (1 + e) * tw ≤ (1 + e) * tw' ∧
      (1 + e) * rho0 * tw + (1 + e⁻¹) * td ≤ (1 + e) * rho0 * tw' + (1 + e⁻¹) * td' := by
  have he1 : 0 ≤ 1 + e := by linarith
  have he2 : 0 ≤ 1 + e⁻¹ := by have := inv_pos.2 he; linarith
  have hg := gp2_pos
  refine ⟨?_, mul_le_mul_of_nonneg_left hw he1, ?_⟩
  · have := mul_le_mul_of_nonneg_left hw he1
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd he2) hg.le
    linarith
  · have := mul_le_mul_of_nonneg_left hw (mul_nonneg he1 (by unfold rho0; norm_num : (0 : ℝ) ≤ rho0))
    have := mul_le_mul_of_nonneg_left hd he2
    linarith

theorem cwb0 (c : ℝ) {T e sA sB : ℝ} (hT : 0 ≤ T) (he : 0 < e)
    (hA : √(T * (dW0 + dWs0)) ≤ sA) (hB : √(T * XR0) ≤ sB) :
    (cv0 (rhoT c) gp2 rho0 e T).1 ≤ (cwV0 T e sA sB).1 ∧ (cv0 (rhoT c) gp2 rho0 e T).2.1 ≤ (cwV0 T e sA sB).2.1 ∧
      (cv0 (rhoT c) gp2 rho0 e T).2.2 ≤ (cwV0 T e sA sB).2.2 := by
  have hr : rhoT c ≤ rhoM := rhoT_le c
  have hr0 := rhoT_one_nonneg c
  have hw : convWg (rhoT c) b22R b32R b33R (tab0 T) (Je gp2) NumD1.Glit 0
      ≤ (1 + rhoM) * ((1 + NumD1.Glit 0) ^ 2 * (T * Je gp2 0)) := by
    rw [convWg_zero _ _ _ _ _ _ _ (Glit_nonneg 0) (mul_nonneg hT Je2_0)]
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (sq_nonneg _) (mul_nonneg hT Je2_0))
  have hd : convDg (rhoT c) dW XRamp (tab0 T) 0 ≤ (1 + rhoM) * (sA + sB) ^ 2 := by
    unfold convDg
    have e1 : convBase (tab0 T) dW ((0 : Fin 4) : ℕ) = T * (dW0 + dWs0) := by simp [convBase, tab0, dWv0]
    have e2 : tab0 T 0 * XRamp 0 = T * XR0 := rfl
    rw [e1, e2]
    have hs : (√(T * (dW0 + dWs0)) + √(T * XR0)) ^ 2 ≤ (sA + sB) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (add_le_add hA hB) 2
    exact mul_le_mul (by linarith) hs (sq_nonneg _) (by linarith)
  exact trq_mono2 he hw hd

theorem cwb1 (c : ℝ) {T e s1 s0 sA sB : ℝ} (hT : 0 ≤ T) (he : 0 < e)
    (h1 : √(T * Je gp2 1) ≤ s1) (h0 : √(T / 196 * Je gp2 0) ≤ s0)
    (hA : √(T * (dW1 + dWs1)) ≤ sA) (hB : √(T / 196 * XR1) ≤ sB) :
    (cv1 (rhoT c) gp2 rho0 e T).1 ≤ (cwV1 e s1 s0 sA sB).1 ∧
      (cv1 (rhoT c) gp2 rho0 e T).2.1 ≤ (cwV1 e s1 s0 sA sB).2.1 ∧
      (cv1 (rhoT c) gp2 rho0 e T).2.2 ≤ (cwV1 e s1 s0 sA sB).2.2 := by
  have hr : rhoT c ≤ rhoM := rhoT_le c
  have hr0 := rhoT_one_nonneg c
  have hT0 : 0 ≤ T / 196 := by positivity
  have hw : convWg (rhoT c) b22R b32R b33R (tab1 T) (Je gp2) NumD1.Glit 1
      ≤ (1 + rhoM) * ((1 + NumD1.Glit 0) * s1 + NumD1.Glit 1 * s0) ^ 2 := by
    rw [convWg_one _ _ _ _ _ _ _ (Glit_nonneg 0) (Glit_nonneg 1)
      (by rw [tab1_zero]; exact mul_nonneg hT0 Je2_0) (by rw [tab1_one]; exact mul_nonneg hT Je2_1),
      tab1_one, tab1_zero]
    have hG0 := Glit_nonneg 0; have hG1 := Glit_nonneg 1
    have hs : ((1 + NumD1.Glit 0) * √(T * Je gp2 1) + NumD1.Glit 1 * √(T / 196 * Je gp2 0)) ^ 2
        ≤ ((1 + NumD1.Glit 0) * s1 + NumD1.Glit 1 * s0) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 + NumD1.Glit 0)
      have := mul_le_mul_of_nonneg_left h0 hG1
      linarith
    exact mul_le_mul (by linarith) hs (sq_nonneg _) (by linarith)
  have hd : convDg (rhoT c) dW XRamp (tab1 T) 1 ≤ (1 + rhoM) * (sA + sB) ^ 2 := by
    unfold convDg
    have e1 : convBase (tab1 T) dW ((1 : Fin 4) : ℕ) = T * (dW1 + dWs1) := by
      rw [show ((1 : Fin 4) : ℕ) = 1 from rfl, convBase_one, tab1_one, dWv1]
    have e2 : tab1 T 0 * XRamp 1 = T / 196 * XR1 := by rw [tab1_zero]; rfl
    rw [e1, e2]
    have hs : (√(T * (dW1 + dWs1)) + √(T / 196 * XR1)) ^ 2 ≤ (sA + sB) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (add_le_add hA hB) 2
    exact mul_le_mul (by linarith) hs (sq_nonneg _) (by linarith)
  exact trq_mono2 he hw hd

theorem cwb2 (c : ℝ) {T1 T2 e s2 s1 s0 sA sB : ℝ} (_hT1 : 0 ≤ T1) (_hT2 : 0 ≤ T2) (he : 0 < e)
    (h2 : √(2 * (T1 * Je gp2 1 + T2 * Je gp2 2)) ≤ s2) (h1 : √(T1 * Je gp2 1) ≤ s1) (h0 : √(T1 / 196 * Je gp2 0) ≤ s0)
    (hA : √(2 * (T1 * (dW1 + dWs1) + T2 * (dW2 + dWs2))) ≤ sA) (hB : √(T1 / 196 * XR2) ≤ sB) :
    (cv2 (rhoT c) gp2 rho0 e T1 T2).1 ≤ (cwV2 e s2 s1 s0 sA sB).1 ∧
      (cv2 (rhoT c) gp2 rho0 e T1 T2).2.1 ≤ (cwV2 e s2 s1 s0 sA sB).2.1 ∧
      (cv2 (rhoT c) gp2 rho0 e T1 T2).2.2 ≤ (cwV2 e s2 s1 s0 sA sB).2.2 := by
  have hr : rhoT c ≤ rhoM := rhoT_le c
  have hr0 := rhoT_one_nonneg c
  have hb := b22R_nonneg
  have t0 : tab2 T1 T2 0 = T1 / 196 := by simp [tab2]
  have t1 : tab2 T1 T2 1 = T1 := by simp [tab2]
  have t2 : tab2 T1 T2 2 = T2 := by simp [tab2]
  have hw : convWg (rhoT c) b22R b32R b33R (tab2 T1 T2) (Je gp2) NumD1.Glit 2
      ≤ (1 + rhoM) * (1 + b22R) ^ 2 * ((1 + NumD1.Glit 0) * s2 + 2 * NumD1.Glit 1 * s1 + NumD1.Glit 2 * s0) ^ 2 := by
    rw [convWg_two _ _ _ _ _ _ _ (Glit_nonneg 0) (Glit_nonneg 1) (Glit_nonneg 2) hb, t0, t1, t2]
    have hG0 := Glit_nonneg 0; have hG1 := Glit_nonneg 1; have hG2 := Glit_nonneg 2
    have hs : ((1 + NumD1.Glit 0) * √(2 * (T1 * Je gp2 1 + T2 * Je gp2 2)) + 2 * NumD1.Glit 1 * √(T1 * Je gp2 1)
          + NumD1.Glit 2 * √(T1 / 196 * Je gp2 0)) ^ 2
        ≤ ((1 + NumD1.Glit 0) * s2 + 2 * NumD1.Glit 1 * s1 + NumD1.Glit 2 * s0) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 + NumD1.Glit 0)
      have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 2 * NumD1.Glit 1)
      have := mul_le_mul_of_nonneg_left h0 hG2
      linarith
    have hp : (1 + rhoT c) * (1 + b22R) ^ 2 ≤ (1 + rhoM) * (1 + b22R) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    exact mul_le_mul hp hs (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
  have hd : convDg (rhoT c) dW XRamp (tab2 T1 T2) 2 ≤ (1 + rhoM) * (sA + sB) ^ 2 := by
    unfold convDg
    have e1 : convBase (tab2 T1 T2) dW ((2 : Fin 4) : ℕ) = 2 * (T1 * (dW1 + dWs1) + T2 * (dW2 + dWs2)) := by
      rw [show ((2 : Fin 4) : ℕ) = 2 from rfl, convBase_two, t1, t2, dWv1, dWv2]
    have e2 : tab2 T1 T2 0 * XRamp 2 = T1 / 196 * XR2 := by rw [t0]; rfl
    rw [e1, e2]
    have hs : (√(2 * (T1 * (dW1 + dWs1) + T2 * (dW2 + dWs2))) + √(T1 / 196 * XR2)) ^ 2 ≤ (sA + sB) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (add_le_add hA hB) 2
    exact mul_le_mul (by linarith) hs (sq_nonneg _) (by linarith)
  exact trq_mono2 he hw hd

theorem cv2_fst_nonneg2 (c : ℝ) {T1 T2 e : ℝ} (he : 0 < e) : 0 ≤ (cv2 (rhoT c) gp2 rho0 e T1 T2).1 := by
  unfold cv2
  have := convWg_nonneg (rhoT_one_nonneg c) (tab2 T1 T2) (Je gp2) NumD1.Glit 2
  have := convDg_nonneg' (rhoT_one_nonneg c) (tab2 T1 T2) 2
  have he2 : 0 ≤ 1 + e⁻¹ := by have := inv_pos.2 he; linarith
  have := gp2_pos
  simp only
  exact add_nonneg (mul_nonneg (by linarith) (by assumption)) (div_nonneg (mul_nonneg he2 (by assumption)) this.le)


theorem dWv3 : Conv.dW 3 = dW3 + dWs3 := by simp [Conv.dW, dWram]

theorem Je2_4 : 0 ≤ Je gp2 4 := Je_nonneg gp2_pos (by simp)

/-- The `k = 3` sqrt-free form (`Q₃..Q₀` of `convWg3_comb` at `ρ_M`). -/
def cwV3 (e s3 s2 s1 s0 sA sB : ℝ) : ℝ × ℝ × ℝ :=
  let tw := (1 + rhoM) * (((1 + b33R) * (1 + NumD1.Glit 0)) * s3
    + ((1 + b33R) * (3 * NumD1.Glit 1) + b32R * (1 + NumD1.Glit 0)) * s2
    + ((1 + b33R) * (3 * NumD1.Glit 2) + b32R * (2 * NumD1.Glit 1)) * s1
    + ((1 + b33R) * NumD1.Glit 3 + b32R * NumD1.Glit 2) * s0) ^ 2
  let td := (1 + rhoM) * (sA + sB) ^ 2
  ((1 + e) * tw + (1 + e⁻¹) * td / gp2, (1 + e) * tw, (1 + e) * rho0 * tw + (1 + e⁻¹) * td)

theorem tab3_vals (T1 T2 T3 : ℝ) : tab3 T1 T2 T3 0 = T1 / 196 ∧ tab3 T1 T2 T3 1 = T1 ∧ tab3 T1 T2 T3 2 = T2 ∧
    tab3 T1 T2 T3 3 = T3 := by
  simp [tab3, tab2]

theorem cwb3 (c : ℝ) {T1 T2 T3 e r s3 s2 s1 s0 sA sB : ℝ} (hT1 : 0 ≤ T1) (hT2 : 0 ≤ T2) (hT3 : 0 ≤ T3) (he : 0 < e)
    (hr : √(Je gp2 2 * Je gp2 4) ≤ r)
    (h3 : √(5 * (T1 * Je gp2 1 + 3 * T2 * Je gp2 2 + T3 * (r + c1W * Je gp2 2))) ≤ s3)
    (h2 : √(2 * (T1 * Je gp2 1 + T2 * Je gp2 2)) ≤ s2) (h1 : √(T1 * Je gp2 1) ≤ s1)
    (h0 : √(T1 / 196 * Je gp2 0) ≤ s0)
    (hA : √(5 * (T1 * (dW1 + dWs1) + 3 * T2 * (dW2 + dWs2) + T3 * (dW3 + dWs3))) ≤ sA)
    (hB : √(T1 / 196 * XR3) ≤ sB) :
    (cv3 (rhoT c) gp2 rho0 e T1 T2 T3).1 ≤ (cwV3 e s3 s2 s1 s0 sA sB).1 ∧
      (cv3 (rhoT c) gp2 rho0 e T1 T2 T3).2.1 ≤ (cwV3 e s3 s2 s1 s0 sA sB).2.1 ∧
      (cv3 (rhoT c) gp2 rho0 e T1 T2 T3).2.2 ≤ (cwV3 e s3 s2 s1 s0 sA sB).2.2 := by
  have hr0 : rhoT c ≤ rhoM := rhoT_le c
  have hρ0 := rhoT_one_nonneg c
  obtain ⟨t0, t1, t2, t3⟩ := tab3_vals T1 T2 T3
  have hG := Glit_nonneg
  have := hG 0; have := hG 1; have := hG 2; have := hG 3
  have hb32 : (0 : ℝ) ≤ b32R := by unfold b32R; norm_num
  have hb33 : (0 : ℝ) ≤ b33R := by unfold b33R; norm_num
  have j0 : Jx gp2 0 = Je gp2 0 := by simp [Jx]
  have j1 : Jx gp2 1 = Je gp2 1 := by simp [Jx]
  have j2 : Jx gp2 2 = Je gp2 2 := by simp [Jx]
  have j3 : Jx gp2 3 ≤ r + c1W * Je gp2 2 := by
    show (if (3 : ℕ) = 3 then √(Je gp2 2 * Je gp2 4) + c1W * Je gp2 2 else Je gp2 3) ≤ _
    rw [if_pos rfl]; linarith
  have hw : convWg (rhoT c) b22R b32R b33R (tab3 T1 T2 T3) (Jx gp2) NumD1.Glit 3
      ≤ (1 + rhoM) * (((1 + b33R) * (1 + NumD1.Glit 0)) * s3
        + ((1 + b33R) * (3 * NumD1.Glit 1) + b32R * (1 + NumD1.Glit 0)) * s2
        + ((1 + b33R) * (3 * NumD1.Glit 2) + b32R * (2 * NumD1.Glit 1)) * s1
        + ((1 + b33R) * NumD1.Glit 3 + b32R * NumD1.Glit 2) * s0) ^ 2 := by
    rw [convWg3_comb hG]
    have x3 : √(X3 (tab3 T1 T2 T3) (Jx gp2)) ≤ s3 := by
      refine le_trans (Real.sqrt_le_sqrt ?_) h3
      simp only [X3, t1, t2, t3, j1, j2]
      have := mul_le_mul_of_nonneg_left j3 hT3; nlinarith
    have x2 : √(X2 (tab3 T1 T2 T3) (Jx gp2)) ≤ s2 := by simp only [X2, t1, t2, j1, j2]; exact h2
    have x1 : √(X1 (tab3 T1 T2 T3) (Jx gp2)) ≤ s1 := by simp only [X1, t1, j1]; exact h1
    have x0 : √(X0 (tab3 T1 T2 T3) (Jx gp2)) ≤ s0 := by simp only [X0, t0, j0]; exact h0
    refine mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) ?_ 2) (sq_nonneg _) (by linarith)
    have := mul_le_mul_of_nonneg_left x3 (show (0 : ℝ) ≤ (1 + b33R) * (1 + NumD1.Glit 0) by positivity)
    have := mul_le_mul_of_nonneg_left x2
      (show (0 : ℝ) ≤ (1 + b33R) * (3 * NumD1.Glit 1) + b32R * (1 + NumD1.Glit 0) by positivity)
    have := mul_le_mul_of_nonneg_left x1
      (show (0 : ℝ) ≤ (1 + b33R) * (3 * NumD1.Glit 2) + b32R * (2 * NumD1.Glit 1) by positivity)
    have := mul_le_mul_of_nonneg_left x0 (show (0 : ℝ) ≤ (1 + b33R) * NumD1.Glit 3 + b32R * NumD1.Glit 2 by positivity)
    linarith
  have hd : convDg (rhoT c) dW XRamp (tab3 T1 T2 T3) 3 ≤ (1 + rhoM) * (sA + sB) ^ 2 := by
    unfold convDg
    have e1 : convBase (tab3 T1 T2 T3) dW ((3 : Fin 4) : ℕ)
        = 5 * (T1 * (dW1 + dWs1) + 3 * T2 * (dW2 + dWs2) + T3 * (dW3 + dWs3)) := by
      rw [show ((3 : Fin 4) : ℕ) = 3 from rfl, convBase_three, t1, t2, t3, dWv1, dWv2, dWv3]
    have e2 : tab3 T1 T2 T3 0 * XRamp 3 = T1 / 196 * XR3 := by rw [t0]; rfl
    rw [e1, e2]
    have hs : (√(5 * (T1 * (dW1 + dWs1) + 3 * T2 * (dW2 + dWs2) + T3 * (dW3 + dWs3))) + √(T1 / 196 * XR3)) ^ 2
        ≤ (sA + sB) ^ 2 := pow_le_pow_left₀ (by positivity) (add_le_add hA hB) 2
    exact mul_le_mul (by linarith) hs (sq_nonneg _) (by linarith)
  have := trq_mono2 he hw hd
  unfold cv3 cwV3
  exact this

theorem cv3_fst_nonneg (c : ℝ) {T1 T2 T3 e : ℝ} (he : 0 < e) : 0 ≤ (cv3 (rhoT c) gp2 rho0 e T1 T2 T3).1 := by
  unfold cv3
  have := convWg_nonneg (rhoT_one_nonneg c) (tab3 T1 T2 T3) (Jx gp2) NumD1.Glit 3
  have := convDg_nonneg' (rhoT_one_nonneg c) (tab3 T1 T2 T3) 3
  have he2 : 0 ≤ 1 + e⁻¹ := by have := inv_pos.2 he; linarith
  have := gp2_pos
  exact add_nonneg (mul_nonneg (by linarith) (by assumption)) (div_nonneg (mul_nonneg he2 (by assumption)) this.le)

/-- **The Φ triple below literals.** -/
theorem phi_bnd {A Bc K GG C : ℝ} (hA : PW2.D2.cA ≤ A) (hB : PW2.D2.cB ≤ Bc) (hK : PW2.D2.k2T gp2 ≤ K)
    (hG : PW2.D2.ggT gp2 ≤ GG) (hC : PW2.D2.C0 ≤ C) :
    (phiT gp2 rho0).1 ≤ A * K + Bc * GG + C / gp2 ∧ (phiT gp2 rho0).2.1 ≤ A * K + Bc * GG ∧
      (phiT gp2 rho0).2.2 ≤ rho0 * (A * K + Bc * GG) + C := by
  have hk0 : 0 ≤ PW2.D2.k2T gp2 := mul_nonneg PW2.D2.rhoM_one_nonneg (PW2.D2.convK_nonneg _ _ _ _)
  have hg0 : 0 ≤ PW2.D2.ggT gp2 := by
    unfold PW2.D2.ggT PW2.D2.k3T
    have := mul_nonneg PW2.D2.rhoM_one_nonneg (PW2.D2.convK_nonneg PW2.D2.FR (Jx gp2) NumD1.Glit 3); positivity
  have hcA := PW2.D2.cA_nonneg; have hcB := PW2.D2.cB_nonneg
  have h1 : PW2.D2.cA * PW2.D2.k2T gp2 + PW2.D2.cB * PW2.D2.ggT gp2 ≤ A * K + Bc * GG :=
    add_le_add (mul_le_mul hA hK hk0 (hcA.trans hA)) (mul_le_mul hB hG hg0 (hcB.trans hB))
  have hρ : (0 : ℝ) ≤ rho0 := by unfold rho0; norm_num
  have hgp := gp2_pos
  refine ⟨?_, h1, ?_⟩
  · unfold phiT; simp only
    have := div_le_div_of_nonneg_right hC hgp.le; linarith
  · unfold phiT; simp only
    have := mul_le_mul_of_nonneg_left h1 hρ; linarith


end CWFlow.Hairclip.Step3.SA.D1.Asm2.S
