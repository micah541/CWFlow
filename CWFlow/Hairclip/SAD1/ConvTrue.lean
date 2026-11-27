import CWFlow.Hairclip.SAD1.ConvCore3
import CWFlow.Hairclip.SAD1.HypT

/-!
# The conversion lemma A:lem:conv in the **true reading** (REVIEW_CONV R-2, route (a))

Records `writeup/lean_wp/CONV_FIX2/`. `conv_core3` (`ConvCore3.lean`) at the chart shift `c = −σ_tip` and the table
shift `ct = yShift`:

* every chart input is the certified true-reading one (`RampChartC (−σ_tip)`, `DProfFactsC (−σ_tip)`,
  `n1_chart`, `b0_dprof`); the sliver sups `G` are those of `ζ(σ − σ_tip)` on `σ ∈ [14 − eR, 28 + 2⁻¹⁹]`
  (`f12_sliver` `F1.G_needed`: built with `X0lo = 2.2490776505 ≤ −σ_tip`, so it covers every `c` of the enclosure);
* the tables are the chain's, at `W(y + yShift)` (`assembly_arb.py:38, 53`);
* the **only meeting point** of the two shifts is table weight `W(Y + yShift)` against the chart's weight transfer
  `W(Y + c)/W(σ + c)` (REVIEW_CONV R-2). `wW_mix` proves the case split:
  `c ≤ yShift ⇒ W(t + yShift) ≤ W(t + c)` (factor 1), and
  `yShift < c ≤ tipHi ⇒ W(t + yShift) ≤ (1 + 4.8·10⁻¹²) W(t + c)`, for every curve point `t = Y(σ)` of the chart
  (`t ∈ [14 − 2⁻¹⁹ − eR, 28 + 2⁻¹⁹ + eR]`). Hence the weight transfer at mixed shifts holds with
  `1 + ρ = (1 + ρ_meas)(1 + mixK c)` (`transfer_mix`), and the core applies with `ρ = rhoT c`.

`conv_true : ConvRampStatementT`; `conv_true_unif`: the same with the worst case `ρ = (1 + ρ_meas)(1 + 4.8e-12) − 1`
for every `c` in the enclosure; `conv_true_of_SAHypT`: the instance under `SAHypT` at one `τ ∈ [τ₁, τ′]`.
-/

open Set Real MeasureTheory intervalIntegral Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.TR

open Conv

/-! ### The mixed-shift factor (case split) -/

theorem mixK_nonneg (c : ℝ) : 0 ≤ mixK c := by
  unfold mixK kapMix; split_ifs <;> norm_num

theorem mixK_le (c : ℝ) : mixK c ≤ kapMix := by
  unfold mixK kapMix; split_ifs <;> norm_num

/-- `δ(2x + δ) ≤ e(1 + x²)` for `x ≥ 16.249`, `δ = 1.95·10⁻¹¹`, `e = 2.392·10⁻¹²`. -/
theorem quad_mix {x dd : ℝ} (hx : 16.249 ≤ x) (hd0 : 0 ≤ dd) (hd1 : dd ≤ 195 / 10 ^ 13) :
    dd * (2 * x + dd) ≤ 2392 / 10 ^ 15 * (1 + x ^ 2) := by
  have h1 : dd * (2 * x + dd) ≤ 195 / 10 ^ 13 * (2 * x + 195 / 10 ^ 13) :=
    mul_le_mul hd1 (by linarith) (by linarith) (by norm_num)
  have h2 : 0 ≤ (x - 16.249) * (2392 / 10 ^ 15 * (x + 16.249) - 2 * (195 / 10 ^ 13)) :=
    mul_nonneg (by linarith) (by nlinarith)
  nlinarith

/-- **The mixed-shift factor, case split** (REVIEW_CONV R-2). For a curve point `t` of the chart range and a chart
shift `c` in the tip enclosure, `W(t + yShift) ≤ (1 + mixK c) W(t + c)`: factor `1` if `c ≤ yShift` (`W`
decreasing), `1 + 4.8·10⁻¹²` if `c > yShift` (`c − yShift ≤ tipHi − yShift = 1.95·10⁻¹¹`). -/
theorem wW_mix {c t : ℝ} (hc0 : tipLo ≤ c) (hc1 : c ≤ tipHi) (ht0 : 14 - ws19 - eR ≤ t)
    (ht1 : t ≤ 28 + ws19 + eR) : wW (t + yShift) ≤ (1 + mixK c) * wW (t + c) := by
  have hx0 : 16.249 ≤ t + yShift := by norm_num [ws19, eR, yShift] at ht0 ⊢; linarith
  have hc0' : 0 ≤ t + c := by norm_num [ws19, eR, tipLo] at ht0 hc0 ⊢; linarith
  have hxc1 : t + c ≤ 30.25 := by norm_num [ws19, eR, tipHi] at ht1 hc1 ⊢; linarith
  have hxs1 : t + yShift ≤ 30.25 := by norm_num [ws19, eR, yShift] at ht1 ⊢; linarith
  rw [wW_eq (by linarith) hxs1, wW_eq hc0' hxc1]
  unfold mixK
  split_ifs with hc
  · -- `c ≤ yShift`: `W` is decreasing on `[0, 30.25]`
    rw [add_zero, one_mul]
    have hle : 1 + (t + c) ^ 2 ≤ 1 + (t + yShift) ^ 2 := by nlinarith
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hle 2)
  · -- `yShift < c ≤ tipHi`
    rw [not_le] at hc
    set x := t + yShift with hxdef
    set dd := c - yShift with hdd
    have hd0 : 0 ≤ dd := by linarith
    have hd1 : dd ≤ 195 / 10 ^ 13 := by
      have : c - yShift ≤ tipHi - yShift := by linarith
      calc dd ≤ tipHi - yShift := this
        _ = 195 / 10 ^ 13 := by norm_num [tipHi, yShift]
    have hxc : t + c = x + dd := by rw [hxdef, hdd]; ring
    rw [hxc]
    have hA : 0 < 1 + x ^ 2 := by positivity
    have hB : 1 + (x + dd) ^ 2 ≤ (1 + 2392 / 10 ^ 15) * (1 + x ^ 2) := by
      have := quad_mix hx0 hd0 hd1
      nlinarith
    have hB0 : 0 ≤ 1 + (x + dd) ^ 2 := by positivity
    have hsq : (1 + (x + dd) ^ 2) ^ 2 ≤ (1 + kapMix) * (1 + x ^ 2) ^ 2 := by
      have h1 : (1 + (x + dd) ^ 2) ^ 2 ≤ ((1 + 2392 / 10 ^ 15) * (1 + x ^ 2)) ^ 2 :=
        pow_le_pow_left₀ hB0 hB 2
      have h2 : ((1 + 2392 / 10 ^ 15 : ℝ) * (1 + x ^ 2)) ^ 2 ≤ (1 + kapMix) * (1 + x ^ 2) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by norm_num [kapMix]) (by positivity)
      exact h1.trans h2
    have hpA : 0 < (1 + x ^ 2) ^ 2 := by positivity
    have hpB : 0 < (1 + (x + dd) ^ 2) ^ 2 := by positivity
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hpA hpB, one_mul]
    exact hsq

theorem one_add_rhoT (c : ℝ) : 1 + rhoT c = (1 + rhoR) * (1 + mixK c) := by unfold rhoT; ring

theorem rhoR_nonneg : 0 ≤ rhoR := by norm_num [rhoR]

/-- **The weight transfer at mixed shifts**: the chart's `Y′(σ/Y)^{2m} W(Y + c)/W(σ + c) ≤ 1 + ρ_meas` and
`|Y − σ| ≤ eR` give `Y′(σ/Y)^{2m} W(Y + yShift)/W(σ + c) ≤ 1 + rhoT c`. -/
theorem transfer_mix {c σ Y dY : ℝ} (m : ℕ) (hc0 : tipLo ≤ c) (hc1 : c ≤ tipHi)
    (hσ : σ ∈ Icc (14 - ws19) (28 + ws19)) (hY : |Y - σ| ≤ eR) (hdY : 0 < dY)
    (htr : dY * (σ / Y) ^ (2 * m) * wW (Y + c) / wW (σ + c) ≤ 1 + rhoR) :
    dY * (σ / Y) ^ (2 * m) * wW (Y + yShift) / wW (σ + c) ≤ 1 + rhoT c := by
  have hYa := abs_le.mp hY
  have hP : 0 ≤ dY * (σ / Y) ^ (2 * m) := mul_nonneg hdY.le (by rw [pow_mul]; positivity)
  have hmix := wW_mix (t := Y) hc0 hc1 (by linarith [hσ.1, hYa.1]) (by linarith [hσ.2, hYa.2])
  have hw := wW_pos (σ + c)
  calc dY * (σ / Y) ^ (2 * m) * wW (Y + yShift) / wW (σ + c)
      ≤ dY * (σ / Y) ^ (2 * m) * ((1 + mixK c) * wW (Y + c)) / wW (σ + c) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmix hP) hw.le
    _ = (1 + mixK c) * (dY * (σ / Y) ^ (2 * m) * wW (Y + c) / wW (σ + c)) := by ring
    _ ≤ (1 + mixK c) * (1 + rhoR) := mul_le_mul_of_nonneg_left htr (by linarith [mixK_nonneg c])
    _ = 1 + rhoT c := by rw [one_add_rhoT]; ring

/-! ### The statement and its proof -/

/-- **The conversion lemma A:lem:conv at one time `τ`, true reading** (route (a)): chart and `d` at the shift
`c = −σ_tip` (`RampChartC`, `DProfFactsC`), tables at `W(y + yShift)` (the chain's), sliver sups of `ζ(σ − σ_tip)`
on `σ ∈ [14 − eR, 28 + 2⁻¹⁹]` for `i ≤ k` (R-1, R-4), the tip enclosure; the right side with
`1 + ρ = (1 + ρ_meas)(1 + mixK(−σ_tip))`. -/
def ConvRampStatementT : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ : ℝ) (k : Fin 4) (F : ℝ → ℝ) (tab G : ℕ → ℝ) (η : ℝ),
    (∀ y ∈ Icc (14 : ℝ) 28, 0 ≤ F y) → ContinuousOn F (Icc (14 : ℝ) 28) →
    (∀ y ∈ Icc (14 : ℝ) 28, ∀ m : ℕ, m ≤ k → F y * y ^ (2 * (m : ℤ) - 1) / wW (y + yShift) ≤ tab m) →
    (∀ i : ℕ, i ≤ k → ∀ σ ∈ Icc (14 - eR) (28 + ws19),
      |sDer i (fun σ' => (Step3.zeta (σ' + -S.sigmaTip))⁻¹) (Real.log σ) - (if i = 0 then 1 else 0)| ≤ G i) →
    TipEncl S → RampChartC (-S.sigmaTip) D B τ → DProfFactsC (-S.sigmaTip) D → |B.alpha τ| ≤ alpha1 →
    ContDiffOn ℝ 4 (B.w D τ) (Icc xIR0 xOR1) → 0 < η →
    (∫ s in (Real.log 14)..(Real.log 28), F (Real.exp s) * sDer k (B.vA τ) s ^ 2)
      ≤ (1 + η) * convWg (rhoT (-S.sigmaTip)) b22R b32R b33R tab (fun m => VSq (B.w D τ) m) G k
        + (1 + η⁻¹) * convDg (rhoT (-S.sigmaTip)) dW XRamp tab k

set_option pp.parens true in
#print ConvRampStatementT

/-- **`ConvRampStatementT` holds**: `conv_core3` at `c = −σ_tip`, `ct = yShift`, `ρ = rhoT c`. -/
theorem conv_true : ConvRampStatementT := by
  intro S D B τ k F tab G η hF0 hFc htab hG htip hRC hDP hα hw hη
  obtain ⟨W, hcov, hpt, hX, hXi⟩ := hRC
  obtain ⟨hc0, hc1⟩ := htip
  have hk3 : (k : ℕ) ≤ 3 := Nat.lt_succ_iff.mp k.isLt
  refine conv_core3 (-S.sigmaTip) yShift (rhoT (-S.sigmaTip)) b22R b32R b33R dW XRamp k F tab G η (B.vA τ)
    (B.w D τ) (dProfC D (B.alpha τ) (-S.sigmaTip)) W
    (by norm_num [xIR0, tipLo] at hc0 ⊢; linarith) (by norm_num [xOR1, tipHi] at hc1 ⊢; linarith) hF0 hFc htab
    (fun i hi σ hσ h14 => hG i hi σ ⟨sigma_ge_of_Y (hpt σ hσ).2.2.2.1 h14, hσ.2⟩) hcov (fun σ hσ => ?_)
    (hXi k) (hX k)
    ((dProfC_contDiffOn D (B.alpha τ) _).mono fun y hy => by have := hy.1; show (0 : ℝ) < y; linarith)
    (fun m hm => ?_) hw hη
  · obtain ⟨h1, h2, h3, h4, -, h6, -, h8, h9, h10, -⟩ := hpt σ hσ
    exact ⟨h1, h2, h3, fun m hm => transfer_mix m hc0 hc1 hσ h4 h2 (h6 m (hm.trans hk3)), h8, h9, h10⟩
  · have hm4 : m < 4 := by omega
    have := hDP.wnorm (B.alpha τ) hα ⟨m, hm4⟩
    simpa [dW, hm4] using this

/-- The worst case over the enclosure: `rhoT c ≤ (1 + ρ_meas)(1 + 4.8·10⁻¹²) − 1`. -/
theorem rhoT_le (c : ℝ) : rhoT c ≤ (1 + rhoR) * (1 + kapMix) - 1 := by
  unfold rhoT
  have := mixK_le c
  nlinarith [rhoR_nonneg]

/-- `convWg`, `convDg` are monotone in `ρ` (they are `(1 + ρ)` times a square). -/
theorem convWg_mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') (b22 b32 b33 : ℝ) (a J G : ℕ → ℝ) (k : ℕ) :
    convWg ρ b22 b32 b33 a J G k ≤ convWg ρ' b22 b32 b33 a J G k := by
  unfold convWg
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

theorem convDg_mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') (dWv : ℕ → ℝ) (X : Fin 4 → ℝ) (a : ℕ → ℝ) (k : Fin 4) :
    convDg ρ dWv X a k ≤ convDg ρ' dWv X a k := by
  unfold convDg
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- **The true-reading conversion lemma with the uniform worst-case factor** `1 + ρ = (1 + ρ_meas)(1 + 4.8e-12)`
(what `d1_replay_v2.py` evaluates). -/
theorem conv_true_unif (S : Shrinker) (D : SlowData) (B : BSData) (τ : ℝ) (k : Fin 4) (F : ℝ → ℝ)
    (tab G : ℕ → ℝ) (η : ℝ) (hF0 : ∀ y ∈ Icc (14 : ℝ) 28, 0 ≤ F y) (hFc : ContinuousOn F (Icc (14 : ℝ) 28))
    (htab : ∀ y ∈ Icc (14 : ℝ) 28, ∀ m : ℕ, m ≤ k → F y * y ^ (2 * (m : ℤ) - 1) / wW (y + yShift) ≤ tab m)
    (hG : ∀ i : ℕ, i ≤ k → ∀ σ ∈ Icc (14 - eR) (28 + ws19),
      |sDer i (fun σ' => (Step3.zeta (σ' + -S.sigmaTip))⁻¹) (Real.log σ) - (if i = 0 then 1 else 0)| ≤ G i)
    (htip : TipEncl S) (hRC : RampChartC (-S.sigmaTip) D B τ) (hDP : DProfFactsC (-S.sigmaTip) D)
    (hα : |B.alpha τ| ≤ alpha1) (hw : ContDiffOn ℝ 4 (B.w D τ) (Icc xIR0 xOR1)) (hη : 0 < η) :
    (∫ s in (Real.log 14)..(Real.log 28), F (Real.exp s) * sDer k (B.vA τ) s ^ 2)
      ≤ (1 + η) * convWg ((1 + rhoR) * (1 + kapMix) - 1) b22R b32R b33R tab (fun m => VSq (B.w D τ) m) G k
        + (1 + η⁻¹) * convDg ((1 + rhoR) * (1 + kapMix) - 1) dW XRamp tab k := by
  refine (conv_true S D B τ k F tab G η hF0 hFc htab hG htip hRC hDP hα hw hη).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (convWg_mono (rhoT_le _) _ _ _ _ _ _ _) (by linarith)
  · exact mul_le_mul_of_nonneg_left (convDg_mono (rhoT_le _) _ _ _ _) (by positivity)

/-- **The instance under `SAHypT`** at one `τ ∈ [τ₁, τ′]` (chart, `d` tables, tip enclosure, `|α| ≤ α₁` and
`w ∈ C⁴` from the hypothesis set). -/
theorem conv_true_of_SAHypT {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}
    (hH : SAHypT S D B τ' N2) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') (k : Fin 4) (F : ℝ → ℝ) (tab G : ℕ → ℝ) (η : ℝ)
    (hF0 : ∀ y ∈ Icc (14 : ℝ) 28, 0 ≤ F y) (hFc : ContinuousOn F (Icc (14 : ℝ) 28))
    (htab : ∀ y ∈ Icc (14 : ℝ) 28, ∀ m : ℕ, m ≤ k → F y * y ^ (2 * (m : ℤ) - 1) / wW (y + yShift) ≤ tab m)
    (hG : ∀ i : ℕ, i ≤ k → ∀ σ ∈ Icc (14 - eR) (28 + ws19),
      |sDer i (fun σ' => (Step3.zeta (σ' + -S.sigmaTip))⁻¹) (Real.log σ) - (if i = 0 then 1 else 0)| ≤ G i)
    (hη : 0 < η) :
    (∫ s in (Real.log 14)..(Real.log 28), F (Real.exp s) * sDer k (B.vA τ) s ^ 2)
      ≤ (1 + η) * convWg (rhoT (-S.sigmaTip)) b22R b32R b33R tab (fun m => VSq (B.w D τ) m) G k
        + (1 + η⁻¹) * convDg (rhoT (-S.sigmaTip)) dW XRamp tab k :=
  conv_true S D B τ k F tab G η hF0 hFc htab hG hH.tip (hH.chart τ hτ) hH.dprof (hH.alpha_le τ hτ)
    (hH.w_contDiffOn hτ) hη

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.TR.wW_mix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wW_mix
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.TR.transfer_mix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms transfer_mix
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.TR.conv_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms conv_true
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.TR.conv_true_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms conv_true_unif
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.TR.conv_true_of_SAHypT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms conv_true_of_SAHypT

end CWFlow.Hairclip.Step3.SA.D1.TR
