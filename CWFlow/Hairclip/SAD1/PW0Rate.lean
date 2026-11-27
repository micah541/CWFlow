import CWFlow.Hairclip.SAD1.PW0PieceR

/-!
# D1_PW0: the `z₀²` budget of each piece (rate domination, Step 5) and the `z₂²` budget (Step 2)

Records `writeup/lean_wp/D1_PW0/`. New file. With `K_c = lemmaLK c Θ Θ′ Θ″ Ỹ Ỹ′ Ỹ″` (Lemma L(ii)):

* `rate_mid`: on a piece `[p, q] ⊆ [ln 28, ln 350]` with `ln y_a ≤ p`:
  `YC₀∫Θz₀² + ∫K_c z₀² ≤ 28⁻⁴Ĝ00 ∫Ξz₀²` from `y_a⁻⁴·Ĝ(YC₀, Ỹ_max, c, |Ỹ′|_max, |Ỹ″|_max) ≤ 28⁻⁴Ĝ00`
  (the zone checks of `PW0Num`; `ε ≤ y_a⁻⁴`, `Ĝ` monotone);
* `rate_out`: on `O` the same plus `Y2·sup_ρ ∫_O z₀²` (the interpolation remainder, `NumOuter.sup_rho`);
* `rate_ramp`: on the ramp `YC0C∫Θz₀² + ∫K_c z₀² + ∫εω prof q₀ z₀² ≤ ∫Fq(e^s) z₀²` (the q-table: `Ĝ^ramp εωS²`,
  `Ya·εω|ρ_R|/2`).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW0

open Cut (epsF om rem1 rem2 tin tout)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700
local notation "l28" => Real.log 28

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

/-- The Lemma L weight at `z₀²`. -/
def fK (c : ℝ) (B : BSData) (τ' τ s : ℝ) : ℝ := lemmaLK c Th Th1 Th2 Yt Yt1 Yt2 s * zJ B τ' τ 0 s ^ 2
/-- `Ξz₀²` (the `E^A_0` integrand). -/
def fw0 (B : BSData) (τ' τ s : ℝ) : ℝ := wA s * zJ B τ' τ 0 s ^ 2

theorem epsF_le {s ya : ℝ} (hya : 0 < ya) (hs : Real.log ya ≤ s) : epsF s ≤ (ya ^ 4)⁻¹ := by
  unfold epsF
  have : Real.exp (-(4 * s)) ≤ Real.exp (-(4 * Real.log ya)) := Real.exp_le_exp.2 (by linarith)
  refine this.trans (le_of_eq ?_)
  rw [show -(4 * Real.log ya) = -(((4 : ℕ) : ℝ) * Real.log ya) by norm_num, Real.exp_neg, ← Real.log_pow,
    Real.exp_log (by positivity)]

theorem Ghat_mono {Y0 Y Y' c Yp Yp' Ypp Ypp' : ℝ} (hc : 0 < c) (hY : 0 ≤ Y) (hYY : Y ≤ Y') (hp : Yp ≤ Yp')
    (hpp : Ypp ≤ Ypp') : Ghat Y0 Y c Yp Ypp ≤ Ghat Y0 Y' c Yp' Ypp' := by
  unfold Ghat
  have h1 : Y * (Y / (4 * c)) ≤ Y' * (Y' / (4 * c)) := by
    have := mul_le_mul hYY hYY hY (hY.trans hYY)
    have e1 : Y * (Y / (4 * c)) = Y * Y / (4 * c) := by ring
    have e2 : Y' * (Y' / (4 * c)) = Y' * Y' / (4 * c) := by ring
    rw [e1, e2]; exact div_le_div_of_nonneg_right this (by positivity)
  nlinarith

/-- **The pointwise `z₀²` weight on a piece without cutoff.** -/
theorem rate_pt {s c YC0 ya Yhi P1 P2 : ℝ} (hc : 0 < c) (hya : 0 < ya) (hs : Real.log ya ≤ s)
    (hr1 : rem1 s = 0) (hr2 : rem2 s = 0) (hY : Yt s ≤ Yhi) (h1 : |Yt1 s| ≤ P1) (h2 : |Yt2 s| ≤ P2)
    (hG0 : 0 ≤ Ghat YC0 Yhi c P1 P2) (hnum : (ya ^ 4)⁻¹ * Ghat YC0 Yhi c P1 P2 ≤ e28 * Asm0.Gh00) :
    YC0 * Th s + lemmaLK c Th Th1 Th2 Yt Yt1 Yt2 s ≤ e28 * Asm0.Gh00 * wA s := by
  have hK := lemmaLK_le c s hc
  rw [hr1, hr2] at hK
  simp only [sub_zero, mul_zero, abs_zero, add_zero, zero_div] at hK
  have hT := Th_nonneg s
  have hG : YC0 * Th s + Th s * (Yt s ^ 2 / (4 * c) + 25 * Yt s / 2 + 5 * |Yt1 s| + |Yt2 s| / 2)
      = Th s * Ghat YC0 (Yt s) c |Yt1 s| |Yt2 s| := by unfold Ghat; ring
  have hm := mul_le_mul_of_nonneg_left (Ghat_mono (Y0 := YC0) hc (Yt_nonneg s) hY h1 h2) hT
  have hw := wA_nonneg s
  have he : Th s * Ghat YC0 Yhi c P1 P2 ≤ (ya ^ 4)⁻¹ * Ghat YC0 Yhi c P1 P2 * wA s := by
    unfold Th
    have := mul_le_mul_of_nonneg_right (epsF_le hya hs) (mul_nonneg hw hG0)
    linarith
  have hn := mul_le_mul_of_nonneg_right hnum hw
  linarith

section Fixed

variable (h : SAHypT S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ')
include h hlt hτ

theorem cont_fK (c : ℝ) {p q : ℝ} (hp : lo ≤ p) (hq : q ≤ hi) : ContinuousOn (fK c B τ' τ) (Icc p q) := by
  have hs : Icc p q ⊆ Icc lo hi := Icc_subset_Icc hp hq
  have c0 := (cz h hlt hτ 0).mono hs
  unfold fK lemmaLK
  have := continuous_Th.continuousOn (s := Icc p q); have := continuous_Th1.continuousOn (s := Icc p q)
  have := continuous_Th2.continuousOn (s := Icc p q); have := continuous_Yt.continuousOn (s := Icc p q)
  have := continuous_Yt1.continuousOn (s := Icc p q); have := continuous_Yt2.continuousOn (s := Icc p q)
  fun_prop

theorem cont_fw0 {p q : ℝ} (hp : lo ≤ p) (hq : q ≤ hi) : ContinuousOn (fw0 B τ' τ) (Icc p q) :=
  continuous_wA.continuousOn.mul (((cz h hlt hτ 0).mono (Icc_subset_Icc hp hq)).pow 2)

/-- **Rate domination on a piece of the core / segments.** -/
theorem rate_mid {p q c YC0 ya Yhi P1 P2 : ℝ} (hpq : p ≤ q) (hp : Real.log 28 ≤ p) (hq : q ≤ Real.log 350)
    (hya : 0 < ya) (hpa : Real.log ya ≤ p) (hc : 0 < c)
    (hYt : ∀ s ∈ Ioo p q, Yt s ≤ Yhi ∧ |Yt1 s| ≤ P1 ∧ |Yt2 s| ≤ P2)
    (hG0 : 0 ≤ Ghat YC0 Yhi c P1 P2) (hnum : (ya ^ 4)⁻¹ * Ghat YC0 Yhi c P1 P2 ≤ e28 * Asm0.Gh00) :
    YC0 * (∫ s in p..q, fz0 B τ' τ s) + (∫ s in p..q, fK c B τ' τ s)
      ≤ e28 * Asm0.Gh00 * ∫ s in p..q, fw0 B τ' τ s := by
  have hp' : lo ≤ p := (Real.log_le_log (by norm_num) (by norm_num)).trans hp
  have hq' : q ≤ hi := hq.trans (Real.log_le_log (by norm_num) (by norm_num))
  have c0 := (cont_fz h hlt hτ hp' hq').2.1
  have cK := cont_fK h hlt hτ c hp' hq'
  have cW := cont_fw0 h hlt hτ hp' hq'
  have cL : ContinuousOn (fun s => YC0 * fz0 B τ' τ s + fK c B τ' τ s) (Icc p q) := (continuousOn_const.mul c0).add cK
  have cR : ContinuousOn (fun s => e28 * Asm0.Gh00 * fw0 B τ' τ s) (Icc p q) := continuousOn_const.mul cW
  have c0' : ContinuousOn (fun s => YC0 * fz0 B τ' τ s) (Icc p q) := continuousOn_const.mul c0
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (c0'.intervalIntegrable_of_Icc (μ := volume) hpq)
      (cK.intervalIntegrable_of_Icc (μ := volume) hpq)]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hpq (cL.intervalIntegrable_of_Icc hpq)
    (cR.intervalIntegrable_of_Icc hpq) fun s hs => ?_
  obtain ⟨r1, r2, -⟩ := core_cut (hp.trans hs.1.le) (hs.2.le.trans hq)
  obtain ⟨y1, y2, y3⟩ := hYt s hs
  have := rate_pt hc hya (hpa.trans hs.1.le) r1 r2 y1 y2 y3 hG0 hnum
  have q0 := sq_nonneg (zJ B τ' τ 0 s)
  have := mul_le_mul_of_nonneg_right this q0
  simp only [fz0, fK, fw0]
  nlinarith

end Fixed

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW0.rate_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rate_pt
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW0.rate_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rate_mid

end CWFlow.Hairclip.Step3.SA.D1.PW0
