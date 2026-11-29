import CWFlow.Hairclip.SAD1.PW1L4Defs

/-!
# D1_L1 unit C: **`L4Spec L4Yf L4Uf ofoot1`** (the localised `L⁴` identity at level 1)

Records `writeup/lean_wp/D1_L1/` (`LOG_C.md`). New file.

Two pieces on `[ln 14, ln 700]` with weights `φ₁ = Θ cos²θ`, `φ₂ = Θ sin²θ` (`Θ = Th`; both vanish at `ln 14`, `ln 700`;
`C¹`): `l4_gen` with `|φ′| ≤ √φ (k₁ + k₂)`, `k₁ = √Θ g` (the `κ`, `q` part), `k₂ = 2√(εω)|η′||cosθ|` resp.
`|sinθ|` (the cutoff part: the ramp foot on `P₁`, the outer foot on `P₂`), `|z₁| ≤ M1f`; then `alloc3` with
`P₁`: `d₁, μ₁, ε₂ = c_f/W_C`; `P₂`: `d₂, μ₂, ε₂ = Z₁μ_o`; foot data `∫k₂²M²z₂² ≤ c_f² ∫_ramp εω z₂²` resp.
`≤ Z₁² HF N̄₂²`.

* `l4Spec_holds : L4Spec L4Yf L4Uf ofoot1`;
* `L4_int`: integrability of `Θ(L4Yf z₂² + L4Uf z₃²)` on `[ln 14, ln 700]`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW1

open LemmaO (sstep sstep1)
open PW0 (Th Th1 K0 aO)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700
local notation "l28" => Real.log 28
local notation "l350" => Real.log 350

/-! ### Continuity, derivative -/

theorem cont_sstep : Continuous sstep := LemmaO.contDiff_sstep.continuous
theorem cont_sstep1 : Continuous sstep1 :=
  continuous_iff_continuousAt.2 fun x => (LemmaO.hasDerivAt_sstep1 x).continuousAt
theorem cont_tz : Continuous tz := by unfold tz; fun_prop
theorem cont_th : Continuous th := by unfold th; exact continuous_const.mul (cont_sstep.comp cont_tz)
theorem cont_thd : Continuous thd := by
  unfold thd; exact continuous_const.mul ((cont_sstep1.comp cont_tz).div_const _)

theorem hasDerivAt_th (s : ℝ) : HasDerivAt th (thd s) s := by
  have htz : HasDerivAt tz (1 / l75) s := by
    unfold tz; simpa using ((hasDerivAt_id s).sub_const (Real.log 250)).div_const l75
  have := ((LemmaO.hasDerivAt_sstep (tz s)).comp s htz).const_mul (π / 2)
  unfold th thd; exact this.congr_deriv (by ring)

def phi1 (s : ℝ) : ℝ := Th s * chi1 s
def phi2 (s : ℝ) : ℝ := Th s * chi2 s
def phi1d (s : ℝ) : ℝ := Th1 s * chi1 s + Th s * (2 * Real.cos (th s) * (-Real.sin (th s)) * thd s)
def phi2d (s : ℝ) : ℝ := Th1 s * chi2 s + Th s * (2 * Real.sin (th s) * Real.cos (th s) * thd s)
def k11 (s : ℝ) : ℝ := √(Th s) * g1 s
def k12 (s : ℝ) : ℝ := √(Th s) * g2 s
def k21 (s : ℝ) : ℝ := 2 * √(K0 s) * |Cut.eta1 s| * |Real.cos (th s)|
def k22 (s : ℝ) : ℝ := 2 * √(K0 s) * |Cut.eta1 s| * |Real.sin (th s)|

theorem hasDerivAt_phi1 (s : ℝ) : HasDerivAt phi1 (phi1d s) s := by
  have := (PW0.hasDerivAt_Th s).mul (((Real.hasDerivAt_cos (th s)).comp s (hasDerivAt_th s)).pow 2)
  unfold phi1 phi1d chi1
  exact this.congr_deriv (by simp only [Pi.pow_apply, Pi.mul_apply, Function.comp_apply]; ring)
theorem hasDerivAt_phi2 (s : ℝ) : HasDerivAt phi2 (phi2d s) s := by
  have := (PW0.hasDerivAt_Th s).mul (((Real.hasDerivAt_sin (th s)).comp s (hasDerivAt_th s)).pow 2)
  unfold phi2 phi2d chi2
  exact this.congr_deriv (by simp only [Pi.pow_apply, Pi.mul_apply, Function.comp_apply]; ring)

theorem cont_phi1 : Continuous phi1 := by unfold phi1 chi1; exact PW0.continuous_Th.mul ((Real.continuous_cos.comp cont_th).pow 2)
theorem cont_phi2 : Continuous phi2 := by unfold phi2 chi2; exact PW0.continuous_Th.mul ((Real.continuous_sin.comp cont_th).pow 2)
theorem cont_phi1d : Continuous phi1d := by
  unfold phi1d chi1
  have := cont_th; have := cont_thd; have := PW0.continuous_Th; have := PW0.continuous_Th1; fun_prop
theorem cont_phi2d : Continuous phi2d := by
  unfold phi2d chi2
  have := cont_th; have := cont_thd; have := PW0.continuous_Th; have := PW0.continuous_Th1; fun_prop
theorem cont_k11 : Continuous k11 := by
  unfold k11 g1; have := cont_th; have := cont_thd; have := PW0.continuous_Th; fun_prop
theorem cont_k12 : Continuous k12 := by
  unfold k12 g2; have := cont_th; have := cont_thd; have := PW0.continuous_Th; fun_prop
theorem cont_k21 : Continuous k21 := by
  unfold k21; have := cont_th; have := PW0.continuous_K0; have := Cut.continuous_eta1; fun_prop
theorem cont_k22 : Continuous k22 := by
  unfold k22; have := cont_th; have := PW0.continuous_K0; have := Cut.continuous_eta1; fun_prop

theorem phi1_nonneg (s : ℝ) : 0 ≤ phi1 s := mul_nonneg (PW0.Th_nonneg s) (sq_nonneg _)
theorem phi2_nonneg (s : ℝ) : 0 ≤ phi2 s := mul_nonneg (PW0.Th_nonneg s) (sq_nonneg _)
theorem k11_nonneg (s : ℝ) : 0 ≤ k11 s := by unfold k11 g1; positivity
theorem k12_nonneg (s : ℝ) : 0 ≤ k12 s := by unfold k12 g2; positivity
theorem k21_nonneg (s : ℝ) : 0 ≤ k21 s := by unfold k21; positivity
theorem k22_nonneg (s : ℝ) : 0 ≤ k22 s := by unfold k22; positivity

/-! ### The pointwise derivative bound -/

theorem pt_bound (E η η1 c σ td : ℝ) (hE : 0 ≤ E) (hσ : |σ| ≤ 1) :
    |(-5 * (E ^ 2 * η ^ 2) + E ^ 2 * (2 * η * η1)) * c ^ 2 + E ^ 2 * η ^ 2 * (2 * c * σ * td)|
      ≤ E * |η| * |c| * (E * |η| * (5 * |c| + 2 * |td|) + 2 * E * |η1| * |c|) := by
  have e : (-5 * (E ^ 2 * η ^ 2) + E ^ 2 * (2 * η * η1)) * c ^ 2 + E ^ 2 * η ^ 2 * (2 * c * σ * td)
      = -(5 * E ^ 2 * η ^ 2 * c ^ 2) + (2 * E ^ 2 * c ^ 2) * (η * η1) + (2 * E ^ 2 * η ^ 2) * (c * σ * td) := by ring
  rw [e]
  have t1 := abs_add_le (-(5 * E ^ 2 * η ^ 2 * c ^ 2) + (2 * E ^ 2 * c ^ 2) * (η * η1)) ((2 * E ^ 2 * η ^ 2) * (c * σ * td))
  have t2 := abs_add_le (-(5 * E ^ 2 * η ^ 2 * c ^ 2)) ((2 * E ^ 2 * c ^ 2) * (η * η1))
  rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 5 * E ^ 2 * η ^ 2 * c ^ 2), abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * E ^ 2 * c ^ 2), abs_mul] at t2
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * E ^ 2 * η ^ 2), abs_mul, abs_mul] at t1
  have hr : E * |η| * |c| * (E * |η| * (5 * |c| + 2 * |td|) + 2 * E * |η1| * |c|)
      = 5 * E ^ 2 * η ^ 2 * c ^ 2 + 2 * E ^ 2 * η ^ 2 * (|c| * |td|) + 2 * E ^ 2 * c ^ 2 * (|η| * |η1|) := by
    rw [← sq_abs η, ← sq_abs c]; ring
  rw [hr]
  have hw : |c| * |σ| * |td| ≤ |c| * |td| := by
    have := mul_le_mul_of_nonneg_left hσ (abs_nonneg c)
    have := mul_le_mul_of_nonneg_right this (abs_nonneg td); linarith
  have := mul_le_mul_of_nonneg_left hw (by positivity : (0 : ℝ) ≤ 2 * E ^ 2 * η ^ 2)
  linarith

theorem Th_eq (s : ℝ) : Th s = K0 s * Cut.eta s ^ 2 := by
  simp only [PW0.Th, PW0.K0, Cut.wA_eq]; ring

theorem sqrt_Th (s : ℝ) : √(Th s) = √(K0 s) * |Cut.eta s| := by
  rw [Th_eq, Real.sqrt_mul (PW0.K0_nonneg s), Real.sqrt_sq_eq_abs]

theorem sqrt_phi (s x : ℝ) : √(Th s * x ^ 2) = √(K0 s) * |Cut.eta s| * |x| := by
  rw [Real.sqrt_mul (PW0.Th_nonneg s), sqrt_Th, Real.sqrt_sq_eq_abs]

theorem hk1_bound (s : ℝ) : |phi1d s| ≤ √(phi1 s) * (k11 s + k21 s) := by
  set E := √(K0 s) with hE
  have hE2 : E ^ 2 = K0 s := Real.sq_sqrt (PW0.K0_nonneg s)
  have hE0 : 0 ≤ E := Real.sqrt_nonneg _
  have := pt_bound E (Cut.eta s) (Cut.eta1 s) (Real.cos (th s)) (-Real.sin (th s)) (thd s) hE0
    (by rw [abs_neg]; exact Real.abs_sin_le_one _)
  calc |phi1d s| = _ := by
        congr 1; unfold phi1d chi1; rw [PW0.Th1_eq, Th_eq, ← hE2]; unfold Cut.rem1; ring
    _ ≤ _ := this
    _ = _ := by unfold phi1 chi1 k11 k21 g1; rw [sqrt_phi, sqrt_Th, ← hE]

theorem hk2_bound (s : ℝ) : |phi2d s| ≤ √(phi2 s) * (k12 s + k22 s) := by
  set E := √(K0 s) with hE
  have hE2 : E ^ 2 = K0 s := Real.sq_sqrt (PW0.K0_nonneg s)
  have hE0 : 0 ≤ E := Real.sqrt_nonneg _
  have := pt_bound E (Cut.eta s) (Cut.eta1 s) (Real.sin (th s)) (Real.cos (th s)) (thd s) hE0
    (Real.abs_cos_le_one _)
  calc |phi2d s| = _ := by
        congr 1; unfold phi2d chi2; rw [PW0.Th1_eq, Th_eq, ← hE2]; unfold Cut.rem1; ring
    _ ≤ _ := this
    _ = _ := by unfold phi2 chi2 k12 k22 g2; rw [sqrt_phi, sqrt_Th, ← hE]

/-! ### Step functions -/

theorem meas_M1f : Measurable M1f := by
  unfold M1f
  exact Measurable.ite measurableSet_Iio measurable_const (Measurable.ite measurableSet_Iio measurable_const measurable_const)
theorem meas_W1f : Measurable W1f := by
  unfold W1f
  exact Measurable.ite measurableSet_Iio measurable_const (Measurable.ite measurableSet_Iio measurable_const measurable_const)
theorem abs_M1f (s : ℝ) : |M1f s| ≤ 2 := by
  unfold M1f; split_ifs <;> norm_num
theorem abs_W1f (s : ℝ) : |W1f s| ≤ 4 := by
  unfold W1f WC1 WS1 WO1 PW0.FaC PW0.FbC PW0.FaS PW0.FbS PW0.FaO PW0.FbO; split_ifs <;> norm_num

theorem ii_M (k : ℕ) {F : ℝ → ℝ} (hF : ContinuousOn F (Icc lo hi)) :
    IntervalIntegrable (fun s => M1f s ^ k * F s) volume lo hi :=
  ii_sm Cut.lohi hF (meas_M1f.pow_const k) fun s => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_M1f s) k
theorem ii_W (k : ℕ) {F : ℝ → ℝ} (hF : ContinuousOn F (Icc lo hi)) :
    IntervalIntegrable (fun s => W1f s ^ k * F s) volume lo hi :=
  ii_sm Cut.lohi hF (meas_W1f.pow_const k) fun s => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_W1f s) k

theorem ii_conv {f g : ℝ → ℝ} (hg : IntervalIntegrable g volume lo hi) (e : ∀ s, f s = g s) :
    IntervalIntegrable f volume lo hi := by rwa [show f = g from funext e]

theorem exp_lt' {s c : ℝ} (hc : 0 < c) (h : s < Real.log c) : Real.exp s < c :=
  (Real.exp_lt_exp.2 h).trans_eq (Real.exp_log hc)
theorem exp_le' {s c : ℝ} (hc : 0 < c) (h : Real.log c ≤ s) : c ≤ Real.exp s :=
  (Real.exp_log hc).symm.le.trans (Real.exp_le_exp.2 h)

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

section Fixed

variable (h : SAHypT S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ')
include h hlt hτ

theorem hM1 {s : ℝ} (hs : s ∈ Ioo lo hi) : |zJ B τ' τ 1 s| ≤ M1f s := by
  have he := PW0.exp_mem_of hs
  unfold M1f
  split_ifs with h60 h350
  · have h6 := exp_lt' (by norm_num) h60
    rcases le_or_gt (Real.exp s) 28 with h28 | h28
    · have := (PW0.zbox h.toReg hlt hτ hs (h.box_ramp τ hτ _ ⟨he.1.le, h28⟩)).2; linarith
    · have := (PW0.zbox h.toReg hlt hτ hs (h.box_core τ hτ _ ⟨h28.le, h6.le⟩)).2; linarith
  · have := (PW0.zbox h.toReg hlt hτ hs (h.box_seg τ hτ _
      ⟨exp_le' (by norm_num) (not_lt.1 h60), (exp_lt' (by norm_num) h350).le⟩)).2; linarith
  · have := (PW0.zbox h.toReg hlt hτ hs (h.box_out τ hτ _ ⟨exp_le' (by norm_num) (not_lt.1 h350), he.2.le⟩)).2
    linarith

/-- **One piece**: `l4_gen` on `[lo, hi]` for a weight `φ` with the bound `|φ′| ≤ √φ(k₁ + k₂)`. -/
theorem piece_gen {φ φd k1 k2 : ℝ → ℝ} (cφ : Continuous φ) (cφd : Continuous φd) (ck1 : Continuous k1)
    (ck2 : Continuous k2) (hφd : ∀ s, HasDerivAt φ (φd s) s) (hφ0 : ∀ s, 0 ≤ φ s) (hφa : φ lo = 0)
    (hφb : φ hi = 0) (hk : ∀ s, |φd s| ≤ √(φ s) * (k1 s + k2 s)) (hk1 : ∀ s, 0 ≤ k1 s) (hk2 : ∀ s, 0 ≤ k2 s) :
    (∫ s in lo..hi, φ s * W1f s * |zJ B τ' τ 2 s| ^ 3)
      ≤ √(∫ s in lo..hi, φ s * W1f s ^ 2 * zJ B τ' τ 2 s ^ 2) * (3 * √(∫ s in lo..hi, φ s * M1f s ^ 2 * zJ B τ' τ 3 s ^ 2)
        + √(∫ s in lo..hi, k1 s ^ 2 * M1f s ^ 2 * zJ B τ' τ 2 s ^ 2)
        + √(∫ s in lo..hi, k2 s ^ 2 * M1f s ^ 2 * zJ B τ' τ 2 s ^ 2)) := by
  have z2 := PW0.cz h hlt hτ 2; have z3 := PW0.cz h hlt hτ 3
  have sφ : Continuous fun s => √(φ s) := Real.continuous_sqrt.comp cφ
  refine l4_gen Cut.lohi (fun s _ => hφd s) cφ.continuousOn cφd.continuousOn hφ0 hφa hφb (PW0.cz h hlt hτ 1) z2 z3
    (fun s hs => PW0.dz h hlt hτ 1 hs) (fun s hs => PW0.dz h hlt hτ 2 hs) (fun s hs => hM1 h hlt hτ hs)
    M1f_nonneg (fun s _ => hk s) hk1 hk2 W1f_nonneg ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact ii_conv (ii_M 2 (cφ.continuousOn.mul (z3.pow 2))) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply, Pi.abs_apply]; ring)
  · exact ii_conv (ii_M 1 ((cφ.continuousOn.mul (z2.pow 2)).mul z3.abs)) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply, Pi.abs_apply]; ring)
  · exact ii_conv (ii_M 2 (((ck1.pow 2).continuousOn).mul (z2.pow 2))) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply, Pi.abs_apply]; ring)
  · exact ii_conv (ii_M 1 ((sφ.continuousOn.mul ck1.continuousOn).mul (z2.abs.pow 3))) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply, Pi.abs_apply]; ring)
  · exact ii_conv (ii_M 2 (((ck2.pow 2).continuousOn).mul (z2.pow 2))) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply, Pi.abs_apply]; ring)
  · exact ii_conv (ii_M 1 ((sφ.continuousOn.mul ck2.continuousOn).mul (z2.abs.pow 3))) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply, Pi.abs_apply]; ring)
  · exact ii_conv (ii_W 2 (cφ.continuousOn.mul (z2.pow 2))) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply, Pi.abs_apply]; ring)
  · exact ii_conv (ii_W 1 (cφ.continuousOn.mul (z2.abs.pow 3))) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply, Pi.abs_apply]; ring)

/-- Integrability of the allocation integrands of one piece. -/
theorem piece_ii {φ k1 : ℝ → ℝ} (cφ : Continuous φ) (ck1 : Continuous k1) :
    IntervalIntegrable (fun s => φ s * W1f s ^ 2 * zJ B τ' τ 2 s ^ 2) volume lo hi ∧
      IntervalIntegrable (fun s => φ s * M1f s ^ 2 * zJ B τ' τ 3 s ^ 2) volume lo hi ∧
      IntervalIntegrable (fun s => k1 s ^ 2 * M1f s ^ 2 * zJ B τ' τ 2 s ^ 2) volume lo hi := by
  have z2 := PW0.cz h hlt hτ 2; have z3 := PW0.cz h hlt hτ 3
  refine ⟨?_, ?_, ?_⟩
  · exact ii_conv (ii_W 2 (cφ.continuousOn.mul (z2.pow 2))) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply, Pi.abs_apply]; ring)
  · exact ii_conv (ii_M 2 (cφ.continuousOn.mul (z3.pow 2))) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply, Pi.abs_apply]; ring)
  · exact ii_conv (ii_M 2 (((ck1.pow 2).continuousOn).mul (z2.pow 2))) (fun s => by simp only [Pi.mul_apply, Pi.pow_apply, Pi.abs_apply]; ring)

theorem ii_sub {f : ℝ → ℝ} {a b : ℝ} (hf : IntervalIntegrable f volume lo hi) (ha : lo ≤ a) (hab : a ≤ b)
    (hb : b ≤ hi) : IntervalIntegrable f volume a b :=
  hf.mono_set (by rw [uIcc_of_le Cut.lohi, uIcc_of_le hab]; exact Icc_subset_Icc ha hb)

/-- **The ramp foot datum** (`P₁`). -/
theorem foot1 :
    (∫ s in lo..hi, k21 s ^ 2 * M1f s ^ 2 * zJ B τ' τ 2 s ^ 2)
      ≤ cf ^ 2 * ∫ s in lo..l28, NumD1.epsOmY (Real.exp s) * zJ B τ' τ 2 s ^ 2 := by
  have z2 := PW0.cz h hlt hτ 2
  have hI := ii_M 2 (((cont_k21.pow 2).continuousOn).mul (z2.pow 2))
  have hI' : IntervalIntegrable (fun s => k21 s ^ 2 * M1f s ^ 2 * zJ B τ' τ 2 s ^ 2) volume lo hi :=
    ii_conv hI (fun s => by simp only [Pi.mul_apply, Pi.pow_apply, Pi.abs_apply]; ring)
  have h28 : lo ≤ l28 := PW0.lo_lt_l28.le
  have h28' : l28 ≤ hi := PW0.l28_lt_hi.le
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii_sub h hlt hτ hI' le_rfl h28 h28')
    (ii_sub h hlt hτ hI' h28 h28' le_rfl)]
  have hz : (∫ s in l28..hi, k21 s ^ 2 * M1f s ^ 2 * zJ B τ' τ 2 s ^ 2) = 0 := by
    rw [← intervalIntegral.integral_zero (a := l28) (b := hi) (μ := volume)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le h28'] at hs
    rcases le_or_gt s l350 with h3 | h3
    · obtain ⟨-, e1, -⟩ := Cut.rem_core hs.1 h3
      simp [k21, e1]
    · obtain ⟨e1, -⟩ := th_high h3.le
      simp [k21, e1]
  rw [hz, add_zero, ← intervalIntegral.integral_const_mul]
  have cR : ContinuousOn (fun s => cf ^ 2 * (K0 s * zJ B τ' τ 2 s ^ 2)) (Icc lo l28) :=
    continuousOn_const.mul (PW0.continuous_K0.continuousOn.mul ((z2.mono (Icc_subset_Icc le_rfl h28')).pow 2))
  have eR : (∫ s in lo..l28, cf ^ 2 * (NumD1.epsOmY (Real.exp s) * zJ B τ' τ 2 s ^ 2))
      = ∫ s in lo..l28, cf ^ 2 * (K0 s * zJ B τ' τ 2 s ^ 2) := by
    refine intervalIntegral.integral_congr fun s _ => ?_; simp only [PW0.K0_eq]
  rw [eR]
  refine intervalIntegral.integral_mono_on_of_le_Ioo h28 (ii_sub h hlt hτ hI' le_rfl h28 h28')
    (cR.intervalIntegrable_of_Icc h28) fun s hs => ?_
  have h60 : s < Real.log 60 := hs.2.trans (Real.log_lt_log (by norm_num) (by norm_num))
  have hM : M1f s = 13 / 25 := by unfold M1f; rw [if_pos h60]
  have hb : Cut.tout s ≤ 0 := Cut.tout_le_zero (hs.2.le.trans (lg (by norm_num) (by norm_num)))
  have he : Cut.eta1 s = sstep1 (Cut.tin s) / Real.log 2 := by
    unfold Cut.eta1; rw [Cut.sstep_le_zero hb, Cut.sstep1_le_zero hb]; ring
  have hE : |Cut.eta1 s| ≤ etap := by
    rw [he, abs_div, abs_of_pos log2_pos']; unfold etap
    exact div_le_div_of_nonneg_right (PW0.abs_sstep1_le _) log2_pos'.le
  have hc : |Real.cos (th s)| ≤ 1 := Real.abs_cos_le_one _
  have hK := PW0.K0_nonneg s
  have hk : k21 s ^ 2 ≤ (2 * etap) ^ 2 * K0 s := by
    unfold k21
    have : (2 * √(K0 s) * |Cut.eta1 s| * |Real.cos (th s)|) ^ 2 = 4 * K0 s * (|Cut.eta1 s| * |Real.cos (th s)|) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hK]; ring
    rw [this]
    have h1 : |Cut.eta1 s| * |Real.cos (th s)| ≤ etap := by
      have := mul_le_mul hE hc (abs_nonneg _) etap_pos.le; linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * K0 s)
    nlinarith
  rw [hM]
  have := mul_le_mul_of_nonneg_right hk (by positivity : (0 : ℝ) ≤ (13 / 25) ^ 2 * zJ B τ' τ 2 s ^ 2)
  unfold cf
  calc k21 s ^ 2 * (13 / 25) ^ 2 * zJ B τ' τ 2 s ^ 2 = k21 s ^ 2 * ((13 / 25) ^ 2 * zJ B τ' τ 2 s ^ 2) := by ring
    _ ≤ (2 * etap) ^ 2 * K0 s * ((13 / 25) ^ 2 * zJ B τ' τ 2 s ^ 2) := this
    _ = _ := by ring

/-- **The outer foot datum** (`P₂`). -/
theorem foot2 (hN : NumD1.NumD1) :
    (∫ s in lo..hi, k22 s ^ 2 * M1f s ^ 2 * zJ B τ' τ 2 s ^ 2) ≤ Z1o ^ 2 * HFl * N2 2 := by
  have z2 := PW0.cz h hlt hτ 2
  have hI := ii_M 2 (((cont_k22.pow 2).continuousOn).mul (z2.pow 2))
  have hI' : IntervalIntegrable (fun s => k22 s ^ 2 * M1f s ^ 2 * zJ B τ' τ 2 s ^ 2) volume lo hi :=
    ii_conv hI (fun s => by simp only [Pi.mul_apply, Pi.pow_apply, Pi.abs_apply]; ring)
  have h3 : lo ≤ l350 := lg (by norm_num) (by norm_num)
  have h3' : l350 ≤ hi := lg (by norm_num) (by norm_num)
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii_sub h hlt hτ hI' le_rfl h3 h3')
    (ii_sub h hlt hτ hI' h3 h3' le_rfl)]
  have hz : (∫ s in lo..l350, k22 s ^ 2 * M1f s ^ 2 * zJ B τ' τ 2 s ^ 2) = 0 := by
    rw [← intervalIntegral.integral_zero (a := lo) (b := l350) (μ := volume)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le h3] at hs
    rcases le_or_gt s (Real.log 250) with h2 | h2
    · obtain ⟨e1, -⟩ := th_low h2
      simp [k22, e1]
    · obtain ⟨-, e1, -⟩ := Cut.rem_core ((lg (by norm_num) (by norm_num) : l28 ≤ Real.log 250).trans h2.le) hs.2
      simp [k22, e1]
  rw [hz, zero_add]
  have o2 := h.outer τ hτ 2
  rw [PW0.outer_eq h hlt hτ] at o2
  simp only [Fin.isValue, Fin.val_two] at o2
  have cR : ContinuousOn (fun s => Z1o ^ 2 * HFl * zJ B τ' τ 2 s ^ 2) (Icc l350 hi) :=
    continuousOn_const.mul ((z2.mono (Icc_subset_Icc h3 le_rfl)).pow 2)
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo h3' (ii_sub h hlt hτ hI' h3 h3' le_rfl)
    (cR.intervalIntegrable_of_Icc h3') fun s hs => by
      have hM : M1f s = 583 / 500 := by
        unfold M1f
        rw [if_neg (not_lt.2 ((lg (by norm_num) (by norm_num) : Real.log 60 ≤ l350).trans hs.1.le)),
          if_neg (not_lt.2 hs.1.le)]
      have ht := Ioo_subset_Icc_self (PW0.tout_mem hs)
      have hF := hN.outer.HF _ ht
      rw [NumD1.HF_eq ht, PW0.yO_tout, PW0.sO_tout, ← PW0.K0_eq] at hF
      have hK := PW0.K0_nonneg s
      have hk : k22 s ^ 2 ≤ HFl := by
        unfold k22
        have e : (2 * √(K0 s) * |Cut.eta1 s| * |Real.sin (th s)|) ^ 2
            = 4 * K0 s * Cut.eta1 s ^ 2 * Real.sin (th s) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hK, sq_abs, sq_abs]; ring
        rw [e]
        have := Real.sin_sq_le_one (th s)
        have h0 : 0 ≤ 4 * K0 s * Cut.eta1 s ^ 2 := by positivity
        unfold HFl; nlinarith
      rw [hM]
      have := mul_le_mul_of_nonneg_right hk (by positivity : (0 : ℝ) ≤ (583 / 500) ^ 2 * zJ B τ' τ 2 s ^ 2)
      unfold Z1o
      calc k22 s ^ 2 * (583 / 500) ^ 2 * zJ B τ' τ 2 s ^ 2 = k22 s ^ 2 * ((583 / 500) ^ 2 * zJ B τ' τ 2 s ^ 2) := by ring
        _ ≤ HFl * ((583 / 500) ^ 2 * zJ B τ' τ 2 s ^ 2) := this
        _ = _ := by ring
  rw [intervalIntegral.integral_const_mul] at hmono
  have hc : (0 : ℝ) ≤ Z1o ^ 2 * HFl := by unfold Z1o HFl; norm_num
  exact hmono.trans (mul_le_mul_of_nonneg_left o2 hc)

end Fixed

end CWFlow.Hairclip.Step3.SA.D1.PW1
