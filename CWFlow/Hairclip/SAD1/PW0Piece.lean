import CWFlow.Hairclip.SAD1.PW0Int

/-!
# D1_PW0: the three kinds of pieces of `[ln 14, ln 700]` at level 0

Records `writeup/lean_wp/D1_PW0/`. New file. With `fz1 = ΘỸz₁²`, `fz0 = Θz₀²`, `fz2 = Θz₂²`:

* `piece_mid` (`[p, q] ⊆ [ln 28, ln 350]`, no cutoff): `∫ Qs ≤ ∫fz1 + YC₀∫fz0 − D∫fz2`;
* `piece_out` (`O`): the same plus `sup_w(0,1)∫|z₀z₁| + sup_w(1,1)∫z₁²` (T2 sups, `NumOuter0`);
* `piece_ramp` (`[ln 14, ln 28]`): the base bound with the core data, the pair (0,1) `m ≤ 2` integrated by parts
  (`ibp_half`; `q₀` and the `(0,2)` jet class, Young against `δa_r Θz₂²`), the `m = 3` monomial (`F01`) and the top
  pair (`Ftop`).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW0

open Cut (epsF om rem1 rem2 tin tout)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

def fz1 (B : BSData) (τ' τ s : ℝ) : ℝ := Th s * Yt s * zJ B τ' τ 1 s ^ 2
def fz0 (B : BSData) (τ' τ s : ℝ) : ℝ := Th s * zJ B τ' τ 0 s ^ 2
def fz2 (B : BSData) (τ' τ s : ℝ) : ℝ := Th s * zJ B τ' τ 2 s ^ 2

theorem sub_lohi {p q : ℝ} (hp : lo ≤ p) (hq : q ≤ hi) (hpq : p ≤ q) : uIcc p q ⊆ uIcc lo hi := by
  rw [uIcc_of_le hpq, uIcc_of_le Cut.lohi]; exact Icc_subset_Icc hp hq

section Fixed

variable (h : SAHypT S D B τ' N2) (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ')
include h hlt hτ

theorem cont_fz {p q : ℝ} (hp : lo ≤ p) (hq : q ≤ hi) :
    ContinuousOn (fz1 B τ' τ) (Icc p q) ∧ ContinuousOn (fz0 B τ' τ) (Icc p q) ∧
      ContinuousOn (fz2 B τ' τ) (Icc p q) := by
  have hs : Icc p q ⊆ Icc lo hi := Icc_subset_Icc hp hq
  have c0 := (cz h hlt hτ 0).mono hs; have c1 := (cz h hlt hτ 1).mono hs; have c2 := (cz h hlt hτ 2).mono hs
  have cT := continuous_Th.continuousOn (s := Icc p q); have cY := continuous_Yt.continuousOn (s := Icc p q)
  exact ⟨(cT.mul cY).mul (c1.pow 2), cT.mul (c0.pow 2), cT.mul (c2.pow 2)⟩

theorem Qs_int_on {p q : ℝ} (hp : lo ≤ p) (hq : q ≤ hi) (hpq : p ≤ q) :
    IntervalIntegrable (Qs B τ' τ) volume p q :=
  (Qs_int h hlt hτ).mono_set (sub_lohi hp hq hpq)

/-- `∫ (f + c·g − d·k) = ∫ f + c∫g − d∫k` for continuous `f, g, k`. -/
theorem int_lin {f g k : ℝ → ℝ} {p q c d : ℝ} (hpq : p ≤ q) (hf : ContinuousOn f (Icc p q))
    (hg : ContinuousOn g (Icc p q)) (hk : ContinuousOn k (Icc p q)) :
    (∫ s in p..q, (f s + c * g s - d * k s)) = (∫ s in p..q, f s) + c * (∫ s in p..q, g s) - d * ∫ s in p..q, k s := by
  have i1 := hf.intervalIntegrable_of_Icc (μ := volume) hpq
  have i2 := hg.intervalIntegrable_of_Icc (μ := volume) hpq
  have i3 := hk.intervalIntegrable_of_Icc (μ := volume) hpq
  rw [intervalIntegral.integral_sub (i1.add (i2.const_mul c)) (i3.const_mul d),
    intervalIntegral.integral_add i1 (i2.const_mul c), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

/-- **A piece of the core `[ln 28, ln 350]`.** -/
theorem piece_mid {p q YC0 YC1 Dc : ℝ} (hpq : p ≤ q) (hp : Real.log 28 ≤ p) (hq : q ≤ Real.log 350)
    (hb : ∀ s ∈ Ioo p q, bQ B τ' τ s ≤ Th s * (YC0 * zJ B τ' τ 0 s ^ 2 + YC1 * zJ B τ' τ 1 s ^ 2
      - Dc * zJ B τ' τ 2 s ^ 2))
    (hY : ∀ s ∈ Ioo p q, YC1 ≤ Yt s) :
    (∫ s in p..q, Qs B τ' τ s)
      ≤ (∫ s in p..q, fz1 B τ' τ s) + YC0 * (∫ s in p..q, fz0 B τ' τ s) - Dc * ∫ s in p..q, fz2 B τ' τ s := by
  have hp' : lo ≤ p := (Real.log_le_log (by norm_num) (by norm_num)).trans hp
  have hq' : q ≤ hi := hq.trans (Real.log_le_log (by norm_num) (by norm_num))
  obtain ⟨c1, c0, c2⟩ := cont_fz h hlt hτ hp' hq'
  rw [← int_lin h hlt hτ hpq c1 c0 c2]
  have cL : ContinuousOn (fun s => fz1 B τ' τ s + YC0 * fz0 B τ' τ s - Dc * fz2 B τ' τ s) (Icc p q) :=
    (c1.add (continuousOn_const.mul c0)).sub (continuousOn_const.mul c2)
  refine intervalIntegral.integral_mono_on_of_le_Ioo hpq (Qs_int_on h hlt hτ hp' hq' hpq)
    (cL.intervalIntegrable_of_Icc hpq) fun s hs => ?_
  obtain ⟨r1, r2, r3⟩ := core_cut (hp.trans hs.1.le) (hs.2.le.trans hq)
  have hc : cQ B τ' τ s = 0 := by simp [cQ, cutQ, r1, r2, r3]
  rw [Qs_eq, hc, add_zero]
  refine (hb s hs).trans ?_
  have hT := Th_nonneg s
  have := mul_le_mul_of_nonneg_right (hY s hs) (sq_nonneg (zJ B τ' τ 1 s))
  have := mul_le_mul_of_nonneg_left this hT
  simp only [fz1, fz0, fz2]
  nlinarith

/-- **The outer annulus `O = [ln 350, ln 700]`.** -/
theorem piece_out (hN : NumD1.NumD1) :
    (∫ s in Real.log 350..hi, Qs B τ' τ s)
      ≤ (∫ s in Real.log 350..hi, fz1 B τ' τ s) + YC0O * (∫ s in Real.log 350..hi, fz0 B τ' τ s)
        - (2 * aO - 2 * (aO / 10)) * (∫ s in Real.log 350..hi, fz2 B τ' τ s)
        + 3.8640262692296e-9 * (∫ s in Real.log 350..hi, |zJ B τ' τ 0 s * zJ B τ' τ 1 s|)
        + 3.3668392600047e-10 * ∫ s in Real.log 350..hi, zJ B τ' τ 1 s ^ 2 := by
  have h350 : lo ≤ Real.log 350 := Real.log_le_log (by norm_num) (by norm_num)
  have hpq : Real.log 350 ≤ hi := Real.log_le_log (by norm_num) (by norm_num)
  obtain ⟨c1, c0, c2⟩ := cont_fz h hlt hτ h350 le_rfl
  have hsub : Icc (Real.log 350) hi ⊆ Icc lo hi := Icc_subset_Icc h350 le_rfl
  have cz0 := (cz h hlt hτ 0).mono hsub; have cz1 := (cz h hlt hτ 1).mono hsub
  have cL : ContinuousOn (fun s => fz1 B τ' τ s + YC0O * fz0 B τ' τ s - (2 * aO - 2 * (aO / 10)) * fz2 B τ' τ s)
      (Icc (Real.log 350) hi) := (c1.add (continuousOn_const.mul c0)).sub (continuousOn_const.mul c2)
  have cM : ContinuousOn (fun s => 3.8640262692296e-9 * |zJ B τ' τ 0 s * zJ B τ' τ 1 s|) (Icc (Real.log 350) hi) :=
    continuousOn_const.mul (cz0.mul cz1).abs
  have cN : ContinuousOn (fun s => 3.3668392600047e-10 * zJ B τ' τ 1 s ^ 2) (Icc (Real.log 350) hi) :=
    continuousOn_const.mul (cz1.pow 2)
  have iL := cL.intervalIntegrable_of_Icc (μ := volume) hpq
  have iM := cM.intervalIntegrable_of_Icc (μ := volume) hpq
  have iN := cN.intervalIntegrable_of_Icc (μ := volume) hpq
  have key : (∫ s in Real.log 350..hi, Qs B τ' τ s)
      ≤ ∫ s in Real.log 350..hi, ((fz1 B τ' τ s + YC0O * fz0 B τ' τ s - (2 * aO - 2 * (aO / 10)) * fz2 B τ' τ s)
        + (3.8640262692296e-9 * |zJ B τ' τ 0 s * zJ B τ' τ 1 s| + 3.3668392600047e-10 * zJ B τ' τ 1 s ^ 2)) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hpq (Qs_int_on h hlt hτ h350 le_rfl hpq) (iL.add (iM.add iN))
      fun s hs => ?_
    have hs' : s ∈ Ioo lo hi := ⟨h350.trans_lt hs.1, hs.2⟩
    have hy : Real.exp s ∈ Icc (350 : ℝ) 700 := exp_mem_Icc (by norm_num) (by norm_num) ⟨hs.1.le, hs.2.le⟩
    rw [Qs_eq]
    have hbase := base_out h hN hlt hτ hs' hy
    obtain ⟨c00, c10, c20, c21⟩ := cutO h hN hlt hτ hs' hy
    obtain ⟨b1, b2, b3, -⟩ := out_basis hs
    have ht := tout_mem hs
    have hK := K0_nonneg s
    have hKe : K0 s = NumD1.epsOmY (NumD1.yO (tout s)) := by rw [yO_tout, K0_eq]
    have w01 := hN.outer0.cls01_sup_w (tout s) (Ioo_subset_Icc_self ht)
    have w11 := hN.outer0.cls11_sup_w (tout s) (Ioo_subset_Icc_self ht)
    rw [← hKe] at w01 w11
    have p01 := out_01_pt (t := tout s) c00 c10 c20 c21
    have p11 := out_11_pt (t := tout s) c10 c20 c21
    set z0 := zJ B τ' τ 0 s; set z1 := zJ B τ' τ 1 s
    have hcQ : cQ B τ' τ s ≤ 3.8640262692296e-9 * |z0 * z1| + 3.3668392600047e-10 * z1 ^ 2 := by
      simp only [cQ, cutQ]
      rw [b1, b2, b3]
      set c01 := NumD1.DO_1_0 (tout s) * (2 * aJ B τ 0 0 s + 6 * aJ B τ 1 0 s + 28 * aJ B τ 2 0 s - 6 * aJ B τ 2 1 s)
        + NumD1.DO_2_0 (tout s) * (-2 * aJ B τ 1 0 s - 14 * aJ B τ 2 0 s + 2 * aJ B τ 2 1 s)
        + 2 * NumD1.DO_3_0 (tout s) * aJ B τ 2 0 s
      set c11 := NumD1.DO_1_0 (tout s) * (-3 * aJ B τ 1 0 s - 17 * aJ B τ 2 0 s + 2 * aJ B τ 2 1 s)
        + NumD1.DO_2_0 (tout s) * (4 * aJ B τ 2 0 s)
      have k1 : K0 s * (c01 * (z0 * z1)) ≤ 3.8640262692296e-9 * |z0 * z1| := by
        have : K0 s * (c01 * (z0 * z1)) ≤ K0 s * |c01| * |z0 * z1| := by
          rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hK
          rw [← abs_mul]; exact le_abs_self _
        refine this.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
        exact (mul_le_mul_of_nonneg_left p01 hK).trans (by rw [mul_comm]; exact w01)
      have k2 : K0 s * (c11 * z1 ^ 2) ≤ 3.3668392600047e-10 * z1 ^ 2 := by
        have : K0 s * (c11 * z1 ^ 2) ≤ K0 s * |c11| * z1 ^ 2 := by
          rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hK
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
        refine this.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
        exact (mul_le_mul_of_nonneg_left p11 hK).trans (by rw [mul_comm]; exact w11)
      have e : K0 s * (c01 * (z0 * z1) + c11 * z1 ^ 2) = K0 s * (c01 * (z0 * z1)) + K0 s * (c11 * z1 ^ 2) := by ring
      rw [e]; linarith
    have hY : YC1O ≤ Yt s := YC1O_le.trans (le_of_eq (Yt_high
      ((Real.log_le_log (by norm_num) (by norm_num) : Real.log 250 ≤ Real.log 350).trans hs.1.le)).1.symm)
    have hT := Th_nonneg s
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hY (sq_nonneg z1)) hT
    have hb2 : bQ B τ' τ s ≤ Th s * (YC0O * z0 ^ 2 + YC1O * z1 ^ 2 - (2 * aO - 2 * (aO / 10)) * zJ B τ' τ 2 s ^ 2) :=
      hbase
    simp only [fz1, fz0, fz2]
    nlinarith
  refine key.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_add iL (iM.add iN), intervalIntegral.integral_add iM iN,
    int_lin h hlt hτ hpq c1 c0 c2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

end Fixed

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW0.piece_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms piece_mid
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW0.piece_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms piece_out

end CWFlow.Hairclip.Step3.SA.D1.PW0
