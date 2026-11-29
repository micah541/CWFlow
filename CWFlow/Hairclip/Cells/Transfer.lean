import CWFlow.Hairclip.Cells.Compare
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# WP-22: the rational checks in real form (`ℚ → ℝ` transfer of `tableCheck`)

`stepCheck_real`, `tailCheck_real`, `startCheck_real`: what the `Bool` checks give in `ℝ`, in the form the
first-touch lemmas (`march_step_statement`, `tail_statement`) take, for every `2C′ ∈ [0, twoC]`. `exp` enters
through `expLoQ_le_exp`, `exp_le_expUpQ` (`|x| ≤ 1`, `0 < nexp`); `√` through `sqhi² ≥ hi`, `sqN² ≥ N`,
`sqLF² ≤ L_F`.
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Cells

/-- `exp` between `1` and `e^x` for `z` between `0` and `x`. -/
theorem exp_between {x z : ℝ} (h : z ∈ Icc (min 0 x) (max 0 x)) :
    min 1 (Real.exp x) ≤ Real.exp z ∧ Real.exp z ≤ max 1 (Real.exp x) := by
  rcases le_total 0 x with hx | hx
  · rw [min_eq_left hx, max_eq_right hx] at h
    have h1 : Real.exp 0 ≤ Real.exp z := Real.exp_le_exp.2 h.1
    rw [Real.exp_zero] at h1
    exact ⟨(min_le_left _ _).trans h1, (Real.exp_le_exp.2 h.2).trans (le_max_right _ _)⟩
  · rw [min_eq_right hx, max_eq_left hx] at h
    have h1 : Real.exp z ≤ Real.exp 0 := Real.exp_le_exp.2 h.2
    rw [Real.exp_zero] at h1
    exact ⟨(min_le_right _ _).trans (Real.exp_le_exp.2 h.1), h1.trans (le_max_left _ _)⟩

theorem betaQ_ge (c : AlphaEq) (hnn : c.nonnegB = true) {a sq L : ℚ} (ha : 0 ≤ a) (hsq : 0 ≤ sq)
    (hL : L ≤ sq * sq) : c.beta (a : ℝ) (L : ℝ) ≤ ((c.betaQ a sq L : ℚ) : ℝ) := by
  obtain ⟨-, h2, h3, -, -, -, -, -, -⟩ := c.nonnegB_spec hnn
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hsq' : (0 : ℝ) ≤ sq := by exact_mod_cast hsq
  have hL' : (L : ℝ) ≤ (sq : ℝ) * sq := by exact_mod_cast hL
  have hs : Real.sqrt (L : ℝ) ≤ (sq : ℝ) := by
    rw [Real.sqrt_le_left hsq']
    nlinarith
  have hco : (0 : ℝ) ≤ c.beta0 + c.beta1 * a := by positivity
  have hm := mul_le_mul_of_nonneg_left hs hco
  simp only [AlphaEq.beta, AlphaEq.betaQ, AlphaEq.Fn]
  push_cast
  linarith

/-- `exp` bounds from `ExpQ` in real form. -/
theorem exp_bounds_cast {n : ℕ} (hn : 0 < n) {x : ℚ} (hx : |x| ≤ 1) :
    ((expLoQ n x : ℚ) : ℝ) ≤ Real.exp (x : ℝ) ∧ Real.exp (x : ℝ) ≤ ((expUpQ n x : ℚ) : ℝ) :=
  ⟨expLoQ_le_exp hn hx, exp_le_expUpQ hn hx⟩

/-- **One march step in real form.** -/
theorem stepCheck_real (T : Table) (hn : 0 < T.nexp) (hnn : T.ac.nonnegB = true) (s : Step) (Ln an : ℚ)
    (h : T.stepCheck s Ln an = true) (tc : ℝ) (_htc0 : 0 ≤ tc) (htc : tc ≤ T.twoC) :
    0 < (s.D : ℝ) ∧
    (∀ z ∈ Icc (0 : ℝ) s.D, (s.cell.lo : ℝ) ≤ s.L0 * Real.exp (2 * s.rp * z) ∧
      (s.L0 : ℝ) * Real.exp (2 * s.rp * z) + tc < s.cell.hi) ∧
    (s.cell.U : ℝ) < s.rp ∧ max (s.cell.U : ℝ) 0 * tc < ((s.rp : ℝ) - s.cell.U) * s.cell.lo ∧
    0 ≤ (s.a0 : ℝ) ∧ max (s.a0 : ℝ) s.c ≤ s.au ∧ (s.au : ℝ) ≤ s.cell.aup ∧
    T.ac.beta (s.au : ℝ) (s.cell.hi : ℝ) < s.bb ∧ (s.bb : ℝ) ≤ (T.ac.lamtAbs : ℝ) * s.c ∧
    (s.L0 : ℝ) * Real.exp (2 * s.rp * s.D) ≤ Ln ∧
    (s.c : ℝ) + ((s.a0 : ℝ) - s.c) * Real.exp (-(T.ac.lamtAbs : ℝ) * s.D) ≤ an ∧ 0 < (s.L0 : ℝ) := by
  simp only [Table.stepCheck, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨hD, hx, hy, hlo, hlow, hhigh, hUrp, hC3, hL0, ha0, hfix, haup, hsq0, hsq, hβ, hbb, hLn, han⟩ := h
  obtain ⟨hxl, hxu⟩ := exp_bounds_cast hn hx
  obtain ⟨hyl, hyu⟩ := exp_bounds_cast hn hy
  push_cast at hxl hxu hyl hyu
  have hD' : (0 : ℝ) < s.D := by exact_mod_cast hD
  have hL0' : (0 : ℝ) < s.L0 := by exact_mod_cast hL0
  have hlow' : (s.cell.lo : ℝ) ≤ s.L0 * min 1 ((expLoQ T.nexp (2 * s.rp * s.D) : ℚ) : ℝ) := by
    exact_mod_cast hlow
  have hhigh' : max (s.L0 : ℝ) (s.L0 * ((expUpQ T.nexp (2 * s.rp * s.D) : ℚ) : ℝ)) + T.twoC < s.cell.hi := by
    exact_mod_cast hhigh
  have hC3' : max (s.cell.U : ℝ) 0 * T.twoC < ((s.rp : ℝ) - s.cell.U) * s.cell.lo := by exact_mod_cast hC3
  have hfix' : max (s.a0 : ℝ) s.c ≤ s.au := by exact_mod_cast hfix
  have ha0' : (0 : ℝ) ≤ s.a0 := by exact_mod_cast ha0
  have hau0 : (0 : ℚ) ≤ s.au := le_trans ha0 ((le_max_left _ _).trans hfix)
  have hLn' : (s.L0 : ℝ) * ((expUpQ T.nexp (2 * s.rp * s.D) : ℚ) : ℝ) ≤ Ln := by exact_mod_cast hLn
  have han' : (s.c : ℝ) + max (((s.a0 : ℝ) - s.c) * ((expUpQ T.nexp (-T.ac.lamtAbs * s.D) : ℚ) : ℝ))
      (((s.a0 : ℝ) - s.c) * ((expLoQ T.nexp (-T.ac.lamtAbs * s.D) : ℚ) : ℝ)) ≤ an := by exact_mod_cast han

  refine ⟨hD', ?_, by exact_mod_cast hUrp, ?_, ha0', hfix', by exact_mod_cast haup, ?_, by exact_mod_cast hbb,
    ?_, ?_, hL0'⟩
  · intro z hz
    have hw : 2 * (s.rp : ℝ) * z ∈ Icc (min 0 (2 * (s.rp : ℝ) * (s.D : ℝ))) (max 0 (2 * (s.rp : ℝ) * (s.D : ℝ))) := by
      rcases le_total 0 (s.rp : ℝ) with hr | hr
      · constructor
        · exact (min_le_left _ _).trans (by nlinarith [hz.1])
        · exact (by nlinarith [hz.2] : 2 * (s.rp : ℝ) * z ≤ 2 * (s.rp : ℝ) * (s.D : ℝ)).trans (le_max_right _ _)
      · constructor
        · exact (min_le_right _ _).trans (by nlinarith [hz.2])
        · exact (by nlinarith [hz.1] : 2 * (s.rp : ℝ) * z ≤ 0).trans (le_max_left _ _)
    obtain ⟨hb1, hb2⟩ := exp_between hw
    constructor
    · have : min 1 ((expLoQ T.nexp (2 * s.rp * s.D) : ℚ) : ℝ) ≤ Real.exp (2 * s.rp * z) := by
        exact (min_le_min_left 1 hxl).trans hb1
      calc (s.cell.lo : ℝ) ≤ _ := hlow'
        _ ≤ _ := mul_le_mul_of_nonneg_left (by exact this) hL0'.le
    · have h1 : (s.L0 : ℝ) * Real.exp (2 * s.rp * z) ≤
          max (s.L0 : ℝ) (s.L0 * ((expUpQ T.nexp (2 * s.rp * s.D) : ℚ) : ℝ)) := by
        calc (s.L0 : ℝ) * Real.exp (2 * s.rp * z)
            ≤ s.L0 * max 1 ((expUpQ T.nexp (2 * s.rp * s.D) : ℚ) : ℝ) :=
              mul_le_mul_of_nonneg_left (hb2.trans (max_le_max le_rfl hxu)) hL0'.le
          _ = max ((s.L0 : ℝ) * 1) (s.L0 * ((expUpQ T.nexp (2 * s.rp * s.D) : ℚ) : ℝ)) := mul_max_of_nonneg _ _ hL0'.le
          _ = _ := by rw [mul_one]
      linarith
  · have := mul_le_mul_of_nonneg_left htc (le_max_right (s.cell.U : ℝ) 0)
    linarith
  · exact lt_of_le_of_lt (betaQ_ge T.ac hnn hau0 hsq0 hsq) (by exact_mod_cast hβ)
  · exact (mul_le_mul_of_nonneg_left hxu hL0'.le).trans hLn'
  · have h1 : ((s.a0 : ℝ) - s.c) * Real.exp (-(T.ac.lamtAbs : ℝ) * s.D) ≤
        max (((s.a0 : ℝ) - s.c) * ((expUpQ T.nexp (-T.ac.lamtAbs * s.D) : ℚ) : ℝ))
          (((s.a0 : ℝ) - s.c) * ((expLoQ T.nexp (-T.ac.lamtAbs * s.D) : ℚ) : ℝ)) := by
      rcases le_total 0 ((s.a0 : ℝ) - s.c) with hs | hs
      · exact (mul_le_mul_of_nonneg_left hyu hs).trans (le_max_left _ _)
      · exact (mul_le_mul_of_nonpos_left hyl hs).trans (le_max_right _ _)
    linarith

/-- The whole-tail `α`-condition at one `l ∈ [L_F, N]` from its rational form (monotone split of `closure.py:187`). -/
theorem whole_tail_real {b0 b1 bF f0 f1 f2 q st κ sqN sqLF N LF twoC tc lr l : ℝ}
    (h2 : 0 ≤ b0) (h3 : 0 ≤ b1) (h4 : 0 ≤ bF) (_h5 : 0 ≤ f0) (h6 : 0 ≤ f1) (h7 : 0 ≤ f2) (h8 : 0 ≤ q) (h9 : 0 ≤ st)
    (hκ : 0 ≤ κ) (hsqN0 : 0 ≤ sqN) (hsqN : N ≤ sqN ^ 2) (hsqLF0 : 0 < sqLF) (hsqLF : sqLF ^ 2 ≤ LF) (hLF : 0 < LF)
    (htw : 0 ≤ twoC) (htc0 : 0 ≤ tc) (htc : tc ≤ twoC) (hl : l ∈ Icc LF N)
    (hα : (b0 + b1 * κ * sqN) * (1 + twoC / LF) + bF * (f0 * κ + f1 * κ ^ 2 * sqN + f2 * κ ^ 3 * N) +
      q * (1 + twoC / LF) * sqN + st / sqLF < lr * κ) :
    (b0 + b1 * (κ * Real.sqrt l)) * Real.sqrt (l + tc) +
        bF * (f0 * (κ * Real.sqrt l) + f1 * (κ * Real.sqrt l) ^ 2 + f2 * (κ * Real.sqrt l) ^ 3) +
        q * (l + tc) + st < lr * (κ * Real.sqrt l) := by
  have hl0 : 0 < l := lt_of_lt_of_le hLF hl.1
  set r := Real.sqrt l with hrdef
  have hr0 : 0 < r := Real.sqrt_pos.2 hl0
  have hrr : r * r = l := Real.mul_self_sqrt hl0.le
  clear_value r
  have hrN : r ≤ sqN := (pow_le_pow_iff_left₀ hr0.le hsqN0 two_ne_zero).1 (by rw [sq r, hrr]; linarith [hl.2])
  have hrLF : sqLF ≤ r := (pow_le_pow_iff_left₀ hsqLF0.le hr0.le two_ne_zero).1 (by rw [sq r, hrr]; linarith [hl.1])
  set e : ℝ := twoC / LF with hedef
  have he0 : 0 ≤ e := div_nonneg htw hLF.le
  have htcl : tc ≤ l * e := by
    have h1 : twoC ≤ l * e := by
      rw [hedef, mul_div_assoc', le_div_iff₀ hLF]
      have := mul_le_mul_of_nonneg_left hl.1 htw
      linarith
    linarith
  clear_value e
  have hsqrt : Real.sqrt (l + tc) ≤ r * (1 + e) := by
    have hsq : l + tc ≤ (r * (1 + e)) ^ 2 := by
      have : (r * (1 + e)) ^ 2 = l * (1 + e) ^ 2 := by rw [mul_pow, sq r, hrr]
      rw [this]
      have : 0 ≤ l * e := mul_nonneg hl0.le he0
      have : 0 ≤ l * e ^ 2 := mul_nonneg hl0.le (sq_nonneg e)
      nlinarith
    calc Real.sqrt (l + tc) ≤ Real.sqrt ((r * (1 + e)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = r * (1 + e) := Real.sqrt_sq (by positivity)
  have hA : (b0 + b1 * (κ * r)) * Real.sqrt (l + tc) ≤ r * ((b0 + b1 * κ * sqN) * (1 + e)) := by
    have h1 : 0 ≤ b0 + b1 * (κ * r) := by positivity
    have h2' : b0 + b1 * (κ * r) ≤ b0 + b1 * κ * sqN := by
      have := mul_le_mul_of_nonneg_left hrN (mul_nonneg h3 hκ); linarith
    calc (b0 + b1 * (κ * r)) * Real.sqrt (l + tc) ≤ (b0 + b1 * (κ * r)) * (r * (1 + e)) :=
          mul_le_mul_of_nonneg_left hsqrt h1
      _ ≤ (b0 + b1 * κ * sqN) * (r * (1 + e)) := mul_le_mul_of_nonneg_right h2' (by positivity)
      _ = _ := by ring
  have hB : bF * (f0 * (κ * r) + f1 * (κ * r) ^ 2 + f2 * (κ * r) ^ 3)
      ≤ r * (bF * (f0 * κ + f1 * κ ^ 2 * sqN + f2 * κ ^ 3 * N)) := by
    have e1 : f1 * κ ^ 2 * r ≤ f1 * κ ^ 2 * sqN := mul_le_mul_of_nonneg_left hrN (by positivity)
    have e2 : f2 * κ ^ 3 * (r * r) ≤ f2 * κ ^ 3 * N := mul_le_mul_of_nonneg_left (by rw [hrr]; exact hl.2) (by positivity)
    have e1' := mul_le_mul_of_nonneg_left e1 hr0.le
    have e2' := mul_le_mul_of_nonneg_left e2 hr0.le
    have : f0 * (κ * r) + f1 * (κ * r) ^ 2 + f2 * (κ * r) ^ 3 ≤ r * (f0 * κ + f1 * κ ^ 2 * sqN + f2 * κ ^ 3 * N) := by
      have : f0 * (κ * r) + f1 * (κ * r) ^ 2 + f2 * (κ * r) ^ 3
          = r * (f0 * κ) + r * (f1 * κ ^ 2 * r) + r * (f2 * κ ^ 3 * (r * r)) := by ring
      rw [this]; nlinarith
    have := mul_le_mul_of_nonneg_left this h4
    linarith
  have hC : q * (l + tc) ≤ r * (q * (1 + e) * sqN) := by
    have i1 : l + tc ≤ r * r * (1 + e) := by rw [hrr]; nlinarith [mul_nonneg hl0.le he0]
    have i2 : r * r * (1 + e) ≤ r * sqN * (1 + e) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrN hr0.le) (by linarith)
    have := mul_le_mul_of_nonneg_left (i1.trans i2) h8
    linarith
  have hD : st ≤ r * (st / sqLF) := by
    rw [mul_div_assoc', le_div_iff₀ hsqLF0]
    exact mul_le_mul_of_nonneg_left hrLF h9 |>.trans_eq (by ring)
  have hsum := mul_lt_mul_of_pos_left hα hr0
  linarith

/-- **The tail checks in real form**, for every `2C′ = tc ∈ [0, twoC]`. -/
theorem tailCheck_real (T : Table) (hnn : T.ac.nonnegB = true) (h : T.tailCheck = true) (tc : ℝ)
    (htc0 : 0 ≤ tc) (htc : tc ≤ T.twoC) :
    let t := T.tail
    0 ≤ (T.F0 : ℝ) ∧ 0 ≤ (T.twoC : ℝ) ∧
    0 < (t.rho : ℝ) ∧ (t.rho : ℝ) ≤ -(t.Us : ℝ) ∧ (t.rho : ℝ) < 2 * T.ac.lamtAbs ∧
    2 * (T.F0 : ℝ) ≤ t.rho * t.LF ∧ 0 < (t.LF : ℝ) ∧ (t.LF : ℝ) ≤ t.N ∧ (t.lo : ℝ) ≤ t.N ∧
    (t.N : ℝ) * (t.LF + tc) < t.hi * t.LF ∧ 0 < (t.kappa : ℝ) ∧ 0 ≤ (t.astar : ℝ) ∧
    (t.kappa : ℝ) ^ 2 * t.N ≤ (t.astar : ℝ) ^ 2 ∧ 0 ≤ (t.aN : ℝ) ∧ (t.aN : ℝ) ≤ t.kappa * Real.sqrt t.N ∧
    (∀ l ∈ Icc (t.LF : ℝ) t.N,
      T.ac.beta (t.kappa * Real.sqrt l) (l + tc) < ((T.ac.lamtAbs : ℝ) - t.rho / 2) * (t.kappa * Real.sqrt l)) := by
  intro t
  simp only [Table.tailCheck, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨hρ, hρU, hρl, hfl, hLF, hLFN, hloN, hC4, hκ, hast, hκN, haN0, haN, hsqN0, hsqN, hsqLF0, hsqLF, hα,
    hF0, htw⟩ := h
  obtain ⟨-, h2, h3, h4, h5, h6, h7, h8, h9⟩ := T.ac.nonnegB_spec hnn
  have hLF' : (0 : ℝ) < t.LF := by exact_mod_cast hLF
  have hκ' : (0 : ℝ) < t.kappa := by exact_mod_cast hκ
  have hN' : (0 : ℝ) < t.N := lt_of_lt_of_le hLF' (by exact_mod_cast hLFN)
  have hC4' : (t.N : ℝ) * (t.LF + T.twoC) < t.hi * t.LF := by exact_mod_cast hC4
  have hsqN0' : (0 : ℝ) ≤ t.sqN := by exact_mod_cast hsqN0
  have hsqN' : (t.N : ℝ) ≤ (t.sqN : ℝ) ^ 2 := by exact_mod_cast hsqN
  have hsqLF0' : (0 : ℝ) < t.sqLF := by exact_mod_cast hsqLF0
  have hsqLF' : (t.sqLF : ℝ) ^ 2 ≤ t.LF := by exact_mod_cast hsqLF
  have hα' : ((T.ac.beta0 + T.ac.beta1 * t.kappa * t.sqN) * (1 + T.twoC / t.LF) +
      T.ac.betaF * (T.ac.fn0 * t.kappa + T.ac.fn1 * t.kappa ^ 2 * t.sqN + T.ac.fn2 * t.kappa ^ 3 * t.N) +
      T.ac.qbl * (1 + T.twoC / t.LF) * t.sqN + T.ac.strip / t.sqLF : ℚ) <
      (T.ac.lamtAbs - t.rho / 2) * t.kappa := hα
  have hα'' := (Rat.cast_lt (K := ℝ)).2 hα'
  push_cast at hα''
  have hκN' : (t.kappa : ℝ) ^ 2 * t.N ≤ (t.astar : ℝ) ^ 2 := by exact_mod_cast hκN
  have haN' : (t.aN : ℝ) ^ 2 ≤ (t.kappa : ℝ) ^ 2 * t.N := by exact_mod_cast haN
  have haN0' : (0 : ℝ) ≤ t.aN := by exact_mod_cast haN0
  refine ⟨by exact_mod_cast hF0, by exact_mod_cast htw, by exact_mod_cast hρ, by exact_mod_cast hρU,
    by exact_mod_cast hρl, by exact_mod_cast hfl, hLF', by exact_mod_cast hLFN, by exact_mod_cast hloN, ?_, hκ',
    by exact_mod_cast hast, hκN', haN0', ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (by linarith : (t.LF : ℝ) + tc ≤ t.LF + T.twoC) hN'.le
    linarith
  · have : Real.sqrt ((t.aN : ℝ) ^ 2) ≤ Real.sqrt ((t.kappa : ℝ) ^ 2 * t.N) := Real.sqrt_le_sqrt haN'
    rwa [Real.sqrt_sq haN0', Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hκ'.le] at this
  · intro l hl
    have hρ' : (0 : ℝ) < t.rho := by exact_mod_cast hρ
    have hw := whole_tail_real (b0 := T.ac.beta0) (b1 := T.ac.beta1) (bF := T.ac.betaF) (f0 := T.ac.fn0)
      (f1 := T.ac.fn1) (f2 := T.ac.fn2) (q := T.ac.qbl) (st := T.ac.strip) h2 h3 h4 h5 h6 h7 h8 h9 hκ'.le
      hsqN0' hsqN' hsqLF0' hsqLF' hLF' (by exact_mod_cast htw) htc0 htc hl hα''
    simp only [AlphaEq.beta, AlphaEq.Fn]
    exact hw

/-- The start check in real form. -/
theorem startCheck_real (T : Table) (h : T.startCheck = true) :
    0 < T.nexp ∧ (T.Ly1 : ℝ) ≤ (T.nextLA T.steps).1 ∧ (T.alpha1 : ℝ) ≤ (T.nextLA T.steps).2 := by
  simp only [Table.startCheck, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨h1, h2, h3, -, -⟩ := h
  exact ⟨h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

theorem tableCheck_parts (T : Table) (h : T.tableCheck = true) :
    T.ac.nonnegB = true ∧ T.startCheck = true ∧ T.marchCheck T.steps = true ∧ T.tailCheck = true := by
  simp only [Table.tableCheck, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, h3, h4⟩

end CWFlow.Hairclip.Cells
