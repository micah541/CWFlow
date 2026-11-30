import CWFlow.Hairclip.ModM.E02Block
import CWFlow.Hairclip.ModM.FFDerive

/-!
# Unit M (M3): common lemmas for the hair `E0_mod`, `E2_mod` proofs

* pure algebra: `a1_diff`, `b1_diff` (the `w`-parts of `A₁(u) − A₁(u₀)`, `B₁(u) − B₁(u₀)`, `E0_LEMMA_v4c_v44.tex`
  (v) `𝓗₃` [sym I4]);
* `L²(ρ)` norm calculus on `[0, x_χ₁]` for `GA` functions: `nrm_add_le`, `nrm_cmul`, `nrm_comb`;
* `chiAB_norm`: `‖aχA₁(u) + bχB₁(u)‖_ρ ≤ |(a, b)|(u₀′ + w′)` with the coded `u0pr`, `wprt` (`rhs_iv.py:215–216`;
  `E0_LEMMA_v4c_v44.tex` E2 couplings), from `NumE0N.gabn/ra2/rb2`, `NumE0T.drift`, `NlHyp.chiw1_le`.

Records: `writeup/lean_wp/UNITM_M3/`.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S
open CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit

/-! ### Pure algebra -/

theorem a1_diff {k q U0 W U1 V ag : ℝ} (hag : 0 < ag) (h1 : ag ≤ alG k (U0 + W)) (h0 : ag ≤ alG k U0) :
    |A1 k q (U0 + W) (U1 + V) - A1 k q U0 U1| ≤ |W| + |q| / ag * |V| + |q| * |U1| * |k| / ag ^ 2 * |W| := by
  have d1 : 0 < alG k (U0 + W) := hag.trans_le h1
  have d0 : 0 < alG k U0 := hag.trans_le h0
  have hd : alG k U0 = alG k (U0 + W) + k * W := by unfold alG; ring
  have e : A1 k q (U0 + W) (U1 + V) - A1 k q U0 U1
      = -W + q * V / alG k (U0 + W) + q * U1 * k * W / (alG k (U0 + W) * alG k U0) := by
    unfold A1
    rw [hd] at d0 ⊢
    generalize alG k (U0 + W) = d at d1 d0 ⊢
    have n1 : d ≠ 0 := d1.ne'
    have n0 : d + k * W ≠ 0 := d0.ne'
    have n0' : W * k + d ≠ 0 := by rw [show W * k + d = d + k * W by ring]; exact n0
    field_simp
    have hI : (W * k + d) * (W * k + d)⁻¹ = 1 := mul_inv_cancel₀ n0'
    linear_combination (-(U1 * q)) * hI
  rw [e]
  have t2 : |q * V / alG k (U0 + W)| ≤ |q| / ag * |V| := by
    rw [abs_div, abs_of_pos d1, abs_mul, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) hag h1
  have t3 : |q * U1 * k * W / (alG k (U0 + W) * alG k U0)| ≤ |q| * |U1| * |k| / ag ^ 2 * |W| := by
    rw [abs_div, abs_of_pos (mul_pos d1 d0), abs_mul, abs_mul, abs_mul, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    rw [sq]; exact mul_le_mul h1 h0 hag.le d1.le
  calc |-W + q * V / alG k (U0 + W) + q * U1 * k * W / (alG k (U0 + W) * alG k U0)|
      ≤ |-W| + |q * V / alG k (U0 + W)| + |q * U1 * k * W / (alG k (U0 + W) * alG k U0)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ |W| + |q| / ag * |V| + |q| * |U1| * |k| / ag ^ 2 * |W| := by rw [abs_neg]; linarith

theorem b1_diff {k cs U0 W U1 V ag : ℝ} (hag : 0 < ag) (h1 : ag ≤ alG k (U0 + W)) (h0 : ag ≤ alG k U0)
    (hcs : |cs| ≤ 1) :
    |B1 k cs (U0 + W) (U1 + V) - B1 k cs U0 U1| ≤ 1 / ag * |V| + |U1| * |k| / ag ^ 2 * |W| := by
  have d1 : 0 < alG k (U0 + W) := hag.trans_le h1
  have d0 : 0 < alG k U0 := hag.trans_le h0
  have hd : alG k U0 = alG k (U0 + W) + k * W := by unfold alG; ring
  have e : B1 k cs (U0 + W) (U1 + V) - B1 k cs U0 U1
      = cs * (V / alG k (U0 + W) + U1 * k * W / (alG k (U0 + W) * alG k U0)) := by
    unfold B1
    rw [hd] at d0 ⊢
    generalize alG k (U0 + W) = d at d1 d0 ⊢
    field_simp
    ring
  rw [e, abs_mul]
  have t2 : |V / alG k (U0 + W)| ≤ 1 / ag * |V| := by
    rw [abs_div, abs_of_pos d1, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hag h1
  have t3 : |U1 * k * W / (alG k (U0 + W) * alG k U0)| ≤ |U1| * |k| / ag ^ 2 * |W| := by
    rw [abs_div, abs_of_pos (mul_pos d1 d0), abs_mul, abs_mul, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    rw [sq]; exact mul_le_mul h1 h0 hag.le d1.le
  have hs := abs_add_le (V / alG k (U0 + W)) (U1 * k * W / (alG k (U0 + W) * alG k U0))
  have hn : 0 ≤ |V / alG k (U0 + W) + U1 * k * W / (alG k (U0 + W) * alG k U0)| := abs_nonneg _
  calc |cs| * |V / alG k (U0 + W) + U1 * k * W / (alG k (U0 + W) * alG k U0)|
      ≤ 1 * |V / alG k (U0 + W) + U1 * k * W / (alG k (U0 + W) * alG k U0)| :=
        mul_le_mul_of_nonneg_right hcs hn
    _ ≤ 1 / ag * |V| + |U1| * |k| / ag ^ 2 * |W| := by linarith

/-! ### `L²(ρ)` calculus on `[0, x_χ₁]` -/

section norms

variable {S : Shrinker}

theorem nrm_eq_wl2 (f : ℝ → ℝ) : nrm S f = wl2 rho 0 S.xChi1 f := rfl

theorem nrm_nonneg' (f : ℝ → ℝ) : 0 ≤ nrm S f := Real.sqrt_nonneg _

theorem ii_sq (hhi : S.sigmaTip ≤ -2.249) {f : ℝ → ℝ} (hf : GA S.xChi1 f) :
    IntervalIntegrable (fun x => rho x * f x ^ 2) volume 0 S.xChi1 := by
  have := (ii_of_ga hhi hf hf)
  exact this.congr (fun x _ => by ring)

theorem rhoW (x : ℝ) (_ : x ∈ Icc (0 : ℝ) S.xChi1) : 0 ≤ rho x := (rho_pos' x).le

theorem nrm_add_le (hhi : S.sigmaTip ≤ -2.249) {f g : ℝ → ℝ} (hf : GA S.xChi1 f) (hg : GA S.xChi1 g) :
    nrm S (fun x => f x + g x) ≤ nrm S f + nrm S g :=
  wl2_add_le (xChi1_nonneg' hhi) rhoW (ii_sq hhi hf) (ii_sq hhi hg) (ii_of_ga hhi hf hg)

theorem nrm_cmul (c : ℝ) (f : ℝ → ℝ) : nrm S (fun x => c * f x) = |c| * nrm S f :=
  wl2_const_mul _ _ _ _ c

theorem nrm_abs (f : ℝ → ℝ) : nrm S (fun x => |f x|) = nrm S f := by
  unfold nrm normRhoSq; simp only [sq_abs]

theorem nrm_le_pt (hhi : S.sigmaTip ≤ -2.249) {f g : ℝ → ℝ} (hf : GA S.xChi1 f) (hg : GA S.xChi1 g)
    (hpt : ∀ x ∈ Icc (0 : ℝ) S.xChi1, |f x| ≤ |g x|) : nrm S f ≤ nrm S g :=
  wl2_le_of_abs_le (xChi1_nonneg' hhi) rhoW hpt (ii_sq hhi hf) (ii_sq hhi hg)

/-- Pointwise `|f| ≤ c|g| + d|h|` gives `‖f‖ ≤ c‖g‖ + d‖h‖`. -/
theorem nrm_comb (hhi : S.sigmaTip ≤ -2.249) {f g h : ℝ → ℝ} {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hf : GA S.xChi1 f) (hg : GA S.xChi1 g) (hh : GA S.xChi1 h)
    (hpt : ∀ x ∈ Icc (0 : ℝ) S.xChi1, |f x| ≤ c * |g x| + d * |h x|) : nrm S f ≤ c * nrm S g + d * nrm S h := by
  have k := ga_cont_global (S := S) (continuous_const (y := c))
  have k' := ga_cont_global (S := S) (continuous_const (y := d))
  have g1 : GA S.xChi1 fun x => c * |g x| := k.mul (ga_abs hg)
  have g2 : GA S.xChi1 fun x => d * |h x| := k'.mul (ga_abs hh)
  have e1 : nrm S f ≤ nrm S (fun x => c * |g x| + d * |h x|) :=
    nrm_le_pt hhi hf (g1.add g2) fun x hx => (hpt x hx).trans (le_abs_self _)
  have e2 := nrm_add_le hhi g1 g2
  rw [nrm_cmul, nrm_cmul, nrm_abs, nrm_abs, abs_of_nonneg hc, abs_of_nonneg hd] at e2
  exact e1.trans e2

end norms

/-- info: 'CWFlow.Hairclip.ModM.a1_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms a1_diff

/-- info: 'CWFlow.Hairclip.ModM.b1_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms b1_diff

/-- info: 'CWFlow.Hairclip.ModM.nrm_comb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nrm_comb

end CWFlow.Hairclip.ModM
