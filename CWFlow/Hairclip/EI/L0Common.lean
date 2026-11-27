import CWFlow.Hairclip.EI.L0Statement
import CWFlow.Hairclip.EI.L0Reg
import CWFlow.Hairclip.EI.L0Pair

/-!
# WP-21a: common facts for the level-0 pieces

The state norms of `EIS.normsOf` as `wl2` norms (`V_j = ‖v⁽ʲ⁾‖_W` on `[10.25, 60]`, `ei:40`; `A, W₁, B, W₃, D₄` as
square roots of `shapeRhoSq`), the zone norms bounded by the global ones, `‖|f|‖ = ‖f‖`, Minkowski for continuous
functions, `c₀′ = −(5/2)mp + k²q` along `x` (`c2_t3d.py:56`), and nonnegativity of the table constants used.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EI

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.Toolkit

theorem V0_eq (S : Shrinker) (w : ℝ → ℝ) : (normsOf S w).V0 = wl2 wW xIR0 xOR1 (vOf w) := by
  simp [normsOf, VSq, wl2]

theorem V1_eq (S : Shrinker) (w : ℝ → ℝ) : (normsOf S w).V1 = wl2 wW xIR0 xOR1 (deriv (vOf w)) := by
  simp [normsOf, VSq, wl2, iteratedDeriv_one]

theorem V2_eq (S : Shrinker) (w : ℝ → ℝ) : (normsOf S w).V2 = wl2 wW xIR0 xOR1 (iteratedDeriv 2 (vOf w)) := by
  simp [normsOf, VSq, wl2]

theorem wW_nonneg' : ∀ x ∈ Icc (xIR0 : ℝ) xOR1, 0 ≤ wW x := fun x _ => (wW_pos x).le

theorem hIRle : xIR0 ≤ xIR1 := by norm_num [xIR0, xIR1]
theorem hZ1le : xIR1 ≤ xOR0 := by norm_num [xIR1, xOR0]
theorem hORle : xOR0 ≤ xOR1 := by norm_num [xOR0, xOR1]

/-- A zone norm of `v⁽ʲ⁾` is at most the global `[10.25, 60]` norm. -/
theorem wl2_zone_le {f : ℝ → ℝ} {p q : ℝ} (hp : xIR0 ≤ p) (hpq : p ≤ q) (hq : q ≤ xOR1)
    (hf : ContinuousOn f O61) : wl2 wW p q f ≤ wl2 wW xIR0 xOR1 f :=
  wl2_mono_interval hp hpq hq wW_nonneg'
    (ii_W_sq_of_continuousOn (hIRle.trans (hZ1le.trans hORle)) continuous_wW.continuousOn (hf.mono zone_sub_O61))

theorem wl2_abs (W : ℝ → ℝ) (a b : ℝ) (f : ℝ → ℝ) : wl2 W a b (fun x => |f x|) = wl2 W a b f := by
  simp [wl2, sq_abs]

/-- Minkowski for continuous functions. -/
theorem wl2_add_le_c {W f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hW : ∀ x ∈ Icc a b, 0 ≤ W x)
    (hWc : ContinuousOn W (Icc a b)) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    wl2 W a b (fun x => f x + g x) ≤ wl2 W a b f + wl2 W a b g :=
  wl2_add_le hab hW (ii_W_sq_of_continuousOn hab hWc hf) (ii_W_sq_of_continuousOn hab hWc hg)
    ((hWc.mul hf).mul hg |>.intervalIntegrable_of_Icc hab)

/-- `‖c|f|‖ = c‖f‖` for `c ≥ 0`. -/
theorem wl2_cabs {W f : ℝ → ℝ} {a b c : ℝ} (hc : 0 ≤ c) : wl2 W a b (fun x => c * |f x|) = c * wl2 W a b f := by
  rw [wl2_const_mul W (fun x => |f x|) a b c, wl2_abs, abs_of_nonneg hc]

/-- `c₀′` along the profile: `(¼ − 3m² − kp)′ = −(5/2)mp + k²q` (`c2_t3d.py:56`). -/
theorem hasDerivAt_c0x (S : Shrinker) (x : ℝ) :
    HasDerivAt (fun y => c0 (S.k y) (S.m y) (S.p y)) (c0p (S.k x) (S.m x) (S.p x) (S.q x)) x := by
  have hk := GraphOp.Fr.hasDerivAt_k S x
  have hm := GraphOp.Fr.hasDerivAt_m S x
  have hp := GraphOp.Fr.hasDerivAt_p S x
  have h := ((hm.pow 2).const_mul 3 |>.const_sub (1 / 4)).sub (hk.mul hp)
  unfold c0 c0p
  exact h.congr_deriv (by simp; ring)

theorem c0x'_eq (S : Shrinker) (x : ℝ) : c0x' S x = c0p (S.k x) (S.m x) (S.p x) (S.q x) :=
  (hasDerivAt_c0x S x).deriv

theorem continuous_c0x' (S : Shrinker) : Continuous (c0x' S) := by
  have : c0x' S = fun x => c0p (S.k x) (S.m x) (S.p x) (S.q x) := funext (c0x'_eq S)
  rw [this]
  have := K6.continuous_k S; have := K6.continuous_m S; have := K6.continuous_p S; have := K6.continuous_q S
  unfold c0p; fun_prop

/-- Two-component Minkowski: `√(x₁² + x₂²) ≤ s√(n₁² + n₂²) + t` if `0 ≤ x₁ ≤ sn₁`, `0 ≤ x₂ ≤ sn₂ + t`. -/
theorem sqrt_two_le {x1 x2 s n1 n2 t : ℝ} (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hs : 0 ≤ s) (hn1 : 0 ≤ n1)
    (hn2 : 0 ≤ n2) (ht : 0 ≤ t) (h1 : x1 ≤ s * n1) (h2 : x2 ≤ s * n2 + t) :
    √(x1 ^ 2 + x2 ^ 2) ≤ s * √(n1 ^ 2 + n2 ^ 2) + t := by
  have hN : n2 ≤ √(n1 ^ 2 + n2 ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hN2 : √(n1 ^ 2 + n2 ^ 2) ^ 2 = n1 ^ 2 + n2 ^ 2 := Real.sq_sqrt (by positivity)
  have e1 : x1 ^ 2 ≤ (s * n1) ^ 2 := pow_le_pow_left₀ hx1 h1 2
  have e2 : x2 ^ 2 ≤ (s * n2 + t) ^ 2 := pow_le_pow_left₀ hx2 h2 2
  have e3 := mul_le_mul_of_nonneg_left hN (mul_nonneg hs ht)
  have key : x1 ^ 2 + x2 ^ 2 ≤ (s * √(n1 ^ 2 + n2 ^ 2) + t) ^ 2 := by
    have : (s * √(n1 ^ 2 + n2 ^ 2) + t) ^ 2
        = s ^ 2 * (n1 ^ 2 + n2 ^ 2) + 2 * (s * t * √(n1 ^ 2 + n2 ^ 2)) + t ^ 2 := by
      linear_combination s ^ 2 * hN2
    rw [this]; nlinarith
  calc √(x1 ^ 2 + x2 ^ 2) ≤ √((s * √(n1 ^ 2 + n2 ^ 2) + t) ^ 2) := Real.sqrt_le_sqrt key
    _ = s * √(n1 ^ 2 + n2 ^ 2) + t := Real.sqrt_sq (by positivity)

end CWFlow.Hairclip.EI
