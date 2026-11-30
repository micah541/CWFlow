import Mathlib.Analysis.Calculus.Taylor

/-!
# Unit M6a (generic): Taylor bounds on a ball, one and two variables

* `taylor_ball`: for `f` of class `C^{n+1}` on `(−r, r)` and `|f^{(n+1)}| ≤ M` on `[−|z|, |z|]`:
  `|f(z) − Σ_{k≤n} f^{(k)}(0)zᵏ/k!| ≤ M|z|^{n+1}/(n+1)!` (Lagrange form, Mathlib
  `taylor_mean_remainder_lagrange_iteratedDeriv`).
* `pd2' f i j z₀ z₁ = ∂^i_{z₀}∂^j_{z₁}f` (the slice form of `NlPairDefs.pd2`, `∂_{z₁}` first).
* `taylor2_ord3`, `taylor2_ord2`, `taylor2_ord1`: the two-step (first `z₁`, then `z₀`) expansions of a function of two
  variables with all mixed partials of total order `N` bounded by `M` on the box: remainders
  `M(|z₀| + |z₁|)^N/N!` exactly (the grouping of `ibp_final.forms_of`: `M₃/3·η, 2M₃/3·η, …`).
-/

open Set

noncomputable section

namespace CWFlow.Hairclip.ModM

open scoped Nat

/-- **Taylor on a ball.** -/
theorem taylor_ball {f : ℝ → ℝ} {r z M : ℝ} {n : ℕ} (hf : ContDiffOn ℝ (n + 1) f (Ioo (-r) r)) (hz : |z| < r)
    (hM : ∀ y : ℝ, |y| ≤ |z| → |iteratedDeriv (n + 1) f y| ≤ M) :
    |f z - ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f 0 * z ^ k / k !| ≤ M * |z| ^ (n + 1) / (n + 1)! := by
  rcases eq_or_ne z 0 with rfl | hz0
  · have : ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f 0 * (0 : ℝ) ^ k / k ! = f 0 := by
      rw [Finset.sum_range_succ']
      simp
    rw [this]; simp
  have hr : 0 < r := (abs_nonneg z).trans_lt hz
  have hsub : uIcc 0 z ⊆ Ioo (-r) r := by
    intro y hy
    have : |y| ≤ |z| := by
      rcases le_total 0 z with h | h
      · rw [uIcc_of_le h] at hy; rw [abs_of_nonneg hy.1, abs_of_nonneg h]; exact hy.2
      · rw [uIcc_of_ge h] at hy; rw [abs_of_nonpos hy.2, abs_of_nonpos h]; linarith [hy.1]
    exact ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
  have hx : (0 : ℝ) ≠ z := hz0.symm
  obtain ⟨x', hx', h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hx (hf.mono hsub)
  have hu : UniqueDiffOn ℝ (uIcc 0 z) := uniqueDiffOn_uIcc hx
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have hca : ContDiffAt ℝ (n + 1) f 0 := hf.contDiffAt (Ioo_mem_nhds h0.1 h0.2)
  have htay : taylorWithinEval f n (uIcc 0 z) 0 z = ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f 0 * z ^ k / k ! := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : (k : WithTop ℕ∞) ≤ (n + 1 : ℕ) := by
      have := Finset.mem_range.1 hk; exact_mod_cast (by omega : k ≤ n + 1)
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hca.of_le (by exact_mod_cast hk')) left_mem_uIcc]
    simp only [sub_zero, smul_eq_mul]
    field_simp
  rw [← htay, h]
  have hx'z : |x'| ≤ |z| := by
    have := uIoo_subset_uIcc_self hx'
    rcases le_total 0 z with hz' | hz'
    · rw [uIcc_of_le hz'] at this; rw [abs_of_nonneg this.1, abs_of_nonneg hz']; exact this.2
    · rw [uIcc_of_ge hz'] at this; rw [abs_of_nonpos this.2, abs_of_nonpos hz']; linarith [this.1]
  rw [abs_div, abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < ((n + 1)! : ℝ))]
  rw [sub_zero]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hM x' hx'z) (pow_nonneg (abs_nonneg z) _))
    (Nat.cast_nonneg _)

/-- `∂^i_{z₀}∂^j_{z₁} f` at `(z₀, z₁)` (`∂_{z₁}` first). -/
def pd2' (f : ℝ → ℝ → ℝ) (i j : ℕ) (z0 z1 : ℝ) : ℝ :=
  iteratedDeriv i (fun s => iteratedDeriv j (fun t => f s t) z1) z0

/-- Regularity for the two-step expansion of order `N` on `(−r, r)²`. -/
structure Slices (f : ℝ → ℝ → ℝ) (r : ℝ) (N : ℕ) : Prop where
  inner : ∀ z0 ∈ Ioo (-r) r, ContDiffOn ℝ N (fun t => f z0 t) (Ioo (-r) r)
  outer : ∀ j ≤ N, ContDiffOn ℝ (N - j : ℕ) (fun s => iteratedDeriv j (fun t => f s t) 0) (Ioo (-r) r)

theorem iteratedDeriv_pd2'_outer (f : ℝ → ℝ → ℝ) (i j : ℕ) (s : ℝ) :
    iteratedDeriv i (fun s => iteratedDeriv j (fun t => f s t) 0) s = pd2' f i j s 0 := rfl

theorem iteratedDeriv_pd2'_inner (f : ℝ → ℝ → ℝ) (j : ℕ) (z0 y : ℝ) :
    iteratedDeriv j (fun t => f z0 t) y = pd2' f 0 j z0 y := by
  simp [pd2']

/-- One step: the `z₁`-expansion of order `N` (remainder from `∂^N_{z₁}`), then each coefficient `g_j(z₀)` expanded
to order `N − 1 − j` in `z₀`. -/
theorem taylor2_gen {f : ℝ → ℝ → ℝ} {r M : ℝ} {N : ℕ} (hN : 1 ≤ N) (hs : Slices f r N) {z0 z1 : ℝ}
    (h0 : |z0| < r) (h1 : |z1| < r)
    (hM : ∀ y0 y1 : ℝ, |y0| ≤ |z0| → |y1| ≤ |z1| → ∀ j ≤ N, |pd2' f (N - j) j y0 y1| ≤ M) :
    |f z0 z1 - ∑ j ∈ Finset.range N, (∑ i ∈ Finset.range (N - j), pd2' f i j 0 0 * z0 ^ i / i !) * z1 ^ j / j !|
      ≤ M * ∑ j ∈ Finset.range (N + 1), |z0| ^ (N - j) / (N - j)! * (|z1| ^ j / j !) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0 (by simp) (by simp) 0 (by omega))
  have hz0m : z0 ∈ Ioo (-r) r := ⟨by linarith [neg_abs_le z0], by linarith [le_abs_self z0]⟩
  -- step A (z₁)
  have hA := taylor_ball (n := n) (hs.inner z0 hz0m) h1 (M := M) fun y hy => by
    rw [iteratedDeriv_pd2'_inner]
    have := hM z0 y le_rfl hy (n + 1) le_rfl
    simpa using this
  -- step B (z₀) for each j ≤ n
  have hB : ∀ j ∈ Finset.range (n + 1),
      |iteratedDeriv j (fun t => f z0 t) 0 - ∑ i ∈ Finset.range (n + 1 - j), pd2' f i j 0 0 * z0 ^ i / i !|
        ≤ M * |z0| ^ (n + 1 - j) / (n + 1 - j)! := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    obtain ⟨m, hm⟩ : ∃ m, n + 1 - j = m + 1 := ⟨n - j, by omega⟩
    have hc := hs.outer j (by omega)
    rw [hm] at hc ⊢
    have := taylor_ball (n := m) hc h0 (M := M) fun y hy => by
      rw [iteratedDeriv_pd2'_outer]
      have hh := hM y 0 hy (by simp) j (by omega)
      have e : n + 1 - j = m + 1 := hm
      rwa [e] at hh
    exact this
  -- combine
  set T := ∑ j ∈ Finset.range (n + 1), iteratedDeriv j (fun t => f z0 t) 0 * z1 ^ j / j ! with hT
  have hsplit : f z0 z1 - ∑ j ∈ Finset.range (n + 1),
      (∑ i ∈ Finset.range (n + 1 - j), pd2' f i j 0 0 * z0 ^ i / i !) * z1 ^ j / j !
      = (f z0 z1 - T) + ∑ j ∈ Finset.range (n + 1), (iteratedDeriv j (fun t => f z0 t) 0
          - ∑ i ∈ Finset.range (n + 1 - j), pd2' f i j 0 0 * z0 ^ i / i !) * z1 ^ j / j ! := by
    rw [hT]; simp only [sub_mul, sub_div, Finset.sum_sub_distrib]; ring
  rw [hsplit]
  calc _ ≤ |f z0 z1 - T| + |∑ j ∈ Finset.range (n + 1), (iteratedDeriv j (fun t => f z0 t) 0
          - ∑ i ∈ Finset.range (n + 1 - j), pd2' f i j 0 0 * z0 ^ i / i !) * z1 ^ j / j !| := abs_add_le _ _
    _ ≤ M * |z1| ^ (n + 1) / (n + 1)! + ∑ j ∈ Finset.range (n + 1), M * |z0| ^ (n + 1 - j) / (n + 1 - j)!
          * (|z1| ^ j / j !) := by
        gcongr
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        rw [mul_div_assoc, abs_mul, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (j ! : ℝ))]
        exact mul_le_mul_of_nonneg_right (hB j hj) (by positivity)
    _ = M * ∑ j ∈ Finset.range (n + 1 + 1), |z0| ^ (n + 1 - j) / (n + 1 - j)! * (|z1| ^ j / j !) := by
        rw [Finset.sum_range_succ (fun j => |z0| ^ (n + 1 - j) / ↑(n + 1 - j)! * (|z1| ^ j / ↑j !)) (n + 1),
          mul_add, Finset.mul_sum]
        have e : n + 1 - (n + 1) = 0 := Nat.sub_self _
        rw [e]; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
        rw [add_comm]
        congr 1
        · exact Finset.sum_congr rfl fun j _ => by ring
        · ring

end CWFlow.Hairclip.ModM
