import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Rat.Cast.Order

/-!
# WP-22-S: rational two-sided bounds of `exp` (for the checkable cell table)

The barrier of the verifier's march (`step3nl_v4c/verifier/closure.py:101–140`) is built from `exp`. To make the
cell table a predicate on finitely many rational numbers (decided by the kernel, `Cells/TableCheck.lean`), every
`exp` in a table check is replaced by the degree-`(n−1)` Taylor polynomial plus or minus Mathlib's remainder bound
(`Real.exp_bound`: `|exp x − ∑_{i<n} xⁱ/i!| ≤ |x|ⁿ (n+1)/(n!·n)` for `|x| ≤ 1`).

Everything here is in `ℚ`, by structural recursion (no `Finset` sums), so `decide` evaluates it; the bridge to `ℝ`
is `expLoQ_le_exp`, `exp_le_expUpQ`.
-/

namespace CWFlow.Hairclip.Cells

open Real Finset

/-- `∑_{i<n} xⁱ/i!` in `ℚ`, by recursion on `n`. -/
def expTQ : ℕ → ℚ → ℚ
  | 0, _ => 0
  | n + 1, x => expTQ n x + x ^ n / (Nat.factorial n : ℚ)

/-- Mathlib's remainder bound `|x|ⁿ (n+1)/(n!·n)`. -/
def expErrQ (n : ℕ) (x : ℚ) : ℚ := |x| ^ n * ((n + 1 : ℚ) / ((Nat.factorial n : ℚ) * n))

/-- Upper bound of `exp x` for `|x| ≤ 1`. -/
def expUpQ (n : ℕ) (x : ℚ) : ℚ := expTQ n x + expErrQ n x

/-- Lower bound of `exp x` for `|x| ≤ 1`. -/
def expLoQ (n : ℕ) (x : ℚ) : ℚ := expTQ n x - expErrQ n x

theorem expTQ_cast (n : ℕ) (x : ℚ) :
    ((expTQ n x : ℚ) : ℝ) = ∑ i ∈ range n, (x : ℝ) ^ i / (Nat.factorial i : ℝ) := by
  induction n with
  | zero => simp [expTQ]
  | succ n ih => rw [expTQ, sum_range_succ, ← ih]; push_cast; ring

theorem expErrQ_cast (n : ℕ) (x : ℚ) :
    ((expErrQ n x : ℚ) : ℝ) = |(x : ℝ)| ^ n * ((n.succ : ℝ) / ((Nat.factorial n : ℝ) * n)) := by
  simp [expErrQ, Nat.succ_eq_add_one]

theorem exp_le_expUpQ {n : ℕ} (hn : 0 < n) {x : ℚ} (hx : |x| ≤ 1) :
    Real.exp (x : ℝ) ≤ ((expUpQ n x : ℚ) : ℝ) := by
  have hx' : |(x : ℝ)| ≤ 1 := by exact_mod_cast hx
  have h := (abs_sub_le_iff.1 (Real.exp_bound hx' hn)).1
  rw [expUpQ, Rat.cast_add, expTQ_cast, expErrQ_cast]
  linarith

theorem expLoQ_le_exp {n : ℕ} (hn : 0 < n) {x : ℚ} (hx : |x| ≤ 1) :
    ((expLoQ n x : ℚ) : ℝ) ≤ Real.exp (x : ℝ) := by
  have hx' : |(x : ℝ)| ≤ 1 := by exact_mod_cast hx
  have h := (abs_sub_le_iff.1 (Real.exp_bound hx' hn)).2
  rw [expLoQ, Rat.cast_sub, expTQ_cast, expErrQ_cast]
  linarith

/-- Kernel evaluation test (one step-0 check of the `α₁ = 1.5·10⁻⁴` table, `L₀ · exp(2r′D) + 2C′ < Ly^hi`). -/
example : (25 / 10 ^ 16 : ℚ) * expUpQ 8 (2 * (30426988341121 / 10 ^ 15) * (8131694028238676 / 10 ^ 17))
    + 5304 / 10 ^ 29 < 26276250000026283 / 10 ^ 31 := by decide +kernel

example : (25 / 10 ^ 16 : ℚ) * expUpQ 8 (2 * (30426988341121 / 10 ^ 15) * (8131694028238676 / 10 ^ 17))
    + 5304 / 10 ^ 29 < 26276250000026283 / 10 ^ 31 := by
  norm_num [expUpQ, expTQ, expErrQ, Nat.factorial]

end CWFlow.Hairclip.Cells
