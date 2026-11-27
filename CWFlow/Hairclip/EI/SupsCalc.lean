import CWFlow.Hairclip.Prelude

/-!
# WP-21d, part 1: pointwise calculus for the derived sups

`writeup/lean_plan/PLAN_CORE_v2.md`, WP-21d. Generic one-variable facts used to prove the WP-21d targets
(`EIS/DerivedSups.lean`, `interp_statement`, `derivedSups_statement`):

* jets of a function that is `C^n` at a point (`hasDerivAt_iteratedDeriv_of_contDiffAt`,
  `continuousAt_iteratedDeriv_of_contDiffAt`);
* the Leibniz rule as a pointwise bound (`abs_iteratedDeriv_mul_le_of_bounds`), from Mathlib's `iteratedDeriv_fun_mul`;
* derivatives vanish at the edge of a region where the function vanishes (`iteratedDeriv_eq_zero_of_Iio`, `…_Ioi`);
* interval integrability of a measurable function bounded off a finite set (`intervalIntegrable_of_bdd_off`).
-/

open Set Filter Topology MeasureTheory

noncomputable section

namespace CWFlow.Hairclip.EI

/-- A function `C^n` at `x` is `C^n` on an open neighbourhood of `x`. -/
theorem exists_open_contDiffOn {f : ℝ → ℝ} {x : ℝ} {n : ℕ} (h : ContDiffAt ℝ n f x) :
    ∃ O : Set ℝ, IsOpen O ∧ x ∈ O ∧ ContDiffOn ℝ n f O := by
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ n f y := h.eventually (by simp)
  refine ⟨interior {y | ContDiffAt ℝ n f y}, isOpen_interior, mem_interior_iff_mem_nhds.2 hev, ?_⟩
  intro y hy
  exact (show ContDiffAt ℝ n f y from interior_subset hy).contDiffWithinAt

/-- `iteratedDeriv m f` has derivative `iteratedDeriv (m + 1) f x` at `x` when `f` is `C^n` at `x`, `m < n`. -/
theorem hasDerivAt_iteratedDeriv_of_contDiffAt {f : ℝ → ℝ} {x : ℝ} {n m : ℕ} (h : ContDiffAt ℝ n f x)
    (hm : m < n) : HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f x) x := by
  obtain ⟨O, hO, hxO, hf⟩ := exists_open_contDiffOn h
  have hd : DifferentiableOn ℝ (iteratedDerivWithin m f O) O :=
    hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hm) hO.uniqueDiffOn
  have heq : iteratedDerivWithin m f O =ᶠ[𝓝 x] iteratedDeriv m f :=
    Filter.eventuallyEq_of_mem (hO.mem_nhds hxO) (iteratedDerivWithin_of_isOpen hO)
  have hda : DifferentiableAt ℝ (iteratedDeriv m f) x :=
    ((hd x hxO).differentiableAt (hO.mem_nhds hxO)).congr_of_eventuallyEq heq.symm
  rw [iteratedDeriv_succ]
  exact hda.hasDerivAt

/-- `iteratedDeriv m f` is continuous at `x` when `f` is `C^n` at `x`, `m ≤ n`. -/
theorem continuousAt_iteratedDeriv_of_contDiffAt {f : ℝ → ℝ} {x : ℝ} {n m : ℕ} (h : ContDiffAt ℝ n f x)
    (hm : m ≤ n) : ContinuousAt (iteratedDeriv m f) x := by
  obtain ⟨O, hO, hxO, hf⟩ := exists_open_contDiffOn h
  have hc : ContinuousOn (iteratedDerivWithin m f O) O :=
    hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hm) hO.uniqueDiffOn
  have heq : iteratedDerivWithin m f O =ᶠ[𝓝 x] iteratedDeriv m f :=
    Filter.eventuallyEq_of_mem (hO.mem_nhds hxO) (iteratedDerivWithin_of_isOpen hO)
  exact ((hc x hxO).continuousAt (hO.mem_nhds hxO)).congr heq

theorem continuousOn_iteratedDeriv_of_forall {f : ℝ → ℝ} {s : Set ℝ} {n m : ℕ}
    (h : ∀ x ∈ s, ContDiffAt ℝ n f x) (hm : m ≤ n) : ContinuousOn (iteratedDeriv m f) s :=
  fun x hx => (continuousAt_iteratedDeriv_of_contDiffAt (h x hx) hm).continuousWithinAt

/-- `C^n` at `x` passes to `C^m`, `m ≤ n`. -/
theorem contDiffAt_of_le {f : ℝ → ℝ} {x : ℝ} {n m : ℕ} (h : ContDiffAt ℝ n f x) (hm : m ≤ n) :
    ContDiffAt ℝ m f x :=
  h.of_le (by exact_mod_cast hm)

/-- `f` `C^(n+1)` at `x` ⇒ `f′` `C^n` at `x`. -/
theorem contDiffAt_deriv_of_succ {f : ℝ → ℝ} {x : ℝ} {n : ℕ} (h : ContDiffAt ℝ (n + 1) f x) :
    ContDiffAt ℝ n (deriv f) x := by
  obtain ⟨O, hO, hxO, hf⟩ := exists_open_contDiffOn h
  exact ((hf.deriv_of_isOpen hO (m := n) (by exact_mod_cast le_rfl)) x hxO).contDiffAt (hO.mem_nhds hxO)

/-! ### Leibniz as a bound -/

/-- `|(fg)^{(n)}(x)| ≤ Σ C(n,i)|f^{(i)}(x)||g^{(n−i)}(x)|`. -/
theorem abs_iteratedDeriv_mul_le {f g : ℝ → ℝ} {x : ℝ} {n : ℕ} (hf : ContDiffAt ℝ n f x)
    (hg : ContDiffAt ℝ n g x) :
    |iteratedDeriv n (fun y => f y * g y) x|
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * |iteratedDeriv i f x| * |iteratedDeriv (n - i) g x| := by
  rw [iteratedDeriv_fun_mul hf hg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [abs_mul, abs_mul, Nat.abs_cast]

/-- Leibniz bound with given bounds of the factors' jets. -/
theorem abs_iteratedDeriv_mul_le_of_bounds {f g : ℝ → ℝ} {x : ℝ} {n : ℕ} (hf : ContDiffAt ℝ n f x)
    (hg : ContDiffAt ℝ n g x) (F G : ℕ → ℝ) (hF : ∀ i ≤ n, |iteratedDeriv i f x| ≤ F i)
    (hG : ∀ i ≤ n, |iteratedDeriv i g x| ≤ G i) :
    |iteratedDeriv n (fun y => f y * g y) x| ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * F i * G (n - i) := by
  refine (abs_iteratedDeriv_mul_le hf hg).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 := hF i hi'
  have h2 := hG (n - i) (Nat.sub_le n i)
  have h0 : (0 : ℝ) ≤ n.choose i := Nat.cast_nonneg _
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 h0) h2 (abs_nonneg _)
    (mul_nonneg h0 ((abs_nonneg _).trans h1))

/-- If all jets of `f` of order `≤ n` vanish at `x`, so do those of `fg`. -/
theorem iteratedDeriv_mul_eq_zero {f g : ℝ → ℝ} {x : ℝ} {n : ℕ} (hf : ContDiffAt ℝ n f x)
    (hg : ContDiffAt ℝ n g x) (h0 : ∀ i ≤ n, iteratedDeriv i f x = 0) :
    iteratedDeriv n (fun y => f y * g y) x = 0 := by
  rw [iteratedDeriv_fun_mul hf hg]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [h0 i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
  ring

/-! ### Vanishing jets at the edge of a zero region -/

theorem iteratedDeriv_eq_zero_of_eventually {f : ℝ → ℝ} {y : ℝ} (k : ℕ) (h : f =ᶠ[𝓝 y] fun _ => 0) :
    iteratedDeriv k f y = 0 := by
  rw [h.iteratedDeriv_eq k, iteratedDeriv_const]
  split_ifs <;> rfl

/-- `f = 0` on `(−∞, c)` and `f^{(k)}` continuous at `c` ⇒ `f^{(k)}(c) = 0`. -/
theorem iteratedDeriv_eq_zero_of_Iio {f : ℝ → ℝ} {c : ℝ} {k : ℕ} (hcont : ContinuousAt (iteratedDeriv k f) c)
    (hz : ∀ y < c, f y = 0) : iteratedDeriv k f c = 0 := by
  have h1 : ∀ y ∈ Iio c, iteratedDeriv k f y = 0 := fun y hy =>
    iteratedDeriv_eq_zero_of_eventually k
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds hy) fun z hzc => hz z hzc)
  have ht : Tendsto (iteratedDeriv k f) (𝓝[<] c) (𝓝 (iteratedDeriv k f c)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have ht0 : Tendsto (iteratedDeriv k f) (𝓝[<] c) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventuallyEq_nhdsWithin_of_eqOn fun y hy => (h1 y hy).symm)
  exact tendsto_nhds_unique ht ht0

/-- `f = 0` on `(c, ∞)` and `f^{(k)}` continuous at `c` ⇒ `f^{(k)}(c) = 0`. -/
theorem iteratedDeriv_eq_zero_of_Ioi {f : ℝ → ℝ} {c : ℝ} {k : ℕ} (hcont : ContinuousAt (iteratedDeriv k f) c)
    (hz : ∀ y > c, f y = 0) : iteratedDeriv k f c = 0 := by
  have h1 : ∀ y ∈ Ioi c, iteratedDeriv k f y = 0 := fun y hy =>
    iteratedDeriv_eq_zero_of_eventually k
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hy) fun z hzc => hz z hzc)
  have ht : Tendsto (iteratedDeriv k f) (𝓝[>] c) (𝓝 (iteratedDeriv k f c)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have ht0 : Tendsto (iteratedDeriv k f) (𝓝[>] c) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventuallyEq_nhdsWithin_of_eqOn fun y hy => (h1 y hy).symm)
  exact tendsto_nhds_unique ht ht0

/-! ### Integrability -/

theorem measurable_iteratedDeriv_succ (f : ℝ → ℝ) (k : ℕ) : Measurable (iteratedDeriv (k + 1) f) := by
  rw [iteratedDeriv_succ]
  exact measurable_deriv _

/-- A measurable function bounded on `[a, b]` off a finite set is interval integrable. -/
theorem intervalIntegrable_of_bdd_off {h : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b) (hm : Measurable h) (B : Finset ℝ)
    (hb : ∀ x ∈ Icc a b, x ∉ B → |h x| ≤ M) : IntervalIntegrable h volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine Measure.integrableOn_of_bounded (M := M) (by simp) hm.aestronglyMeasurable ?_
  have hB : ∀ᵐ x ∂(volume.restrict (Icc a b)), x ∉ (B : Set ℝ) :=
    ae_restrict_of_ae (B.finite_toSet.countable.ae_notMem volume)
  filter_upwards [hB, ae_restrict_mem measurableSet_Icc] with x hxB hx
  rw [Real.norm_eq_abs]
  exact hb x hx (by simpa using hxB)

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.EI.hasDerivAt_iteratedDeriv_of_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasDerivAt_iteratedDeriv_of_contDiffAt
/-- info: 'CWFlow.Hairclip.EI.abs_iteratedDeriv_mul_le_of_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abs_iteratedDeriv_mul_le_of_bounds
/-- info: 'CWFlow.Hairclip.EI.iteratedDeriv_eq_zero_of_Iio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms iteratedDeriv_eq_zero_of_Iio
/-- info: 'CWFlow.Hairclip.EI.intervalIntegrable_of_bdd_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms intervalIntegrable_of_bdd_off

end CWFlow.Hairclip.EI
