import CWFlow.Hairclip.Prelude

/-!
# D1_PW0: generic analysis lemmas for the level-0 coefficient bounds

Records `writeup/lean_wp/D1_PW0/`. New file.

* `hasDerivAt_integral01`: differentiation under `∫₀¹ dθ` (integrand jointly continuous `s`-derivative on
  `[0,1] × [c,d]`, at an interior `s₀`); used for the difference quotients `Δ̄𝔞 = ∫₀¹ 𝔞′(U + θ(V−U)) dθ` (risk R-3).
* `iteratedDeriv_one_two_of`: two `HasDerivAt` steps on an open set identify `iteratedDeriv 1, 2`.
* `hasDerivAt_iteratedDeriv_of_Icc`: a `C^∞` function on `[lo, hi]` has `D(f^{(k)}) = f^{(k+1)}` inside.
* `abs_integral01_le`: `|∫₀¹ g| ≤ C` from `|g| ≤ C` on `[0, 1]`.
-/

open Set Real MeasureTheory intervalIntegral Filter Topology
open scoped ContDiff Interval

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW0

/-- **Differentiation under `∫₀¹`.** -/
theorem hasDerivAt_integral01 {F F' : ℝ → ℝ → ℝ} {c d s0 : ℝ} (hs0 : s0 ∈ Ioo c d)
    (hF : ∀ s ∈ Ioo c d, ContinuousOn (fun θ => F θ s) (Icc 0 1))
    (hd : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioo c d, HasDerivAt (fun s => F θ s) (F' θ s) s)
    (hc : ContinuousOn (fun q : ℝ × ℝ => F' q.1 q.2) (Icc 0 1 ×ˢ Icc c d)) :
    HasDerivAt (fun s => ∫ θ in (0 : ℝ)..1, F θ s) (∫ θ in (0 : ℝ)..1, F' θ s0) s0 := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  have hO : Ioo c d ∈ 𝓝 s0 := Ioo_mem_nhds hs0.1 hs0.2
  have hI : Ι (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have hF's0 : ContinuousOn (fun θ => F' θ s0) (Icc 0 1) :=
    hc.comp (continuous_id.prodMk continuous_const).continuousOn fun θ hθ => ⟨hθ, Ioo_subset_Icc_self hs0⟩
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := 1)
    (F := fun s θ => F θ s) (F' := fun s θ => F' θ s) (x₀ := s0) (bound := fun _ => C) hO
    (Filter.eventually_of_mem hO fun s hs =>
      ((hF s hs).mono hI).aestronglyMeasurable measurableSet_uIoc)
    ((hF s0 hs0).intervalIntegrable_of_Icc zero_le_one)
    ((hF's0.mono hI).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun θ hθ s hs => by
      simpa using hC (θ, s) ⟨hI hθ, Ioo_subset_Icc_self hs⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ hθ s hs => hd θ (hI hθ) s hs)
  exact key.2

/-- Two derivative steps on an open set identify `iteratedDeriv 1` and `iteratedDeriv 2`. -/
theorem iteratedDeriv_one_two_of {g G1 G2 : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O)
    (h1 : ∀ s ∈ O, HasDerivAt g (G1 s) s) (h2 : ∀ s ∈ O, HasDerivAt G1 (G2 s) s) {s : ℝ} (hs : s ∈ O) :
    iteratedDeriv 1 g s = G1 s ∧ iteratedDeriv 2 g s = G2 s := by
  have e1 : ∀ x ∈ O, deriv g x = G1 x := fun x hx => (h1 x hx).deriv
  have ev : deriv g =ᶠ[𝓝 s] G1 := Filter.eventually_of_mem (hO.mem_nhds hs) e1
  refine ⟨by rw [iteratedDeriv_one]; exact e1 s hs, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, ev.deriv_eq]
  exact (h2 s hs).deriv

/-- `D(f^{(k)}) = f^{(k+1)}` at interior points of `[lo, hi]` for `f` `C^∞` on `[lo, hi]`. -/
theorem hasDerivAt_iteratedDeriv_of_Icc {f : ℝ → ℝ} {lo hi : ℝ} (hf : ContDiffOn ℝ ∞ f (Icc lo hi)) (k : ℕ)
    {s : ℝ} (hs : s ∈ Ioo lo hi) : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f s) s := by
  have hfO : ContDiffOn ℝ ∞ f (Ioo lo hi) := hf.mono Ioo_subset_Icc_self
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin k f (Ioo lo hi)) (Ioo lo hi) :=
    hfO.differentiableOn_iteratedDerivWithin (by exact_mod_cast ENat.natCast_lt_top k) (isOpen_Ioo.uniqueDiffOn)
  have heq : iteratedDerivWithin k f (Ioo lo hi) =ᶠ[𝓝 s] iteratedDeriv k f :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun x hx => iteratedDerivWithin_of_isOpen isOpen_Ioo hx
  have hd : DifferentiableAt ℝ (iteratedDeriv k f) s :=
    ((hdiff s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)).congr_of_eventuallyEq heq.symm
  rw [iteratedDeriv_succ]
  exact hd.hasDerivAt

/-- `|∫₀¹ g| ≤ C` from a pointwise bound on `[0, 1]`. -/
theorem abs_integral01_le {g : ℝ → ℝ} {C : ℝ} (h : ∀ θ ∈ Icc (0 : ℝ) 1, |g θ| ≤ C) :
    |∫ θ in (0 : ℝ)..1, g θ| ≤ C := by
  have hI : Ι (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (f := g) (C := C)
    fun θ hθ => by simpa [Real.norm_eq_abs] using h θ (hI hθ)
  simpa [Real.norm_eq_abs] using this

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW0.hasDerivAt_integral01' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hasDerivAt_integral01
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW0.iteratedDeriv_one_two_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms iteratedDeriv_one_two_of
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW0.hasDerivAt_iteratedDeriv_of_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hasDerivAt_iteratedDeriv_of_Icc
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW0.abs_integral01_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms abs_integral01_le

end CWFlow.Hairclip.Step3.SA.D1.PW0
