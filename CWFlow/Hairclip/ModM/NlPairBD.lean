import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Unit M6b toolkit (pure Mathlib): functions with bounded top derivative off a finite set

Records: `writeup/lean_wp/UNITM_M6b/`. Fix an open `O ⊆ ℝ`, a compact `K = [a, b] ⊆ O` and a finite `E`.
`BD n f` says: `f, f′, …, f^{(n−2)}` are differentiable on `O`, `f^{(n−1)}` is continuous on `O` and differentiable
off `E`, and `f^{(n)}` is bounded on `K` off `E` (no continuity, no value claimed on `E`):

* `BD 0 f`: `f` bounded on `K \ E`;
* `BD (n+1) f`: `f` continuous on `O`, differentiable at every `x ∈ O` (only off `E` if `n = 0`), and `BD n f′`.

This replaces a Faà di Bruno formula: `BD n` is closed under sums, products and composition with `C^∞` functions
of finitely many variables (`bd_comp`, induction on `n` through the chain rule), and contains `C^n` functions on `O`
(`bd_of_contDiffOn`) and the functions that are `C^{n−1}` on `O`, `C^n` off `E` with `f^{(n)}` bounded off `E`
(`bd_of_reg`: the pattern of `EIReg.s5/s5b`, `F3Reg.c4/c4b`, `χ` off its two breaks). Consequences (`bd_hasDerivAt`,
`bd_contOn`, `bd_top`): the jets needed by the Lagrange identity and the bound of the top derivative.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.ModM.BDf

variable (O : Set ℝ) (a b : ℝ) (E : Finset ℝ)

/-- **`BD n f`** (see the module doc). -/
def BD : ℕ → (ℝ → ℝ) → Prop
  | 0, f => ∃ M : ℝ, ∀ x ∈ Icc a b, x ∉ E → |f x| ≤ M
  | n + 1, f => ContinuousOn f O ∧ (∀ x ∈ O, (n ≠ 0 ∨ x ∉ E) → DifferentiableAt ℝ f x) ∧ BD n (deriv f)

variable {O a b E}

theorem bd_succ {n : ℕ} {f : ℝ → ℝ} :
    BD O a b E (n + 1) f ↔
      ContinuousOn f O ∧ (∀ x ∈ O, (n ≠ 0 ∨ x ∉ E) → DifferentiableAt ℝ f x) ∧ BD O a b E n (deriv f) :=
  Iff.rfl

theorem bd_zero {f : ℝ → ℝ} : BD O a b E 0 f ↔ ∃ M : ℝ, ∀ x ∈ Icc a b, x ∉ E → |f x| ≤ M := Iff.rfl

section open_

variable (hO : IsOpen O) (hK : Icc a b ⊆ O)
include hO hK

omit hO in
theorem bdd_of_contOn {f : ℝ → ℝ} (hf : ContinuousOn f O) : BD O a b E 0 f := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.mono hK)
  exact ⟨M, fun x hx _ => by simpa [Real.norm_eq_abs] using hM x hx⟩

theorem bd_mono : ∀ (n : ℕ) {f : ℝ → ℝ}, BD O a b E (n + 1) f → BD O a b E n f
  | 0, f, h => bdd_of_contOn hK h.1
  | n + 1, f, h => ⟨h.1, fun x hx _ => h.2.1 x hx (Or.inl (Nat.succ_ne_zero n)), bd_mono n h.2.2⟩

theorem bd_mono_le {m n : ℕ} (hmn : m ≤ n) {f : ℝ → ℝ} (h : BD O a b E n f) : BD O a b E m f := by
  induction n with
  | zero => rwa [Nat.le_zero.1 hmn]
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le hmn with h1 | h1
    · exact ih (Nat.lt_succ_iff.1 h1) (bd_mono hO hK n h)
    · rwa [h1]

theorem bd_congr : ∀ (n : ℕ) {f g : ℝ → ℝ}, BD O a b E n f → (∀ x ∈ O, (n ≠ 0 ∨ x ∉ E) → f x = g x) →
    BD O a b E n g
  | 0, f, g, ⟨M, hM⟩, he => ⟨M, fun x hx hE => by rw [← he x (hK hx) (Or.inr hE)]; exact hM x hx hE⟩
  | n + 1, f, g, h, he => by
    have he' : ∀ x ∈ O, f x = g x := fun x hx => he x hx (Or.inl (Nat.succ_ne_zero n))
    have hev : ∀ x ∈ O, f =ᶠ[𝓝 x] g := fun x hx =>
      Filter.eventuallyEq_of_mem (hO.mem_nhds hx) fun y hy => he' y hy
    refine ⟨h.1.congr fun x hx => (he' x hx).symm, fun x hx hn => (h.2.1 x hx hn).congr_of_eventuallyEq
      (hev x hx).symm, bd_congr n h.2.2 fun x hx _ => (hev x hx).deriv_eq⟩

theorem bd_of_contDiffOn : ∀ (n : ℕ) {f : ℝ → ℝ}, ContDiffOn ℝ n f O → BD O a b E n f
  | 0, f, h => bdd_of_contOn hK (contDiffOn_zero.1 h)
  | n + 1, f, h => by
    refine ⟨h.continuousOn, fun x hx _ => ?_, bd_of_contDiffOn n (h.deriv_of_isOpen hO (by simp))⟩
    exact (h.differentiableOn (by simp) x hx).differentiableAt (hO.mem_nhds hx)

theorem bd_const (n : ℕ) (c : ℝ) : BD O a b E n fun _ => c :=
  bd_of_contDiffOn hO hK n contDiffOn_const

theorem isOpen_diff : IsOpen (O \ (E : Set ℝ)) := hO.sdiff E.finite_toSet.isClosed

theorem bd_of_reg : ∀ (n : ℕ) {f : ℝ → ℝ}, ContDiffOn ℝ n f O → ContDiffOn ℝ (n + 1) f (O \ (E : Set ℝ)) →
    (∃ M : ℝ, ∀ x ∈ Icc a b, x ∉ E → |iteratedDeriv (n + 1) f x| ≤ M) → BD O a b E (n + 1) f
  | 0, f, h0, h1, ⟨M, hM⟩ => by
    refine ⟨contDiffOn_zero.1 h0, fun x hx hn => ?_, ⟨M, fun x hx hE => by simpa using hM x hx hE⟩⟩
    have hxE : x ∉ E := hn.resolve_left (by simp)
    exact (h1.differentiableOn (by simp) x ⟨hx, hxE⟩).differentiableAt
      ((isOpen_diff hO hK).mem_nhds ⟨hx, hxE⟩)
  | n + 1, f, h0, h1, ⟨M, hM⟩ => by
    refine ⟨h0.continuousOn, fun x hx _ => (h0.differentiableOn (by simp) x hx).differentiableAt
      (hO.mem_nhds hx), bd_of_reg n (h0.deriv_of_isOpen hO (by simp))
      (h1.deriv_of_isOpen (isOpen_diff hO hK) (by simp)) ⟨M, fun x hx hE => ?_⟩⟩
    rw [← iteratedDeriv_succ']; exact hM x hx hE

theorem bd_add : ∀ (n : ℕ) {f g : ℝ → ℝ}, BD O a b E n f → BD O a b E n g → BD O a b E n (fun x => f x + g x)
  | 0, f, g, ⟨M, hM⟩, ⟨N, hN⟩ => ⟨M + N, fun x hx hE => (abs_add_le _ _).trans (add_le_add (hM x hx hE) (hN x hx hE))⟩
  | n + 1, f, g, hf, hg => by
    refine ⟨hf.1.add hg.1, fun x hx hn => (hf.2.1 x hx hn).add (hg.2.1 x hx hn), ?_⟩
    exact bd_congr hO hK n (bd_add n hf.2.2 hg.2.2) fun x hx hn => (HasDerivAt.add (hf.2.1 x hx hn).hasDerivAt (hg.2.1 x hx hn).hasDerivAt).deriv.symm

theorem bd_mul : ∀ (n : ℕ) {f g : ℝ → ℝ}, BD O a b E n f → BD O a b E n g → BD O a b E n (fun x => f x * g x)
  | 0, f, g, ⟨M, hM⟩, ⟨N, hN⟩ => ⟨|M| * |N|, fun x hx hE => by
      rw [abs_mul]; exact mul_le_mul ((hM x hx hE).trans (le_abs_self _)) ((hN x hx hE).trans (le_abs_self _))
        (abs_nonneg _) (abs_nonneg _)⟩
  | n + 1, f, g, hf, hg => by
    refine ⟨hf.1.mul hg.1, fun x hx hn => (hf.2.1 x hx hn).mul (hg.2.1 x hx hn), ?_⟩
    have h := bd_add hO hK n (bd_mul n hf.2.2 (bd_mono hO hK n hg)) (bd_mul n (bd_mono hO hK n hf) hg.2.2)
    exact bd_congr hO hK n h fun x hx hn => (HasDerivAt.mul (hf.2.1 x hx hn).hasDerivAt (hg.2.1 x hx hn).hasDerivAt).deriv.symm

theorem bd_neg (n : ℕ) {f : ℝ → ℝ} (hf : BD O a b E n f) : BD O a b E n (fun x => -f x) :=
  bd_congr hO hK n (bd_mul hO hK n (bd_const hO hK n (-1)) hf) fun _ _ _ => by ring

theorem bd_sub (n : ℕ) {f g : ℝ → ℝ} (hf : BD O a b E n f) (hg : BD O a b E n g) :
    BD O a b E n (fun x => f x - g x) :=
  bd_congr hO hK n (bd_add hO hK n hf (bd_neg hO hK n hg)) fun _ _ _ => by ring

theorem bd_const_mul (n : ℕ) (c : ℝ) {f : ℝ → ℝ} (hf : BD O a b E n f) : BD O a b E n (fun x => c * f x) :=
  bd_mul hO hK n (bd_const hO hK n c) hf

theorem bd_sum (n : ℕ) {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, BD O a b E n (f i)) :
    BD O a b E n (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bd_const hO hK n (0 : ℝ)
  | insert j s hj ih =>
    have h := bd_add hO hK n (hf j (Finset.mem_insert_self j s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact bd_congr hO hK n h fun x _ _ => by rw [Finset.sum_insert hj]

omit hO hK in
theorem bd_contOn : ∀ (n : ℕ) {f : ℝ → ℝ}, BD O a b E (n + 1) f → ContinuousOn f O
  | _, _, h => h.1

/-- **Composition with a `C^∞` function of finitely many variables.** -/
theorem bd_comp {m : ℕ} {U : Set (Fin m → ℝ)} (J : Fin m → ℝ → ℝ) (hJc : ∀ l, ContinuousOn (J l) O)
    (hJU : ∀ y ∈ O, (fun l => J l y) ∈ U) :
    ∀ (n : ℕ) {G : (Fin m → ℝ) → ℝ}, (∀ v ∈ U, ContDiffAt ℝ ∞ G v) → (∀ l, BD O a b E n (J l)) →
      BD O a b E n (fun y => G (fun l => J l y))
  | 0, G, hG, _ => by
    have hc : ContinuousOn (fun y => G (fun l => J l y)) O := fun y hy =>
      ((hG _ (hJU y hy)).continuousAt).comp_continuousWithinAt (continuousOn_pi.2 hJc y hy)
    exact bdd_of_contOn hK hc
  | n + 1, G, hG, hJ => by
    have hc : ContinuousOn (fun y => G (fun l => J l y)) O := fun y hy =>
      ((hG _ (hJU y hy)).continuousAt).comp_continuousWithinAt (continuousOn_pi.2 hJc y hy)
    have hd : ∀ x ∈ O, (n ≠ 0 ∨ x ∉ E) →
        HasDerivAt (fun y => G (fun l => J l y)) (fderiv ℝ G (fun l => J l x) fun l => deriv (J l) x) x := by
      intro x hx hn
      have hJd : HasDerivAt (fun y => fun l => J l y) (fun l => deriv (J l) x) x :=
        hasDerivAt_pi.2 fun l => ((hJ l).2.1 x hx hn).hasDerivAt
      exact (((hG _ (hJU x hx)).differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt x hJd
    refine ⟨hc, fun x hx hn => (hd x hx hn).differentiableAt, ?_⟩
    -- the partial derivatives `∂_l G` are `C^∞` on `U`
    have hP : ∀ l, ∀ v ∈ U, ContDiffAt ℝ ∞ (fun v => fderiv ℝ G v (Pi.single l 1)) v := fun l v hv =>
      ((hG v hv).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have hterm : ∀ l ∈ (Finset.univ : Finset (Fin m)),
        BD O a b E n (fun y => deriv (J l) y * fderiv ℝ G (fun l => J l y) (Pi.single l 1)) := fun l _ =>
      bd_mul hO hK n (hJ l).2.2 (bd_comp J hJc hJU n (hP l) fun l' => bd_mono hO hK n (hJ l'))
    refine bd_congr hO hK n (bd_sum hO hK n Finset.univ hterm) fun x hx hn => ?_
    rw [(hd x hx hn).deriv]
    have hv : (fun l => deriv (J l) x) = ∑ l, deriv (J l) x • (Pi.single l (1 : ℝ) : Fin m → ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    simp [smul_eq_mul]

/-! ### Consequences -/

omit hO hK in
theorem bd_iter : ∀ (j n : ℕ) {f : ℝ → ℝ}, BD O a b E (n + j) f → BD O a b E n (deriv^[j] f)
  | 0, n, f, h => h
  | j + 1, n, f, h => by
    rw [Function.iterate_succ_apply']
    have h1 : BD O a b E (n + 1 + j) f := by rwa [show n + 1 + j = n + (j + 1) by omega]
    exact (bd_iter j (n + 1) h1).2.2

omit hO hK in
theorem bd_hasDerivAt {n j : ℕ} {f : ℝ → ℝ} (h : BD O a b E n f) (hj : j < n) {x : ℝ} (hx : x ∈ O)
    (hE : j + 1 < n ∨ x ∉ E) : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 + j := ⟨n - (j + 1), by omega⟩
  have h1 := bd_iter j (k + 1) h
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, Function.iterate_succ_apply']
  refine (h1.2.1 x hx ?_).hasDerivAt
  rcases hE with hE | hE
  · left; omega
  · right; exact hE

omit hO hK in
theorem bd_contOn_iter {n j : ℕ} {f : ℝ → ℝ} (h : BD O a b E n f) (hj : j < n) :
    ContinuousOn (iteratedDeriv j f) O := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 + j := ⟨n - (j + 1), by omega⟩
  rw [iteratedDeriv_eq_iterate]
  exact (bd_iter j (k + 1) h).1

omit hO hK in
theorem bd_top {n : ℕ} {f : ℝ → ℝ} (h : BD O a b E n f) :
    ∃ M : ℝ, ∀ x ∈ Icc a b, x ∉ E → |iteratedDeriv n f x| ≤ M := by
  rw [iteratedDeriv_eq_iterate]
  exact bd_iter n 0 (by simpa using h)

end open_

end CWFlow.Hairclip.ModM.BDf
