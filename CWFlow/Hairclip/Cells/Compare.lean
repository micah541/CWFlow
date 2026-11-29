import CWFlow.Hairclip.Cells.Defs
import Mathlib.Analysis.Calculus.MeanValue

/-!
# WP-22: comparison tools for the first-touch proofs

* `nonpos_of_pos_deriv_neg`: a continuous `h` with `h(a) ≤ 0` and a negative right derivative at every point where
  `h > 0` stays `≤ 0` (the `α`-barrier argument; no derivative is needed where `h ≤ 0`, e.g. where `α = 0`);
* monotonicity and continuity of `β` (`AlphaEq.beta`) from `nonnegB`;
* `nonnegB` unpacked into real inequalities.
-/

open Set Real Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Cells

theorem nonpos_of_pos_deriv_neg {h : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn h (Icc a b)) (ha : h a ≤ 0)
    (hd : ∀ u ∈ Ico a b, 0 < h u → ∃ d < 0, HasDerivWithinAt h d (Ici u) u) : ∀ u ∈ Icc a b, h u ≤ 0 := by
  intro t ht
  by_contra hpos
  push Not at hpos
  set T : Set ℝ := Icc a t ∩ h ⁻¹' Iic 0 with hT
  have hTc : IsClosed T := (hc.mono (Icc_subset_Icc le_rfl ht.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hTne : T.Nonempty := ⟨a, ⟨le_rfl, ht.1⟩, ha⟩
  have hTb : BddAbove T := ⟨t, fun u hu => hu.1.2⟩
  set s := sSup T
  have hsT : s ∈ T := hTc.csSup_mem hTne hTb
  have hst : s < t := lt_of_le_of_ne hsT.1.2 (fun he => by
    have := hsT.2; rw [he] at this; exact absurd this (not_le.2 hpos))
  -- `h > 0` on `(s, t]`
  have hgt : ∀ u ∈ Ioc s t, 0 < h u := by
    intro u hu
    by_contra hle; push Not at hle
    have : u ≤ s := le_csSup hTb ⟨⟨hsT.1.1.trans hu.1.le, hu.2⟩, hle⟩
    linarith [hu.1]
  -- the derivative function
  classical
  let f' : ℝ → ℝ := fun z => if H : z ∈ Ico a b ∧ 0 < h z then Classical.choose (hd z H.1 H.2) else 0
  have hf' : ∀ z, (H : z ∈ Ico a b ∧ 0 < h z) → f' z < 0 ∧ HasDerivWithinAt h (f' z) (Ici z) z := by
    intro z H
    simp only [f', dif_pos H]
    exact Classical.choose_spec (hd z H.1 H.2)
  -- `h t ≤ h u` for every `u ∈ (s, t]`
  have hmono : ∀ u ∈ Ioc s t, h t ≤ h u := by
    intro u hu
    have hsub : Icc u t ⊆ Icc a b := Icc_subset_Icc (hsT.1.1.trans hu.1.le) ht.2
    have hmem : ∀ z ∈ Ico u t, z ∈ Ico a b ∧ 0 < h z := fun z hz =>
      ⟨⟨hsT.1.1.trans (hu.1.le.trans hz.1), hz.2.trans_le ht.2⟩, hgt z ⟨hu.1.trans_le hz.1, hz.2.le⟩⟩
    have := image_le_of_deriv_right_lt_deriv_boundary' (f := h) (f' := f') (a := u) (b := t)
      (hc.mono hsub) (fun z hz => (hf' z (hmem z hz)).2) (B := fun _ => h u) (B' := fun _ => 0) le_rfl
      continuousOn_const (fun _ _ => hasDerivWithinAt_const _ _ _)
      (fun z hz _ => (hf' z (hmem z hz)).1)
    exact this ⟨hu.2, le_rfl⟩
  -- continuity at `s` from the right
  have hcs : ContinuousWithinAt h (Icc a b) s := hc s ⟨hsT.1.1, hsT.1.2.trans ht.2⟩
  obtain ⟨δ, hδ, hδh⟩ := Metric.continuousWithinAt_iff.1 hcs (h t / 2) (by linarith)
  set u := min (s + δ / 2) t
  have hu : u ∈ Ioc s t := ⟨lt_min (by linarith) hst, min_le_right _ _⟩
  have hdist : dist u s < δ := by
    rw [Real.dist_eq, abs_of_pos (by linarith [hu.1])]
    have : u ≤ s + δ / 2 := min_le_left _ _
    linarith
  have h1 := hδh ⟨hsT.1.1.trans hu.1.le, hu.2.trans ht.2⟩ hdist
  rw [Real.dist_eq] at h1
  have h2 := hmono u hu
  have h3 := hsT.2
  simp only [mem_preimage, mem_Iic] at h3
  have := (abs_lt.1 h1).2
  linarith

/-! ### `β` -/

namespace AlphaEq

variable (c : AlphaEq)

/-- `nonnegB` unpacked. -/
theorem nonnegB_spec (h : c.nonnegB = true) :
    0 < (c.lamtAbs : ℝ) ∧ 0 ≤ (c.beta0 : ℝ) ∧ 0 ≤ (c.beta1 : ℝ) ∧ 0 ≤ (c.betaF : ℝ) ∧ 0 ≤ (c.fn0 : ℝ) ∧
      0 ≤ (c.fn1 : ℝ) ∧ 0 ≤ (c.fn2 : ℝ) ∧ 0 ≤ (c.qbl : ℝ) ∧ 0 ≤ (c.strip : ℝ) := by
  simp only [nonnegB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4,
    by exact_mod_cast h5, by exact_mod_cast h6, by exact_mod_cast h7, by exact_mod_cast h8, by exact_mod_cast h9⟩

theorem Fn_mono (h : c.nonnegB = true) {a a' : ℝ} (ha : 0 ≤ a) (haa : a ≤ a') : c.Fn a ≤ c.Fn a' := by
  obtain ⟨-, -, -, -, h5, h6, h7, -, -⟩ := c.nonnegB_spec h
  unfold Fn
  have : a ^ 2 ≤ a' ^ 2 := pow_le_pow_left₀ ha haa 2
  have : a ^ 3 ≤ a' ^ 3 := pow_le_pow_left₀ ha haa 3
  nlinarith

theorem Fn_nonneg (h : c.nonnegB = true) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ c.Fn a := by
  have := c.Fn_mono h le_rfl ha
  simpa [Fn] using this

theorem beta_mono (h : c.nonnegB = true) {a a' L L' : ℝ} (ha : 0 ≤ a) (haa : a ≤ a') (hL : 0 ≤ L)
    (hLL : L ≤ L') : c.beta a L ≤ c.beta a' L' := by
  obtain ⟨-, h2, h3, h4, -, -, -, h8, -⟩ := c.nonnegB_spec h
  unfold beta
  have hs : Real.sqrt L ≤ Real.sqrt L' := Real.sqrt_le_sqrt hLL
  have hs0 : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
  have hF := c.Fn_mono h ha haa
  have h1 : (c.beta0 : ℝ) + c.beta1 * a ≤ c.beta0 + c.beta1 * a' := by nlinarith
  have h1' : 0 ≤ (c.beta0 : ℝ) + c.beta1 * a := by nlinarith
  nlinarith [mul_le_mul h1 hs hs0 (by nlinarith)]

theorem beta_nonneg (h : c.nonnegB = true) {a L : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) : 0 ≤ c.beta a L := by
  obtain ⟨-, h2, h3, h4, -, -, -, h8, h9⟩ := c.nonnegB_spec h
  unfold beta
  have := c.Fn_nonneg h ha
  have : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
  positivity

theorem beta_continuous : Continuous fun p : ℝ × ℝ => c.beta p.1 p.2 := by
  unfold beta Fn
  fun_prop

end AlphaEq

end CWFlow.Hairclip.Cells
