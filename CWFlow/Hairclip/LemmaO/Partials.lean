import CWFlow.Hairclip.Prelude

/-!
# Partial derivatives on a closed rectangle (WP-2, reusable)

For `u : ℝ × ℝ → ℝ` smooth on the closed rectangle `R = [0, t₁] × [a, b]` (`ContDiffOn ℝ ∞`, as in
`GraphCDF.smooth`), the partial derivatives are taken from the Fréchet derivative within `R`:
`pdx u q = D_R u(q)·(0,1)` and `pdt u q = D_R u(q)·(1,0)`. This file proves:

* `contDiffOn_pdx`, `contDiffOn_pdt`, `contDiffOn_pdx_iterate`: they stay smooth on `R`;
* `hasDerivWithinAt_pdx`, `hasDerivWithinAt_pdt`: they are the derivatives of the slices `u(t, ·)` on `[a, b]`
  and `u(·, x)` on `[0, t₁]`;
* `iteratedDerivWithin_eq_pdx_iterate`: the `k`-th derivative of `u(t, ·)` within `[a, b]` (the `dx` of
  `Defs.lean`) is `pdx^[k] u (t, x)`; `derivWithin_eq_pdt`: the `dt` of `Defs.lean` is `pdt u`;
* `pdt_pdx`: the mixed partials commute on `R` (symmetry of the second derivative within `R`).
-/

open Set Real Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.LemmaO

/-- The closed rectangle `[0, t₁] × [a, b]`. -/
def rect (t₁ a b : ℝ) : Set (ℝ × ℝ) := Icc 0 t₁ ×ˢ Icc a b

/-- `∂ₓ u` within the rectangle. -/
def pdx (t₁ a b : ℝ) (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := fderivWithin ℝ u (rect t₁ a b) q (0, 1)

/-- `∂ₜ u` within the rectangle. -/
def pdt (t₁ a b : ℝ) (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := fderivWithin ℝ u (rect t₁ a b) q (1, 0)

variable {t₁ a b : ℝ} {u w : ℝ × ℝ → ℝ}

theorem mem_rect {q : ℝ × ℝ} : q ∈ rect t₁ a b ↔ q.1 ∈ Icc 0 t₁ ∧ q.2 ∈ Icc a b := Iff.rfl

theorem uniqueDiffOn_rect (ht : 0 < t₁) (hab : a < b) : UniqueDiffOn ℝ (rect t₁ a b) :=
  (uniqueDiffOn_Icc ht).prod (uniqueDiffOn_Icc hab)

theorem rect_subset_closure_interior (ht : 0 < t₁) (hab : a < b) :
    rect t₁ a b ⊆ closure (interior (rect t₁ a b)) := by
  show Icc 0 t₁ ×ˢ Icc a b ⊆ closure (interior (Icc 0 t₁ ×ˢ Icc a b))
  rw [interior_prod_eq, interior_Icc, interior_Icc, closure_prod_eq, closure_Ioo ht.ne, closure_Ioo hab.ne]

theorem contDiffOn_pdx (hu : ContDiffOn ℝ ∞ u (rect t₁ a b)) (ht : 0 < t₁) (hab : a < b) :
    ContDiffOn ℝ ∞ (pdx t₁ a b u) (rect t₁ a b) :=
  ((contDiffOn_infty_iff_fderivWithin (uniqueDiffOn_rect ht hab)).1 hu).2.clm_apply contDiffOn_const

theorem contDiffOn_pdt (hu : ContDiffOn ℝ ∞ u (rect t₁ a b)) (ht : 0 < t₁) (hab : a < b) :
    ContDiffOn ℝ ∞ (pdt t₁ a b u) (rect t₁ a b) :=
  ((contDiffOn_infty_iff_fderivWithin (uniqueDiffOn_rect ht hab)).1 hu).2.clm_apply contDiffOn_const

theorem contDiffOn_pdx_iterate (hu : ContDiffOn ℝ ∞ u (rect t₁ a b)) (ht : 0 < t₁) (hab : a < b) (k : ℕ) :
    ContDiffOn ℝ ∞ ((pdx t₁ a b)^[k] u) (rect t₁ a b) := by
  induction k with
  | zero => simpa using hu
  | succ k ih => rw [Function.iterate_succ_apply']; exact contDiffOn_pdx ih ht hab

/-- `pdx u (t, x)` is the derivative of `u(t, ·)` within `[a, b]`. -/
theorem hasDerivWithinAt_pdx (hu : ContDiffOn ℝ ∞ u (rect t₁ a b)) {t x : ℝ} (hq : (t, x) ∈ rect t₁ a b) :
    HasDerivWithinAt (fun y => u (t, y)) (pdx t₁ a b u (t, x)) (Icc a b) x := by
  have hd : HasFDerivWithinAt u (fderivWithin ℝ u (rect t₁ a b) (t, x)) (rect t₁ a b) (t, x) :=
    ((hu.differentiableOn (by simp)) _ hq).hasFDerivWithinAt
  have hl : HasDerivWithinAt (fun y : ℝ => ((t, y) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) (Icc a b) x :=
    (hasDerivWithinAt_const x _ t).prodMk (hasDerivWithinAt_id x _)
  exact hd.comp_hasDerivWithinAt (f := fun y : ℝ => ((t, y) : ℝ × ℝ)) x hl (fun y hy => ⟨hq.1, hy⟩)

/-- `pdt u (t, x)` is the derivative of `u(·, x)` within `[0, t₁]`. -/
theorem hasDerivWithinAt_pdt (hu : ContDiffOn ℝ ∞ u (rect t₁ a b)) {t x : ℝ} (hq : (t, x) ∈ rect t₁ a b) :
    HasDerivWithinAt (fun s => u (s, x)) (pdt t₁ a b u (t, x)) (Icc 0 t₁) t := by
  have hd : HasFDerivWithinAt u (fderivWithin ℝ u (rect t₁ a b) (t, x)) (rect t₁ a b) (t, x) :=
    ((hu.differentiableOn (by simp)) _ hq).hasFDerivWithinAt
  have hl : HasDerivWithinAt (fun s : ℝ => ((s, x) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) (Icc 0 t₁) t :=
    (hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ x)
  exact hd.comp_hasDerivWithinAt (f := fun s : ℝ => ((s, x) : ℝ × ℝ)) t hl (fun s hs => ⟨hs, hq.2⟩)

/-- At interior times, `pdt u` is an honest derivative of `u(·, x)`. -/
theorem hasDerivAt_pdt (hu : ContDiffOn ℝ ∞ u (rect t₁ a b)) {t x : ℝ} (ht : t ∈ Ioo 0 t₁) (hx : x ∈ Icc a b) :
    HasDerivAt (fun s => u (s, x)) (pdt t₁ a b u (t, x)) t :=
  (hasDerivWithinAt_pdt hu ⟨⟨ht.1.le, ht.2.le⟩, hx⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- The `dx` of `Defs.lean` is an iterate of `pdx`. -/
theorem iteratedDerivWithin_eq_pdx_iterate (hu : ContDiffOn ℝ ∞ u (rect t₁ a b)) (ht : 0 < t₁) (hab : a < b)
    {t : ℝ} (htI : t ∈ Icc 0 t₁) (k : ℕ) :
    ∀ x ∈ Icc a b, iteratedDerivWithin k (fun y => u (t, y)) (Icc a b) x = (pdx t₁ a b)^[k] u (t, x) := by
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    rw [iteratedDerivWithin_succ, Function.iterate_succ_apply']
    rw [derivWithin_congr (f := fun y => (pdx t₁ a b)^[k] u (t, y)) (fun y hy => ih y hy) (ih x hx)]
    exact (hasDerivWithinAt_pdx (contDiffOn_pdx_iterate hu ht hab k) ⟨htI, hx⟩).derivWithin
      (uniqueDiffOn_Icc hab x hx)

/-- The `dt` of `Defs.lean` is `pdt`. -/
theorem derivWithin_eq_pdt (hu : ContDiffOn ℝ ∞ u (rect t₁ a b)) (ht : 0 < t₁) {t x : ℝ}
    (hq : (t, x) ∈ rect t₁ a b) : derivWithin (fun s => u (s, x)) (Icc 0 t₁) t = pdt t₁ a b u (t, x) :=
  (hasDerivWithinAt_pdt hu hq).derivWithin (uniqueDiffOn_Icc ht t hq.1)

/-- The derivative of `u(t, ·)` within `[a, b]` is `pdx u`. -/
theorem derivWithin_eq_pdx (hu : ContDiffOn ℝ ∞ u (rect t₁ a b)) (hab : a < b) {t x : ℝ}
    (hq : (t, x) ∈ rect t₁ a b) : derivWithin (fun y => u (t, y)) (Icc a b) x = pdx t₁ a b u (t, x) :=
  (hasDerivWithinAt_pdx hu hq).derivWithin (uniqueDiffOn_Icc hab x hq.2)

theorem pdx_congr (h : EqOn u w (rect t₁ a b)) {q : ℝ × ℝ} (hq : q ∈ rect t₁ a b) :
    pdx t₁ a b u q = pdx t₁ a b w q := by
  simp only [pdx, fderivWithin_congr' h hq]

theorem pdx_neg (ht : 0 < t₁) (hab : a < b) {q : ℝ × ℝ} (hq : q ∈ rect t₁ a b) :
    pdx t₁ a b (fun p => -u p) q = -pdx t₁ a b u q := by
  simp only [pdx]
  rw [fderivWithin_fun_neg (uniqueDiffOn_rect ht hab q hq)]
  rfl

/-- **Mixed partials commute** on the closed rectangle. -/
theorem pdt_pdx (hu : ContDiffOn ℝ ∞ u (rect t₁ a b)) (ht : 0 < t₁) (hab : a < b) {q : ℝ × ℝ}
    (hq : q ∈ rect t₁ a b) : pdt t₁ a b (pdx t₁ a b u) q = pdx t₁ a b (pdt t₁ a b u) q := by
  have hU := uniqueDiffOn_rect ht hab
  have hD : ContDiffOn ℝ ∞ (fderivWithin ℝ u (rect t₁ a b)) (rect t₁ a b) :=
    ((contDiffOn_infty_iff_fderivWithin hU).1 hu).2
  have hdiff : DifferentiableWithinAt ℝ (fderivWithin ℝ u (rect t₁ a b)) (rect t₁ a b) q :=
    (hD.differentiableOn (by simp)) q hq
  have e1 : ∀ v z : ℝ × ℝ, fderivWithin ℝ (fun p => fderivWithin ℝ u (rect t₁ a b) p v) (rect t₁ a b) q z =
      fderivWithin ℝ (fderivWithin ℝ u (rect t₁ a b)) (rect t₁ a b) q z v := by
    intro v z
    have h' : HasFDerivWithinAt (fun p => fderivWithin ℝ u (rect t₁ a b) p v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderivWithin ℝ (fderivWithin ℝ u (rect t₁ a b)) (rect t₁ a b) q))
        (rect t₁ a b) q :=
      ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt).comp_hasFDerivWithinAt q hdiff.hasFDerivWithinAt
    rw [h'.fderivWithin (hU q hq)]
    rfl
  have hsymm := (hu.contDiffWithinAt hq).isSymmSndFDerivWithinAt (n := ∞)
    (by simp; exact WithTop.coe_le_coe.2 le_top) hU
    (rect_subset_closure_interior ht hab hq) hq
  show fderivWithin ℝ (fun p => fderivWithin ℝ u (rect t₁ a b) p (0, 1)) (rect t₁ a b) q (1, 0) =
    fderivWithin ℝ (fun p => fderivWithin ℝ u (rect t₁ a b) p (1, 0)) (rect t₁ a b) q (0, 1)
  rw [e1, e1]
  exact hsymm _ _

/-- info: 'CWFlow.Hairclip.LemmaO.pdt_pdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pdt_pdx
/-- info: 'CWFlow.Hairclip.LemmaO.iteratedDerivWithin_eq_pdx_iterate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms iteratedDerivWithin_eq_pdx_iterate

end CWFlow.Hairclip.LemmaO
