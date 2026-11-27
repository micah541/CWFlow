import CWFlow.Hairclip.P3.P3Statement
import CWFlow.Hairclip.P3.Steps
import CWFlow.Hairclip.LemmaO.Smoothstep

/-!
# WP-27: from the statement objects to the rectangle, and the cutoff

* For `P3Hyp a b 0 T Σ K E h` and `0 < t₁ < T`: `phi = Φ` on `[0, t₁] × [a, b]`, `dth = pdt`, and `RCtx` holds.
* `ctf c d δ`: the shifted quintic smoothstep of Lemma O, `= 1` on `[c, d]`, a `Cut` on `[c − 2δ, d + 2δ]`.
-/

open Set Real Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.P3

open CWFlow.Hairclip.LemmaO

variable {a b T Sg K E : ℝ} {h : ℝ × ℝ → ℝ}

section
variable (H : P3Hyp a b 0 T Sg K E h) {t₁ : ℝ} (ht₁ : 0 < t₁) (hT : t₁ < T)
include H ht₁ hT

theorem P3Hyp.rect_sub : rect t₁ a b ⊆ Ico 0 T ×ˢ Icc a b :=
  prod_mono (fun s hs => ⟨hs.1, hs.2.trans_lt hT⟩) le_rfl

theorem P3Hyp.sm : Sm t₁ a b h := H.smooth.mono (H.rect_sub ht₁ hT)

theorem P3Hyp.dxk1 {t x : ℝ} (hq : (t, x) ∈ rect t₁ a b) : dxk a b h 1 t x = Pf t₁ a b h (t, x) := by
  have := iteratedDerivWithin_eq_pdx_iterate (H.sm ht₁ hT) ht₁ H.hab hq.1 1 x hq.2
  simpa [dxk, Pf] using this

theorem P3Hyp.dxk2 {t x : ℝ} (hq : (t, x) ∈ rect t₁ a b) :
    dxk a b h 2 t x = pdx t₁ a b (Pf t₁ a b h) (t, x) := by
  have := iteratedDerivWithin_eq_pdx_iterate (H.sm ht₁ hT) ht₁ H.hab hq.1 2 x hq.2
  simpa [dxk, Pf] using this

theorem P3Hyp.gv_eq {t x : ℝ} (hq : (t, x) ∈ rect t₁ a b) : gv a b h t x = Vf t₁ a b h (t, x) := by
  simp only [gv, Vf, H.dxk1 ht₁ hT hq]

theorem P3Hyp.phi_eq (n : ℕ) : ∀ {t x : ℝ}, (t, x) ∈ rect t₁ a b → phi a b h n t x = Phi t₁ a b h n (t, x) := by
  induction n with
  | zero =>
    intro t x hq
    simp only [phi, kap, Phi, Kf, Wf, H.dxk2 ht₁ hT hq, H.gv_eq ht₁ hT hq, inv_pow]
  | succ n ih =>
    intro t x hq
    simp only [phi, Phi, Wf, H.gv_eq ht₁ hT hq]
    congr 1
    rw [derivWithin_congr (f := fun y => Phi t₁ a b h n (t, y)) (fun y hy => ih ⟨hq.1, hy⟩) (ih hq)]
    exact derivWithin_eq_pdx (sm_Phi ht₁ H.hab (H.sm ht₁ hT) n) H.hab hq

theorem P3Hyp.dth_eq {t x : ℝ} (hq : (t, x) ∈ rect t₁ a b) : dth 0 T h t x = pdt t₁ a b h (t, x) := by
  have hq' : (t, x) ∈ Ico 0 T ×ˢ Icc a b := H.rect_sub ht₁ hT hq
  have hd : DifferentiableWithinAt ℝ h (Ico 0 T ×ˢ Icc a b) (t, x) :=
    (H.smooth.differentiableOn (by simp)) _ hq'
  have hl : HasDerivWithinAt (fun s : ℝ => ((s, x) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) (Ico 0 T) t :=
    (hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ x)
  have h1 := hd.hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s : ℝ => ((s, x) : ℝ × ℝ)) t hl
    (fun s hs => ⟨hs, hq.2⟩)
  have e1 : dth 0 T h t x = fderivWithin ℝ h (Ico 0 T ×ˢ Icc a b) (t, x) (1, 0) :=
    h1.derivWithin (uniqueDiffOn_Ico 0 T t hq'.1)
  have h2 := h1.mono (fun s (hs : s ∈ Icc 0 t₁) => (⟨hs.1, hs.2.trans_lt hT⟩ : s ∈ Ico 0 T))
  rw [e1, ← derivWithin_eq_pdt (H.sm ht₁ hT) ht₁ hq]
  exact (h2.derivWithin (uniqueDiffOn_Icc ht₁ t hq.1)).symm

theorem P3Hyp.rctx : RCtx t₁ a b Sg K E h where
  ht := ht₁
  hab := H.hab
  hh := H.sm ht₁ hT
  heq := by
    intro q hq
    obtain ⟨t, x⟩ := q
    rw [← H.dth_eq ht₁ hT hq, H.eqn t (H.rect_sub ht₁ hT hq).1 x hq.2]
    have e : (fun y => (gv a b h t y)⁻¹ * derivWithin (fun z => kap a b h t z) (Icc a b) y) =
        fun y => phi a b h 1 t y := rfl
    rw [e, derivWithin_congr (f := fun y => Phi t₁ a b h 1 (t, y)) (fun y hy => H.phi_eq ht₁ hT 1 ⟨hq.1, hy⟩)
      (H.phi_eq ht₁ hT 1 hq), derivWithin_eq_pdx (sm_Phi ht₁ H.hab (H.sm ht₁ hT) 1) H.hab hq,
      pdx_Phi 1 hq]
  hP := by
    intro q hq; obtain ⟨t, x⟩ := q
    rw [← H.dxk1 ht₁ hT hq]; exact H.slope t (H.rect_sub ht₁ hT hq).1 x hq.2
  hK := by
    intro q hq; obtain ⟨t, x⟩ := q
    rw [show Kf t₁ a b h (t, x) = Phi t₁ a b h 0 (t, x) from rfl, ← H.phi_eq ht₁ hT 0 hq]
    exact H.curv t (H.rect_sub ht₁ hT hq).1 x hq.2
  hE := by
    intro t ht
    have := H.energy t ⟨ht.1, ht.2.trans_lt hT⟩
    rwa [intervalIntegral.integral_congr (g := fun x => Phi t₁ a b h 1 (t, x) ^ 2) (fun x hx => by
      rw [uIcc_of_le H.hab.le] at hx; simp only [H.phi_eq ht₁ hT 1 ⟨ht, hx⟩])] at this

end

/-! ## The cutoff -/

/-- `η(x) = S((ρ + δ − |x − μ|)/δ)`, `μ = (c + d)/2`, `ρ = (d − c)/2 + δ`. -/
def ctf (c d δ x : ℝ) : ℝ := cutoff ((d - c) / 2 + δ) δ (x - (c + d) / 2)
def ctf1 (c d δ x : ℝ) : ℝ := cutoff1 ((d - c) / 2 + δ) δ (x - (c + d) / 2)
def ctf2 (c d δ x : ℝ) : ℝ := cutoff2 ((d - c) / 2 + δ) δ (x - (c + d) / 2)

theorem ctf_cut {c d δ : ℝ} (hcd : c ≤ d) (hδ : 0 < δ) :
    Cut (c - 2 * δ) (d + 2 * δ) (S1 / δ) (S2 / δ ^ 2) (ctf c d δ) (ctf1 c d δ) (ctf2 c d δ) where
  d0 x := by
    have hρ : 0 < (d - c) / 2 + δ := by linarith
    have := (hasDerivAt_cutoff hρ hδ (x - (c + d) / 2)).comp x ((hasDerivAt_id x).sub_const ((c + d) / 2))
    exact this.congr_deriv (mul_one _)
  d1 x := by
    have hρ : 0 < (d - c) / 2 + δ := by linarith
    have := (hasDerivAt_cutoff1 hρ hδ (x - (c + d) / 2)).comp x ((hasDerivAt_id x).sub_const ((c + d) / 2))
    exact this.congr_deriv (mul_one _)
  c2 := (continuous_cutoff2).comp (continuous_id.sub continuous_const)
  nonneg x := cutoff_nonneg _
  le_one x := cutoff_le_one _
  b1 x := abs_cutoff1_le hδ _
  b2 x := abs_cutoff2_le hδ _
  ea := by
    apply cutoff_eq_zero hδ
    rw [show c - 2 * δ - (c + d) / 2 = -((d - c) / 2 + 2 * δ) by ring, abs_neg, abs_of_nonneg (by linarith)]
    linarith
  eb := by
    apply cutoff_eq_zero hδ
    rw [show d + 2 * δ - (c + d) / 2 = (d - c) / 2 + 2 * δ by ring, abs_of_nonneg (by linarith)]
    linarith

theorem ctf_one {c d δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : x ∈ Icc c d) : ctf c d δ x = 1 := by
  apply cutoff_eq_one hδ
  rw [abs_le]; constructor <;> linarith [hx.1, hx.2]

end CWFlow.Hairclip.P3
