import CWFlow.Hairclip.P3.InductionB

/-!
# WP-27, Step 7 of Proposition 1 (l.107–108), first part: `φ_m` bounded on `[0, T) × [c, d]`, uniformly over the
class; and the time shift `t ↦ t + t₀` that reduces Proposition 1 to `t₀ = 0`.
-/

open Set Real Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.P3

open CWFlow.Hairclip.LemmaO

variable {a b T Sg K E : ℝ} {h₀ : ℝ → ℝ}

/-- **Step 7**, `φ_m` bounded (l.107), uniformly over the class, `t₀ = 0`. -/
theorem phi_bound0 (m : ℕ) {c d : ℝ} (hac : a < c) (hcd : c ≤ d) (hdb : d < b) :
    ∃ C : ℝ, ∀ h, Cls a b T Sg K E h₀ h → ∀ t ∈ Ico 0 T, ∀ x ∈ Icc c d, |phi a b h m t x| ≤ C := by
  obtain ⟨hδ, hα, hβ⟩ := dl_spec hac hdb
  set δ := dl a b c d
  have hαβ : c - 2 * δ < d + 2 * δ := by linarith
  obtain ⟨hGs, -⟩ := good_all (a := a) (b := b) (T := T) (Sg := Sg) (K := K) (E := E) (h₀ := h₀) (m + 1)
    (by omega) (c - 2 * δ) (d + 2 * δ) hα hαβ hβ
  obtain ⟨Cm, hCm⟩ := hGs m (by omega)
  obtain ⟨Cm1, hCm1⟩ := hGs (m + 1) le_rfl
  refine ⟨√(Lw (c - 2 * δ) (d + 2 * δ) Sg * max Cm 0 + vbar Sg * max Cm1 0), fun h hh t ht x hx => ?_⟩
  obtain ⟨h1, h2⟩ := mid_mem ht
  have C := hh.1.rctx h1.1 h1.2
  have hx' : x ∈ Icc (c - 2 * δ) (d + 2 * δ) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hq : (t, x) ∈ rect ((t + T) / 2) a b := ⟨h2, by linarith [hx'.1], by linarith [hx'.2]⟩
  rw [hh.1.phi_eq h1.1 h1.2 m hq]
  have s := C.sob hα.le hαβ hβ.le h2 m hx'
  rw [hh.1.An_eq h1.1 h1.2 hα.le hαβ.le hβ.le m h2, hh.1.An_eq h1.1 h1.2 hα.le hαβ.le hβ.le (m + 1) h2] at s
  have q1 := mul_le_mul_of_nonneg_left ((hCm h hh t ht).trans (le_max_left Cm 0)) (Lw_nonneg hαβ Sg)
  have q2 := mul_le_mul_of_nonneg_left ((hCm1 h hh t ht).trans (le_max_left Cm1 0)) (vbar_nonneg Sg)
  exact Real.abs_le_sqrt (by linarith)

/-! ## Time shift -/

/-- `h(· + t₀, ·)`. -/
def shift (t₀ : ℝ) (h : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := h (q.1 + t₀, q.2)

theorem dxk_shift (t₀ : ℝ) (h : ℝ × ℝ → ℝ) (k : ℕ) (t x : ℝ) :
    dxk a b (shift t₀ h) k t x = dxk a b h k (t + t₀) x := rfl

theorem gv_shift (t₀ : ℝ) (h : ℝ × ℝ → ℝ) (t x : ℝ) : gv a b (shift t₀ h) t x = gv a b h (t + t₀) x := rfl

theorem kap_shift (t₀ : ℝ) (h : ℝ × ℝ → ℝ) (t x : ℝ) : kap a b (shift t₀ h) t x = kap a b h (t + t₀) x := rfl

theorem phi_shift (t₀ : ℝ) (h : ℝ × ℝ → ℝ) (n : ℕ) : ∀ t x, phi a b (shift t₀ h) n t x = phi a b h n (t + t₀) x := by
  induction n with
  | zero => intro t x; rfl
  | succ n ih =>
    intro t x
    simp only [phi, gv_shift]
    congr 2
    funext y; exact ih t y

variable {t₀ : ℝ} {h : ℝ × ℝ → ℝ}

theorem dth_shift (H : P3Hyp a b t₀ T Sg K E h) {t x : ℝ} (ht : t ∈ Ico 0 (T - t₀)) (hx : x ∈ Icc a b) :
    dth 0 (T - t₀) (shift t₀ h) t x = dth t₀ T h (t + t₀) x := by
  have ht' : t + t₀ ∈ Ico t₀ T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hd : DifferentiableWithinAt ℝ h (Ico t₀ T ×ˢ Icc a b) (t + t₀, x) :=
    (H.smooth.differentiableOn (by simp)) _ ⟨ht', hx⟩
  have hl : HasDerivWithinAt (fun s : ℝ => ((s + t₀, x) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) (Ico 0 (T - t₀)) t :=
    ((hasDerivWithinAt_id t _).add_const t₀).prodMk (hasDerivWithinAt_const t _ x)
  have h1 := hd.hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s : ℝ => ((s + t₀, x) : ℝ × ℝ)) t hl
    (fun s hs => ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hx⟩)
  have hl' : HasDerivWithinAt (fun s : ℝ => ((s, x) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) (Ico t₀ T) (t + t₀) :=
    (hasDerivWithinAt_id _ _).prodMk (hasDerivWithinAt_const _ _ x)
  have h2 := hd.hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s : ℝ => ((s, x) : ℝ × ℝ)) (t + t₀) hl'
    (fun s hs => ⟨hs, hx⟩)
  have e1 : derivWithin (fun s => shift t₀ h (s, x)) (Ico 0 (T - t₀)) t =
      fderivWithin ℝ h (Ico t₀ T ×ˢ Icc a b) (t + t₀, x) (1, 0) :=
    (h1 : HasDerivWithinAt (fun s => shift t₀ h (s, x)) _ _ _).derivWithin (uniqueDiffOn_Ico 0 (T - t₀) t ht)
  have e2 : derivWithin (fun s => h (s, x)) (Ico t₀ T) (t + t₀) =
      fderivWithin ℝ h (Ico t₀ T ×ˢ Icc a b) (t + t₀, x) (1, 0) :=
    (h2 : HasDerivWithinAt (fun s => h (s, x)) _ _ _).derivWithin (uniqueDiffOn_Ico t₀ T _ ht')
  rw [dth, dth, e1, e2]

theorem P3Hyp.shift (H : P3Hyp a b t₀ T Sg K E h) : P3Hyp a b 0 (T - t₀) Sg K E (shift t₀ h) where
  hab := H.hab
  hT := by linarith [H.hT]
  smooth := by
    have hmap : ContDiff ℝ ∞ (fun q : ℝ × ℝ => ((q.1 + t₀, q.2) : ℝ × ℝ)) := by fun_prop
    exact H.smooth.comp hmap.contDiffOn (fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩)
  eqn := by
    intro t ht x hx
    rw [dth_shift H ht hx, H.eqn (t + t₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x hx]
    rfl
  slope := fun t ht x hx => H.slope (t + t₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x hx
  curv := fun t ht x hx => H.curv (t + t₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x hx
  energy := fun t ht => by
    have := H.energy (t + t₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa only [phi_shift] using this

end CWFlow.Hairclip.P3
