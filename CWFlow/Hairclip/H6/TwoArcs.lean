import CWFlow.Hairclip.H6.Arc

/-!
# WP-7: two arcs over two cylinders (`AI` Lemma O4, `author_items.tex:167–171`)

* `lemmaO4_mem`: let `J_c(t)`, `J_m(t)` be graph arcs over cylinders `c`, `m`, with slope `≤ ¼` for `c` in its own
  frame, and let the axes satisfy `ω + arctan ¼ < π/2` (in Lean: `|Im(e_c ē_m)| < 4 Re(e_c ē_m)`, i.e. `tan ω < 4`,
  `Re > 0`). If `J_c(t) ∩ J_m(t) ≠ ∅`, every `u ∈ J_c(t)` with `|ξ_m(γ(t, u))| ≤ X_m L_m` lies in `J_m(t)`.
* `lemmaO4_meet`: `J_c(t) ∩ J_m(t) ≠ ∅` for all `t` if it holds at `ta` and at no time an end point of `c` equals
  the opposite end point of `m` (parameters).
* `noEndMeet_of_faces`: the geometric form of that hypothesis (`AI` Remark Ogap): the end face
  `{ξ_c = ±X_cL_c}` does not meet the opposite end face of `m` within the height `H` reached by the arc of `c`.

Parameters are in the lift `ℝ` (`Gauge.GraphArc`); the text's "`J_c ∪ J_m ≠ S¹`" is replaced by working with
intervals of the lift, and "`J_c ∩ J_m ≠ ∅`" means the lift intervals meet. The slope of `m` is not needed
(`∂_u ξ_m > 0` on `J_m` is part of the definition of a graph arc).
-/

open Set Real CWFlow.Curve CWFlow.Hairclip.Chart

noncomputable section

namespace CWFlow.Hairclip.H6

open Gauge (Cyl GraphArc graphFn xiOf)
open LemmaO (dx)

/-- If `w` has slope `≤ ¼` (`|Im w| ≤ Re w/4`, `Re w > 0`) and `q` has `|Im q| < 4 Re q`, then `Re(w q) > 0`. -/
theorem re_mul_pos {w q : ℂ} (hw : 0 < w.re) (hs : |w.im| ≤ w.re / 4) (hq : |q.im| < 4 * q.re) :
    0 < (w * q).re := by
  rw [Complex.mul_re]
  have h1 : w.im * q.im ≤ |w.im| * |q.im| := by rw [← abs_mul]; exact le_abs_self _
  have h2 : |w.im| * |q.im| ≤ w.re / 4 * |q.im| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  have h3 : w.re / 4 * |q.im| < w.re / 4 * (4 * q.re) := mul_lt_mul_of_pos_left hq (by linarith)
  nlinarith

/-- One-dimensional core of Lemma O4: `∂_u F(t, ·) > 0` on two meeting intervals; a point of the first interval
whose value lies between the end values of the second lies in the second. -/
theorem mem_of_meet {F : ℝ × ℝ → ℝ} {t a b a' b' u : ℝ} (hpos : ∀ v ∈ Icc a b, 0 < pθ F (t, v))
    (hpos' : ∀ v ∈ Icc a' b', 0 < pθ F (t, v)) (hab' : a' ≤ b') (hmeet : max a a' ≤ min b b')
    (hu : u ∈ Icc a b) (hlo : F (t, a') ≤ F (t, u)) (hhi : F (t, u) ≤ F (t, b')) : u ∈ Icc a' b' := by
  have hU := pos_union (G := fun v => pθ F (t, v)) hpos hpos' hmeet
  have hmono := strictMonoOn_slice (F := F) (t := t) hU
  have hu' : u ∈ Icc (min a a') (max b b') :=
    ⟨(min_le_left _ _).trans hu.1, hu.2.trans (le_max_left _ _)⟩
  have ha' : a' ∈ Icc (min a a') (max b b') := ⟨min_le_right _ _, hab'.trans (le_max_right _ _)⟩
  have hb' : b' ∈ Icc (min a a') (max b b') := ⟨(min_le_right _ _).trans hab', le_max_right _ _⟩
  constructor
  · by_contra h
    push Not at h
    have := hmono hu' ha' h
    simp only at this
    linarith
  · by_contra h
    push Not at h
    have := hmono hb' hu' h
    simp only at this
    linarith

/-- The slope bound `|h_x| ≤ ¼` of a graph arc in its own frame gives `|Im w| ≤ Re w/4` for `w = γ_u ē` at every
parameter of the arc (`Gauge.dx_one_graphFn`: `h_x = Im w/Re w`). -/
theorem slope_ratio {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {C : Cyl} {ta tb : ℝ} {um up : ℝ → ℝ} (hγ : IsCDF I γ)
    (hsub : Icc ta tb ⊆ I) (hab : ta < tb) (hJ : GraphArc γ C ta tb um up)
    (hsl : ∀ τ ∈ Icc 0 ((tb - ta) / C.L ^ 4), ∀ x ∈ Icc (-C.X) C.X,
      |dx C.X (graphFn γ C ta um up) 1 τ x| ≤ 1 / 4)
    {s u : ℝ} (hs : s ∈ Icc ta tb) (hu : u ∈ Icc (um s) (up s)) :
    0 < (pθ γ (s, u) * (starRingEnd ℂ) C.e).re ∧
      |(pθ γ (s, u) * (starRingEnd ℂ) C.e).im| ≤ (pθ γ (s, u) * (starRingEnd ℂ) C.e).re / 4 := by
  have hL : 0 < C.L := C.L_pos
  have hL4 : 0 < C.L ^ 4 := pow_pos hL 4
  set τ := (s - ta) / C.L ^ 4 with hτdef
  have hτs : ta + C.L ^ 4 * τ = s := by rw [hτdef]; field_simp; ring
  have hτ : τ ∈ Icc 0 ((tb - ta) / C.L ^ 4) :=
    ⟨div_nonneg (by linarith [hs.1]) hL4.le, div_le_div_of_nonneg_right (by linarith [hs.2]) hL4.le⟩
  set x := C.xi (γ (s, u)) / C.L with hxdef
  have hFu : xiOf C γ (s, u) ∈ Icc (-(C.X * C.L)) (C.X * C.L) := by
    rw [← MonoArc.image_eq hJ hs]
    exact ⟨u, hu, rfl⟩
  have hx : x ∈ Icc (-C.X) C.X := by
    obtain ⟨h1, h2⟩ := hFu
    constructor
    · have h1' : -(C.X * C.L) ≤ C.xi (γ (s, u)) := h1
      rw [hxdef, le_div_iff₀ hL]; linarith
    · have h2' : C.xi (γ (s, u)) ≤ C.X * C.L := h2
      rw [hxdef, div_le_iff₀ hL]; linarith
  have hM := Gauge.monoArc_std C hJ
  have hpar : Gauge.stdParam γ C ta um up (τ, x) = u := by
    symm
    apply hM.eq_invCoord hτ hx
    · show u ∈ Icc (um (ta + C.L ^ 4 * τ)) (up (ta + C.L ^ 4 * τ))
      rw [hτs]; exact hu
    · rw [congrFun (Gauge.stdXi_slice C τ) u, hτs]
      rfl
  have hslope := hsl τ hτ x hx
  rw [Gauge.dx_one_graphFn hγ hsub hab hJ hτ hx, hpar,
    Gauge.pθ_stdCurve hγ (by rw [hτs]; exact hsub hs), hτs] at hslope
  set w := pθ γ (s, u) * (starRingEnd ℂ) C.e with hw
  have hwF : w.re = pθ (xiOf C γ) (s, u) := (Gauge.pθ_xiOf hγ (hsub hs) u).symm
  have hwpos : 0 < w.re := by rw [hwF]; exact hJ.pos s hs u hu
  have hratio : (pθ γ (s, u) * ((starRingEnd ℂ) C.e / (C.L : ℂ))).im /
      (pθ γ (s, u) * ((starRingEnd ℂ) C.e / (C.L : ℂ))).re = w.im / w.re := by
    rw [← mul_div_assoc, Complex.div_ofReal_im, Complex.div_ofReal_re, ← hw]
    field_simp
  rw [hratio, abs_div, abs_of_pos hwpos, div_le_iff₀ hwpos] at hslope
  exact ⟨hwpos, by linarith⟩

/-- **`AI` Lemma O4, first part.** Graph arcs `J_c`, `J_m` on `[ta, tb]` of a CDF flow; slope `≤ ¼` for `c`;
axes with `tan ω < 4` (`|Im(e_c ē_m)| < 4 Re(e_c ē_m)`). At a time `s` at which the arcs meet, every
`u ∈ J_c(s)` with `|ξ_m(γ(s, u))| ≤ X_m L_m` lies in `J_m(s)`. -/
theorem lemmaO4_mem {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {c m : Cyl} {ta tb : ℝ} {umc upc umm upm : ℝ → ℝ}
    (hγ : IsCDF I γ) (hsub : Icc ta tb ⊆ I) (hab : ta < tb) (hJc : GraphArc γ c ta tb umc upc)
    (hJm : GraphArc γ m ta tb umm upm)
    (hsl : ∀ τ ∈ Icc 0 ((tb - ta) / c.L ^ 4), ∀ x ∈ Icc (-c.X) c.X,
      |dx c.X (graphFn γ c ta umc upc) 1 τ x| ≤ 1 / 4)
    (hang : |(c.e * (starRingEnd ℂ) m.e).im| < 4 * (c.e * (starRingEnd ℂ) m.e).re)
    {s : ℝ} (hs : s ∈ Icc ta tb) (hmeet : max (umc s) (umm s) ≤ min (upc s) (upm s))
    {u : ℝ} (hu : u ∈ Icc (umc s) (upc s)) (hxi : |m.xi (γ (s, u))| ≤ m.X * m.L) :
    u ∈ Icc (umm s) (upm s) := by
  -- `∂_u ξ_m > 0` on `J_c(s)`
  have hposc : ∀ v ∈ Icc (umc s) (upc s), 0 < pθ (xiOf m γ) (s, v) := by
    intro v hv
    obtain ⟨hw, hws⟩ := slope_ratio hγ hsub hab hJc hsl hs hv
    rw [Gauge.pθ_xiOf hγ (hsub hs) v]
    have he : pθ γ (s, v) * (starRingEnd ℂ) m.e =
        (pθ γ (s, v) * (starRingEnd ℂ) c.e) * (c.e * (starRingEnd ℂ) m.e) := by
      have h1 : (starRingEnd ℂ) c.e * c.e = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, c.norm_e]; simp
      calc pθ γ (s, v) * (starRingEnd ℂ) m.e = pθ γ (s, v) * ((starRingEnd ℂ) c.e * c.e) * (starRingEnd ℂ) m.e := by
            rw [h1, mul_one]
        _ = _ := by ring
    rw [he]
    exact re_mul_pos hw hws hang
  have hxi' := abs_le.1 hxi
  exact mem_of_meet (F := xiOf m γ) hposc (hJm.pos s hs) (hJm.le s hs) hmeet hu
    (by rw [hJm.left s hs]; exact hxi'.1) (by rw [hJm.right s hs]; exact hxi'.2)

/-- **`AI` Lemma O4, second part.** If the lift intervals meet at `ta` and at no time an end point of `c`
coincides with the opposite end point of `m`, they meet at every time of `[ta, tb]`. -/
theorem lemmaO4_meet {γ : ℝ × ℝ → ℂ} {c m : Cyl} {ta tb : ℝ} {umc upc umm upm : ℝ → ℝ}
    (hJc : GraphArc γ c ta tb umc upc) (hJm : GraphArc γ m ta tb umm upm)
    (h0 : max (umc ta) (umm ta) ≤ min (upc ta) (upm ta))
    (hface : ∀ s ∈ Icc ta tb, upc s ≠ umm s ∧ upm s ≠ umc s) :
    ∀ s ∈ Icc ta tb, max (umc s) (umm s) ≤ min (upc s) (upm s) := by
  -- an arc is never a single point: `ξ` runs from `−XL` to `XL > −XL`
  have hne : ∀ (C : Cyl) (um up : ℝ → ℝ), GraphArc γ C ta tb um up → ∀ s ∈ Icc ta tb, um s ≠ up s := by
    intro C um up hJ s hs he
    have h1 := hJ.left s hs; have h2 := hJ.right s hs
    rw [he, h2] at h1
    have : 0 < C.X * C.L := mul_pos C.X_pos C.L_pos
    linarith
  set g : ℝ → ℝ := fun s => min (upc s) (upm s) - max (umc s) (umm s) with hg
  have hgc : ContinuousOn g (Icc ta tb) :=
    (ContinuousOn.inf hJc.cont_p hJm.cont_p).sub (ContinuousOn.sup hJc.cont_m hJm.cont_m)
  intro s hs
  by_contra hcon
  push Not at hcon
  have hgs : g s < 0 := by simp only [hg]; linarith
  have hg0 : 0 ≤ g ta := by simp only [hg]; linarith
  have hsub' : Icc ta s ⊆ Icc ta tb := Icc_subset_Icc le_rfl hs.2
  obtain ⟨r, hr, hgr⟩ := intermediate_value_Icc' hs.1 (hgc.mono hsub') ⟨hgs.le, hg0⟩
  have hrI : r ∈ Icc ta tb := hsub' hr
  simp only [hg] at hgr
  have heq : min (upc r) (upm r) = max (umc r) (umm r) := by linarith
  obtain ⟨hf1, hf2⟩ := hface r hrI
  rcases min_choice (upc r) (upm r) with hmin | hmin <;> rcases max_choice (umc r) (umm r) with hmax | hmax <;>
    rw [hmin, hmax] at heq
  · exact hne c umc upc hJc r hrI heq.symm
  · exact hf1 heq
  · exact hf2 heq
  · exact hne m umm upm hJm r hrI heq.symm

/-- **The end-face condition in geometric form** (`AI` Remark Ogap): if the end face `{ξ_c = X_cL_c}` does not
meet `{ξ_m = −X_mL_m}`, and `{ξ_m = X_mL_m}` does not meet `{ξ_c = −X_cL_c}`, at points of height `|η_c| ≤ H`,
and the arc of `c` stays at height `≤ H`, then the end points of the two arcs never coincide. -/
theorem noEndMeet_of_faces {γ : ℝ × ℝ → ℂ} {c m : Cyl} {ta tb H : ℝ} {umc upc umm upm : ℝ → ℝ}
    (hJc : GraphArc γ c ta tb umc upc) (hJm : GraphArc γ m ta tb umm upm)
    (hfaces : ∀ z : ℂ, |c.eta z| ≤ H →
      ¬ (c.xi z = c.X * c.L ∧ m.xi z = -(m.X * m.L)) ∧ ¬ (m.xi z = m.X * m.L ∧ c.xi z = -(c.X * c.L)))
    (hH : ∀ s ∈ Icc ta tb, ∀ u ∈ Icc (umc s) (upc s), |c.eta (γ (s, u))| ≤ H) :
    ∀ s ∈ Icc ta tb, upc s ≠ umm s ∧ upm s ≠ umc s := by
  intro s hs
  constructor
  · intro he
    refine (hfaces (γ (s, upc s)) (hH s hs _ ⟨hJc.le s hs, le_rfl⟩)).1 ⟨hJc.right s hs, ?_⟩
    rw [he]; exact hJm.left s hs
  · intro he
    refine (hfaces (γ (s, umc s)) (hH s hs _ ⟨le_rfl, hJc.le s hs⟩)).2 ⟨?_, hJc.left s hs⟩
    rw [← he]; exact hJm.right s hs

end CWFlow.Hairclip.H6
