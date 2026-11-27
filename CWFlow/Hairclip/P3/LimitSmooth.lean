import CWFlow.Hairclip.P3.Main
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# WP-27b (review RC4 F-1): the limit curve of Proposition 1 is smooth

`P3_statement`, conclusion 4, gives for each `j` separately some uniform limit `g_j` of `∂_x^j h(t, ·)` on `[c, d]`
as `t ↑ T`. Here: **any** such family of limits satisfies `g_j = g_0^{(j)}` on `[c, d]` and `g_0 ∈ C^∞([c, d])`
(`P3_limit_smooth_statement`, proved as `P3_limit_smooth_holds`, a corollary of `P3_holds`). Also: a family of limits
exists whose members are differentiable at every point of `[c, d]` with `g_j' = g_{j+1}` there
(`P3_limit_exists_holds`).

Proof: enlarge `[c, d]` to `[c', d'] ⊂ (a, b)`; on the open `(c', d')` the slices `∂_x^j h(t, ·)` have derivative
`∂_x^{j+1} h(t, ·)` (interior points of `[a, b]`), and the uniform limit theorem for derivatives (Mathlib
`hasDerivAt_of_tendstoUniformlyOn`) gives `g_j' = g_{j+1}` on `(c', d')`; limits are unique (`𝓝[<] T ≠ ⊥`).
-/

open Set Real Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.P3

variable {a b t0 T Sg K E : ℝ} {h : ℝ × ℝ → ℝ}

/-- Interior slice derivative: `∂_x (∂_x^j h(t, ·)) = ∂_x^{j+1} h(t, ·)` at `y ∈ (a, b)`, `t ∈ [t0, T)`. -/
theorem dxk_hasDerivAt (H : P3Hyp a b t0 T Sg K E h) {t : ℝ} (ht : t ∈ Ico t0 T) (j : ℕ) {y : ℝ}
    (hy : y ∈ Ioo a b) : HasDerivAt (fun x => dxk a b h j t x) (dxk a b h (j + 1) t y) y := by
  have hs : ContDiffOn ℝ ∞ (fun x => h (t, x)) (Icc a b) :=
    H.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) (fun x hx => ⟨ht, hx⟩)
  have hd := hs.differentiableOn_iteratedDerivWithin (m := j) (by exact_mod_cast ENat.natCast_lt_top j)
    (uniqueDiffOn_Icc H.hab)
  have hn : Icc a b ∈ 𝓝 y := Icc_mem_nhds hy.1 hy.2
  have hda := (hd y (Ioo_subset_Icc_self hy)).differentiableAt hn
  have e : dxk a b h (j + 1) t y = deriv (fun x => dxk a b h j t x) y := by
    simp only [dxk]
    rw [iteratedDerivWithin_succ, derivWithin_of_mem_nhds hn]
  rw [e]
  exact hda.hasDerivAt

/-- Uniqueness of uniform limits on a set, pointwise. -/
theorem tendstoUniformlyOn_unique {F : ℝ → ℝ → ℝ} {g g' : ℝ → ℝ} {s : Set ℝ}
    (h1 : TendstoUniformlyOn F g (𝓝[<] T) s) (h2 : TendstoUniformlyOn F g' (𝓝[<] T) s) :
    EqOn g g' s := fun _ hx => tendsto_nhds_unique (h1.tendsto_at hx) (h2.tendsto_at hx)

/-- On an open set `U`, `g_j' = g_{j+1}` for all `j` gives `g_0 ∈ C^∞(U)` and `iteratedDeriv j g_0 = g_j`. -/
theorem smooth_of_deriv_chain {U : Set ℝ} (hU : IsOpen U) {g : ℕ → ℝ → ℝ}
    (hg : ∀ j, ∀ x ∈ U, HasDerivAt (g j) (g (j + 1) x) x) :
    (∀ j, ContDiffOn ℝ ∞ (g j) U) ∧ ∀ j, ∀ x ∈ U, iteratedDeriv j (g 0) x = g j x := by
  have hdiff : ∀ j, DifferentiableOn ℝ (g j) U := fun j x hx =>
    (hg j x hx).differentiableAt.differentiableWithinAt
  have hder : ∀ j, EqOn (deriv (g j)) (g (j + 1)) U := fun j x hx => (hg j x hx).deriv
  have hn : ∀ n : ℕ, ∀ j, ContDiffOn ℝ n (g j) U := by
    intro n
    induction n with
    | zero => intro j; exact contDiffOn_zero.2 (hdiff j).continuousOn
    | succ n ih =>
      intro j
      have := (contDiffOn_succ_iff_deriv_of_isOpen (n := (n : ℕ∞ω)) hU).2
        ⟨hdiff j, by simp, (ih (j + 1)).congr (hder j)⟩
      exact_mod_cast this
  refine ⟨fun j => contDiffOn_infty.2 fun n => hn n j, fun j => ?_⟩
  induction j with
  | zero => intro x _; rfl
  | succ j ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv j (g 0) =ᶠ[𝓝 x] g j :=
      Filter.eventually_of_mem (hU.mem_nhds hx) ih
    rw [hev.deriv_eq]
    exact (hg j x hx).deriv

/-- **F-1, existence form**: for `[c, d] ⊂ (a, b)` there are uniform limits `g_j` of `∂_x^j h(t, ·)` on `[c, d]`
(`t ↑ T`), with `g_j' = g_{j+1}` at every point of `[c, d]`, `g_0` smooth on `[c, d]`, and
`iteratedDeriv j g_0 = g_j` on `[c, d]`. -/
def P3_limit_exists_statement : Prop :=
  ∀ (a b t0 T Sg K E : ℝ) (h : ℝ × ℝ → ℝ), P3Hyp a b t0 T Sg K E h →
    ∀ c d : ℝ, a < c → c ≤ d → d < b →
      ∃ g : ℕ → ℝ → ℝ,
        (∀ j, TendstoUniformlyOn (fun t x => dxk a b h j t x) (g j) (𝓝[<] T) (Icc c d)) ∧
        (∀ j, ∀ x ∈ Icc c d, HasDerivAt (g j) (g (j + 1) x) x) ∧
        ContDiffOn ℝ ∞ (g 0) (Icc c d) ∧
        (∀ j, ∀ x ∈ Icc c d, iteratedDeriv j (g 0) x = g j x)

/-- **F-1** (review RC4 of WP-27): for `[c, d] ⊂ (a, b)`, `c < d`, **any** uniform limits `G_j` of `∂_x^j h(t, ·)`
on `[c, d]` (as `t ↑ T`, the objects of conclusion 4 of `P3_statement`) satisfy: `G_0 ∈ C^∞([c, d])` and
`G_0^{(j)} = G_j` on `[c, d]` (derivatives within `[c, d]`). I.e. the limit `h(T, ·)` is smooth on `[c, d]` and the
`C^∞` convergence is to it. -/
def P3_limit_smooth_statement : Prop :=
  ∀ (a b t0 T Sg K E : ℝ) (h : ℝ × ℝ → ℝ), P3Hyp a b t0 T Sg K E h →
    ∀ c d : ℝ, a < c → c < d → d < b →
      ∀ G : ℕ → ℝ → ℝ, (∀ j, TendstoUniformlyOn (fun t x => dxk a b h j t x) (G j) (𝓝[<] T) (Icc c d)) →
        ContDiffOn ℝ ∞ (G 0) (Icc c d) ∧
        ∀ j, ∀ x ∈ Icc c d, iteratedDerivWithin j (G 0) (Icc c d) x = G j x

theorem P3_limit_exists_holds : P3_limit_exists_statement := by
  intro a b t0 T Sg K E h H c d hac hcd hdb
  set c' := (a + c) / 2
  set d' := (d + b) / 2
  have hac' : a < c' := by simp only [c']; linarith
  have hcd' : c' ≤ d' := by simp only [c', d']; linarith
  have hdb' : d' < b := by simp only [d']; linarith
  have hsub : Icc c d ⊆ Ioo c' d' := fun x hx =>
    ⟨by simp only [c']; linarith [hx.1], by simp only [d']; linarith [hx.2]⟩
  have hU : Ioo c' d' ⊆ Icc c' d' := Ioo_subset_Icc_self
  choose g hg using (P3_holds a b t0 T Sg K E h H c' d' hac' hcd' hdb').2.2.2
  -- `g_j' = g_{j+1}` on `(c', d')`
  have hev : ∀ᶠ t in 𝓝[<] T, t ∈ Ico t0 T := by
    have : Ioo t0 T ∈ 𝓝[<] T := Ioo_mem_nhdsLT H.hT
    filter_upwards [this] with t ht using Ioo_subset_Ico_self ht
  have hder : ∀ j, ∀ x ∈ Ioo c' d', HasDerivAt (g j) (g (j + 1) x) x := by
    intro j x hx
    refine hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo ((hg (j + 1)).mono hU) ?_
      (fun y hy => (hg j).tendsto_at (hU hy)) hx
    filter_upwards [hev] with t ht y hy
    exact dxk_hasDerivAt H ht j ⟨hac'.trans hy.1, hy.2.trans hdb'⟩
  obtain ⟨hsm, hit⟩ := smooth_of_deriv_chain isOpen_Ioo hder
  exact ⟨g, fun j => (hg j).mono (hsub.trans hU), fun j x hx => hder j x (hsub hx),
    (hsm 0).mono hsub, fun j x hx => hit j x (hsub hx)⟩

theorem P3_limit_smooth_holds : P3_limit_smooth_statement := by
  intro a b t0 T Sg K E h H c d hac hcd hdb G hG
  set c' := (a + c) / 2
  set d' := (d + b) / 2
  have hac' : a < c' := by simp only [c']; linarith
  have hdb' : d' < b := by simp only [d']; linarith
  have hsub : Icc c d ⊆ Ioo c' d' := fun x hx =>
    ⟨by simp only [c']; linarith [hx.1], by simp only [d']; linarith [hx.2]⟩
  obtain ⟨g, hg, hder, -, -⟩ := P3_limit_exists_holds a b t0 T Sg K E h H c' d' hac'
    (by simp only [c', d']; linarith) hdb'
  have hUc : Ioo c' d' ⊆ Icc c' d' := Ioo_subset_Icc_self
  have hder' : ∀ j, ∀ x ∈ Ioo c' d', HasDerivAt (g j) (g (j + 1) x) x := fun j x hx => hder j x (hUc hx)
  obtain ⟨hsm, hit⟩ := smooth_of_deriv_chain isOpen_Ioo hder'
  have heq : ∀ j, EqOn (G j) (g j) (Icc c d) := fun j =>
    tendstoUniformlyOn_unique (hG j) ((hg j).mono (hsub.trans hUc))
  refine ⟨((hsm 0).mono hsub).congr (heq 0), fun j x hx => ?_⟩
  rw [iteratedDerivWithin_congr (heq 0) hx,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hcd)
      (((hsm 0).contDiffAt (isOpen_Ioo.mem_nhds (hsub hx))).of_le (by exact_mod_cast le_top)) hx,
    hit j x (hsub hx), heq j hx]

/-- The two statements are non-vacuous together: conclusion 4 of `P3_statement` supplies a family `G`. -/
theorem P3_limit_smooth_of_P3 (H : P3Hyp a b t0 T Sg K E h) {c d : ℝ} (hac : a < c) (hcd : c < d)
    (hdb : d < b) : ∃ G : ℕ → ℝ → ℝ,
      (∀ j, TendstoUniformlyOn (fun t x => dxk a b h j t x) (G j) (𝓝[<] T) (Icc c d)) ∧
      ContDiffOn ℝ ∞ (G 0) (Icc c d) ∧ ∀ j, ∀ x ∈ Icc c d, iteratedDerivWithin j (G 0) (Icc c d) x = G j x := by
  choose G hG using (P3_holds a b t0 T Sg K E h H c d hac hcd.le hdb).2.2.2
  exact ⟨G, hG, P3_limit_smooth_holds a b t0 T Sg K E h H c d hac hcd hdb G hG⟩

set_option pp.parens true in
#print P3_limit_exists_statement

set_option pp.parens true in
#print P3_limit_smooth_statement

/-- info: 'CWFlow.Hairclip.P3.P3_limit_exists_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms P3_limit_exists_holds
/-- info: 'CWFlow.Hairclip.P3.P3_limit_smooth_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms P3_limit_smooth_holds
/-- info: 'CWFlow.Hairclip.P3.P3_limit_smooth_of_P3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms P3_limit_smooth_of_P3

end CWFlow.Hairclip.P3
