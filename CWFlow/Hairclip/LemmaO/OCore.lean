import CWFlow.Hairclip.LemmaO.Interp
import CWFlow.Hairclip.LemmaO.OCoreStatement

/-!
# Lemma O, core part: reduction to the two energy estimates (WP-4)

`lemmaO_core_of_E1_E3 : E1_statement → E3_statement → lemmaO_core_statement`. At a time `t ∈ (0, t₁]` the slices
`x ↦ h(t, x)`, `x ↦ h(0, x)` are smooth on `[-X, X]`, so `g_j = ∂ₓʲh(t) − ∂ₓʲh(0)` form a `C1On` chain;
`E1_statement`, `E3_statement` give `E₁ ≤ Λ₁t`, `E₃ ≤ C_s t`; `interp_core` concludes. `t = 0` is trivial.
(Applied on closed sub-intervals; `C₁, C₂, C₃` are independent of `t₁`, R1 item 2.3.)
-/

open Set Real MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.LemmaO

/-- A time slice of a function smooth on `[0, t₁] × [-X, X]` is smooth on `[-X, X]`. -/
theorem contDiffOn_slice {X t₁ t : ℝ} {h : ℝ × ℝ → ℝ} (hh : ContDiffOn ℝ ∞ h (Icc 0 t₁ ×ˢ Icc (-X) X))
    (ht : t ∈ Icc 0 t₁) : ContDiffOn ℝ ∞ (fun y => h (t, y)) (Icc (-X) X) :=
  hh.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hy => Set.mk_mem_prod ht hy

/-- The `C1On` chain `∂ₓᵏ g → ∂ₓᵏ⁺¹ g` of `g = h(t) − h(0)` on `[-X, X]`. -/
theorem c1On_diff_slice {X t₁ t : ℝ} {h : ℝ × ℝ → ℝ} (hX : -X < X)
    (hh : ContDiffOn ℝ ∞ h (Icc 0 t₁ ×ˢ Icc (-X) X)) (ht : t ∈ Icc 0 t₁) (h0 : (0 : ℝ) ∈ Icc 0 t₁) (k : ℕ) :
    C1On (-X) X (fun x => dx X h k t x - dx X h k 0 x) (fun x => dx X h (k + 1) t x - dx X h (k + 1) 0 x) :=
  (c1On_iteratedDerivWithin hX (contDiffOn_slice hh ht) k).sub
    (c1On_iteratedDerivWithin hX (contDiffOn_slice hh h0) k)

/-- **Theorem O, core part, from Propositions 2 and 3.** -/
theorem lemmaO_core_of_E1_E3 (H1 : E1_statement) (H3 : E3_statement) : lemmaO_core_statement := by
  intro P t₁ Cs h hO hCs t ht
  rcases eq_or_lt_of_le ht.1 with h0 | htpos
  · subst h0
    refine ⟨fun x _ => ?_, ?_⟩ <;> simp
  have hX : -P.X < P.X := by linarith [hO.adm.1]
  have h0I : (0 : ℝ) ∈ Icc 0 t₁ := ⟨le_rfl, ht.1.trans ht.2⟩
  have hsm := hO.cdf.smooth
  exact interp_core P hO.adm htpos (c1On_diff_slice hX hsm ht h0I 1) (c1On_diff_slice hX hsm ht h0I 2)
    (H1 P t₁ h hO t ht) (H3 P t₁ Cs h hO hCs t ht)

end CWFlow.Hairclip.LemmaO
