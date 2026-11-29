import CWFlow.Hairclip.U1P.U1Main
import Mathlib.Analysis.Complex.Circle
import CWFlow.Hairclip.U1.ModStatement

/-!
# WP-19: join identities and hand-off obligations (review R_WP19 F-2 (a), (c), (e))

Records `writeup/lean_wp/WP19/`.

* `rhsV0_eq_pair0`, `rhsV2_eq_pair2`: for any `U1Concl` chart, U-1's `½ d/dτ V₀²`, `½ d/dτ V₂²` right sides are
  `2·EIS.pair0`, `2·EIS.pair2` (the pairings of the `E_I` lemma) at `(α, a, b_graph, β) = (α, Aa, −Ab, Aβ)(P(τ))`
  (from `U1Concl.w_eq_x`; at `x = 60` both integrands vanish since `ζ(60) = 0`).
* `symAbout_of_conj`: the light form of the link `cdf_symmetric → SymAbout`: if `conj Φ(t, p⁻¹) = Φ(t, p)` for
  `t ∈ [0, T]` (the conclusion of `Curve/N1.cdf_symmetric`), the lifted flow `γ(t, θ) = Φ(t, e^{iθ})` (the `γ` of
  `Curve/Lift.IsFlow.lift_isCDF`, which is `IsCDF (Ioo 0 T)`) is `SymAbout (Ioo 0 T) γ 0`. The one-line
  instantiation with `cdf_symmetric` imports the heavy `IsFlow` closure and belongs in `HairclipGlue/`.
* `HandOffObl` / `P1_mem_OMod`: the named hand-off obligations for (P2′)(b): `t₁ ∈ (0, T)` (open `I ∋ t₁`),
  `λ₁ > 0`, (GS) at `P₁` (GS-1 certificate), `det m(P₁) ≠ 0` (Neumann bound, WP-20), `c_j(P₁) = 0` ((S4.3)).
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.U1P

open CWFlow.Curve CWFlow.Hairclip Step3 U1 GraphOp

variable {S : Shrinker} {D : SlowData5} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} {Aa Ab Aβ : P4 → ℝ}
  {t lam xi α : ℝ → ℝ} {τ₁ τ' : ℝ} {W : Set (ℝ × ℝ)} {uC : ℝ × ℝ → ℝ}

theorem wRHS_eq_wRHS1 (τ : ℝ) :
    K5.wRHS S D.toSlowData α (fun σ => Aa (K5.framePt4 t lam xi α σ)) (fun σ => -Ab (K5.framePt4 t lam xi α σ))
      (fun σ => Aβ (K5.framePt4 t lam xi α σ)) uC τ =
    EIS.wRHS1 S D.toSlowData (α τ) (Aa (K5.framePt4 t lam xi α τ)) (-Ab (K5.framePt4 t lam xi α τ))
      (Aβ (K5.framePt4 t lam xi α τ)) (fun y => wFun D.toSlowData α uC (τ, y)) := by
  funext y
  have hu : EIS.uOf D.toSlowData (α τ) (fun y => wFun D.toSlowData α uC (τ, y)) = fun y' => uC (τ, y') := by
    funext y'; simp only [EIS.uOf, u0, wFun]; ring
  simp only [K5.wRHS, EIS.wRHS1, K5.wPath, hu]
  rfl

theorem deriv_wRHS1_eq (h : U1Concl S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC) {τ : ℝ} (hτ : τ ∈ Icc τ₁ τ')
    {x : ℝ} (hx : x ∈ Icc xIR0 xOR1) :
    zeta x * deriv (EIS.wRHS1 S D.toSlowData (α τ) (Aa (K5.framePt4 t lam xi α τ)) (-Ab (K5.framePt4 t lam xi α τ))
      (Aβ (K5.framePt4 t lam xi α τ)) (fun y => wFun D.toSlowData α uC (τ, y))) x =
    vTau (tauD τ₁ τ' (wFun D.toSlowData α uC)) (τ, x) := by
  rcases eq_or_lt_of_le hx.2 with h60 | h60
  · have hz : zeta x = 0 := zeta_of_ge (by rw [h60]; norm_num [xOR1])
    simp only [vTau, hz, zero_mul]
  · have hxI : x ∈ Ioo (-XS) XS := ⟨by have := hx.1; norm_num [xIR0, XS] at this ⊢; linarith,
      by have := h60; norm_num [xOR1, XS] at this ⊢; linarith⟩
    have hd := h.w_eq_x τ hτ x hxI
    rw [wRHS_eq_wRHS1 τ] at hd
    simp only [vTau, hd.deriv]

/-- **`rhsV0 = 2·pair0`** (the join of U-1 (b) with the level-0 `E_I` pairing). -/
theorem rhsV0_eq_pair0 (h : U1Concl S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC) {τ : ℝ} (hτ : τ ∈ Icc τ₁ τ') :
    rhsV0 (wFun D.toSlowData α uC) (tauD τ₁ τ' (wFun D.toSlowData α uC)) τ =
      2 * EIS.pair0 S D.toSlowData (α τ) (Aa (K5.framePt4 t lam xi α τ)) (-Ab (K5.framePt4 t lam xi α τ))
        (Aβ (K5.framePt4 t lam xi α τ)) (fun y => wFun D.toSlowData α uC (τ, y)) := by
  unfold rhsV0 EIS.pair0 EIS.vtau
  congr 1
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le (by norm_num [xIR0, xOR1])] at hx
  simp only [deriv_wRHS1_eq h hτ hx]
  rfl

/-- **`rhsV2 = 2·pair2`** (the join of U-1 (b) with the level-2 `E_I` pairing). -/
theorem rhsV2_eq_pair2 (h : U1Concl S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC) {τ : ℝ} (hτ : τ ∈ Icc τ₁ τ') :
    rhsV2 (wFun D.toSlowData α uC) (tauD τ₁ τ' (wFun D.toSlowData α uC)) τ =
      2 * EIS.pair2 S D.toSlowData (α τ) (Aa (K5.framePt4 t lam xi α τ)) (-Ab (K5.framePt4 t lam xi α τ))
        (Aβ (K5.framePt4 t lam xi α τ)) (fun y => wFun D.toSlowData α uC (τ, y)) := by
  unfold rhsV2 EIS.pair2 EIS.vtau
  congr 1
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le (by norm_num [xIR0, xOR1])] at hx
  simp only [deriv_wRHS1_eq h hτ hx]
  rfl

/-- **`SymAbout` for the lifted flow** from the conclusion of `Curve/N1.cdf_symmetric`. -/
theorem symAbout_of_conj {Φ : ℝ → Circle → ℂ} {T : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) T, ∀ p : Circle, conj (Φ t p⁻¹) = Φ t p) :
    SymAbout (Ioo 0 T) (fun q : ℝ × ℝ => Φ q.1 (Circle.exp q.2)) 0 := by
  intro s hs θ
  have h1 := h s (Ioo_subset_Icc_self hs) (Circle.exp θ)
  simp only [zero_sub, zero_add, Circle.exp_neg]
  rw [← h1, Complex.conj_conj]

/-- **The hand-off obligations of (P2′)(b)** at `P₁ = (t₁, λ₁, ξ₁, α₁)`, for the flow on `I = (0, T)`. -/
structure HandOffObl (S : Shrinker) (D : Step3.SlowData) (T : ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (P₁ : P4) : Prop where
  /-- `0 < t₁ < T` (the open time interval `I ∋ t₁`; `t₁ > 0` by C-1, `t₁ < T_max` by the Lean flow) -/
  t_mem : P₁.1 ∈ Ioo 0 T
  /-- `λ₁ > 0` -/
  lam_pos : 0 < P₁.2.1
  /-- (GS) at `P₁` (GS-1, `GS_tau1.json`) -/
  gs : GSat S γ θtip (toFP P₁)
  /-- `det m(P₁) ≠ 0` (Neumann bound `ν ≤ 0.0466`, WP-20 / `MOD_IBP.md`) -/
  det : (mMod S D γ θtip P₁).det ≠ 0
  /-- `c_j(P₁) = 0` ((S4.3), the hand-off constraints) -/
  c0 : ∀ j : Fin 3, cMod S D γ θtip j P₁ = 0

/-- The obligations give `P₁ ∈ 𝒪` (the hypothesis of (P2′)(b)). -/
theorem P1_mem_OMod {D' : Step3.SlowData} {T : ℝ} {P₁ : P4} (h : HandOffObl S D' T γ θtip P₁) :
    P₁ ∈ OMod S D' (Ioo 0 T) γ θtip :=
  ⟨⟨h.t_mem, h.lam_pos, h.gs.gso⟩, h.det⟩

/-- info: 'CWFlow.Hairclip.U1P.rhsV0_eq_pair0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rhsV0_eq_pair0

/-- info: 'CWFlow.Hairclip.U1P.rhsV2_eq_pair2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rhsV2_eq_pair2

/-- info: 'CWFlow.Hairclip.U1P.symAbout_of_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms symAbout_of_conj

set_option pp.parens true in
#print HandOffObl

end CWFlow.Hairclip.U1P
