import CWFlow.Hairclip.U1P.ModA
import CWFlow.Hairclip.U1P.ODE

/-!
# WP-19: **Proposition (P2′)(b) proved** (`modulation_b_statement`)

`v44/U1_regularity_v44.tex:146`, proof (b) (U1:156): the modulation ODE `P′ = modField(P)` has a `C^∞` field on the
open `𝒪` ((P2′)(a)), so it has a unique maximal solution from `P₁` (`ode_maximal`); `c_j` has derivative `0` along it
(`cMod_deriv_zero`), so `c_j ≡ c_j(P₁) = 0`. Records `writeup/lean_wp/WP19/`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.U1P

open CWFlow.Curve CWFlow.Hairclip Step3 U1 GraphOp

theorem modField_smooth (S : Shrinker) (D : Step3.SlowData) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) (hf3 : Continuous D.f3) :
    ContDiffOn ℝ ∞ (modField S D γ θtip) (OMod S D I γ θtip) :=
  Lift.contDiffOn_frameField (AMod_smooth S D hγ hsym htip hf3 0) (AMod_smooth S D hγ hsym htip hf3 1)
    (AMod_smooth S D hγ hsym htip hf3 2)

/-- `c_j` is constant along a solution on `[τ₁, τ]`. -/
theorem cMod_const_of_sol (S : Shrinker) (D : Step3.SlowData) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) (hf3 : Continuous D.f3)
    {P : ℝ → P4} {τ₁ τ : ℝ} (hτ : τ₁ ≤ τ)
    (hP : ∀ σ ∈ Icc τ₁ τ, P σ ∈ OMod S D I γ θtip ∧ HasDerivWithinAt P (modField S D γ θtip (P σ)) (Ici τ₁) σ)
    (j : Fin 3) : cMod S D γ θtip j (P τ) = cMod S D γ θtip j (P τ₁) := by
  have hcont : ContinuousOn (fun σ => cMod S D γ θtip j (P σ)) (Icc τ₁ τ) := fun σ hσ =>
    ((cMod_deriv_zero S D hγ hsym htip hf3 P (Ici τ₁) σ (hP σ hσ).1 (hP σ hσ).2 j).continuousWithinAt).mono
      fun x hx => hx.1
  have hd : ∀ x ∈ Ico τ₁ τ, HasDerivWithinAt (fun σ => cMod S D γ θtip j (P σ)) 0 (Ici x) x := fun x hx =>
    cMod_deriv_zero S D hγ hsym htip hf3 P (Ici x) x (hP x (Ico_subset_Icc_self hx)).1
      ((hP x (Ico_subset_Icc_self hx)).2.mono fun z hz => (show τ₁ ≤ z from hx.1.trans hz)) j
  exact constant_of_has_deriv_right_zero hcont hd τ ⟨hτ, le_rfl⟩

/-- **Proposition (P2′)(b)** (WP-19-S `modulation_b_statement`, unchanged). -/
theorem modulation_b_holds : modulation_b_statement := by
  intro S D I γ θtip hγ hsym htip hf3 τ₁ P₁ hP₁ hc0
  obtain ⟨τm, P, hlt, hP1, hsol, hmax⟩ :=
    ode_maximal (OMod_open S D hγ hsym htip hf3) (modField_smooth S D hγ hsym htip hf3) τ₁ hP₁
  refine ⟨τm, P, hlt, hP1, fun τ hτ1 hτm => ⟨(hsol τ hτ1 hτm).1, (hsol τ hτ1 hτm).2, fun j => ?_⟩,
    fun T Q hT hQ hQsol => hmax T Q hT hQ hQsol⟩
  have hP : ∀ σ ∈ Icc τ₁ τ, P σ ∈ OMod S D I γ θtip ∧
      HasDerivWithinAt P (modField S D γ θtip (P σ)) (Ici τ₁) σ := fun σ hσ =>
    hsol σ hσ.1 (lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hσ.2) hτm)
  rw [cMod_const_of_sol S D hγ hsym htip hf3 hτ1 hP j, hP1, hc0 j]

/-- info: 'CWFlow.Hairclip.U1P.modulation_b_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modulation_b_holds

end CWFlow.Hairclip.U1P
