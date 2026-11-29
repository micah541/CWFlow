import CWFlow.Hairclip.U1P.ModC
import CWFlow.Hairclip.U1P.Graph2

/-!
# WP-19: RC3 N-6 (`f₃` continuity as a field) and N-2 (`Λ̄ ≥ sup L + 2C′`)

Records `writeup/lean_wp/WP19/`.

* **N-6** (RC3 F-3): `SlowData6` = `SlowData5` + `f3_cont : Continuous f3`; the (P2′) theorems without the loose
  hypothesis `Continuous D.f3` (`modulation_a_of6`, `modulation_b_of6`, `modulation_c_of6`). For the real data
  `f₃ = χF − aη₁ − bη₃` is `C³` (RC3 §3); `ContDiff ℝ 3` is left to WP-20-S (MOD_IBP), as RC3 F-3 says.
* **N-2**: `mem_BmodSet_of`: the bootstrap's `τ`-dependent B1(b), `Λ(τ) ≤ L(τ) + 2C′`, implies the `τ`-free
  `Λ ≤ Λ̄` of `BmodSet` whenever `Λ̄ ≥ L(τ) + 2C′` (in particular for `Λ̄ ≥ sup L + 2C′`). The numerical fact
  `sup_τ L(τ) + 2C′ < ∞` (and a value of `Λ̄`) is a WP-22/28 obligation, not checked here.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.U1P

open CWFlow.Curve CWFlow.Hairclip Step3 U1

/-- `SlowData5` with the continuity of `f₃` as a field (RC3 N-6 / F-3). -/
structure SlowData6 extends SlowData5 where
  f3_cont : Continuous f3

theorem modulation_a_of6 (S : Shrinker) (D : SlowData6) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ)
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) :
    IsOpen (OMod S D.toSlowData I γ θtip) ∧
    (∀ j : Fin 3, ContDiffOn ℝ ∞ (cMod S D.toSlowData γ θtip j) {P : P4 | tlx P ∈ OGS S I γ θtip}) ∧
    (∀ i : Fin 3, ContDiffOn ℝ ∞ (fun P => AMod S D.toSlowData γ θtip P i) (OMod S D.toSlowData I γ θtip)) ∧
    ∀ (P : ℝ → P4) (s : Set ℝ) (τ : ℝ), P τ ∈ OMod S D.toSlowData I γ θtip →
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) s τ →
        ∀ j : Fin 3, HasDerivWithinAt (fun σ => cMod S D.toSlowData γ θtip j (P σ)) 0 s τ :=
  modulation_a_holds S D.toSlowData I γ θtip hγ hsym htip D.f3_cont

theorem modulation_b_of6 (S : Shrinker) (D : SlowData6) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ)
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) (τ₁ : ℝ) (P₁ : P4)
    (hP₁ : P₁ ∈ OMod S D.toSlowData I γ θtip) (hc : ∀ j : Fin 3, cMod S D.toSlowData γ θtip j P₁ = 0) :
    ∃ (τm : EReal) (P : ℝ → P4), (τ₁ : EReal) < τm ∧ P τ₁ = P₁ ∧
      (∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
        P τ ∈ OMod S D.toSlowData I γ θtip ∧
          HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ ∧
          ∀ j : Fin 3, cMod S D.toSlowData γ θtip j (P τ) = 0) ∧
      ∀ (T : ℝ) (Q : ℝ → P4), τ₁ < T → Q τ₁ = P₁ →
        (∀ τ ∈ Ico τ₁ T, Q τ ∈ OMod S D.toSlowData I γ θtip ∧
          HasDerivWithinAt Q (modField S D.toSlowData γ θtip (Q τ)) (Ici τ₁) τ) →
          (T : EReal) ≤ τm ∧ ∀ τ ∈ Ico τ₁ T, Q τ = P τ :=
  modulation_b_holds S D.toSlowData I γ θtip hγ hsym htip D.f3_cont τ₁ P₁ hP₁ hc

theorem modulation_c_of6 (S : Shrinker) (D : SlowData6) (t₀ : ℝ) (Tend : EReal) (γ : ℝ × ℝ → ℂ) (θtip : ℝ)
    (hγ : IsCDF {t : ℝ | t₀ < t ∧ (t : EReal) < Tend} γ)
    (hsym : SymAbout {t : ℝ | t₀ < t ∧ (t : EReal) < Tend} γ θtip) (htip : SigmaTipBox S)
    (𝔅 : Set P4) (cbar αmax : ℝ)
    (hC : ContSet S D.toSlowData {t : ℝ | t₀ < t ∧ (t : EReal) < Tend} γ θtip t₀ Tend 𝔅 cbar αmax)
    (τ₁ τm : ℝ) (P : ℝ → P4) (hlt : τ₁ < τm)
    (hsol : SolvesOn S D.toSlowData {t : ℝ | t₀ < t ∧ (t : EReal) < Tend} γ θtip P τ₁ τm)
    (hB : ∀ τ ∈ Ico τ₁ τm, P τ ∈ 𝔅)
    (hno : ¬ ∃ (T : ℝ) (Q : ℝ → P4), τm < T ∧
      SolvesOn S D.toSlowData {t : ℝ | t₀ < t ∧ (t : EReal) < Tend} γ θtip Q τ₁ T ∧
        ∀ τ ∈ Ico τ₁ τm, Q τ = P τ) :
    Tend ≠ ⊤ ∧ Tendsto (fun τ => ((P τ).1 : EReal)) (𝓝[<] τm) (𝓝 Tend) :=
  modulation_c_holds S D.toSlowData t₀ Tend γ θtip hγ hsym htip D.f3_cont 𝔅 cbar αmax hC τ₁ τm P hlt hsol hB hno

/-- **RC3 N-2.** B1(b) in the bootstrap form `Λ ≤ L(τ) + 2C′` gives membership in `𝔅_mod` (`Λ ≤ Λ̄`) as soon as
`L(τ) + 2C′ ≤ Λ̄`. -/
theorem mem_BmodSet_of {S : Shrinker} {D : Step3.SlowData} {γ : ℝ × ℝ → ℂ} {θtip Λbar Lτ twoC : ℝ} {P : P4}
    (hGS : GSat S γ θtip (toFP P))
    (hV : ValidityBox S P.2.2.2 (wOf D P.2.2.2 (gsU S γ θtip (toFP P))))
    (hL : LamOf S D P.2.2.2 (gsU S γ θtip (toFP P)) ≤ Lτ + twoC) (hbar : Lτ + twoC ≤ Λbar) :
    P ∈ BmodSet S D γ θtip Λbar :=
  ⟨hGS, hV, hL.trans hbar⟩

/-- The same along a path, with a barrier `L` and `Λ̄ ≥ sup L + 2C′` in the form `∀ τ, L τ + 2C′ ≤ Λ̄`. -/
theorem path_mem_BmodSet {S : Shrinker} {D : Step3.SlowData} {γ : ℝ × ℝ → ℂ} {θtip Λbar twoC : ℝ}
    {L : ℝ → ℝ} {P : ℝ → P4} {J : Set ℝ} (hbar : ∀ τ ∈ J, L τ + twoC ≤ Λbar)
    (h : ∀ τ ∈ J, GSat S γ θtip (toFP (P τ)) ∧
      ValidityBox S (P τ).2.2.2 (wOf D (P τ).2.2.2 (gsU S γ θtip (toFP (P τ)))) ∧
      LamOf S D (P τ).2.2.2 (gsU S γ θtip (toFP (P τ))) ≤ L τ + twoC) :
    ∀ τ ∈ J, P τ ∈ BmodSet S D γ θtip Λbar := fun τ hτ =>
  mem_BmodSet_of (h τ hτ).1 (h τ hτ).2.1 (h τ hτ).2.2 (hbar τ hτ)

end CWFlow.Hairclip.U1P
