import CWFlow.Hairclip.SAD1.Asm1Forc

/-!
# D1_L1, level 1: the top of the tree (Step 7 at `j = 1`) — reduction of `SA_level_atT SAlit 1`

Records `writeup/lean_wp/D1_L1/`. New file; nothing existing is edited. Mirror of `Asm0Main.lean` at `j = 1`:
`level_bound_1T` + `forcing1_le` (node `forc/1/F2`) + `gp1_arith` (node `asm/1/gp`) + `PW1 𝔰` give (D1) at level 1
pointwise (`d1_level1`); `SA_level_atT_1_of` reduces `SA_level_atT SAlit 1` to `Src1 𝔰 ∧ PW1 𝔰` for every `SAHypT` instance.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.Asm1

open Cut (JetOn XiJ epsF)

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

/-- **(D1) at level 1, pointwise, with `SAlit`**, from `PW1`. -/
theorem d1_level1 (h : SAHypT S D B τ' N2) (hN : NumD1.NumForc) {𝔰 : ℝ → ℝ} (hpw : PW1 B τ' N2 𝔰)
    {τ : ℝ} (hτ : τ ∈ Ioo B.τ₁ τ') :
    EAd B τ' 1 τ + SAlit.gp 1 * EA B 1 τ + rExp 1 * ac * XA B 1 τ
      ≤ 𝔰 τ + 2 * √(EA B 1 τ) * √(SAlit.F2 1) + coupOf SAlit.Gh (fun i => EA B i τ) 1 + ohOf SAlit.kap N2 1 := by
  obtain ⟨cθ, hcθ, hsl⟩ := h.slope
  have hF := forcing1_le h hN hcθ hτ
  have hlb := level_bound_1T h hcθ hsl hτ hF
  have hp := hpw τ hτ
  have hE := EA_nonneg B 1 τ
  have hg : SAlit.gp 1 = gp1 := rfl
  have hgp := gp1_arith
  rw [hg]
  have : gp1 * EA B 1 τ ≤ (((1 / 4 - abar - abar / 14) - abar / 14) - e28 * Gh11) * EA B 1 τ :=
    mul_le_mul_of_nonneg_right hgp hE
  have h3 := add_le_add (add_le_add hlb (le_refl (gp1 * EA B 1 τ))) (le_refl (rExp 1 * ac * XA B 1 τ))
  refine h3.trans ?_
  have e : ((1 / 4 - abar - abar / 14 - abar / 14 - e28 * Gh11) * EA B 1 τ)
      = (1 / 4 - abar - abar / 14 - abar / 14) * EA B 1 τ - (e28 * Gh11) * EA B 1 τ := by ring
  rw [e] at this
  generalize (∫ s in Real.log 14..Real.log 28, Cut.om s * Cut.rem1 s * zJ B τ' τ 1 s ^ 2) = I at hlb hp h3
  generalize (∫ s in Real.log 14..Real.log 700,
    Div.CZ_1_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s) (fun k => zJ B τ' τ k s)) = C0 at hlb hp h3
  generalize (∫ s in Real.log 14..Real.log 700,
    Div.CZ_1_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s) (fun k => zJ B τ' τ k s)) = C1 at hlb hp h3
  generalize (∫ s in Real.log 14..Real.log 700,
    Div.CZ_1_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s)) = C2 at hlb hp h3
  linarith

/-- **`SA_level_atT SAlit 1`** from `NumForc` and, for every instance of `SAHypT`, a ramp source `𝔰` with `Src1 𝔰`
and `PW1 𝔰`. -/
theorem SA_level_atT_1_of (hN : NumD1.NumForc)
    (hS : ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHypT S D B τ' N2 →
      ∃ 𝔰 : ℝ → ℝ, Src1 B τ' 𝔰 ∧ PW1 B τ' N2 𝔰) :
    SA_level_atT SAlit 1 := by
  refine SA_level_atT_of_D1 SAlit 1 fun S D B τ' N2 hH => ?_
  obtain ⟨𝔰, ⟨hi, h0, hd, hw⟩, hpw⟩ := hS S D B τ' N2 hH
  exact ⟨𝔰, hi, h0, fun τ hτ => d1_level1 hH hN hpw hτ, hd, hw⟩

set_option pp.parens true in
#check @SA_level_atT_1_of

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm1.d1_level1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms d1_level1
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm1.SA_level_atT_1_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SA_level_atT_1_of

end CWFlow.Hairclip.Step3.SA.D1.Asm1
