import CWFlow.Hairclip.SAD1.Asm2Stmt

/-!
# WP23b_S, level 2: the top of the tree (Step 7 at `j = 2`) — reduction of `SA_level_atT SAlit 2`

Records `writeup/lean_wp/WP23b_S/`. New file; nothing existing is edited. Mirror of `Asm1Main.lean` at `j = 2`:
`LevelBound2Spec` (energy identity + transport + forcing pairing) + `Forcing2Spec` (node `forc/2/F2`) + `gp2_arith`
(node `asm/2/gp`) + `PW2 𝔰` give (D1) at level 2 pointwise (`d1_level2`); `SA_level_atT_2_of` reduces `SA_level_atT SAlit 2`
to `Src2 𝔰 ∧ PW2 𝔰`; `SA_level_atT_2_of_PW2` takes `𝔰 = src2 B`.

The two specs are hypotheses here (unit A of DESIGN_L2 §4 proves them); `PW2`/`Src2` are the unit M / unit A targets.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.Asm2

open Cut (JetOn XiJ epsF)

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

/-- **(D1) at level 2, pointwise, with `SAlit`**, from the two specs and `PW2`. -/
theorem d1_level2 (hLB : LevelBound2Spec) (hFS : Forcing2Spec) (h : SAHypT S D B τ' N2) (hN : NumD1.NumForc)
    (hN2 : NumD1L2.NumForc2) {𝔰 : ℝ → ℝ} (hpw : PW2 B τ' N2 𝔰) {τ : ℝ} (hτ : τ ∈ Ioo B.τ₁ τ') :
    EAd B τ' 2 τ + SAlit.gp 2 * EA B 2 τ + rExp 2 * ac * XA B 2 τ
      ≤ 𝔰 τ + 2 * √(EA B 2 τ) * √(SAlit.F2 2) + coupOf SAlit.Gh (fun i => EA B i τ) 2 + ohOf SAlit.kap N2 2 := by
  obtain ⟨cθ, hcθ, hsl⟩ := h.slope
  have hF := hFS S D B τ' N2 h hN hN2 cθ hcθ τ hτ
  have hlb := hLB S D B τ' N2 h cθ hcθ hsl τ hτ (SAlit.F2 2) hF
  have hp := hpw τ hτ
  have hE := EA_nonneg B 2 τ
  have hg : SAlit.gp 2 = gp2 := rfl
  have hgp := gp2_arith
  rw [hg]
  have : gp2 * EA B 2 τ ≤ ((((1 / 4 - abar - abar / 14) - 3 * (abar / 14)) - abar / 14) - e28 * Gh22) * EA B 2 τ :=
    mul_le_mul_of_nonneg_right hgp hE
  have e : ((((1 / 4 - abar - abar / 14) - 3 * (abar / 14)) - abar / 14) - e28 * Gh22) * EA B 2 τ
      = ((1 / 4 - abar - abar / 14) - 3 * (abar / 14)) * EA B 2 τ - abar / 14 * EA B 2 τ - e28 * Gh22 * EA B 2 τ := by
    ring
  rw [e] at this
  generalize (∫ s in Real.log 14..Real.log 28, Cut.om s * Cut.rem1 s * zJ B τ' τ 2 s ^ 2) = I at hlb hp
  generalize (∫ s in Real.log 14..Real.log 700,
    Div.CZ_2_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s) (fun k => zJ B τ' τ k s)) = C0 at hlb hp
  generalize (∫ s in Real.log 14..Real.log 700,
    Div.CZ_2_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s) (fun k => zJ B τ' τ k s)) = C1 at hlb hp
  generalize (∫ s in Real.log 14..Real.log 700,
    Div.CZ_2_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s)) = C2 at hlb hp
  linarith

/-- **`SA_level_atT SAlit 2`** from the two `A`-side specs, `NumForc`, `NumForc2` and, for every instance of `SAHypT`, a
ramp source `𝔰` with `Src2 𝔰` and `PW2 𝔰`. -/
theorem SA_level_atT_2_of (hLB : LevelBound2Spec) (hFS : Forcing2Spec) (hN : NumD1.NumForc) (hN2 : NumD1L2.NumForc2)
    (hS : ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHypT S D B τ' N2 →
      ∃ 𝔰 : ℝ → ℝ, Src2 B τ' 𝔰 ∧ PW2 B τ' N2 𝔰) :
    SA_level_atT SAlit 2 := by
  refine SA_level_atT_of_D1 SAlit 2 fun S D B τ' N2 hH => ?_
  obtain ⟨𝔰, ⟨hi, h0, hd, hw⟩, hpw⟩ := hS S D B τ' N2 hH
  exact ⟨𝔰, hi, h0, fun τ hτ => d1_level2 hLB hFS hH hN hN2 hpw hτ, hd, hw⟩

/-- **`SA_level_atT SAlit 2`** with the chain's source `𝔰 = src2 B`: from the two `A`-side specs, `NumD1`, `NumD1L2`,
`Src2 (src2 B)` (unit A: source tree, conversions, Lemma Φ) and `PW2 (src2 B)` (unit M) for every `SAHypT` instance. -/
theorem SA_level_atT_2_of_PW2 (hLB : LevelBound2Spec) (hFS : Forcing2Spec) (hN : NumD1.NumD1) (hN2 : NumD1L2.NumD1L2)
    (hsrc : ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHypT S D B τ' N2 →
      Src2 B τ' (src2 B))
    (hpw : ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHypT S D B τ' N2 →
      PW2 B τ' N2 (src2 B)) :
    SA_level_atT SAlit 2 :=
  SA_level_atT_2_of hLB hFS hN.forc hN2.forc fun S D B τ' N2 hH => ⟨src2 B, hsrc S D B τ' N2 hH, hpw S D B τ' N2 hH⟩

set_option pp.parens true in
#check @d1_level2
set_option pp.parens true in
#check @SA_level_atT_2_of
set_option pp.parens true in
#check @SA_level_atT_2_of_PW2

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm2.d1_level2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms d1_level2
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm2.SA_level_atT_2_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SA_level_atT_2_of
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm2.SA_level_atT_2_of_PW2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SA_level_atT_2_of_PW2

end CWFlow.Hairclip.Step3.SA.D1.Asm2
