import CWFlow.Hairclip.SAD1.Asm0Forc
import CWFlow.Hairclip.SAD1.LevelBoundT
import CWFlow.Hairclip.SAD1.LevelAtT

/-!
# D1_ASM, level 0: the top of the tree (Step 7 of `SA:` §A:sec:proof) — reduction of `SA_level_atT SAlit 0`

Records `writeup/lean_wp/D1_ASM/`. New file; nothing existing is edited.

The (D1) inequality at level 0, with the constants of `SAlit`, is assembled from

* the level-0 energy bound `level_bound_0T` (Step 1 + the divergence form, already proved; true reading),
* the forcing node `forc/0/F2` (`Asm0Forc.forcing0_le`, proved from `NumForc`),
* the damping node `asm/0/gp`: `gp0 ≤ (c_min − ā/14) − 28⁻⁴ Ĝ^core_00` with Ĝ^core_00 the d1_tree node literal
  `w/0/Ghat_core/0` (`gp0_arith`, exact arithmetic; room 6.4e-8 since Lean's transport loss is `ā/14`, the chain's
  `2ā/14`, L-5),
* `coupOf SAlit.Gh E 0 = 0` (no level below 0),

and two statements that are **not proved here** (they are the rest of the tree, see `D1_ASM/LOG.md`):

* `PW0 𝔰` (Steps 2–5 at level 0, pointwise in `τ`): inflow + `Σ_i ∫ CZ_{0,i}` ≤ `28⁻⁴Ĝ00·E₀ − r₀a_c X₀ + 𝔰(τ) + oh₀`;
* `Src0 𝔰` (Lemma A:lem:int inputs for the ramp source): integrable, `≥ 0`, damped `≤ D^src_0`, windows `≤ D^src_0 + D^s_0 T`.

`SA_level_atT_0_of` proves `SA_level_atT SAlit 0` from `NumForc` and, for every `SAHypT` instance, a source `𝔰` with
`Src0 𝔰 ∧ PW0 𝔰`. Fidelity: the form of `PW0` is the chain's Step 7 (`SA:` §A:sec:proof Step 7, `assembly_rep.py:141`:
`gp = cmin − (|1−2j|+1)ā/14 − e28·Ĝ_jj`).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.Asm0

open Cut (JetOn XiJ epsF)

/-- d1_tree node `w/0/Ghat_core/0` (literal, `d1_tree_v3.json` `nodes`, side up). -/
def Gh00 : ℝ := 4.3476556357949e3

/-- **Node `asm/0/gp`** in Lean's form: `gp0 ≤ (1/4 − ā − ā/14 − ā/14) − 28⁻⁴ Ĝ00`. -/
theorem gp0_arith : gp0 ≤ ((1 / 4 - abar - abar / 14) - abar / 14) - e28 * Gh00 := by
  unfold gp0 abar e28 Gh00; norm_num

/-- **Steps 2–5 at level 0, pointwise** (open; `D1_ASM/LOG.md`): at every `τ ∈ (τ₁, τ′)`, the inflow term and the
three divergence-form integrals of `level_bound_0T` are bounded by the base rate `+28⁻⁴Ĝ00 E^A_0` (a growth term), the retained
dissipation `−r₀ a_c X₀`, the ramp source `𝔰(τ)` and the outer term `oh₀ = Σ_k κᵒ_{0k} N̄_k²`. -/
def PW0 (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ) (𝔰 : ℝ → ℝ) : Prop :=
  ∀ τ ∈ Ioo B.τ₁ τ',
    (1 / 4 + abar + abar / 14) * (∫ s in Real.log 14..Real.log 28, Cut.om s * Cut.rem1 s * zJ B τ' τ 0 s ^ 2)
      + ((∫ s in Real.log 14..Real.log 700,
            Div.CZ_0_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s) (fun k => zJ B τ' τ k s))
        + (∫ s in Real.log 14..Real.log 700,
            Div.CZ_0_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s) (fun k => zJ B τ' τ k s))
        + (∫ s in Real.log 14..Real.log 700,
            Div.CZ_0_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s)))
      ≤ e28 * Gh00 * EA B 0 τ - rExp 0 * ac * XA B 0 τ + 𝔰 τ + ohOf SAlit.kap N2 0

/-- **The ramp-source conditions at level 0** (Lemma A:lem:int inputs; open). -/
def Src0 (B : BSData) (τ' : ℝ) (𝔰 : ℝ → ℝ) : Prop :=
  IntervalIntegrable 𝔰 volume B.τ₁ τ' ∧ (∀ τ ∈ Icc B.τ₁ τ', 0 ≤ 𝔰 τ) ∧
    (∀ τ ∈ Icc B.τ₁ τ', damped (SAlit.gp 0) 𝔰 B.τ₁ τ ≤ SAlit.Dsrc 0) ∧
    (∀ τa T : ℝ, Window B.τ₁ τ' τa T → (∫ τ in τa..τa + T, 𝔰 τ) ≤ SAlit.Dsrc 0 + SAlit.Ds 0 * T)

theorem coup0 (E : Fin 3 → ℝ) : coupOf SAlit.Gh E 0 = 0 := by
  unfold coupOf; simp

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

/-- **(D1) at level 0, pointwise, with `SAlit`**, from `PW0`. -/
theorem d1_level0 (h : SAHypT S D B τ' N2) (hN : NumD1.NumForc) {𝔰 : ℝ → ℝ} (hpw : PW0 B τ' N2 𝔰)
    {τ : ℝ} (hτ : τ ∈ Ioo B.τ₁ τ') :
    EAd B τ' 0 τ + SAlit.gp 0 * EA B 0 τ + rExp 0 * ac * XA B 0 τ
      ≤ 𝔰 τ + 2 * √(EA B 0 τ) * √(SAlit.F2 0) + coupOf SAlit.Gh (fun i => EA B i τ) 0 + ohOf SAlit.kap N2 0 := by
  obtain ⟨cθ, hcθ, hsl⟩ := h.slope
  have hF := forcing0_le h hN hcθ hτ
  have hlb := level_bound_0T h hcθ hsl hτ hF
  have hp := hpw τ hτ
  have hE := EA_nonneg B 0 τ
  have hg : SAlit.gp 0 = gp0 := rfl
  have hgp := gp0_arith
  rw [coup0, hg]
  have : gp0 * EA B 0 τ ≤ (((1 / 4 - abar - abar / 14) - abar / 14) - e28 * Gh00) * EA B 0 τ :=
    mul_le_mul_of_nonneg_right hgp hE
  have h3 := add_le_add (add_le_add hlb (le_refl (gp0 * EA B 0 τ))) (le_refl (rExp 0 * ac * XA B 0 τ))
  refine h3.trans ?_
  have e : ((1 / 4 - abar - abar / 14 - abar / 14 - e28 * Gh00) * EA B 0 τ)
      = (1 / 4 - abar - abar / 14 - abar / 14) * EA B 0 τ - (e28 * Gh00) * EA B 0 τ := by ring
  rw [e] at this
  generalize (∫ s in Real.log 14..Real.log 28, Cut.om s * Cut.rem1 s * zJ B τ' τ 0 s ^ 2) = I at hlb hp h3
  generalize (∫ s in Real.log 14..Real.log 700,
    Div.CZ_0_0 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 0 r s) (fun k => zJ B τ' τ k s)) = C0 at hlb hp h3
  generalize (∫ s in Real.log 14..Real.log 700,
    Div.CZ_0_1 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 1 r s) (fun k => zJ B τ' τ k s)) = C1 at hlb hp h3
  generalize (∫ s in Real.log 14..Real.log 700,
    Div.CZ_0_2 (epsF s) (fun m => XiJ m s) (fun r => aJ B τ 2 r s) (fun k => zJ B τ' τ k s)) = C2 at hlb hp h3
  linarith

/-- **`SA_level_atT SAlit 0`** from `NumForc` and, for every instance of `SAHypT`, a ramp source `𝔰` with `Src0 𝔰`
and `PW0 𝔰`. -/
theorem SA_level_atT_0_of (hN : NumD1.NumForc)
    (hS : ∀ (S : Shrinker) (D : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ), SAHypT S D B τ' N2 →
      ∃ 𝔰 : ℝ → ℝ, Src0 B τ' 𝔰 ∧ PW0 B τ' N2 𝔰) :
    SA_level_atT SAlit 0 := by
  refine SA_level_atT_of_D1 SAlit 0 fun S D B τ' N2 hH => ?_
  obtain ⟨𝔰, ⟨hi, h0, hd, hw⟩, hpw⟩ := hS S D B τ' N2 hH
  exact ⟨𝔰, hi, h0, fun τ hτ => d1_level0 hH hN hpw hτ, hd, hw⟩

set_option pp.parens true in
#print PW0
set_option pp.parens true in
#print Src0
set_option pp.parens true in
#check @SA_level_atT_0_of

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm0.gp0_arith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gp0_arith
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm0.d1_level0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms d1_level0
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Asm0.SA_level_atT_0_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SA_level_atT_0_of

end CWFlow.Hairclip.Step3.SA.D1.Asm0
