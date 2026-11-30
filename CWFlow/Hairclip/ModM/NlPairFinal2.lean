import CWFlow.Hairclip.ModM.NlPairIBP2
import CWFlow.Hairclip.ModM.NlPairFinal

/-!
# Unit M6b, steps 7–8: `NumNlInt` (the `Λ` part from regularity) and `NlPair` from `NumNl₀ + F3Reg + NumE0T`

Records: `writeup/lean_wp/UNITM_M6b/`.

* `numNlInt_of`: `S5Reg D B` (the `s5/s5b` facts, review RM3 F-1), `F3Reg`, `NumE0T`, tip box and the strip
  integrability of the six Taylor coefficients `γ^j_kl` (`NlIntGam`, now proved: `nlIntGam_of`, `NlPairGam.lean`)
  ⇒ `NumNlInt`.
  The `Λ` conjuncts (`Λ_j`, `Λ_j²/ρ`, `Λ₀Λ₁/ρ`) are proved (`lam_GA`).
* **`nlPair_of_modC2`**: `NumNl₀ S D modC`, `F3Reg D B_f`, `NumE0T S D e02C`, tip box, `NlIntGam S D` ⇒
  `NlPair S D modC B`. `NumNlInt` is built inside the proof after the state (and its `EIReg`) is introduced, so it
  is not a top-level hypothesis (RM3 F-1). `NlIBP` is no longer a hypothesis (`nlIBP_hair`).
* `ModHyp2` (RM3 F-3) is in `NlPairGam.lean`.
  Ledger note: `F3Reg` is structural [hand]: `f₃ = χF − aη₁ − bη₃` (`lyap_copy.py:203`) taken as its even extension;
  text sentence owed (`f₃` on the line is the even extension).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S BDf

variable (S : Shrinker) (D : SlowData)

/-- **The open part of `NumNlInt`**: the strip integrability of the six Taylor coefficients of `QR`. -/
structure NlIntGam : Prop where
  g : ∀ j : Fin 3, ∀ α : ℝ, |α| ≤ 5e-4 →
    IntervalIntegrable (gam00 S D (PsiI S D j) α) volume S.xChi0 S.xChi1 ∧
    IntervalIntegrable (gam01 S D (PsiI S D j) α) volume S.xChi0 S.xChi1 ∧
    IntervalIntegrable (gam11 S D (PsiI S D j) α) volume S.xChi0 S.xChi1 ∧
    IntervalIntegrable (gam02 S D (PsiI S D j) α) volume S.xChi0 S.xChi1 ∧
    IntervalIntegrable (gam12 S D (PsiI S D j) α) volume S.xChi0 S.xChi1 ∧
    IntervalIntegrable (gam22 S D (PsiI S D j) α) volume S.xChi0 S.xChi1

variable {B Bf : Finset ℝ}

theorem ga_invRho (b : ℝ) : GA b fun x => (rho x)⁻¹ :=
  GA.of_cont (contDiff_rhoX.continuous.inv₀ fun x => (Real.exp_pos _).ne').continuousOn

/-- **R-3, the `Λ` part, and `NumNlInt`** (given the `γ` part). -/
theorem numNlInt_of {C : E02C} (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (hs : S5Reg D B)
    (hf : F3Reg D Bf) (hT : NumE0T S D C) (hag : 6 * (1 - C.AG_MIN) < 1) (hγ : NlIntGam S D) : NumNlInt S D := by
  have hX0 : 0 ≤ S.xChi1 := by unfold Shrinker.xChi1; linarith
  have hX60 : S.xChi1 ≤ 60 := by unfold Shrinker.xChi1; linarith
  have h00 : 0 ≤ S.xChi0 := by unfold Shrinker.xChi0; linarith
  have h01 : S.xChi0 ≤ S.xChi1 := by unfold Shrinker.xChi0 Shrinker.xChi1; linarith
  have hsub : Icc 0 S.xChi1 ⊆ Ioo (-1) 61 := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hK : ∀ α : ℝ, |α| ≤ 5e-4 → Icc 0 S.xChi1 ⊆ Oal S D α := fun α hα x hx =>
    ⟨hsub hx, by simpa [aV] using al_state S D hT hag hx hα (z := 0) (by norm_num)⟩
  have P : ∀ j : Fin 3, ∀ α : ℝ, |α| ≤ 5e-4 → NlIntPsi S D (PsiI S D j) α := by
    intro j α hα
    have L1 := lam_GA (Bf := Bf) S D (hK α hα) hX60 hs hf j (b := S.xChi1) le_rfl
    have L0 := lam_GA (Bf := Bf) S D (hK α hα) hX60 hs hf j (b := S.xChi0) h01
    have e : (fun x => Lam S D (PsiI S D j) α x ^ 2 / rho x)
        = fun x => Lam S D (PsiI S D j) α x * Lam S D (PsiI S D j) α x * (rho x)⁻¹ := by
      funext x; ring
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hγ.g j α hα
    exact ⟨L1.ii hX0, by rw [e]; exact ((L0.mul L0).mul (ga_invRho _)).ii h00, g1, g2, g3, g4, g5, g6⟩
  refine ⟨P 0, P 1, P 2, fun α hα => ?_⟩
  have L0 := lam_GA (Bf := Bf) S D (hK α hα) hX60 hs hf 0 (b := S.xChi0) h01
  have L1 := lam_GA (Bf := Bf) S D (hK α hα) hX60 hs hf 1 (b := S.xChi0) h01
  have e : (fun x => Lam S D (PsiI S D 0) α x * Lam S D (PsiI S D 1) α x / rho x)
      = fun x => Lam S D (PsiI S D 0) α x * Lam S D (PsiI S D 1) α x * (rho x)⁻¹ := by
    funext x; ring
  rw [e]; exact ((L0.mul L1).mul (ga_invRho _)).ii h00

/-- **`NlPair` at `modC`/`e02C`** from the certified `NumNl₀`, the structural `F3Reg`, `NumE0T`, the tip box and
`NlIntGam` (proved in `NlPairGam.lean`, `nlIntGam_of`; the form without it is `nlPair_of_modC3`).
`NlIBP` and the `Λ` part of `NumNlInt` are proved; `NumNlInt` is built after the state. -/
theorem nlPair_of_modC2 {S : Shrinker} {D : SlowData} {B Bf : Finset ℝ}
    (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (h0 : NumNl0 S D modC) (hf : F3Reg D Bf)
    (hT : NumE0T S D e02C) (hγ : NlIntGam S D) : NlPair S D modC B := by
  intro α w S0 S1 S2 S3 hr ht hc hbox
  have hi := numNlInt_of S D hlo hhi (S5Reg.of_eiReg hr) hf hT six_ag_lt hγ
  exact nlPair_of_modC hlo hhi h0 hi (nlIBP_hair S D hlo hhi hf hT six_ag_lt) hf hT α w S0 S1 S2 S3 hr ht hc hbox

/-- info: 'CWFlow.Hairclip.ModM.nlPair_of_modC2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nlPair_of_modC2

end CWFlow.Hairclip.ModM
