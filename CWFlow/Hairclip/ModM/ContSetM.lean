import CWFlow.Hairclip.ModM.FromHyp
import CWFlow.Hairclip.U1.ModStatement

/-!
# Unit M (M5), review M-6: the `ContSet` data on unit M's side (replaces `Bridges.contSet_modBound_statement`)

`Bridges.contSet_modBound_statement` (free `cbar`, `amax`) is a schema, false for `cbar = 0`; it is kept unchanged
(not used) and superseded by the statements here.

* `𝔅` (`BmodM`): `𝔅_mod ∩ {t ∈ I, λ > 0} ∩ {c_j = 0}` (as `U1P.BmodIZ`) **∩ the core boxes** `CoreBoxes`
  (`|α| ≤ 2.5·10⁻⁴` and `|w| ≤ 0.02` on `[0, 34.25]` (`E0Box`, F-U: `F_n` is certified for `|α| ≤ 2.5·10⁻⁴` only),
  `JetBox16`, `|w′| ≤ 0.02` on `[16.25, x_χ₀]`, the two-zone `EBox`). The design's claim (DESIGN_NUMMOD §9) that
  `ValidityBox` alone suffices is wrong: `NlPair` needs the core jet box and G-e the core box `|w| ≤ 0.01`.
  `ContSet.alphaBound` is used with `αmax = 2.5·10⁻⁴` (`alphaBound_M`, proved).
* `cbarM Bbar`: the explicit `c̄` of the closure form at `|α| ≤ 2.5·10⁻⁴`, `A, W₁ ≤ 10⁻³`, `B ≤ B̄`; `B ≤ B̄` follows
  from `Λ ≤ Λ̄ ≤ ε_E B̄²` (`energyE_le_Lam`).
* `bridgeM_statement`: the `AMod ↔ ModEq` bridge (`b_graph = −b_frame`). **Not proved**: needs the U-1 `w`-equation
  at fixed `P` (the chain rule `Σ_i x_i m_ij + r_j = ⟨χ·wRHS1(x), f_j⟩`, affine in `x`), across packages (U1P).
* `subM_statement`: `ContSet.sub` (`𝔅 ⊆ 𝒪`, i.e. `det m ≠ 0`). **Not proved**: needs the same U-1 identity in the form
  `m = −(G + E)` up to the row scaling `(λ, −λ, 1)` (U1:155), then `‖HEᵀ‖_d ≤ ν < 1` (`ModArith.nu_*`, proved) and
  `det G ≠ 0` (chain, proved); and `tlx P ∈ 𝒪_GS` on `𝔅` (GS° on `𝔅_mod`, U1P).
* `contSetM_modBound_statement Bbar`: `ContSet.modBound` with `c̄ = cbarM Bbar`, given the bridge and the regularity
  on `𝔅` as hypotheses: **proved** (`contSetM_modBound`, from `FromHyp.modBoundsR2_holds` + monotonicity).
* Still owed for `ContSet.closed`: closedness of the extra `CoreBoxes` clauses on slabs (the GS-4 limit argument of
  `U1P.Bmod_closed_holds`, pointwise boxes of `w, w′` are closed conditions there).
-/

open Set

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.U1 CWFlow.Curve

/-- The remainder `w(P) = 𝒰(P; ·) − αψ̂₃ − α²ĥ₂` at a frame point. -/
def wAt (S : Shrinker) (D : SlowData) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (P : P4) : ℝ → ℝ :=
  wOf D P.2.2.2 (gsU S γ θtip (toFP P))

/-- The state-independent part of `ModHyp` (hair constants). -/
structure ModNum (S : Shrinker) (D : SlowData) (B : Finset ℝ) : Prop where
  arith : ModArith modC eiC e02C
  num : NumMod S D modC e02C
  spec : NumSpectral S D e02C
  e0t : NumE0T S D e02C
  e0n : NumE0N S D e02C
  nl : NlPair S D modC B
  tip : SigmaTipBox S
  f3c : Continuous D.f3
  agmin : 0 < e02C.AG_MIN
  numT : NumEIT S D B eiC

/-- The pointwise boxes beyond `ValidityBox` that `ModHyp` needs. -/
structure CoreBoxes (S : Shrinker) (α : ℝ) (w : ℝ → ℝ) : Prop where
  e0box : E0Box α w
  jet16 : JetBox16 w
  d1core : ∀ x ∈ Icc (16.25 : ℝ) S.xChi0, |deriv w x| ≤ 0.02
  ebox : EBox S α w

/-- **`𝔅` of unit M**: `𝔅_mod ∩ {t ∈ I, λ > 0} ∩ {c_j = 0} ∩ CoreBoxes`. -/
def BmodM (S : Shrinker) (D : SlowData) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip Λbar : ℝ) : Set P4 :=
  {P | P ∈ BmodSet S D γ θtip Λbar ∧ P.1 ∈ I ∧ 0 < P.2.1 ∧ (∀ j : Fin 3, cMod S D γ θtip j P = 0) ∧
    CoreBoxes S P.2.2.2 (wAt S D γ θtip P)}

/-- The closure-form `β` bound at `|α| ≤ 2.5·10⁻⁴`, `A, W₁ ≤ 10⁻³`, `B ≤ B̄`. -/
def cbarBeta (Bbar : ℝ) : ℝ :=
  (eiC.BETA0 + eiC.BETA0_dlead + eiC.BETA1 * 2.5e-4) * 1e-3 + eiC.QB * (2e-3 + Bbar) ^ 2
    + eiC.BETAF * Fn eiC 2.5e-4 + modC.stripBR2

/-- The closure-form `(a, b)` bound at the same box. -/
def cbarAB (Bbar : ℝ) : ℝ :=
  (eiC.CAB0 + eiC.CAB0_dlead + eiC.MAB * 2.5e-4) * 1e-3 + eiC.QAB * (2e-3 + Bbar) ^ 2
    + eiC.PHIAB * Fn eiC 2.5e-4 + modC.stripABR2

/-- **`c̄`** of `ContSet.modBound`. -/
def cbarM (Bbar : ℝ) : ℝ := max (cbarBeta Bbar) (cbarAB Bbar)

/-- **The `AMod ↔ ModEq` bridge** (statement; not proved, needs U-1 `w_eq` at fixed `P`). The graph equation's `b` is
`−b_frame` (`BSMembers` doc, WP-16). -/
def bridgeM_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (B : Finset ℝ) (P : P4),
    IsCDF I γ → SymAbout I γ θtip → SigmaTipBox S → Continuous D.f3 → P ∈ OMod S D I γ θtip →
    EIReg D B (wAt S D γ θtip P) →
      ModEq S D P.2.2.2 (AMod S D γ θtip P 0) (-(AMod S D γ θtip P 1)) (AMod S D γ θtip P 2) (wAt S D γ θtip P)

/-- **`ContSet.sub` on unit M's `𝔅`** (statement; not proved, see the module doc). -/
def subM_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip Λbar : ℝ) (B : Finset ℝ),
    IsCDF I γ → SymAbout I γ θtip → ModNum S D B →
    (∀ P ∈ BmodM S D I γ θtip Λbar, EIReg D B (wAt S D γ θtip P) ∧ E02Tip (wAt S D γ θtip P)) →
      BmodM S D I γ θtip Λbar ⊆ OMod S D I γ θtip

/-- **`ContSet.modBound` on unit M's `𝔅`**, `c̄ = cbarM B̄`, given the bridge (`ModEq` at `AMod`) and the regularity
on `𝔅`. -/
def contSetM_modBound_statement (Bbar : ℝ) : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip Λbar : ℝ) (B : Finset ℝ),
    ModNum S D B → 0 ≤ Bbar → Λbar ≤ epsE * Bbar ^ 2 →
    (∀ P ∈ BmodM S D I γ θtip Λbar, EIReg D B (wAt S D γ θtip P) ∧ E02Tip (wAt S D γ θtip P) ∧
      ModEq S D P.2.2.2 (AMod S D γ θtip P 0) (-(AMod S D γ θtip P 1)) (AMod S D γ θtip P 2) (wAt S D γ θtip P)) →
    ∀ P ∈ BmodM S D I γ θtip Λbar, ∀ i : Fin 3, |AMod S D γ θtip P i| ≤ cbarM Bbar

/-- `ContSet.alphaBound` with `αmax = 2.5·10⁻⁴` (F-U). -/
theorem alphaBound_M {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip Λbar : ℝ} :
    ∀ P ∈ BmodM S D I γ θtip Λbar, |P.2.2.2| ≤ 2.5e-4 := fun _ hP => hP.2.2.2.2.e0box.1

theorem Fn_mono_hair {al : ℝ} (h0 : 0 ≤ al) (h1 : al ≤ 2.5e-4) : Fn eiC al ≤ Fn eiC 2.5e-4 := by
  have h := modArith_hair
  unfold Fn
  have a1 := mul_le_mul_of_nonneg_left h1 h.CE_FN0_nn
  have a2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 2) h.CE_FN1_nn
  have a3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 3) h.CE_C3_nn
  linarith

theorem B_le_of_Lam {S : Shrinker} (hhi : S.sigmaTip ≤ -2.249) {w : ℝ → ℝ} {Λbar Bbar : ℝ} (hB0 : 0 ≤ Bbar)
    (hL : Lam S w ≤ Λbar) (hΛ : Λbar ≤ epsE * Bbar ^ 2) : (normsOf S w).B ≤ Bbar := by
  have hE := energyE_le_Lam S w
  have h0 : 0 ≤ shapeRhoSq S w 0 := normRhoSq_nonneg' hhi _
  have h2 : shapeRhoSq S w 2 ≤ Bbar ^ 2 := by
    unfold energyE at hE
    have : epsE * shapeRhoSq S w 2 ≤ epsE * Bbar ^ 2 := by linarith
    exact le_of_mul_le_mul_left this (by norm_num [epsE])
  show Real.sqrt (shapeRhoSq S w 2) ≤ Bbar
  exact (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq hB0)

theorem abs_le_sqrt_add {x y : ℝ} : |x| ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg y))

/-- **`ContSet.modBound` on unit M's `𝔅`, proved** from `modBoundsR2_holds` (bridge and regularity as hypotheses). -/
theorem contSetM_modBound (Bbar : ℝ) : contSetM_modBound_statement Bbar := by
  intro S D I γ θtip Λbar B N hB0 hΛ hreg P hP i
  have hP' := hP
  obtain ⟨⟨_, hV, hL⟩, _, _, hc, hcb⟩ := hP
  obtain ⟨hr, ht, hm⟩ := hreg P hP'
  have hcons : Constraints S D (wAt S D γ θtip P) := by
    refine ⟨?_, ?_, ?_⟩
    · have := hc 0; simpa [cMod, fMod, wAt] using this
    · have := hc 1; simpa [cMod, fMod, wAt] using this
    · have := hc 2; simpa [cMod, fMod, wAt] using this
  have H : ModHyp S D modC eiC e02C B P.2.2.2 (AMod S D γ θtip P 0) (-(AMod S D γ θtip P 1))
      (AMod S D γ θtip P 2) (wAt S D γ θtip P) :=
    { arith := N.arith, num := N.num, spec := N.spec, e0t := N.e0t, e0n := N.e0n, nl := N.nl,
      tipLo := N.tip.1, tipHi := N.tip.2, reg := hr, tip := ht, f3c := N.f3c, cons := hcons, modEq := hm,
      valid := hV, e0box := hcb.e0box, jet16 := hcb.jet16, agmin := N.agmin, ebox := hcb.ebox, numT := N.numT,
      d1core := hcb.d1core }
  have hα := hcb.e0box.1
  obtain ⟨hβ, hab⟩ := modBoundsR2_holds S D B _ _ _ _ _ H hα
  have h := N.arith
  set w := wAt S D γ θtip P
  have hA : (normsOf S w).A ≤ 1e-3 := sqrt_le_milli hV.A
  have hW : (normsOf S w).W1 ≤ 1e-3 := sqrt_le_milli hV.W1
  have hBb : (normsOf S w).B ≤ Bbar := B_le_of_Lam N.tip.2 hB0 hL hΛ
  have hA0 : 0 ≤ (normsOf S w).A := Real.sqrt_nonneg _
  have hW0 : 0 ≤ (normsOf S w).W1 := Real.sqrt_nonneg _
  have hB00 : 0 ≤ (normsOf S w).B := Real.sqrt_nonneg _
  have hQ : Qs (normsOf S w) ≤ (2e-3 + Bbar) ^ 2 := by
    unfold Qs
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hal := abs_nonneg P.2.2.2
  have hF := Fn_mono_hair hal hα
  have hFn0 : 0 ≤ Fn eiC |P.2.2.2| := Fn_nonneg eiC h.CE_FN0_nn h.CE_FN1_nn h.CE_C3_nn hal
  have hb1 : (eiC.BETA0 + eiC.BETA0_dlead + eiC.BETA1 * |P.2.2.2|) * (normsOf S w).A
      ≤ (eiC.BETA0 + eiC.BETA0_dlead + eiC.BETA1 * 2.5e-4) * 1e-3 := by
    have := mul_le_mul_of_nonneg_left hα h.CE_BETA1_nn
    exact mul_le_mul (by linarith) hA hA0 (by linarith [h.CE_BETA0_nn, h.CE_BETA0_dlead_nn, h.CE_BETA1_nn])
  have hb2 := mul_le_mul_of_nonneg_left hQ h.CE_QB_nn
  have hb3 := mul_le_mul_of_nonneg_left hF h.CE_BETAF_nn
  have ha1 : (eiC.CAB0 + eiC.CAB0_dlead + eiC.MAB * |P.2.2.2|) * (normsOf S w).A
      ≤ (eiC.CAB0 + eiC.CAB0_dlead + eiC.MAB * 2.5e-4) * 1e-3 := by
    have := mul_le_mul_of_nonneg_left hα h.CE_MAB_nn
    exact mul_le_mul (by linarith) hA hA0 (by linarith [h.CE_CAB0_nn, h.CE_CAB0_dlead_nn, h.CE_MAB_nn])
  have ha2 := mul_le_mul_of_nonneg_left hQ h.CE_QAB_nn
  have ha3 := mul_le_mul_of_nonneg_left hF h.CE_PHIAB_nn
  have tβ : |AMod S D γ θtip P 2| ≤ cbarBeta Bbar := by unfold cbarBeta; linarith
  have tab : Real.sqrt (AMod S D γ θtip P 0 ^ 2 + (-(AMod S D γ θtip P 1)) ^ 2) ≤ cbarAB Bbar := by
    unfold cbarAB; linarith
  fin_cases i
  · exact (abs_le_sqrt_add.trans tab).trans (le_max_right _ _)
  · show |AMod S D γ θtip P 1| ≤ cbarM Bbar
    have e : |AMod S D γ θtip P 1| = |-(AMod S D γ θtip P 1)| := (abs_neg _).symm
    rw [e]
    have : |-(AMod S D γ θtip P 1)| ≤ Real.sqrt ((-(AMod S D γ θtip P 1)) ^ 2 + AMod S D γ θtip P 0 ^ 2) :=
      abs_le_sqrt_add
    rw [add_comm] at this
    exact (this.trans tab).trans (le_max_right _ _)
  · exact tβ.trans (le_max_left _ _)

#print BmodM
#print CoreBoxes
#print ModNum
#print cbarM
#print bridgeM_statement
#print subM_statement
#print contSetM_modBound_statement

/-- info: 'CWFlow.Hairclip.ModM.alphaBound_M' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms alphaBound_M

/-- info: 'CWFlow.Hairclip.ModM.contSetM_modBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contSetM_modBound

end CWFlow.Hairclip.ModM
