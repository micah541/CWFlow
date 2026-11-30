import CWFlow.Hairclip.ModM.Pieces
import CWFlow.Hairclip.Cells.Table

/-!
# Unit M stage 1: bridges to the consumers

* `beta_cells` (**`Cells.TrajHyp.alpha_ode`**, R_WP22 D-2): the closure form of `|β|` (`modBoundsR2`) with
  `A ≤ √Λ` and `(A + W₁ + B)² ≤ qblSup·Λ` (`Exports.qbl_le`) gives `|β| ≤ AEq.ac.beta |α| Λ`, the bound that
  `Cells.alpha_ode_of_modulation` consumes. D-3: proved against the `eiC` literals; the `Cells.Table` literals are
  `≥` them (checked here by `norm_num`).
* `E02S.E0_mod_statement`, `E02S.E2_mod_statement` (**E0 / E2 blocks**): unchanged interface statements; their proof
  from `modFine` + `Num.Mod` (E0 lemma (i)–(v), M3) is stage-1 work not done here (report §5).
* **`U1P.ContSet.modBound`**: **superseded** by `ContSetM.lean` (review M-6: the statement below is a schema, false for
  free `cbar`, e.g. `cbar = 0`; kept unchanged, unused). `contSet_modBound_statement` states the reduction (at a parameter `P ∈ 𝔅_mod ∩
  {c_j = 0}`, the triple `AMod P` satisfies `ModEq` for the state `(α(P), w(P))`, design §9); not proved (needs U-1
  `w_eq` at fixed `P`; and the `F_n` field covers `|α| ≤ 2.5·10⁻⁴` only, against `ContSet.alphaBound = 5·10⁻⁴`,
  finding F-U, report §3).
-/

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.Cells

/-- D-3 and the copies: the `Cells.Table` literals dominate the `eiC` / `modC` ones. -/
theorem cells_literals :
    eiC.BETA0 + eiC.BETA0_dlead ≤ ((AEq.beta0lead + AEq.beta0dlead : ℚ) : ℝ) ∧ eiC.BETA1 ≤ ((AEq.beta1 : ℚ) : ℝ) ∧
      eiC.BETAF ≤ ((AEq.betaF : ℚ) : ℝ) ∧ eiC.QB ≤ ((AEq.qb : ℚ) : ℝ) ∧ modC.qblSup = ((AEq.qblSup : ℚ) : ℝ) ∧
      modC.stripBR2 = ((AEq.strip : ℚ) : ℝ) ∧ eiC.FN0 ≤ ((AEq.fn0 : ℚ) : ℝ) ∧ eiC.FN1 ≤ ((AEq.fn1 : ℚ) : ℝ) ∧
      eiC.C3 ≤ ((AEq.fn2 : ℚ) : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [eiC, modC, AEq.beta0lead, AEq.beta0dlead, AEq.beta1, AEq.betaF, AEq.qb, AEq.qblSup, AEq.strip,
      AEq.fn0, AEq.fn1, AEq.fn2]

/-- **Bridge to `Cells.TrajHyp.alpha_ode`**: the closure-form `β` bound in the `AEq.ac` constants. -/
theorem beta_cells {β al A Q Λ : ℝ} (hβ : |β| ≤ (eiC.BETA0 + eiC.BETA0_dlead + eiC.BETA1 * al) * A + eiC.QB * Q
      + eiC.BETAF * Fn eiC al + modC.stripBR2)
    (hal : 0 ≤ al) (hA : 0 ≤ A) (hAL : A ≤ Real.sqrt Λ) (hQ : Q ≤ modC.qblSup * Λ) (hQ0 : 0 ≤ Q) :
    |β| ≤ AEq.ac.beta al Λ := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := cells_literals
  have h := modArith_hair
  have hb0 : 0 ≤ eiC.BETA0 + eiC.BETA0_dlead + eiC.BETA1 * al :=
    add_nonneg (add_nonneg h.CE_BETA0_nn h.CE_BETA0_dlead_nn) (mul_nonneg h.CE_BETA1_nn hal)
  have hsq : 0 ≤ Real.sqrt Λ := Real.sqrt_nonneg _
  have t1 : (eiC.BETA0 + eiC.BETA0_dlead + eiC.BETA1 * al) * A
      ≤ (((AEq.beta0lead + AEq.beta0dlead : ℚ) : ℝ) + (AEq.beta1 : ℝ) * al) * Real.sqrt Λ := by
    have := mul_le_mul_of_nonneg_right c2 hal
    exact mul_le_mul (by linarith) hAL hA (by linarith)
  have hFn0 : 0 ≤ Fn eiC al := Fn_nonneg eiC h.CE_FN0_nn h.CE_FN1_nn h.CE_C3_nn hal
  have hFn : Fn eiC al ≤ AEq.ac.Fn al := by
    unfold Fn AlphaEq.Fn
    have a1 := mul_le_mul_of_nonneg_right c7 hal
    have a2 := mul_le_mul_of_nonneg_right c8 (sq_nonneg al)
    have a3 := mul_le_mul_of_nonneg_right c9 (pow_nonneg hal 3)
    simp only [AEq.ac]
    linarith
  have t2 : eiC.BETAF * Fn eiC al ≤ (AEq.betaF : ℝ) * AEq.ac.Fn al :=
    mul_le_mul c3 hFn hFn0 (h.CE_BETAF_nn.trans c3)
  have t3 : eiC.QB * Q ≤ ((AEq.qb * AEq.qblSup : ℚ) : ℝ) * Λ := by
    have := mul_le_mul c4 hQ hQ0 (h.CE_QB_nn.trans c4)
    rw [c5] at this
    push_cast; linarith
  unfold AlphaEq.beta
  simp only [AEq.ac] at t2 ⊢
  push_cast at t1 t3 ⊢
  rw [c6] at hβ
  linarith

/-- **Bridge statement to `U1P.ContSet.modBound`** (not proved; report §5): every state of the closure box satisfies
`|a|, |b|, |β| ≤ cbar` for the explicit `cbar` of the closure form at `A, W₁ ≤ 10⁻³`, `B ≤ B̄`, `|α| ≤ α_max`. -/
def contSet_modBound_statement (cbar Bbar amax : ℝ) : Prop :=
  ∀ (S : Shrinker) (D : Step3.SlowData) (B : Finset ℝ) (α a b β : ℝ) (w : ℝ → ℝ),
    ModHyp S D modC eiC e02C B α a b β w → |α| ≤ amax → (normsOf S w).B ≤ Bbar →
      |a| ≤ cbar ∧ |b| ≤ cbar ∧ |β| ≤ cbar

end CWFlow.Hairclip.ModM
