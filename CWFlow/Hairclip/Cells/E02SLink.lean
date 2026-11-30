import CWFlow.Hairclip.Cells.Table
import CWFlow.Hairclip.E02S.Const
import CWFlow.Hairclip.E02S.LamtLink

/-!
# WP-22: links of the cell table's α-equation constants to `EIS.eiC` and `E02S.e02C`

Review R_WP22 D-3 and X-1.

* D-3: the eight shared α-equation literals of `Cells/Table.lean` are now generated as `max(own, eiC)`; here the
  inequalities `eiC ≤ AEq` (equalities after the alignment) are proved, so a bound proved with the `eiC` literals
  transfers to `AEq.ac`.
* X-1: since WP20P (review R_WP20S2 F-3) `E02S` uses `LAMTabs` = the exact certificate double
  `0.256153222457746299056680072681047022342681884765625` (`NumSpectral.lamt : D.lamt = −LAMTabs`), and the cell
  table `lamtRes` is the same double: `lamtRes = −LAMTabs` exactly (`E02S.lamtRes_eq_neg_LAMTabs`), and
  `−LAMTabs ≤ −lamtAbs`, so the link `D.lamt ≤ −lamtAbs` of `alpha_ode_of_modulation` holds for the `E02S` form too.
  (WP20Q: `LAMTabs_eq` restated with the exact literal, the old 16-digit `rfl` being false; the two theorems below
  are unchanged in statement and now derived from `E02S/LamtLink.lean`.)

This file depends on `E02S/Const.lean` (being edited by WP-20); only this file must be recompiled when it changes.
-/

namespace CWFlow.Hairclip.Cells

theorem LAMTabs_eq : E02S.e02C.LAMTabs = 0.256153222457746299056680072681047022342681884765625 :=
  E02S.LAMTabs_eq_exact

/-- `−LAMTabs ≤ −lamtAbs`: the `E02S` value of `λ̃` satisfies the link of `alpha_ode_of_modulation`. -/
theorem neg_LAMTabs_le : -E02S.e02C.LAMTabs ≤ -(AEq.lamtAbs : ℝ) :=
  E02S.neg_LAMTabs_le_lamtAbs

/-- `lamtRes` and `−LAMTabs` are `≤ 10⁻¹⁸` apart (in fact equal: `E02S.lamtRes_eq_neg_LAMTabs`). -/
theorem lamtRes_near_LAMTabs : |(AEq.lamtRes : ℝ) + E02S.e02C.LAMTabs| ≤ 1e-18 := by
  rw [E02S.lamtRes_eq_neg_LAMTabs]; norm_num

/-- D-3: every shared `eiC` literal is `≤` the cell-table literal (here: equal). -/
theorem eiC_le_AEq :
    EIS.eiC.BETA0 ≤ (AEq.beta0lead : ℝ) ∧ EIS.eiC.BETA0_dlead ≤ (AEq.beta0dlead : ℝ) ∧
    EIS.eiC.BETA1 ≤ (AEq.beta1 : ℝ) ∧ EIS.eiC.BETAF ≤ (AEq.betaF : ℝ) ∧ EIS.eiC.FN0 ≤ (AEq.fn0 : ℝ) ∧
    EIS.eiC.FN1 ≤ (AEq.fn1 : ℝ) ∧ EIS.eiC.C3 ≤ (AEq.fn2 : ℝ) ∧ EIS.eiC.QB ≤ (AEq.qb : ℝ) := by
  have e1 : EIS.eiC.BETA0 = 0.0024397688740427663 := rfl
  have e2 : EIS.eiC.BETA0_dlead = 7.100283929173144e-10 := rfl
  have e3 : EIS.eiC.BETA1 = 66.52383270616748 := rfl
  have e4 : EIS.eiC.BETAF = 0.6565275306344319 := rfl
  have e5 : EIS.eiC.FN0 = 7.932501281596601e-7 := rfl
  have e6 : EIS.eiC.FN1 = 2.7693212788311077e-6 := rfl
  have e7 : EIS.eiC.C3 = 12.104385241866114 := rfl
  have e8 : EIS.eiC.QB = 5.526373957889095 := rfl
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  simp only [AEq.beta0lead, AEq.beta0dlead, AEq.beta1, AEq.betaF, AEq.fn0, AEq.fn1, AEq.fn2, AEq.qb]
  norm_num

/-- info: 'CWFlow.Hairclip.Cells.eiC_le_AEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms eiC_le_AEq

/-- info: 'CWFlow.Hairclip.Cells.lamtRes_near_LAMTabs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms lamtRes_near_LAMTabs

/-- info: 'CWFlow.Hairclip.Cells.neg_LAMTabs_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms neg_LAMTabs_le

end CWFlow.Hairclip.Cells
