import CWFlow.Hairclip.Cells.Table
import CWFlow.Hairclip.E02S.Const

/-!
# WP20P (review R_WP20S2 F-3, X-1): one convention for `λ̃`, the exact certificate double

`E02C.LAMTabs` is the exact binary double `576805778605229·2⁻⁵¹ = 0.256153222457746299056680072681047022342681884765625`
(`e2_consts.json` `a_LAMT`), and the cell table's `AEq.lamtRes` is the same double with the sign of `λ̃`. So the
`NumSpectral.lamt` link `D.lamt = −LAMTabs` and the cell link `D.lamt = lamtRes` hold together.

Note: `Cells/E02SLink.lean` (not edited here) proves `LAMTabs_eq : e02C.LAMTabs = 0.2561532224577463 := rfl` against
the old 16-digit literal; that proof no longer holds and that file must be updated by its owner (its
`neg_LAMTabs_le` and `lamtRes_near_LAMTabs` follow from `lamtRes_eq_neg_LAMTabs` below).
-/

namespace CWFlow.Hairclip.E02S

theorem LAMTabs_eq_exact : e02C.LAMTabs = 0.256153222457746299056680072681047022342681884765625 := rfl

/-- **`lamtRes = −LAMTabs`** (exact equality of rationals). -/
theorem lamtRes_eq_neg_LAMTabs : ((Cells.AEq.lamtRes : ℚ) : ℝ) = -e02C.LAMTabs := by
  rw [LAMTabs_eq_exact]; simp only [Cells.AEq.lamtRes]; push_cast; norm_num

/-- The `E02S` value of `λ̃` lies on the safe side of the verifier's `LAMT` (`−LAMTabs ≤ −lamtAbs`). -/
theorem neg_LAMTabs_le_lamtAbs : -e02C.LAMTabs ≤ -((Cells.AEq.lamtAbs : ℚ) : ℝ) := by
  rw [LAMTabs_eq_exact]; simp only [Cells.AEq.lamtAbs]; push_cast; norm_num

/-- info: 'CWFlow.Hairclip.E02S.lamtRes_eq_neg_LAMTabs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms lamtRes_eq_neg_LAMTabs

/-- info: 'CWFlow.Hairclip.E02S.neg_LAMTabs_le_lamtAbs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms neg_LAMTabs_le_lamtAbs

end CWFlow.Hairclip.E02S
