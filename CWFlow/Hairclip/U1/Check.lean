import CWFlow.Hairclip.U1.GraphStatement
import CWFlow.Hairclip.U1.ModStatement
import CWFlow.Hairclip.U1.U1Statement

/-!
# WP-19-S: sanity checks of the definitions (no statement of the package is proved here)

* `slowBreaksPos` has the 21 breakpoints of `c4fun.py` (the list itself is compared with the Python modules by
  `writeup/lean_wp/WP19S/tools/check_breaks.py`, log `logs/check_breaks.log`); `slowPieces` has 21 pieces.
* `BU1` is even and contains the corners of `ζ`, `χ` and the breakpoints of `ψ̂₃, ĥ₂` (U1:162).
* `SlowData5` is satisfiable (`zeroSlow5`), so its fields are not contradictory.
-/

open Set
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.U1

open Step3

theorem slowBreaksPos_length : slowBreaksPos.length = 21 := rfl

theorem slowPieces_length : slowPieces.length = 21 := rfl

/-- `B` is even (U1:162, "even"). -/
theorem neg_mem_BU1 {S : Shrinker} {x : ℝ} (h : x ∈ BU1 S) : -x ∈ BU1 S := by
  unfold BU1 at *
  simp only [List.mem_toFinset, List.mem_append, List.mem_map] at *
  rcases h with h | ⟨y, hy, rfl⟩
  · exact Or.inr ⟨x, h, rfl⟩
  · left; simpa using hy

/-- The corners of `ζ` and of `χ`, and the extension point `28`, are in `B`. -/
theorem corners_mem_BU1 (S : Shrinker) :
    xIR0 ∈ BU1 S ∧ xIR1 ∈ BU1 S ∧ xOR0 ∈ BU1 S ∧ xOR1 ∈ BU1 S ∧ S.xChi0 ∈ BU1 S ∧ S.xChi1 ∈ BU1 S ∧
      (28 : ℝ) ∈ BU1 S ∧ (0 : ℝ) ∈ BU1 S := by
  unfold BU1 BU1pos slowBreaksPos
  simp

/-- **Non-vacuity of `SlowData5`**: the zero data. -/
def zeroSlow5 : SlowData5 where
  psi3 := 0
  h2 := 0
  lamt := 0
  f3 := 0
  psi3_contDiff := contDiff_const
  h2_contDiff := contDiff_const
  psi3_even := fun _ => rfl
  h2_even := fun _ => rfl
  psi3_piece := fun _ _ => ⟨univ, 0, isOpen_univ, subset_univ _, contDiffOn_const, fun _ _ => rfl⟩
  h2_piece := fun _ _ => ⟨univ, 0, isOpen_univ, subset_univ _, contDiffOn_const, fun _ _ => rfl⟩

/-- info: 'CWFlow.Hairclip.U1.neg_mem_BU1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms neg_mem_BU1

/-- info: 'CWFlow.Hairclip.U1.corners_mem_BU1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms corners_mem_BU1

set_option pp.parens true in
#print SlowData5

set_option pp.parens true in
#print BU1pos

end CWFlow.Hairclip.U1
