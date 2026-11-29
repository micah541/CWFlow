import CWFlow.Hairclip.Cells.Table

/-!
# WP-22-S: the two cell tables are consistent (kernel-decided)

`tableCheck` (`Cells/Defs.lean`) is a `Bool` computation in `ℚ` over the finitely many numbers of a table (the
certified cell boxes and rate bounds, the anchor certificate, and the Lean barrier values). `decide +kernel` evaluates
it in the kernel (`decide +kernel`; no compiled evaluation, standard axioms only).

What this does **not** check: the certificates themselves (that `U` bounds the verifier's right-hand side on each
cell, `Cells/Statement.lean` `CellsCert`); those are hypotheses with certificate tags (`Cells/Table.lean`).
-/

namespace CWFlow.Hairclip.Cells

/-- The table `α₁ = 1.5·10⁻⁴` (10 steps, one per certified march cell; tail anchor). -/
theorem tableCheck_A15 : A15.table.tableCheck = true := by decide +kernel

/-- The table `α₁ = 1.25·10⁻⁴` (9 steps, one per certified march cell; tail anchor). -/
theorem tableCheck_A125 : A125.table.tableCheck = true := by decide +kernel

/-- info: 'CWFlow.Hairclip.Cells.tableCheck_A15' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms tableCheck_A15

/-- info: 'CWFlow.Hairclip.Cells.tableCheck_A125' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms tableCheck_A125

end CWFlow.Hairclip.Cells
