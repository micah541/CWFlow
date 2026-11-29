import CWFlow.Hairclip.Cells.TableCheck
import CWFlow.Hairclip.Cells.Statement

/-!
# WP-22-S, sanity: the hypotheses of `cells_B1_statement` are jointly satisfiable (non-vacuity)

A toy right-hand side `totS(a, x) = −F₀ − Lyap(x)` satisfies every cell certificate of both production tables and
joint scaling, and the constant trajectory `Λ = 0, α = 0, x = 0, φ ≡ s = 1` satisfies `TrajHyp` (with `C′ = 0`,
`S′ = s`). So `cells_B1_statement T` is not vacuous for the production tables. (The toy is not the verifier's
right-hand side; it only shows that the hypothesis family is consistent.)
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Cells

/-- Toy right-hand side. -/
def toyTot (F0 : ℝ) : Rhs := fun _ x => -F0 - lyap x

theorem toy_march {F0 : ℝ} {c : Cell} (hU : (-1 : ℚ) ≤ c.U) : MarchCellBound (toyTot F0) F0 c := by
  intro a x _ _ _ _ _
  have hL : 0 ≤ lyap x := lyap_nonneg
  have hU' : (-1 : ℝ) ≤ c.U := by exact_mod_cast hU
  simp only [toyTot]
  nlinarith

theorem toy_anchor {F0 : ℝ} {t : Tail} (hF : 0 ≤ F0) (hU : (-1 : ℚ) ≤ t.Us) : AnchorBound (toyTot F0) t := by
  intro a x _ _ _ _ _
  have hL : 0 ≤ lyap x := lyap_nonneg
  have hU' : (-1 : ℝ) ≤ t.Us := by exact_mod_cast hU
  simp only [toyTot]
  nlinarith

theorem toy_joint {F0 : ℝ} (hF : 0 ≤ F0) : JointScaling (toyTot F0) := by
  intro l a x hl hl1 _ _
  simp only [toyTot, lyap_smul]
  have hl2 : l ^ 2 ≤ 1 := by nlinarith
  nlinarith

/-- Every march cell rate bound is `≥ −1` (here all are positive). -/
def stepsUge (T : Table) : Bool := T.steps.all fun s => decide ((-1 : ℚ) ≤ s.cell.U)

theorem toy_cells (T : Table) (h1 : stepsUge T = true) (h2 : (-1 : ℚ) ≤ T.tail.Us) (hF : (0 : ℚ) ≤ T.F0) :
    CellsCert (toyTot (T.F0 : ℝ)) T where
  march := fun s hs => toy_march (by
    have := List.all_eq_true.1 h1 s hs
    simpa using this)
  anchor := toy_anchor (by exact_mod_cast hF) h2

/-- The zero state. -/
def zeroState : VState := ⟨0, 0, 0, 0, 0, 0⟩

/-- Toy trajectory: `Λ = 0`, `α = 0`, `x = 0`, `φ ≡ 1`. -/
def toyTraj : Traj := ⟨fun _ => 0, fun _ => 0, fun _ => zeroState, fun _ => 1⟩

theorem toy_traj (T : Table) (hC : (0 : ℚ) ≤ T.twoC) (hL : (0 : ℚ) ≤ T.Ly1) (ha : (0 : ℚ) ≤ T.alpha1) :
    TrajHyp T (toyTot (T.F0 : ℝ)) 0 1 1 0 1 toyTraj where
  le := zero_le_one
  lyap_eq := fun _ _ => by simp [toyTraj, zeroState, lyap]
  x_nonneg := fun _ _ => by simp [toyTraj, zeroState, VState.Nonneg]
  Λ_cont := continuousOn_const
  al_cont := continuousOn_const
  G_int := by simp only [toyTraj]; exact intervalIntegrable_const
  φ_nonneg := fun _ _ => by simp [toyTraj]
  φ_int := by simp only [toyTraj]; exact intervalIntegrable_const
  flux_win := fun σ' τ _ _ _ => by simp [toyTraj]
  s_pos := one_pos
  Sp_le := le_rfl
  Cp_nonneg := le_rfl
  Cp_le := by simp only [mul_zero]; exact_mod_cast hC
  energy := fun t₀ t _ _ _ => by
    have h0 : (fun u => toyTot (T.F0 : ℝ) |toyTraj.al u| (toyTraj.x u) + (T.F0 : ℝ) - 1 + toyTraj.φ u) =
        fun _ => (0 : ℝ) := by
      funext u; simp [toyTot, toyTraj, zeroState, lyap]
    rw [h0]; simp [toyTraj]
  alpha_ode := fun _ _ h => absurd rfl h
  init_L := by simp only [toyTraj]; exact_mod_cast hL
  init_al := by simp only [toyTraj, abs_zero]; exact_mod_cast ha

/-- The hypotheses of `cells_B1_statement A15.table` hold for the toy data. -/
example : A15.table.tableCheck = true ∧ CellsCert (toyTot (A15.table.F0 : ℝ)) A15.table ∧
    JointScaling (toyTot (A15.table.F0 : ℝ)) ∧
    TrajHyp A15.table (toyTot (A15.table.F0 : ℝ)) 0 1 1 0 1 toyTraj :=
  ⟨tableCheck_A15, toy_cells _ (by decide +kernel) (by decide +kernel) (by decide +kernel),
    toy_joint (by exact_mod_cast (show (0 : ℚ) ≤ A15.table.F0 by decide +kernel)),
    toy_traj _ (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- The same for `A125.table`. -/
example : A125.table.tableCheck = true ∧ CellsCert (toyTot (A125.table.F0 : ℝ)) A125.table ∧
    JointScaling (toyTot (A125.table.F0 : ℝ)) ∧
    TrajHyp A125.table (toyTot (A125.table.F0 : ℝ)) 0 1 1 0 1 toyTraj :=
  ⟨tableCheck_A125, toy_cells _ (by decide +kernel) (by decide +kernel) (by decide +kernel),
    toy_joint (by exact_mod_cast (show (0 : ℚ) ≤ A125.table.F0 by decide +kernel)),
    toy_traj _ (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- info: 'CWFlow.Hairclip.Cells.toy_traj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms toy_traj

end CWFlow.Hairclip.Cells
