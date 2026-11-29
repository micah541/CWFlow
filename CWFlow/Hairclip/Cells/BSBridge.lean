import CWFlow.Hairclip.Cells.Statement
import CWFlow.Hairclip.Cells.Table
import CWFlow.Hairclip.EIS.Defs
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# WP-22-S, bridge: the cell barriers as the B1 members of `BS` and as WP-10's `first_touch`

`BSMembers.lean` leaves the B1 barriers abstract (`BSConsts.alphaBar`, `BSConsts.Lbar`, `BSConsts.twoC`). Here they
are instantiated by a cell table (`bsConsts`), the verifier's state of a remainder `w` is identified
(`stateOf`, `lyap_stateOf`: `Lyap(x) = Λ`), and the field `first_touch` of WP-10's `BootstrapHyp` is reduced to
`cells_B1_statement` plus the trajectory obligation `TrajObligation` ("the members other than B1(a,b) on `[τ₁, σ]`
give the trajectory hypotheses on `[τ₁, σ]`": U-1, E_I, E0/E2, flux, modulation; WP-19/20/21/24/28).

`bootstrap_v44.tex:46, 100–102`: B1(a,b) are re-derived on `[τ₁, σ]` by first touch "from the other members only".
-/

open Set Real MeasureTheory

noncomputable section

namespace CWFlow.Hairclip.Cells

open CWFlow.Hairclip.Step3

/-- The verifier's state of the norms `(A, W₁, B, W₃, D₄, V₀, …, V₄)`: the six independent variables. -/
def stateOf (N : EIS.EINorms) : VState := ⟨N.A, N.B, N.D4, N.V0, N.V2, N.V4⟩

theorem stateOf_nonneg (S : Shrinker) (w : ℝ → ℝ) : (stateOf (EIS.normsOf S w)).Nonneg :=
  ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _, Real.sqrt_nonneg _, Real.sqrt_nonneg _, Real.sqrt_nonneg _,
    Real.sqrt_nonneg _⟩

/-- **`Lyap(x(w)) = Λ(w)`**: the verifier's `Lyap = A² + εB² + μ(V₀² + ε_I V₂²)` of the true norms is WP-8's `Λ`. -/
theorem lyap_stateOf (S : Shrinker) (hσ : S.sigmaTip ≤ 32) (w : ℝ → ℝ) :
    lyap (stateOf (EIS.normsOf S w)) = Lam S w := by
  simp only [lyap, stateOf, EIS.normsOf, Lam, energyE, energyEI, epsQ, muQ, epsIQ, epsE, muL, epsI]
  unfold shapeRhoSq
  rw [Real.sq_sqrt (normRhoSq_nonneg S hσ _), Real.sq_sqrt (normRhoSq_nonneg S hσ _),
    Real.sq_sqrt (VSq_nonneg w 0), Real.sq_sqrt (VSq_nonneg w 2)]
  push_cast
  ring

/-- The `BSConsts` with the B1 barriers of a cell table (march starts at `τ₁`); the other constants from `K`. -/
def bsConsts (T : Table) (τ₁ : ℝ) (K : BSConsts) : BSConsts :=
  { K with alphaBar := T.abar τ₁, Lbar := T.Lbar τ₁, twoC := (T.twoC : ℝ) }

/-- The comparison trajectory of the bootstrap data: `Λ(τ)`, `α(τ)`, the norms of `w(τ)`, and a flux remainder `φ`. -/
def trajOf (S : Shrinker) (D : SlowData) (B : BSData) (φ : ℝ → ℝ) : Traj where
  Λ := fun τ => LamOf S D (B.alpha τ) (B.uAt τ)
  al := B.alpha
  x := fun τ => stateOf (EIS.normsOf S (B.w D τ))
  φ := φ

/-- All members of `BS` except B1(a,b) at `τ` (WP-10's `Others`). -/
def MemOthers (S : Shrinker) (D : SlowData) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (K : BSConsts) (τ : ℝ) : Prop :=
  MemReg S γ θ₀ B τ ∧ MemScalar S D γ B K τ ∧ MemLate B K τ

/-- **The trajectory obligation** (for WP-19/20/21/24/28): whenever the members other than B1(a,b) hold on
`[τ₁, σ]`, `σ < τ_mod`, the trajectory hypotheses of the table hold on `[τ₁, σ]` for some flux remainder `φ`, slack
`s`, and window constants `C′, S′`. Only for `σ ≥ τ₁` (review R_WP22 F-1: for `σ < τ₁` the conclusion contains
`τ₁ ≤ σ`, so the unrestricted form was unsatisfiable). -/
def TrajObligation (S : Shrinker) (D : SlowData) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (K : BSConsts)
    (τmod : WithTop ℝ) (T : Table) (totS : Rhs) : Prop :=
  ∀ σ : ℝ, B.τ₁ ≤ σ → (σ : WithTop ℝ) < τmod →
    (∀ τ ∈ Icc B.τ₁ σ, MemOthers S D γ θ₀ B (bsConsts T B.τ₁ K) τ) →
    ∃ (φ : ℝ → ℝ) (s Cp Sp : ℝ), TrajHyp T totS B.τ₁ σ s Cp Sp (trajOf S D B φ)

/-- **First touch for the bootstrap** (WP-10's `BootstrapHyp.first_touch`, Step3 form): cells ⇒ B1, the table
check, the certificates and the trajectory obligation give B1(a,b) on `[τ₁, σ]` whenever the other members hold
there. -/
theorem firstTouch_of_cells {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts}
    {τmod : WithTop ℝ} {T : Table} {totS : Rhs} (hB1 : cells_B1_statement T) (hT : T.tableCheck = true)
    (hC : CellsCert totS T) (hJ : JointScaling totS) (hO : TrajObligation S D γ θ₀ B K τmod T totS)
    (σ : ℝ) (hσ : (σ : WithTop ℝ) < τmod)
    (hoth : ∀ τ ∈ Icc B.τ₁ σ, MemOthers S D γ θ₀ B (bsConsts T B.τ₁ K) τ) :
    ∀ τ ∈ Icc B.τ₁ σ, MemNoGap S D B (bsConsts T B.τ₁ K) τ := by
  intro τ hτ
  have h1σ : B.τ₁ ≤ σ := hτ.1.trans hτ.2
  obtain ⟨φ, s, Cp, Sp, h⟩ := hO σ h1σ hσ hoth
  obtain ⟨ha, hb⟩ := hB1 hT totS hC hJ B.τ₁ σ s Cp Sp _ h τ hτ
  exact ⟨ha, B1b_twoC h.Cp_le hb⟩

/-! ### R-3: the `α`-equation link and the hand-off source of `init_L`, `init_al` -/

/-- `λ̃_res ≤ −|λ̃|_verifier`: the residual `λ̃ = −0.2561532224577463` is more negative than the verifier's typed
`LAMT = −0.2561532` (`e2_consts.json` `a_LAMT`: difference `2.2458·10⁻⁸`). -/
theorem lamtRes_le : (AEq.lamtRes : ℝ) ≤ -(AEq.lamtAbs : ℝ) := by
  have : AEq.lamtRes ≤ -AEq.lamtAbs := by decide +kernel
  exact_mod_cast this

/-- **From the modulation equation to `TrajHyp.alpha_ode`** (R-3). If `α′ = λ̃α + β` (one-sided at `τ`) with
`λ̃ ≤ −|λ̃|_verifier` (for `SlowData` `D`: the link `D.lamt ≤ −lamtAbs`, e.g. `D.lamt = lamtRes`, `lamtRes_le`) and
`|β| ≤ bnd`, then `|α|` has a right derivative `≤ −|λ̃|_verifier |α| + bnd` wherever `α ≠ 0`. With
`bnd = T.ac.beta |α| Λ` this is the field `alpha_ode`. -/
theorem alpha_ode_of_modulation {α : ℝ → ℝ} {lamt βv bnd lamtAbs τ : ℝ} (hlink : lamt ≤ -lamtAbs)
    (hd : HasDerivWithinAt α (lamt * α τ + βv) (Ici τ) τ) (h0 : α τ ≠ 0) (hb : |βv| ≤ bnd) :
    ∃ d : ℝ, HasDerivWithinAt (fun t => |α t|) d (Ici τ) τ ∧ d ≤ -lamtAbs * |α τ| + bnd := by
  have hbv := abs_le.1 hb
  rcases h0.lt_or_gt with hneg | hpos
  · refine ⟨-1 * (lamt * α τ + βv), (hasDerivAt_abs_neg hneg).comp_hasDerivWithinAt τ hd, ?_⟩
    rw [abs_of_neg hneg]
    nlinarith
  · refine ⟨1 * (lamt * α τ + βv), (hasDerivAt_abs_pos hpos).comp_hasDerivWithinAt τ hd, ?_⟩
    rw [abs_of_pos hpos]
    nlinarith

/-- (H1) of step 4, `|α(τ₁)|`: base value `alpha_abs_max` of the 16 hand-off points; the final bound with the `Ȳ`
correction (`C_α Ȳ ≤ 7.3·10⁻¹³`) is `≤ 1.1739·10⁻⁴` (`step4/STEP4_RESULT.md:31`; `p2/out/h1slab/summary.json`, pinned
in `FINAL_manifest.json`). This is the source of `TrajHyp.init_al` (with `handoff_fits`).
  @cert file=s1spec/step4/p2/out/h1slab/summary.json key=alpha_abs_max raw=0.00011738738414036986 lit=1.1739e-4 dir=up kind=d -/
def handoffAlpha : ℚ := 1.1739e-4

/-- (H1) of step 4, `√Λ(τ₁)`: base value `sup_sqrtLam_base` of the 16 hand-off points; the final bound with the
`Ȳ` correction is `≤ 2.29·10⁻⁸` (`STEP4_RESULT.md:32`, `t9h/clam.py`: holds for `Ȳ ≤ 1.12·10⁻⁹`, certified
`Ȳ = 10⁻¹²`). Source of `TrajHyp.init_L` (with `handoff_fits`).
  @cert file=s1spec/step4/p2/out/h1slab/summary.json key=sup_sqrtLam_base raw=2.2812787365061243e-08 lit=2.29e-8 dir=up kind=d -/
def handoffSqrtL : ℚ := 2.29e-8

/-- The hand-off bounds fit both tables (certified values). Note (review R_WP22 D-1): the Lean hand-off structure
`HandOffWith` states `|α(τ₁)| ≤ 1.5·10⁻⁴` (`HandOff.lean`), which feeds only the A15 table; A125 needs a hand-off
field `≤ 1.25·10⁻⁴` (certified `1.1739·10⁻⁴`, this lemma) — owed to WP-28. The hand-off bounds fit both tables: `|α(τ₁)| ≤ 1.1739·10⁻⁴ ≤ α₁` and `Λ(τ₁) ≤ (2.29·10⁻⁸)² ≤ Ly₁`. -/
theorem handoff_fits :
    handoffAlpha ≤ A15.table.alpha1 ∧ handoffSqrtL ^ 2 ≤ A15.table.Ly1 ∧
      handoffAlpha ≤ A125.table.alpha1 ∧ handoffSqrtL ^ 2 ≤ A125.table.Ly1 := by
  decide +kernel

/-- info: 'CWFlow.Hairclip.Cells.firstTouch_of_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms firstTouch_of_cells

/-- info: 'CWFlow.Hairclip.Cells.lamtRes_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms lamtRes_le

/-- info: 'CWFlow.Hairclip.Cells.handoff_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms handoff_fits

/-- info: 'CWFlow.Hairclip.Cells.alpha_ode_of_modulation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms alpha_ode_of_modulation

/-- info: 'CWFlow.Hairclip.Cells.lyap_stateOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms lyap_stateOf

end CWFlow.Hairclip.Cells
