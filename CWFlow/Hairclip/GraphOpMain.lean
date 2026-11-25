import CWFlow.Hairclip.GraphOpAssemble
import CWFlow.Hairclip.GraphOpKss
import CWFlow.Hairclip.GraphOpReparam

/-!
# WP-16: the graph equation and the `w`-equation (joined)

`graphEquation : graphEquation_statement` and `wEquation : wEquation_statement`, from
`graphGeom` (`GraphOpKss.lean`), `kssNu_reparam` (`GraphOpReparam.lean`), WP-14's `rescaledFrame` and the algebra of
`GraphOpAlgebra.lean`. The only hypothesis not proved here is the normal-graph chart at `(τ, x)`,
`NormalGraphChartAt` (inside the statements), which is WP-15's conclusion.
-/

namespace CWFlow.Hairclip

namespace GraphOp

/-- **The graph equation** over `S₁` along a rescaled curve diffusion flow (`EI_SPEC.md` §2.1). -/
theorem graphEquation : graphEquation_statement := graphEquation_of graphGeom kssNu_reparam

/-- **WP-16: the `w`-equation** `w_τ = Lw + Φ_F + N(w) + M` (`ei_lemma_v4c_v44.tex:64`). -/
theorem wEquation : wEquation_statement := wEquation_of graphEquation

/-- info: 'CWFlow.Hairclip.GraphOp.wEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wEquation

/-- info: 'CWFlow.Hairclip.GraphOp.graphEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms graphEquation

/-- info: 'CWFlow.Hairclip.GraphOp.NAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NAt_eq

/-- info: 'CWFlow.Hairclip.GraphOp.Fgr_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Fgr_zero

/-- info: 'CWFlow.Hairclip.GraphOp.d300_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms d300_eq

end GraphOp

end CWFlow.Hairclip
