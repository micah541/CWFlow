import CWFlow.Curve.Energy
import CWFlow.Curve.EndgameScale
import CWFlow.Curve.EndgameTurn
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Hair clip programme: the light prelude (WP-0)

`writeup/lean_plan/PLAN.md` §1, rule R1. Every light file of `CWFlow/Hairclip/` imports this file (and other light
`Hairclip` files) only. The import set is fixed here once:

* `CWFlow.Curve.{Energy, EndgameScale, EndgameTurn}`: the curve diffusion equation in coordinates
  (`IsCDF I γ` for `γ : ℝ × ℝ → ℂ`), `curv`, `bendingEnergy`, the energy inequality (T5), the endgame's scale and
  turning lemmas. All Mathlib-only closures; no `Circle` manifold structure, no `IsFlow`, no `flowVel`.
* Mathlib: Grönwall, Picard–Lindelöf and ODE uniqueness, the `C^n` implicit function theorem, Taylor's theorem
  (Lagrange and integral forms), parametric interval integrals.

Never add `import Mathlib`, `Geometry.Manifold.*`, or any module whose closure reaches `IsFlow`/`flowVel`; check with
`lean_plan/tools/import_closure.py CWFlow.Hairclip.X` (must print `heavy=[]`, at most 3000 MB). Measured for this
file: 4130 modules, 2874 MB of oleans, `heavy=[]`.
-/

namespace CWFlow.Hairclip

/-- Marker: the light prelude is loaded. -/
theorem prelude_loaded : True := trivial

end CWFlow.Hairclip
