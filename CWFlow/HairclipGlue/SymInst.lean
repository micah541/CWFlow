import CWFlow.Curve.N1
import CWFlow.Hairclip.U1P.Join

/-!
# WP-19d: symmetry of the flow for U-1 (heavy glue; review R_WP19 §6 (e))

Records `writeup/lean_wp/WP19d/`. Instantiates `U1P.symAbout_of_conj` (light, `Join.lean`) with Curve/N1
`cdf_symmetric`: for an `IsFlow` solution `Φ` from a curve symmetric under `p ↦ conj Φ₀(p⁻¹)`, the lifted flow
`γ(t, θ) = Φ(t, e^{iθ})` satisfies `SymAbout (Ioo 0 T) γ 0` (the hypothesis of U-1, (P2′), `Bmod_closed`).

HEAVY (imports the `IsFlow` closure): compile only with `lq.sh CWFlow/HairclipGlue/SymInst.lean 6000`. No light file
may import this file.
-/

open Set
open scoped ComplexConjugate

noncomputable section

namespace CWFlow.HairclipGlue

open CWFlow CWFlow.Curve

/-- **`SymAbout` for the lifted flow** of a symmetric initial curve. -/
theorem symAbout_of_isFlow {T : ℝ} {Φ : ℝ → Circle → ℂ} (h : IsFlow E1 Jc T Φ)
    (hsym : ∀ p : Circle, conj (Φ 0 p⁻¹) = Φ 0 p) :
    Hairclip.U1.SymAbout (Ioo 0 T) (fun q : ℝ × ℝ => Φ q.1 (Circle.exp q.2)) 0 :=
  Hairclip.U1P.symAbout_of_conj (cdf_symmetric h hsym)

/-- info: 'CWFlow.HairclipGlue.symAbout_of_isFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms symAbout_of_isFlow

end CWFlow.HairclipGlue
