import CWFlow.Hairclip.Toolkit.WL2
import CWFlow.Hairclip.Toolkit.Interp
import CWFlow.Hairclip.Toolkit.Sobolev
import CWFlow.Hairclip.Toolkit.CutoffIBP
import CWFlow.Hairclip.Toolkit.HairKWIR

/-!
# Toolkit I (WP-18a): index

`writeup/lean_plan/PLAN_CORE_v2.md` WP-18a; records `writeup/lean_wp/WP18a/`.

* `WL2`: Young; weighted Cauchy–Schwarz from integrability only (jumps allowed); Minkowski; domination; interval
  monotonicity (zone norms); change of weight `‖f‖_W ≤ r‖f‖_ρ` (`RWR`); zone additivity. Reuses `K6/IBP`.
* `Interp`: `V₁ ≤ (V₀(V₂ + c_{1W}V₀))^{1/2}` and `V₃ ≤ (V₂(V₄ + c_{1W}V₂))^{1/2}` (`c1W`).
* `Sobolev`: right-end sups (`K_W`, `K_ρ`, `Ψ₁`), left-end sup with `ψ′ ≥ 0` (`K_{W,IR}`), Hardy pointwise and
  integrated (`Φ`, `HD[*]`, `C0Hb`).
* `CutoffIBP`: level-0 cutoff IBP (I10), zone bound with `κ_zone` (`KAP_*`), three-zone form.
* `HairKWIR`: the hair-clip instance `KWIR = (1 + 16.25²)² = 70258.12890625`, `1 ≤ KWIR·W` on IR.
-/
