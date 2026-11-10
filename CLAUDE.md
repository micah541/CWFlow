# Working on this repository

A Lean 4 proof of short-time existence and uniqueness for the Hamiltonian gradient flow of volume
`∂ₜF = J∇div(JH)` (Chen–Warren, arXiv:2403.13997, Prop. 3.2 and Thm 3.4) for compact immersed
Lagrangians in `ℂⁿ` with its standard structure. `notes/PLAN.md` gives the route and status.

Upstream: `../MM` (`ShortTime`: short-time existence/uniqueness for even-order parabolic equations on
closed manifolds, i.e. [MM12, Thm 1.1] in general form) and, through it, DifferentialGeometry v0.1.3
and Mathlib v4.33.1. Sibling `../Whitney` (immersion calculus in coordinates) and `../SLAG master`.

## Hard rules

1. No new axioms: no `axiom`, `native_decide`, `implemented_by`, or `set_option maxHeartbeats 0`. `#print axioms` of a
   proved result lists only `propext`, `Classical.choice`, `Quot.sound`.
2. No `sorry` in finished results. Results that need machinery not available here are stated as explicit `Prop`
   hypotheses with a docstring citing the source, never as `axiom` or `sorry`.
3. Never weaken a statement to make it provable. Errors or gaps found in the source go in `notes/errata.md`.

## Building (16 GB RAM, Windows)

- `.lake/packages` is a directory junction to `../MM/.lake/packages`; `ShortTime` is a path dependency on `../MM`.
  Do not run `lake update`; `lake-manifest.json` was written by hand from `../MM`'s.
- `LEAN_NUM_THREADS=4`, one Lean build at a time. `scripts/compile1.sh` shares its lock with `../SLAG master`.
- Commit only when the user asks.
