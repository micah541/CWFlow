# CWFlow

A Lean 4 / Mathlib formalization of

> J. Chen and M. Warren, *The Hamiltonian gradient flow of volume for Lagrangian submanifolds*,
> [arXiv:2403.13997](https://arxiv.org/abs/2403.13997) (v2).

The flow is `∂ₜF = J∇div(JH)` for Lagrangian immersions `F : L → N` of a closed manifold `L`, where `H` is the mean
curvature vector. It is the gradient flow of volume among Hamiltonian deformations. The repository proves the paper's
short-time existence, uniqueness, extension and maximal-flow theorems. They are proved in `ℂⁿ` and in compact almost
Kähler manifolds, together with the paper's Lemma 2.2 and the evolution of the Lagrangian angle.

Every main result ends with a `#guard_msgs` check that `#print axioms` lists only `propext`, `Classical.choice` and
`Quot.sound`. There is no `sorry`, `axiom`, `native_decide` or `implemented_by` anywhere in the library.

## Main theorems

**In `ℂⁿ`** (any real inner product space `V` with a compatible complex structure `J`, `dim V = 2 dim L`):

| Result | Lean name | File |
| --- | --- | --- |
| Short-time existence (Prop. 3.2) | `CWFlow.exists_flow_of_immersion` | `CWFlow/Flow/Main.lean` |
| Uniqueness, literally as maps (Thm 3.4) | `CWFlow.flow_unique_of_immersion` | `CWFlow/Flow/UniqueMain.lean` |
| Extension under a bound on the second fundamental form (Thm 4.1) | `CWFlow.flow_extends_of_bounded_A` | `CWFlow/Flow/ExtensionTheorem.lean` |
| Maximal flow; `\|A\|` is unbounded if `Tmax < ∞` | `CWFlow.exists_maximal_flow` | `CWFlow/Flow/MaximalFlow.lean` |

**In a compact almost Kähler manifold `N`** (`AKMfd`, `IsAKMfd`), with no auxiliary metric or spray in the statements:

| Result | Lean name | File |
| --- | --- | --- |
| Short-time existence (Prop. 3.2) | `CWFlow.AK.exists_flowAK_of_compact` | `CWFlow/AK/ExistenceAK.lean` |
| Uniqueness (Thm 3.4) | `CWFlow.AK.flow_uniqueAK_of_compact` | `CWFlow/AK/FlowUniqueAK.lean` |
| Extension under a bound on the second fundamental form (Thm 4.1) | `CWFlow.AK.flowAK_extends_of_bounded_A` | `CWFlow/Tier3/ExtensionAK.lean` |
| Maximal flow | `CWFlow.AK.exists_maximal_flowAK` | `CWFlow/Tier3/ExtensionAK.lean` |
| Lemma 2.2 (embedded case): the flow moves by a Hamiltonian isotopy of `N` | `CWFlow.Ham.exists_hamiltonian_isotopyAK` | `CWFlow/Ham/Main.lean` |

**Lagrangian angle in `ℂⁿ`:**

| Result | Lean name | File |
| --- | --- | --- |
| `H = J∇θ` | `CWFlow.meanCurv_eq_J_grad` | `CWFlow/Angle/Vector.lean` |
| `∂ₜθ = −Δ²θ` along a flow, in every chart | `CWFlow.angle_evolution_flow` | `CWFlow/Angle/FlowM.lean` |

The extension theorems take the bound `|A| ≤ K` as a hypothesis, as the paper's Prop. 4.2 does. Lemma 2.2 is proved
for embeddings, which is how the paper states it. It also assumes `M` compact, which the global flow needs.

## Corrections to the source

Formalizing turned up a number of gaps and slips in the paper. Each one is recorded with its repair in
[`notes/errata.md`](notes/errata.md) and in Section 9 of the blueprint. For example:

* Thm 3.4 states uniqueness literally, but the printed proof gives it only up to reparametrization. The fix is
  proved here.
* The scalar equation's parabolicity and uniqueness are used without proof or citation.
* A partition-of-unity term is missing in the energy estimate of Prop. 4.2.
* The appendix's injectivity-radius step is not needed.

No statement was weakened to make it provable.

## How the proof goes

1. **Weinstein neighbourhoods without injectivity** (`Weinstein/`, `Moser/`): an immersed Weinstein map on `T*L`
   with an explicit primitive for `Φ₀*ω₀ − ω_can`, followed by Moser's trick, chartwise.
2. **The scalar equation** (`Scalar/`, `Bridge/`): nearby Lagrangians are graphs of exact forms `du`. The flow
   becomes a fourth-order parabolic equation for `u`, solved with the short-time theory for even-order parabolic
   equations on closed manifolds (Mantegazza–Martinazzi), from the `ShortTime` dependency.
3. **Reparametrization and uniqueness** (`Flow/`): Chen–Warren's Claim 3.3, using time-dependent flows on closed
   manifolds.
4. **Extension** (`Extension/`, `Interp/`, `Tier3/`): graph charts with uniform bounds, interpolation inequalities,
   energy estimates for `|∇ᵏA|²`, a limit at `T` and a restart.
5. **Almost Kähler `N`** (`AK/`, `Tier3/`): the same argument with Darboux-type charts on `N`.
6. **Lemma 2.2** (`Ham/`) and **the Lagrangian angle** (`Angle/`).

Other folders: `OpBridge/` (the flow as an abstract chart operator), and `Curve/`, `Hairclip/` and `HairclipGlue/`
(the case `n = 1`, curve diffusion: the `L²` blow-up criterion and the hairclip endgame).

The detailed route, work-package log and design decisions are in [`notes/PLAN.md`](notes/PLAN.md). The blueprint
(statements and proofs at formalization level) is
[`lit/CW-blueprint-2026-11-16.pdf`](lit/CW-blueprint-2026-11-16.pdf).

## Building

* Lean `v4.33.1`, Mathlib `v4.33.1`, DifferentialGeometry `v0.1.3`.
* Dependency: `ShortTime` ([micah541/parabolic-short-time-lean](https://github.com/micah541/parabolic-short-time-lean)).
  `lakefile.toml` refers to it by the local path `../MM`, so clone it next to this repository under the name `MM`:

  ```
  git clone https://github.com/micah541/parabolic-short-time-lean MM
  git clone https://github.com/micah541/CWFlow
  cd CWFlow
  lake exe cache get   # Mathlib oleans
  lake build
  ```

  `lake-manifest.json` pins Mathlib and DifferentialGeometry to exact revisions. The build has so far been run
  only in the author's working tree, never from a fresh clone.

  `CWFlow.lean` imports all 943 modules (about 205k lines), so a full build checks everything. It is heavy: with
  `LEAN_NUM_THREADS=2` it needs about 10 GB of free memory.
