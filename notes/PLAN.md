# Plan: short-time existence and uniqueness for `∂ₜF = J∇div(JH)` in `ℂⁿ`

Target (Chen–Warren, Prop. 3.2 + Thm 3.4, restricted to `ℂⁿ`): for a closed manifold `L` and a smooth
Lagrangian immersion `F₀ : L → ℂⁿ` there is `T > 0` and a smooth family of Lagrangian immersions
`F : [0,T] × L → ℂⁿ` with `∂ₜF = J∇div(JH)`, `F(0) = F₀`; two such solutions agree (literally, as maps)
where both are defined.

## Route

1. **Immersion geometry on a closed manifold.** `g = F*⟨,⟩`, `H`, `div(JH)`, the velocity `J∇div(JH)`,
   intrinsically on `L`; agreement with the coordinate calculus of `../Whitney/Whitney/Immersion.lean`.
2. **Immersed Weinstein in `ℂⁿ`.** `Φ₀(x, ξ) = F₀(x) + J dF₀(g⁻¹ξ)` on `T*L`. Then
   `σ = Φ₀*ω₀ − ω_can = dβ` with the explicit primitive
   `β = Φ₀*λ₀ − λ_can − π*(F₀*λ₀) − dℓ`, `ℓ(x, ξ) = ½ ξ(∇^g |F₀|²/2)`,
   which vanishes on all tangent vectors along the zero section (no homotopy operator needed).
   Moser: `ι_{X_t} ω_t = −β`, `ω_t = ω_can + tσ`; `X_t = 0` on the zero section, so (after a cutoff) the flow
   `ψ_t` exists to `t = 1` near the zero section, and `Φ = Φ₀ ∘ ψ₁` satisfies `Φ*ω₀ = ω_can`, `Φ = F₀` on the
   zero section, `Φ` a local diffeomorphism near it. Injectivity is never needed.
   Missing upstream: interior product and `d/dt ψ_t*ω_t = ψ_t*(L_{X_t}ω_t + ω̇_t)` with Cartan for 2-forms;
   proved here chartwise (`D ψᵀ (DXᵀΩ + ΩDX + DΩ·X + Ω̇) Dψ`, `dΩ = 0` as cyclic symmetry).
3. **The scalar equation.** For `u : L → ℝ`, `F_u = Φ(x, du)` is a Lagrangian immersion; the flow becomes
   `∂ₜu = div(JH)[F_u]`, fourth order, principal part `−g^{ap}g^{ij}∂⁴_{apij}u` with `g = g(D²u)`.
   Write it as `ShortTime.EquationData` (r = s = 0, p = 2) on `(L, g₀)`. Legendre: with the pairing `(a,i)(p,j)`
   the principal form is `tr(g⁻¹ηg⁻¹η) = |η|²_g > 0` for symmetric `η`, at every jet where `F_u` is an immersion,
   so every solution is parabolic. Then `ShortTime.exists_solution` and `ShortTime.solution_unique`.
4. **Reparametrization (CW Claim 3.3).** `∂ₜ F_u` has normal part `J∇u_t`; the tangential part is removed by the
   flow `χ_t` of `V = −dF⁻¹(∂ₜF_u)^⊤`, via DifferentialGeometry's time-dependent flows on closed manifolds.
5. **Assembly.** Existence: `F = F_u ∘ χ_t`. Uniqueness, literally: a solution near `F₀` is a Weinstein graph of
   an exact form (Hamiltonian deformation), its potential solves the scalar equation (unique up to the
   normalization `u_t = div(JH)`), and `χ_t` is determined by `u`; this closes the gap noted in `errata.md`.

## Globalization design (2026-11-10, revised: cotangent bundle)

Work on `T*L` (user's choice; canonical, matches the paper's `Ψ(x, dφ)`). Mathlib has it as the total space of the
hom bundle `Hom(TL, ℝ)` (`ContMDiffVectorBundle.continuousLinearMap`, `Bundle.TotalSpace.isManifold`, chart formula
`hom_chart`); DifferentialGeometry names it `Bundle.dual`. Induced charts have model `E × E*` (`E* = E →L ℝ`), the
fibre coordinate change is `ξ ↦ ξ ∘ (Dφ)⁻¹`. The coordinate files are stated for a fibre type `G` (here `G = E*`)
and a general lift `A`; the cotangent case is `A = liftA F` (`Weinstein/Lift.lean`, `A_x = DF_x ∘ g_x⁻¹`), for
which `λ_A = λ_can` (`lamA_liftA`) and `dλ_can` is nondegenerate (`nondeg_of_lift`).
Revised route (2026-11-11): no intrinsic forms on `T*L` are needed.
(a) **Euclidean Moser flow** (`Moser/Flow.lean`, next). For `f : ℝ → W → W` smooth, cut off in time and space,
    autonomize on `ℝ × W` with field `(1, f)`; DifferentialGeometry's
    `exists_globalIntegralCurve_of_hasCompactSupport_sub_const` gives global integral curves, `curveAtDiffeomorph`
    smoothness of `ψ_t` in `x`, and `variationalEquation_spatialDerivative_of_contDiff` jointly smooth local flows
    `φ_h` from any time `t` with the variational equation. Moser identity: `g(t) = (ψ_t*Ω_t)(x)(v, w)` satisfies
    `g(t+h) = (φ_h*Ω_{t+h})(ψ_t x)(Dψ_t v, Dψ_t w)` (uniqueness, chain rule), so `g'(t)` is
    `hasDerivAt_pullback_alt` at `ψ_t x`, which vanishes under the Moser condition along the trajectory.
(b) **One chart per trajectory.** `X_t = 0` on the zero section, so for `ξ` small (uniformly over a compact set of
    base points) the trajectory stays in one chart up to `t = 1`, where the cutoff is `1`; being Lagrangian is
    chart-local, so (a) in that chart gives `(Φ₀ ∘ ψ₁)*ω₀ = ω_can`.
(c) **Naturality and gluing.** Under `(x, ξ) ↦ (φ x, ξ ∘ (Dφ)⁻¹)` the coordinate `Φ₀`, `λ_can`, `ℓ`, `β`, `X_t`
    transform naturally (`extDeriv_pullback`); with ODE uniqueness, `Ψ = Φ₀ ∘ ψ₁` is well defined on a
    neighbourhood of the zero section of `T*L` (Mathlib hom-bundle charts, `hom_chart`).

## Status

- Project set up (path dependency on `../MM`, shared packages; `import ShortTime.MainTheorems` works).
- `CWFlow/Moser/Chart.lean` (compiles): Cartan `L_XΩ = d(ι_XΩ)` for closed 2-form fields, derivative of
  `ψ_s*Ω_s` along a flow with the variational equation, and constancy under the Moser condition.
- `CWFlow/Weinstein/Coord.lean` (compiles): in cotangent coordinates, with `Φ₀ = F − J A(ξ)` (sign chosen so that
  `Φ₀*ω₀ = dλ_can`, `λ_can = ⟨ξ, dx⟩`) and `ℓ = −½⟨F, A ξ⟩`: `d(Φ*λ₀) = Φ*ω₀` (`dOne_pb1`), `β = 0` on the zero section
  (`beta_zero`), `dβ = Φ₀*ω₀ − ω_can` (`dOne_beta`), `Φ₀*ω₀ = ω_can` on the zero section (`pb2_Phi0_zero`).
- **Design decision (2026-11-10).** 2-forms must be represented as alternating maps `W → W [⋀^Fin 2]→L[ℝ] ℝ`
  (Mathlib's `extDeriv`, with `extDeriv_extDeriv`, `extDeriv_pullback`, `extDeriv_apply_vectorField`), not as
  `W → W →L W →L ℝ`: derivatives of the latter are triply nested `→L` types, on which instance search times out
  (`fun_sub`, `HSub`, `comp` all fail at `whnf`). This also matches DifferentialGeometry's `DifferentialForm`
  (fibre `E [⋀^Fin k]→L[ℝ] ℝ`), which is what globalization to `T*L` will use. `Moser/Chart.lean` and
  `Weinstein/Coord.lean` (scalar statements, 1-forms `W →L ℝ`) stay valid; the Moser condition and flow step will be
  redone with `extDeriv`, interior product `curryLeft`, and pullback `compContinuousLinearMap`.
- `CWFlow/Moser/Forms.lean` (compiles): the alternating-form version. `moser_condition`: `Ω_t = ω + t·dβ`,
  `ι_X Ω_t = −β` near `p` ⟹ `dβ + L_X Ω_t = 0` (closedness from `extDeriv_extDeriv_apply`; Cartan used only through
  scalar identities, so no derivative of a form-valued interior product is needed); `hasDerivAt_pullback_alt`,
  `pullback_const_alt`: `ψ_s*Ω_s` is constant along the flow. (The earlier `Moser/Chart.lean` is superseded.)
  Lesson recorded in the file header: never ascribe `DifferentiableAt ℝ f p` for form-valued `f` built from
  terms (TVS vs normed instances); use `HasFDerivAt` ascriptions or let the term determine the type.
- `CWFlow/Weinstein/Bridge.lean` (compiles): `toAlt1 β = ofSubsingleton ∘ β`, `extDeriv (toAlt1 β) (a,b) = dOne β a b`,
  differentiability and `C^k` transfer.
- `CWFlow/Moser/Field.lean` (compiles): `omegaCan` (= `d λ_can`) and `omegaCanEquiv : W ≃L W*` (nondegeneracy);
  for any constant 2-form `σ₀` with `ι_·σ₀` invertible: `omegaT`, `iotaT`, `moserField = −(ι_·Ω_t)⁻¹β`,
  `moserField_spec` (`Ω_t(X_t, b) = −β b`), openness of invertibility, joint smoothness in `(t, q)`.
- `CWFlow/Weinstein/ZeroSection.lean` (compiles): `β` smooth; `dβ = 0` on the zero section; `ι_·Ω_t` invertible
  at `(x, 0)` for every `t`; `X_t = 0` on the zero section.
- Instance hazards met (recorded): alternating-map spaces have TVS vs normed instance paths, `Fin 2` vs
  `Fin (1+1)` for `dβ`; and the `E × E` (inner product) instance path fails for `E × E →L (E×E)[⋀^1]→L ℝ`, so the
  Moser-field theory is stated over a generic normed `W` and instantiated.
- (2026-11-10, later) Coordinate files generalized to `λ_A`; `Moser/Field.lean` now uses a varying base form
  `Ω_t = dλ + t·dβ` on a generic finite-dimensional `W`; `moser_condition_exact` (`Ω = dγ`, any `C²` `γ`);
  `ZeroSection.lean`: `dβ = 0` and invertibility on the zero section for any nondegenerate `λ_A`, and
  `nondeg_fderiv` for the tangent model `A = DF`.
- (later) Fibre type generalized to `G`; `Weinstein/Lift.lean`: metric lift `liftA`, `⟨liftA ξ, DF u⟩ = ξ u`,
  smooth where `F` is an immersion; `nondeg_of_lift`.
- `CWFlow/Moser/Flow.lean` (compiles): for `f` smooth with compact support in `(t, x)`: complete autonomized
  flow (DifferentialGeometry), time-dependent flow `psi` jointly smooth with `∂ₜψ = f(t, ψ)`; variational equation
  from symmetry of second derivatives (`hasDerivAt_spatial_fderiv`); `moser_flow`: Moser condition along a trajectory
  on `[0, 1]` ⟹ `(ψ₁*Ω₁)(x) = Ω₀(x)`; `psi_fixed` (zeros of `f` are fixed), `exists_nhds_psi_mem` (tube lemma).
- **Interface for the almost Kähler case (2026-11-11).** Everything downstream of Weinstein uses only
  `IsLocalWeinstein Ω F U Ψ` (`Weinstein/Interface.lean`). Here `Ω` is an arbitrary field of 2-forms on the target
  chart `V`, `U ⊆ E × E*` is open, `Ψ` is smooth, `Ψ(x, 0) = F x`, and `Ψ*Ω = ω_can`. The existence proof splits
  into two parts.
  (1) Target-specific: a first guess `Φ₀` and a primitive `β` of `Φ₀*Ω − ω_can` vanishing on the zero section. For
      `ℂⁿ` these are `Phi0`, `beta` with `A = liftA F`. For almost Kähler they are the exponential map plus a
      fibrewise homotopy operator.
  (2) Target-independent: `Moser/Theorem.lean` and `Weinstein/Existence.lean`.
  The scalar equation should likewise be stated for an abstract operator, with `ℂⁿ` as the first instance.
- `CWFlow/Moser/Theorem.lean` (revised 2026-11-11): the canonical time-one map. A Moser curve is the solution of
  the uncut ODE `γ' = X_t(γ)` on `[0, 1]` with graph in the good set (`O`, `ι Ω_t` invertible).
  - Moser curves are unique (`moserCurve_unique`).
  - `moserDom` is open (`isOpen_moserDom`), and `moserEnd q = γ(1)` is smooth there (`contDiffOn_moserEnd`).
  - `moserEnd*(dλ + dβ) = dλ` (`moserEnd_symplectic`).
  - Zeros of `β` with good constant curve lie in `moserDom` and are fixed.

  Cut-off flows (`exists_cutoff`, `exists_local_flow`) appear only in proofs, so the map involves no choices.
- `CWFlow/Weinstein/Existence.lean`: `lamCan`, `dλ_can = ω_can`, nondegeneracy. `weinsteinMap Φ₀ β O =
  Φ₀ ∘ moserEnd`. `isLocalWeinstein_weinsteinMap`: for any target form `Ω`, a local Weinstein map on
  `moserDom ⊇` the zero section over `O`; no compactness needed.
- `CWFlow/Weinstein/Cn.lean`: `isLocalWeinstein_Cn`, a smooth Lagrangian immersion on open `S` (not necessarily
  injective) gives the canonical local Weinstein map on a neighbourhood of the zero section over `S`.
- `CWFlow/Moser/Natural.lean`: if `T` (smooth, `DT` invertible on `N`) pulls `(λ₂, β₂)` back to `(λ₁, β₁)`, then
  `T` maps good set to good set, `X₂ ∘ T = DT X₁`, and Moser curves in `N` to Moser curves, so
  `moserEnd₂ ∘ T = T ∘ moserEnd₁` (`moserEnd_natural`). Uses `d T* = T* d` (`dOne_pb1form`).
- `CWFlow/Moser/Transfer.lean`: `moserCurve_transfer`. Two Moser curves from `q` and `T q` correspond on all of
  `[0, 1]`, given only a closure condition (on a manifold: Hausdorff). Proved by real induction.
- `CWFlow/Weinstein/Glue.lean`: cotangent lift `cotLift τ (y, η) = (τ y, η ∘ (Dτ)⁻¹)`: smooth, invertible derivative,
  preserves `λ_can`. Naturality of `liftA`, `Φ₀`, `ℓ`, `β` under `F₁ = F₂ ∘ τ`.
- `CWFlow/Weinstein/Overlap.lean`: `weinsteinMap_natural`, `Ψ₂ ∘ cotLift τ = Ψ₁` along Moser curves over the overlap.
- `CWFlow/Weinstein/Global.lean`: `weinstein_global`. Let `M` be Hausdorff and modelled on `E`, with charts
  `extChartAt 𝓘(ℝ, E) z`, and let `F` be a Lagrangian immersion given chartwise (`IsLagImmersion`). Then the
  canonical chart maps `chartPsi z` are local Weinstein maps for `ω₀` on open sets containing the zero section of
  each chart. They are compatible: `chartPsi w ∘ cotLift (transition z w) = chartPsi z` wherever both sides are
  defined (`chartPsi_compat`, via `moserCurve_transfer` + `T2Space`). This is the global immersed Weinstein theorem
  on `T*M`, stated as a cocycle of chart maps; no Mathlib bundle structure on `T*M` is needed.
- `CWFlow/Weinstein/Intrinsic.lean`: `weinstein_global_of_mfderiv` (hypotheses `ContMDiff F`, injective `mfderiv`,
  `ω₀(mfderiv F u, mfderiv F w) = 0`).
- Next:
  (b) scalar equation: for `u : M → ℝ` with `du` small, `F_u(x) = chartPsi z (φ_z x, D(u ∘ φ_z⁻¹))` for any chart
  with the point in `chartDom` (independent of `z` by compatibility; finitely many charts with uniform thickness on
  compact `M`); then `div(JH)[F_u]` as a function of covariant jets in MM's `EquationData`; Claim 3.3; assembly.

- Globalization: DifferentialGeometry has smooth flows of time-dependent fields on compact boundaryless manifolds
  (`global_flow_jointContMDiffOn_on_closed_manifold`, short time); Moser needs time 1 near the zero section of the
  noncompact `T*L` — plan: cut off `X_t` and use that `X_t = 0` on the zero section (fixed points) for uniform time.

## Scalar equation: MM interface notes (2026-11-11)

- MM (`ShortTime.exists_solution`, `solution_unique`) needs `EquationData I M 0 0 2`: a nonlinearity
  `F t x ζ` of the *covariant* 4-jet `ζ = (u, ∇u, ..., ∇⁴u)(x)` (Levi-Civita of a background
  `SmoothRiemannianMetric g`), smooth in the trivialisations `trivAt` (`localRep`), on a relatively
  open domain, plus parabolicity (Legendre) at the initial datum. `MMData` (`ShortTime/MM/Data.lean`)
  is the worked scalar example (coordinate frames `coordFrame`/`coordCoframe`, contraction `frameSum`).
- Our operator `u ↦ div(JH)[F_u]`, `F_u = chartPsi z (φ_z x, D(u∘φ_z⁻¹))`, is natural in chart partials.
  Needed: the triangular linear correspondence coordinate jets ↔ covariant jets in a chart,
  `D(∇^i u) = P(∇^{i+1}u) + Q(∇^i u)` (Christoffel term). MM has the Euclidean recursion bounds
  (`ShortTime/Analysis/JetRecursion.lean`), but probably not the exact inverse formula; check
  `Nonlinear/FibreMapChart.lean` before writing it.
- Route for `div(JH)`: `JH = ∇θ` up to sign, `θ = arg det_ℂ DF_u` (2-jet of `u`), so
  `div(JH) = -Δ_{g_u} θ` is explicit in the 4-jet; Legendre: `tr(g⁻¹ηg⁻¹η) = |η|²_g`.

## Scalar equation: progress and roadmap (2026-11-11)

Done (axiom-clean):
- `Scalar/Graph.lean`: `F_u = Ψ(y, Du)` is a Lagrangian immersion for any `Ψ` with `Ψ*ω₀ = ω_can`;
  `DΨ` injective; the velocity of a moving graph is vertical and has Hamiltonian potential `∂ₜu`
  (`inner_J_time_fderiv_graphFu`). Hence the scalar equation is `∂ₜu = −div(JH)[F_u]` (sign checked:
  `(∂ₜF)^⊥ = −J∇u_t`, flow wants `J∇h`).
- `Scalar/Pointwise.lean`: basis-free immersion geometry as explicit functions of jets (`gOf`, `ginvOf`, `trOf`,
  `perpOf`, `HOf`, `PotOf`); `meanCurv`, `flowPot = div(JH)`, `flowVel = J∇div(JH)` for maps `E → V`;
  `flowPot X y = PotOf (DX) (D²X) (D³X)`; `HOfP` smooth where `DX` injective. Lean hazard solved:
  second/third-derivative types must be taken from `fderiv` (`Hess`, `Hess3` via `type_of%`); a written
  `E →L E →L V` carries the TVS topology and breaks `HasFDerivAt.comp`.
- `Scalar/Invariance.lean`, `Scalar/Reparam.lean`: frame-invariance of the trace, `perp` and `H`;
  `meanCurv`, `flowPot`, `flowVel` commute with reparametrization `X ↦ X ∘ τ`. So the flow velocity is
  well defined on a manifold, computed in any chart.

Next, in order:
1. DONE (`Scalar/Smooth.lean`): `flowPot X` smooth; `flowVel_comp'` without extra hypotheses.
2. DONE (`Scalar/Locality.lean`, `Multilinear.lean`, `Flat.lean`, `TaylorComp.lean`, `JetFunction.lean`):
   `−div(JH)[F_u](y) = Pjet J Ψ (y, Du, D²u, D³u, D⁴u)` (`neg_flowPot_graphFu_eq_Pjet`), with `Pjet` smooth where
   its first-order part is injective (`contDiffAt_Pjet`). Built from Mathlib's Faà di Bruno (`iteratedFDeriv_comp`,
   `taylorComp`) on flat multilinear jets; joint smoothness of multilinear evaluation proved (`contDiff_cml_apply`).
   Also jet locality by a generic induction (`iteratedFDeriv_comp_eq_of_jets`). Lean hazards: equivalences between
   multilinear spaces need `LinearIsometryEquiv.contDiff (𝕜 := ℝ) _` with an explicit expected type; products of
   multilinear spaces as domains of bundled maps cause instance mismatches (use `inr` compositions instead).
3. Principal part: `Pjet` is affine in the 4-jet with coefficient `−g_u^{ij} g_u^{kl}`
   (via `⟨J DΨ(0, ζ), DF_u a⟩ = ζ(a)`); Legendre `tr(g⁻¹ηg⁻¹η) = |η|²_g`.
4. Covariant jets: MM's `fderiv_chartRd_eq` (`D(chart reading of ∇^iS) = slotIns(∇^{i+1}S) + kerL`) turns
   chart readings of covariant jets into coordinate jets; with `chartPsi_compat` and `flowPot_comp`, define
   `EquationData.F(x, ζ)` in the chart at `x` and prove smoothness in `trivAt x₀`.
5. MM Theorems A/B; Claim 3.3 (tangential reparametrization via DifferentialGeometry flows); assembly.

## Step 2 design: `MMData I M 2` by partition-of-unity gluing (2026-11-11, from an API survey of MM)

- Target: `mantegazza_martinazzi` (MM `MM/Main.lean:48`): existence, uniqueness among ALL solutions, continuous
  dependence. MM proves the Legendre condition itself (rearrangement `MMData.rearranged`), so we supply only
  `Ef` (positive definite symmetric forms on covectors) and `b` (lower order), with smoothness in `trivAt x₀`.
- MM fibres: `TensorRSSpace 0 k I x` = all (not symmetric) multilinear tensors; `covJet` puts the new slot first;
  `trivJet x₀ y (covJet u y) k = chartRd g x₀ (iteratedCovGrad g 0 0 k u) (extChartAt I x₀ y)`.
- Only first-order exact recursion exists (`fderiv_chartRd_eq`, `FibreMapChart.lean:142`): on a patch,
  `D(chartRd ∇^a S) = slotIns(chartRd ∇^{a+1} S) + kerL(chartRd ∇^a S)`. We need the exact iterate
  (`Scalar/JetRec.lean`, in progress): `∂ⁿ(u ∘ φ⁻¹) = ∇ⁿu + lower`, explicit, linear, smooth.
- Well-definedness on non-realizable jets: choose finitely many patches `z` (MM `exists_chart_patch`) and a
  smooth partition of unity `ρ_z`; `F_z(y, ζ) := Pjet(chartPsi z)(chart z y, σ₄ Λ_z(y) ζ)`;
  `Ef := Σ ρ_z · (g_z)⁻¹`, `b := Σ ρ_z · F_z(·, ζ with top slot 0)`. Chart independence is needed only on realizable
  jets (from `chartPsi_compat`, `flowPot_comp`).
- Pieces: A jet recursion (DONE: `Scalar/JetRec.lean`, `iteratedFDeriv_eq_jetLam`, `iteratedFDeriv_eq_jetTop_add`; codomain wrapper
  `JetT` needed for instance reasons); B chart instantiation (200–300); C Pjet top-affine + principal pairing
  + positivity (DONE e5ec3de: `Pjet_add_top`, `cometric_symm`, `cometric_pos` in `Scalar/Principal.lean`; remaining: match
  `tr_g tr_g` with MM's `frameSum` of `Ef = g⁻¹`); D jet chart-change smoothness (100–150); E atlas/partition of unity,
  `dom`, `Ef_smooth`, `b_smooth` (400–600); F realizable identity, `IsSolution` equivalence (200–300).
- Refinement (2026-11-12):
  - B `Bridge/ChartJet.lean`: `coordJet g α y v` (coordinate 4-jet from covariant chart readings, via `jetLam` with
    `slotIns`/`kerL g α · (patchB α)`), `jetOf_scalRd` on `patchΩ α`, `coordJet_eq_addTop`, `topRead`.
  - C' `Bridge/Contract.lean`: `cometricAt α x L` (symmetrized, on `T*_x`), `lam (frameSum 2 (cometricAt…) ζ) =
    −tr tr (rd4 ζ)![a,c,b,d]` (MM pairs slots (0,1),(2,3); `Pjet_add_top` pairs (0,3),(1,2), so the chart operator
    uses the top slot permutation `σ T m = T ![m0, m3, m1, m2]`, harmless on realizable (symmetric) jets).
  - G DONE `Bridge/GraphChart.lean`: chart graphs of `df` over `F`, Weinstein compatibility of the graphs,
    chart independence of `div(JH)` on graphs (`flowPot_chartGraph_transition`), `neg_flowPot_chartGraph`.
  - E: `Ef := Σ ρ_i cometricAt α_i x L_i` (finite partition of unity subordinate to chart patches, `ρ_i ≥ 0`),
    `b := Σ ρ_i F_i(x, zeroTop ζ)`, `dom x := {ζ | ∀ i, x ∈ tsupport ρ_i → (φ_i x, 1-jet) ∈ chartDom α_i}`.
    Realizable identity only needs the cometrics equal on realizable jets (`apply_ginvOf_comp`).
- **Bridge DONE (2026-11-12, uncommitted, axiom-clean, each file compiled with `scripts/compile1.sh`).**
  - `Bridge/Defs.lean`, `Fields.lean`, `Smooth.lean`, `Data.lean`: `cwData g hJi hJJ hF : MMData 𝓘(ℝ, E) M 2`
    (`T₀ = 1`, `dom = mmDom`, `E_1 = E_2 = mmEf`, `b = mmb`). `injective_LOf`: `DF` of a jet is injective wherever the
    1-jet lies in the Weinstein domain, with no symmetry of the second-order part. Top slot permutation is
    `permTop = domDomCongr σ4` (`T ↦ T ![m0, m3, m1, m2]`).
  - `Scalar/Symm4.lean`: `iteratedFDeriv_four_perm` (`D⁴w ![m0, m3, m1, m2] = D⁴w m`; Mathlib has no
    `iteratedFDeriv_comp_perm`).
  - `Bridge/Realizable.lean`: `lam_cwData_F`: for a function `u` whose covariant 4-jet at `x` lies in `mmDom`,
    `lam x (cwData.F t x (covJet u x)) = −flowPot J (chartGraph (fnOf g u) α) (chart α x)` for every chart `α` with
    `x ∈ patchU α` and good jet. Ingredients: `cJet_covJet`, `Fi_covJet`, `flowPot_chart_indep`,
    `cometricAt_covJet_indep`, `mmEf_covJet`, `lam_frameSum_cometricAt_eq`.
  - **Lean hazard (cost an evening and crashed the machine).** `jetLam P Q 4 y` is a recursion at a numeral. For
    `⇑(jetLam P Q 4 y) a =?= ⇑(jetLam P Q 4 y) b` (and under `+`), the unifier and the kernel unfold the map before
    comparing `a` and `b`; the kernel went past 7 GB in `coordJet_eq_addTop`. `ChartJet.lean` now uses the plain
    definitions `lamJ`, `topJ`, `zeroLast`, with lemmas for a variable order `n` that are syntactically the needed
    statements at `n = 4`. Never `unfold`/`simp`/`show` through `coordJet`, `lamJ`, `jetLam` downstream.
    `scripts/compile1.sh` caps Lean at `LEAN_MEM_MB` (default 5000; imports alone take 3.3 GB).
  - `Bridge/Existence.lean`: `exists_scalar_solution` (datum `u = 0`, `covJet_zero_mem_mmDom`),
    `scalar_solution_unique`, and `hasDerivWithinAt_fnOf`: a solution of `cwData` satisfies
    `∂ₜ u(t, x) = −flowPot J (chartGraph (fnOf (u t)) α) (chart α x)` in every good chart.
- Next: the geometric statement. From a scalar solution `u`: the family `F_t = chartPsi α (φ_α x, D(u_t ∘ φ_α⁻¹))`
  is well defined on `M` (chart compatibility), a Lagrangian immersion, with normal velocity `J∇div(JH)`
  (`Flow/Tangential.lean`); Claim 3.3 removes the tangential part (`Flow/Reparam.lean`); then uniqueness of the
  flow of immersions from `scalar_solution_unique`.
- Claim 3.3: DG `seeley_time_extend` (BoundaryExtension/SeeleyTimeExtension.lean) extends the tangential field
  from `[0,T] × M` to `ℝ × M`; then DG `exists_diffeomorph_flow_on_centered_interval` gives χ_t (diffeos, joint smoothness, inverse family,
  `HasMFDerivAt` time derivative); chain rule for `∂ₜ F(t, χ_t x)` DONE (`Flow/Reparam.lean`: `exists_reparam_flow`, `hasDerivAt_comp_curve`).


## Geometric statement: existence DONE (2026-11-13)

All compiled file by file (5 GB cap), no `sorry`; `#print axioms exists_flow` clean.
- `Flow/GraphImm.lean`: `graphImm f : M → V` (chart graphs glued), `graphImm_eq`, `isLagImmersion_graphImm`,
  `graphImm_zero`.
- `Scalar/GraphTime.lean` (Sonnet): one-sided time derivatives of `w` smooth on `Icc 0 T ×ˢ U` (`dtW`, mixed partials,
  `fderivWithin_prod_apply`).
- `Flow/Velocity.lean`: `contDiffOn_wOf`, `isLagImmersion_solution`, `hasDerivWithinAt_graphImm`, `graphVel_eq`.
- `Flow/TanAlgebra.lean` (Sonnet): `tanPart` algebra and smoothness, `flowVel_congr_of_eventuallyEq`.
- `Flow/JointFamily.lean`: `contDiffOn_famRep` (the family is jointly smooth in each chart).
- `Flow/TanField.lean`: `eRep` (minus the tangential coordinates), `eRep_transition`, `tanField`,
  `contMDiffOn_tanField` (smooth section of `TM` over `Icc 0 T × M`).
- `Flow/DiffeoChart.lean` (Sonnet): a diffeomorphism read in charts; `isLagImmersion_comp_diffeo`.
- `Flow/FlowExistence.lean`: `exists_flow`: `∃ T > 0, ∃ Φ, Φ 0 = F ∧ (∀ t ∈ Icc 0 T, IsLagImmersion E J (Φ t)) ∧`
  `∂ₜΦ = flowVel J (chartRep (Φ t) z)` in every chart (one-sided at the endpoints). Hypothesis
  `finrank V = 2 * finrank E`; a background metric `g` is an argument (only used to run MM).
- Build note: DG's `SeeleyTimeExtension` and 10 modules it imports had no `.olean` in the shared package; compiled
  them one by one with `lean -o` from the package directory (scratchpad `dgbuild.sh`); a `lake build` will redo them.

Added later the same day:
- `exists_flow` now includes joint smoothness of `Φ` on `Icc 0 T ×ˢ univ` (`contMDiffOn_reparam`). Note: this file
  takes ~7 min to compile since that lemma was added (not profiled).
- `Flow/InducedMetric.lean`: `exists_inducedMetric` (the metric `⟨DF·, DF·⟩`, via DG `smoothMetric_of_localCoeff`).
- `Flow/Main.lean`: **`exists_flow_of_immersion`**, the same statement with no background metric and no
  `CompleteSpace E` hypothesis. Remaining instance hypotheses: `NeZero (finrank ℝ E)`, `SigmaCompactSpace M`
  (both automatic for a closed manifold of positive dimension, kept because MM asks for them).
- DG modules compiled singly need the package options: `-DmaxSynthPendingDepth=3 -DautoImplicit=false`
  (scratchpad `dginner.sh`); `Geometry/Metric/Construction/{Existence,SmoothMetricFromCoefficients}` were added.

Still open: **uniqueness of the flow of immersions.** The velocity is normal, so the natural statement is literal
uniqueness: two jointly smooth families of Lagrangian immersions on `[0,T]` with the same initial `F` and
`∂ₜΦ = J∇div(JH)[Φ_t]` agree. Route (Chen–Warren): (1) for short time `Φ_t` lifts through the chart Weinstein maps
to a section-like submanifold of `T*M` near the zero section; (2) after a time-dependent reparametrization it is
the graph of a closed 1-form, exact because the deformation is Hamiltonian; (3) the potential solves the scalar
equation, so `scalar_solution_unique` applies; (4) undo the reparametrization (ODE uniqueness for `χ`), and extend
from short time to `[0,T]` by a continuity argument. Steps (1)–(2) are new formalization (lifting, exactness) and
are the bulk of the work; the statement should be agreed with the user first.

## Uniqueness of the flow of immersions (started 2026-11-13; user: graph version first, then literal)

Statement (literal): two `IsFlow E J T Φ` (`Flow/GraphUnique.lean`) with `Φ 0 = F` agree on `[0, T]`.

1. **Graph version** (`Flow/GraphUnique.lean`). If `Φ_t ∘ ψ_t = graphImm (fnOf (u t))` with `u` an MM solution and
   `ψ` jointly smooth, `ψ_0 = id`, then `ψ` solves the transport equation `∂ₜψ + Dψ(tanField) = 0`
   (`fderivWithin_psiRep_eRep`: differentiate, use invariance of `flowVel` and injectivity of `DΦ_t`), hence
   `ψ_t ∘ χ_t = id` for the flow `χ` of `tanField` (`psi_comp_chi`; a curve with zero chart derivative is constant)
   and `Φ_t = G_t ∘ χ_t` (`flow_eq_graph_reparam`). Two such flows agree (`flow_unique_of_graph`,
   `scalar_solution_unique` + `tanField_congr`). No bijectivity of `ψ_t` is assumed: it follows.
2. **Literal version: every flow is such a graph for a short time.** Plan, per patch chart `i`:
   (a) gauge by the inverse function theorem: solve `Φ_t(φ_i⁻¹ z) = Ψ_i(y, ξ)` for `(z, ξ)` near `(y, 0)`; the
       derivative `(DΦ_t, −D_ξΨ_i)` is invertible at `t = 0` (tangent plus vertical). Time extension of `Φ` in a
       chart: DG `borel_interval_extend_param`. Patching in `y` and across charts by uniqueness of lifts
       (`Flow/LiftTopology.lean`: `eqOn_of_lift_of_locallyInjective`, tube lemma), `chartPsi_compat`.
       Output: `ψ_t(x) = φ_i⁻¹ z_i`, and `ξ_i(t, y)` with `Φ_t(ψ_t x) = Ψ_i(φ_i x, ξ_i)`.
   (b) `∂ₜξ = −D flowPot[Γ_t]`, `Γ_t = Φ_t ∘ ψ_t`: `Γ` moves by `flowVel` plus a tangential vector, and a vertical
       vector tangent to a Lagrangian graph vanishes (`Flow/Tangential.lean` is already stated for general `H`).
   (c) `f_t = −∫₀ᵗ flowPot[Γ_s] ds`; joint smoothness by Mathlib's parametric primitive after extension and cutoff;
       `Df_t = ξ_t` since both sides have the same time derivative (mixed partials) and vanish at `t = 0`.
   (d) package `f` as `u : ℝ → SmoothCcTensor g 0 0`, `IsSolution` on `[0, δ]` (jets in `mmDom` by the tube lemma).
   (e) continuity argument in time (restart at `sup` of the agreement set; needs existence data at `Φ_{t*}`).

Status 2026-11-13 (all compiled, axioms `propext, Classical.choice, Quot.sound`; uncommitted):
- (a) done. `Flow/Gauge.lean` `exists_local_gauge` (one chart, Euclidean); `Flow/GlobalGauge.lean`
  `exists_global_gauge`: uniform `δ`, global jointly smooth `ψ`, `ψ_0 = id`, and for every `x` a chart `α`, open
  `B ∋ φ_α x`, smooth `ξ` on `[0, δ] × B`, `ξ(0, ·) = 0`, `Φ_t(ψ_t(φ_α⁻¹ y)) = chartPsi α (y, ξ(t, y))`.
  Overlaps agree by `eqOn_of_locally_unique` on curves `(s, p, η) ∈ ℝ × M × E*` and `chartPsi_compat`.
- (b) done. `Flow/GaugeEvolution.lean` `dtW_gauge_eq`: `dtW ξ T (t, y) a = −D(flowPot J (Ψ(·, ξ(t, ·)))) y a`
  (pairing `⟨J ·, DΓ_t a⟩` of vertical vector, flow velocity, tangent vector). Also `IsFlow.mono`.
- Next (c): global `P_s(x) = flowPot J (chartRep (Φ_s ∘ ψ_s) x) (chart x x)` (chart independent by invariance of
  `flowPot`), `f_t = −∫₀ᵗ P_s ds`; joint smoothness of `(s, y) ↦ flowPot (Ψ(·, ξ(s, ·))) y` on `[0, δ] × B`;
  `D(chartRep f_t α) = ξ(t, ·)` on `B` by (b), FTC and differentiation under the integral; then
  `Φ_t ∘ ψ_t = graphImm f_t` by `graphImm_eq`.
- (d) needs, for `MM` `IsSolution`: `T ≤ D.T₀`, `JointlySmoothOn`, `jets_mem` (tube lemma from `f_0 = 0`),
  `eqn` via `lam_cwData_F` (`Bridge/Realizable.lean`), and a constructor `M → ℝ` to `SmoothCcTensor g 0 0`.
- (e) continuation in time: restart at the sup of the agreement set (Weinstein data of `Φ_{t*}`).
- (c) analysis core done: `Flow/Potential.lean` (leaf file, Mathlib imports only, 19 s): `timePot θ (t, y) = −∫₀ᵗ θ`,
  `hasDerivWithinAt_timePot` (`∂ₜ = −θ`), `hasFDerivAt_timePot` (`D_y = ξ` given `ξ(0) = 0`, `∂ₜξ = −D_yθ`),
  `hasFDerivWithinAt_of_partial`, `contDiffOn_of_partial` (smooth partials on `[0, T] × B` ⇒ smooth; this avoids a
  smooth parametric-integral theorem, which Mathlib does not have).
  Still to do for (c): (c1) joint smoothness of `(s, y) ↦ flowPot J (Ψ(·, ξ(s, ·))) y` (iterate
  `contDiffOn_slice_fderiv`, `contDiffAt_HOfP`, `contDiffAt_ginvOf`, as in `contDiffOn_flowPot`); (c2) chart assembly;
  (c3) global `f_t` and `Φ_t ∘ ψ_t = graphImm f_t` (needs invariance of `flowPot` under transition maps).
- (c) done (2026-11-13). `Scalar/PotFamily.lean` `contDiffOn_flowPot_family`; `Flow/GaugePotential.lean`
  (`flowPotAt E J Φ s m`, `gaugePot E J Φ ψ t x = −∫₀ᵗ flowPotAt (ψ_s x)`, `flowPot_gaugeSec`, `gaugePot_chart`);
  `Flow/GaugeGraph.lean` **`exists_gauge_graph`**: for a flow `Φ` from `F` there are `δ`, jointly smooth `ψ`
  (`ψ_0 = id`) with `f_t = gaugePot E J Φ ψ t` jointly smooth, `∂ₜf_t = −flowPotAt E J Φ t (ψ_t x)`,
  every point covered (`Covers`), and `Φ_t ∘ ψ_t = graphImm E J F f_t` on `[0, δ]`.
- Remaining: (d) turn `f_t` into `u : ℝ → SmoothCcTensor g 0 0` with `fnOf g (u t) = f_t` and prove
  `IsSolution` (then `flow_unique_of_graph` gives agreement on `[0, δ']`); (e) continuation in time.
  Scoping of (d): `IsSolution` (`MM/ShortTime/Setting/Equation.lean:112`) needs `T ≤ D.T₀` (`cwData.T₀ = 1`),
  `JointlySmoothOn g 0 0 (Icc 0 T) u` (`MM/ShortTime/Setting/Jet.lean:53`: `ContMDiffOn` of the total-space map on
  `univ ×ˢ S`, note the order `M × ℝ`), `u 0 = u₀`, `jets_mem` (`mmDom g J F`, `Bridge/Data.lean`), and `eqn` in
  the model fibre. Missing ingredient: a constructor from a smooth `f : M → ℝ` to `SmoothCcTensor g 0 0` with
  `fnOf g u = f` (inverse of `lam`, `MM/ShortTime/MM/PairingBasis.lean:48`; `unitZeroSec`), jointly smooth in
  time. The reverse-direction lemmas are in `Bridge/Realizable.lean` (`lam_cwData_F`, `mem_graphDom_of_good`,
  `flowPot_chart_indep`) and `Flow/Velocity.lean` (`wOf`, `contDiffOn_wOf`).
- (d), (e) done (2026-11-13). **`CWFlow.Bridge.flow_unique`** (`Flow/FlowUnique.lean`), axioms
  `propext, Classical.choice, Quot.sound`: two `IsFlow E J T Φᵢ` with `Φ₁ 0 = Φ₂ 0` agree on `[0, T]`.
  New files: `Bridge/ScalarTensor.lean` (`scalarTensor`, `scalarFam`, `jointlySmoothOn_scalarFam`; built on MM's
  `unit00`), `Bridge/ScalarSolution.lean` (`isSolution_scalarFam`), `Flow/ShortUnique.lean`
  (`flowPot_chartRep_comp`, `exists_time_graphDom`, `isSolution_gaugePot`, `flow_unique_short`),
  `Flow/FlowUnique.lean` (`IsFlow.shift`, `flow_unique`).
  Statement notes: it takes an auxiliary Riemannian metric `g` on `M` as an argument (only used to phrase the MM
  equation) and `E`, `V` in one universe. Not yet done: full `lake build`, commit, paper/blueprint text.
  Final statement without the auxiliary metric: **`CWFlow.flow_unique_of_immersion`** (`Flow/UniqueMain.lean`,
  with a `#guard_msgs` axiom check), companion of `exists_flow_of_immersion`.

## Self-shrinkers move by homothety (2026-11-16, uncommitted; each file compiled, axioms clean)

Added for `../WhitneyFlow` (the explicit examples of `../Whitney` as solutions of the flow):
- `Scalar/Scaling.lean`: `flowVel_smul` etc., the scaling law for the basis-free definitions.
- `Scalar/LinearChange.lean`: invariance of `meanCurv`, `flowPot`, `flowVel`, `perpOf` under a linear
  equivalence `A : E' ≃L[ℝ] E` between two different domain spaces.
- `Flow/NormalFlow.lean`: **`exists_flow_of_normal_family`**, Claim 3.3 for an arbitrary family `G_t` of Lagrangian
  immersions, smooth on `Icc 0 T × M` in charts, whose time derivative is `flowVel + tangent`: there are
  diffeomorphisms `χ_t`, `χ_0 = id`, with `G_t ∘ χ_t` an `IsFlow`. (`FlowExistence.lean` has this only for the
  graph family of a scalar solution; the new file repeats `TanField`/`FlowExistence` with `flowRep E G`.)
- `Flow/Shrinker.lean`: `IsShrinker E J F c`, `shrinkRadius`, **`exists_homothetic_flow`**,
  **`homothetic_flow_unique`**, `range_flow_of_shrinker`.
- `Flow/LocalParam.lean`: `isLagImmersion_and_isShrinker_of_param`, from explicit local parametrizations to the
  chart statements.
