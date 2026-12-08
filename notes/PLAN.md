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

## The full paper (2026-11-16)

Pinned sources: `lit/cw/` (arXiv:2403.13997v2), `lit/jls/` (Joyce–Lee–Schoen, arXiv:0902.3338). The text to
formalize is `lit/CW-blueprint-2026-11-16.tex` (PDF next to it): definitions, target statements, repaired proofs,
map of existing Lean material, work packages P1–P14 in four tiers. Tier 1 (`ℂⁿ`: volume monotonicity and the
extension theorem, Thm 4.1 with all of Section 4) comes first and needs no Darboux theorem; tier 2 is Section 3 in
a compact almost Kähler manifold; tier 3 the uniform Darboux charts and Thm 4.1 there. Nothing of tiers 1–3 is
started.
Decisions (user, 2026-11-16): (1) tier 1 statements are written against general Darboux data, first prototypes in
`ℂⁿ`; (2) `∫_L`, `A` and the ambient metric are defined through charts, comparison lemmas with
DifferentialGeometry later if wanted; (3) `M` compact or `ℂⁿ` throughout. Routine Lean is written by Sonnet
agents, one or two at a time; new tier 1 analysis lives under `CWFlow/Interp/` (Euclidean lemmas, narrow Mathlib
imports) and `CWFlow/Extension/`.

### Tier 1 progress (2026-11-16, uncommitted; each file recompiled by the main session, axioms clean)

`CWFlow/Interp/` (Euclidean lemmas, narrow Mathlib imports, written by Sonnet agents from fixed statements):
`RealLemmas` (`discrete_convex_le`, `exists_iteration_const`), `LogConvex` (`discrete_logconvex_le`),
`RadialLift` (`radial_lift`, blueprint Prop. 5.4 Step 3), `HamiltonStep` (`gradSq`, `hessSq`,
`integral_gradSq_rpow_le`, `hamilton_step`, `hamilton_step_sup`), `Jets` (`jet j ξ` valued in
`PiLp 2 ((Fin j → Fin n) → V)`, `sum_norm_fderiv_jet_sq`, comparison with `iteratedFDeriv`), `Hamilton`
(`hamilton_interp` with constant `(n+2m)^{m(m-j)}`, `integral_prod_norm_jet_le` = blueprint Lemmas 5.11, 5.12),
`SupBound` (`norm_le_integral_norm_iteratedFDeriv` = Lemma 5.15).
Change of plan against the blueprint: Lemma 5.13(c) and (W3) are dropped (they need cutoffs with quantitative
bounds and the iteration lemma). As in the paper, lower order terms are kept on the right-hand sides
(`ε·Σ_{i≤m}∫_{B_R}|Dⁱf|² + C_ε`) and removed at the end through Lemma 5.20 and CW Lemma 4.10.
Added: `Interp/BallInterp` (`ballEnergy`, `jet_congr_of_eventuallyEq`, `exists_global_of_contDiffOn`,
`exists_cutoff_energy`, `exists_const_prod_jet_ball`, `exists_const_prod_jet_ball_lt` = CW Lemma 4.9);
in progress: `Interp/ThreeOrders` (CW Lemma 4.10), `Interp/ClosureExt` (blueprint Lemma 5.21).

Next design juncture (main session, not delegated): the chart calculus of blueprint §5.3 (P4, P6). Pointwise norm
bounds are not enough, because the proof of Prop. 5.16 differentiates the expressions in `x` (integration by
parts) and in `t`. Plan: operators are functions on jet space, `P[φ](x) = 𝔭(x, j^Nφ(x))`, in a class "symbols of
weight `w`": all partial derivatives of `𝔭` in the jet slots are bounded, on the admissible set
(`|D²φ| ≤ 2c₀`, `|D³φ| ≤ K'`), by the weight sums `Σ Π ‖D^{3+jᵢ}φ‖` with total weight lowered by the weights of
the differentiated slots. This class is closed under products, composition with smooth functions, total
`x`-derivative (weight +1) and gives `∂ₜ` by the chain rule with `∂ₜ j^Nφ = j^N(pot)` (weight +4). In `ℂⁿ` the
graph is `x ↦ (x, ∇φ(x))` in `E × E`, `C_{abc} = φ_{abc}` exactly, `g = 1 + (D²φ)²`.
Done and verified: `Interp/ThreeOrders` (`exists_const_jet_three_orders`), `Interp/ClosureExt`
(`exists_contDiffOn_closure_of_bounded`). P5 is complete.

Design of the chart calculus, fixed 2026-11-16 (supersedes the "Σ Π" weight sums above and blueprint Def. 5.8,
Cor. 5.14):
- Jet space `J N = (m : Fin (N+1)) → Z m`, `Z m = PiLp 2 ((Fin m → Fin n) → ℝ)` (so `jet m φ x ∈ Z m`); slot `m`
  has weight `m - 3`. Symbols are functions `𝔭 : E × J N → W`; `P[φ](x) = 𝔭(x, jφ(x))`.
- Weight function `Ω_v^{≤ℓ}(ζ) = 1 + Σ_{1≤j≤min(v,ℓ)} ‖ζ_{3+j}‖^{v/j}` (real exponents). By Young,
  `Ω_a Ω_b ≤ C Ω_{a+b}` and `‖ζ_{3+j}‖ Ω_v ≤ C Ω_{v+j}`; and `∫_{B_ρ} Ω_v(jφ)² ≤ C(1 + Σ_{i≤v}∫_{B_R}|D^{3+i}φ|²)`
  directly from `hamilton_interp` with a cutoff, `∫_{B_ρ} Ω^{≤m}_{2m-1}(jφ) ≤ ε·(…) + C_ε` from exponents
  `(2m-1)/j < 2m/j`. So only single-factor powers are integrated; the product lemmas are not needed.
- Symbol class `𝔖(w, ℓ)`: for all `r` and slots `m₁..m_r`,
  `‖D^r_ζ 𝔭(ζ)[δ¹..δʳ]‖ ≤ C Ω^{≤ℓ}_{w - Σ wt(mᵢ)}(ζ) Π‖δⁱ_{mᵢ}‖` on the admissible set (zero if the index is
  negative). Closed under products, smooth functions of weight-0 symbols, total derivative
  `(𝔇𝔭)(ζ)(e) = D𝔭(ζ)[σ_e ζ]` (`σ_e` = shift of slots, weight +1); `D_x(𝔭∘jφ) = (𝔇𝔭)∘jφ` when `𝔭` does not
  depend on the top slot; `∂ₜ(𝔭∘jφₜ) = D𝔭(jφ)[j(∂ₜφ)]`.
- In `ℂⁿ` first rescale the flow so that `K ≤ c₁` and the charts have scale 1.
Done and verified: `Interp/BallHamilton` (`norm_jet_jet : ‖jet j (jet i ξ) x‖ = ‖jet (j+i) ξ x‖`,
`exists_const_jet_rpow_ball`, `exists_const_jet_rpow_ball_lt`), `Extension/Weights` (`Om`, `Om_mono`,
`exists_Om_mul`, `exists_mul_Om`, `exists_Om_le_eps`, `Om_two_mul`).
In progress: `Extension/Symbols` (definitions `Z`, `J`, `P`, `jp`, `Slot`, `wt`, `comp`, `aOf`, `OmZ`,
`IsSymbol A w ℓ 𝔭` with the bound `‖Dʳ𝔭(p)[δ]‖ ≤ C Σ_{s : Fin r → Slot} OmZ(w − Σ wt(sᵢ)) ℓ (aOf p) Π comp(sᵢ)(δᵢ)`;
`norm_le`, `fderiv_le`, `mono`, `add`, `clm_comp`, `isSymbol_slotProj`, `isSymbol_of_low`) and
`Extension/JetTime` (`dt`, `hasDerivAt_jet_slice`: jets commute with `∂ₜ`).
Still to specify after these: products (`B(𝔭,𝔮) ∈ 𝔖(w+w', max ℓ ℓ')`, needs the Leibniz formula for
`iteratedFDeriv`), total derivative `𝔇` with `𝔖(w,ℓ) → 𝔖(w+1,ℓ+1)` and the realization
`D_x(𝔭 ∘ jp φ) = 𝔇𝔭 ∘ jp φ` for `N ≥ w + 4`, the time derivative `∂ₜ(𝔭 ∘ jp φₜ) = D𝔭[(0, j(∂ₜφ))]`, the integral
bounds for `Om(aOf (jp φ x))` from `BallHamilton`, then the geometric symbols in `ℂⁿ` (`g = 1 + ζ₂²`, `C = ζ₃`,
`𝔱_k`, `pot`) and blueprint Prop. 5.16.
Done and verified: `Extension/Symbols` (493 lines, all parts), `Extension/JetTime` (`dt`, `contDiffOn_dt`,
`hasDerivAt_jet_slice`, and `iteratedFDeriv_cons_eq_snoc`), `Extension/SymbolDeriv` (`contract`,
`fderiv_jet_eq_contract`, `shift`, `totalD`, `hasFDerivAt_symbol_jp` for `w + 4 ≤ N`, `aOf_jp`,
`norm_symbol_jp_le`, `contDiffOn_symbol_jp`).
In progress: `Extension/SymbolProd` (`IsSymbol.bilin`), `Extension/WeightIntegral` (`aJet`, `energy3`,
`exists_const_integral_Om_sq`, `exists_const_integral_Om_odd`), `Extension/SymbolTime`
(`hasDerivAt_symbol_slice`, `IsSymbol.fderiv_jets_le`).
Then: `totalD` maps `𝔖(w,ℓ)` to `𝔖(w+1, max ℓ w + 1)` (needs `bilin`; low slots bounded on `A`; `w + 4 ≤ N`).
Functions on charts are made globally smooth in `x` by a spatial cutoff before these lemmas are applied
(`exists_global_of_contDiffOn`; for time-dependent `Φ` multiply by `χ(x)`).
Done and verified (2026-11-17): `Extension/SymbolTime`, `Extension/WeightIntegral`, `Extension/SymbolProd`
(`IsSymbol.bilin`, `.smul`, `.mul`; helpers `iotaP`, `Dsl`, `BU`, `bu_deriv`). In progress:
`Extension/SymbolTotalD` (`IsSymbol.congr`, `.sum`, `isSymbol_comp_low`, `IsSymbol.Dsl`, `IsSymbol.totalD`).

Next (design fixed, not yet assigned): geometric symbols in `ℂⁿ`, for the graph `x ↦ (x, ∇φ(x))` in `E × E`,
`u = ζ₂` as a matrix:
- `g = 1 + u uᵀ` (positive definite without assuming symmetry), `g⁻¹`, `√det g`: globally smooth functions of
  `ζ₂`, symbols of weight 0 by `isSymbol_comp_low`; `Γ^c_{ab} = g^{cd} ζ₃(a,b,f) u_{df}` (weight 0).
- `C = ζ₃`; `𝔱₁ = ζ₃`, `𝔱_{k+1} = cons(𝔇 𝔱_k) − Γ ∗ 𝔱_k`, valued in `Z n (k+2)`; `𝔱_k ∈ 𝔖(k-1, k-1)`;
  CW Lemma 4.7: `𝔱_k − ζ_{k+2} ∈ 𝔖(k-2, k-2)` for `k ≥ 2`, because `𝔇 ζ_m = ζ_{m+1}`.
- `pot = −g^{cd} g^{ab} 𝔱₂(d,a,b,c)` (weight 1); density `e_k = |𝔱_k|²_g √det g` (weight `2(k-1)`).
- General immersions (for the chart-free energy `E_k` and for `|A|`): `C_X(a,b,c) = ⟨D²X(a,b), J DX c⟩`,
  `Γ_X = g_X⁻¹⟨D²X(a,b), DX·⟩`, `∇S = DS − Σ S(…Γ…)`; for the graph parametrization these are the symbols
  evaluated on `jp φ` (by `hasFDerivAt_symbol_jp`). Bridge to the existing definitions:
  `CWFlow.flowPot J (graph φ) x = pot (jp φ x)`.
Done and verified (2026-11-17): `Extension/SymbolTotalD` (`IsSymbol.congr`, `.sum`, `isSymbol_comp_low`,
`IsSymbol.Dsl`, `IsSymbol.totalD`; the abstract calculus is complete), `Extension/TensorOps` (`slotN`, `curryZ`,
`Dz`, `IsSymbol.Dz`, `Dz_slotN`, `Dz_jp_apply`, `actG`), `Extension/GraphCoeff` (`low23`, `gMat = 1 + u uᵀ`,
`ginvFun`, `volFun`, `gamFun`, `one_le_det_gMat`, `ginvFun_quadratic_le`, smoothness, `isSymbol_g/ginv/vol/gam`).
In progress: `Extension/CovSymbols` (`gamSym`, `tSym k = ∇^k C ∈ Z n (k+3)` of weight `(k,k)`,
`sSym k = tSym k − ζ_{k+3}` of weight `(k-1,k-1)` = CW Lemma 4.7, `tSym_succ_jp_apply`, `potSym` of weight 1),
`Extension/GNorm` (`gNormSq h T`, `gInner`, `gForm`, `lam^m ‖T‖² ≤ |T|²_h ≤ ‖T‖²`, smoothness).
Note the index shift against the blueprint: `tSym k` is `∇^k C` (blueprint `∇^{k-1}A` is `tSym (k-1)`).
Still unspecified in Lean: bridge `CWFlow.flowPot J (graph φ) = potSym ∘ jp φ`; general (non-graph) `C`, `∇^k C`,
`|A|`, chart-free `E_k`; graph radius and covers (P3); first variation (P2); local inequality (P6); global
inequality (P7); conclusion (P8).
Done and verified (2026-11-17): `Extension/CovSymbols` (`isSymbol_tSym`, `isSymbol_sSym` = CW Lemma 4.7,
`tSym_succ_jp_apply`, `potSym`, `isSymbol_potSym`, `isSymbol_potSym_sub`, `Dz_add`, `IsSymbol.sub`).
In progress: `Extension/GNorm`, `Extension/JetSymm` (`jet_swap_first`, `jet_comp_perm`), `Extension/SymbolLow`
(`totalD_add/sub/clm_comp/sum`, `totalD_bilin`, `totalD_comp_low2`, `isSymbol_totalD_comp_low2`).

Proof plan for the local evolution inequality (blueprint Prop. 5.16), in the Lean indexing (`T = tSym k` has
weight `k`, top order of the estimate is `m̄ = k + 2`, i.e. `D^{k+5}φ`). Let `p = jp φₜ x`, `ψ = ∂ₜφ = potSym ∘ jp φₜ`
(normalize the constant of integration to `0`), `Q = gForm (ginv)`, `V = vol`, `S = sSym k`, `e = Q(T,T) V`.
`∂ₜe = 2 Q(∂ₜT, T) V + ∂ₜ(QV)(T,T)`, `∂ₜT = jet (k+3) ψ + DS(p)[(0, jψ)]` (chain rule `hasDerivAt_symbol_slice`).
- (C) `∂ₜ(QV)`: only slot 2; `‖jet 2 ψ‖ ≤ C Om 3 3`, times `|T|²`: total weight `2k+3 = 2m̄-1`, factors `≤ m̄`:
  `exists_const_integral_Om_odd`.
- (B) `DS[(0, jψ)]`: slots `m ≤ k+1` give weight `(k-1-wt m) + (m+1) + k ≤ 2m̄-1`, same lemma; the top slot
  `m = k+2` is linear, `c₁(p)·jet (k+2) ψ`, and `jet (k+2) ψ` contains `D^{k+6}φ`: one integration by parts.
- (A) `2∫ρ² Q(jet (k+3) ψ, T) V`: `jet m ψ = (Dz^m potSym)(p)` and `Dz^m potSym = −G∗ζ_{m+4} + R_m` with
  `R_m ∈ 𝔖(m,m)` (needs the sharp rule: `totalD` of a function of `ζ₂` has weight 0, `SymbolLow`). Two integrations
  by parts on the leading term, moving the two contracted indices of `pot` (`d`, `a` in `g^{cd}g^{ab}φ_{dabc}`),
  which needs symmetry of jets (`JetSymm`), give `−2∫ρ² |D^{k+5}φ|²_{g} V ≤ −2 λ^{k+5} ∫ρ² ‖jet (k+5) φ‖²`
  (`le_gNormSq`), plus terms `D^{k+5}φ ∗ (weight ≤ k+1)` and `R ∗ (…)`, handled by Cauchy–Schwarz with `ε` and
  `exists_const_integral_Om_sq`.
Result: `d/dt ∫ρ² e ≤ −c₀∫ρ²‖jet (k+5) φ‖² + ε∫_{B₃}‖jet (k+5) φ‖² + C_ε(1 + energy3 (k+1) 3 φ)`; the order
`k+4` part of `energy3 (k+1)` is then removed with `exists_const_jet_three_orders`.
Done and verified (2026-11-17): `Extension/GNorm`, `Extension/JetSymm` (`jet_cons_eq_fderiv`, `jet_swap_first`,
`jet_comp_perm`), `Extension/SymbolLow` (`totalD_add/sub/neg/const/clm_comp/sum`, `totalD_bilin/mul/smul`,
`totalD_comp_low2`, `isSymbol_totalD_comp_low2`, `isSymbol_totalD_ginv/g/vol`). 25 files, 6709 lines.
In progress: `Extension/JetOfSymbol` (`jetSym 𝔭 m` = iterated `Dz`; `isSymbol_jetSym`: weight `(w+m, max ℓ w + m)`
for `w + m + 3 ≤ N`; `jet_symbol_jp : jet m (𝔭 ∘ jp φ) x = jetSym 𝔭 m (jp φ x)`; `topPot m`;
`isSymbol_jetSym_potSym_sub : jetSym potSym m − topPot m ∈ 𝔖(m, m)`), `Extension/EnergySymbol` (`qSym`, `eSym k`,
`isSymbol_eSym : 𝔖(2k, k)`, `ginvFun_quadratic_ge` with `lam = (1 + ‖u‖²)⁻¹`, `eSym_le`, `le_eSym`).
Then, for the local inequality: the time derivative of `eSym k ∘ jp φₜ` split into terms (A), (B), (C) of the
plan above; the two integrations by parts for (A); the assembly.
Done and verified (2026-11-17): `Extension/EnergySymbol` (after renaming `contDiff_coord` to `contDiff_coordG` in
`GNorm.lean`: name clash with `GraphCoeff.lean`), `Extension/JetOfSymbol` (`jetSym`, `isSymbol_jetSym`,
`jet_symbol_jp`, `jet_cons_eq_fderiv_of_contDiffAt`, `topPot`, `isSymbol_topPot`, `isSymbol_jetSym_potSym_sub`,
`isSymbol_of_coord`). 27 files, about 7200 lines. When two agents run in parallel, give them disjoint name
prefixes for helper lemmas.

Refined plan for term (A) of the local inequality (correcting the sketch above: the two derivatives to move are one
from each traced pair of `pot = −g^{cd} g^{ab} φ_{dabc}`, namely `a` and `c`; moving an index of `I` gives traces,
not the full norm). With `I = (i, I')`, `|I| = k+3`, `ψ = pot ∘ jφ`, `∂_{I'}ψ = topPot_{k+2} + R_{k+2}`,
`R_{k+2} ∈ 𝔖(k+2, k+2)`:
- A2 `= 2∫ρ² V g^{IJ} (∂_i R_{I'}) T_J = −2∫ R_{I'} ∂_i[ρ² V g^{IJ} T_J]`: weight `(k+2) + (k+1) = 2m̄ − 1`, odd lemma.
- A1b `= −2∫ρ² V g^{IJ} ∂_i(g^{cd} g^{ab}) φ_{I'dabc} T_J`: one integration by parts (index `a`), then
  `D^{k+5}φ ∗ (weight ≤ k+1)`, Cauchy–Schwarz with `ε` and `exists_const_integral_Om_sq`.
- A1a `= −2∫ρ² V g^{IJ} g^{cd} g^{ab} φ_{Idabc} T_J = −2∫ φ_{Idb} ∂_a∂_c[ρ² V g^{IJ} g^{cd} g^{ab} T_J]`; the term
  with both derivatives on `T_J` has top part `φ_{Jac}` and gives `−2∫ρ² V |D^{k+5}φ|²_g` (full pairing
  `I↔J, d↔c, b↔a`; `le_gNormSq`, `jet_comp_perm`); everything else is `D^{k+5}φ ∗ (weight ≤ k+1)` with
  coefficients `ρ², ρ Dρ, Dρ², ρ D²ρ` times symbols.
(B-top) is like A1b. Tools being written: `Extension/JetIBP` (integration by parts for jets against compactly
supported weights), `Extension/SliceSmooth` (slices of `Φ`, joint smoothness of `𝔭(jp φ_s x)`, derivative under
the integral).
Done and verified (2026-11-17): `Extension/JetIBP` (`integral_jet_cons_mul`, `integral_jet_cons_cons_mul`,
`integral_jet_insertNth_mul`, `jet_insertNth_eq_cons`, `jet_snoc_eq_cons`), `Extension/SliceSmooth`
(`contDiff_slice`, `contDiff_dt_slice`, `contDiffOn_jp_slice`, `contDiffOn_symbol_slice`,
`isOpen_symbol_slice_dom`, `hasDerivAt_integral_mul_slice`).
Remaining for the local inequality (not yet assigned): pointwise formula for `∂ₜ(eSym k ∘ jp φₜ)` with the split
`tSym = ζ_{k+3} + sSym`; bounds of the (B-low), (C), (A2) terms by `Om (2(k+2) − 1) (k+2)`; the integrations by
parts A1a, A1b, B-top; assembly.
Done and verified (2026-11-17): `Extension/EvolPointwise` (`admSet`, `GraphEvol N K R T Φ`,
`GraphEvol.jet_dt_eq`, `cTop`, `fderiv_eSym_split`, `exists_const_dt_eSym_sub_le` for `1 ≤ k`, `k + 7 ≤ N`:
`∂ₜ(eSym k) = 2 q(jet (k+3) ψ + cTop(jet (k+2) ψ), T) V + O(Om (2k+3) (k+2))`). The case `k = 0` is false as
first stated (coefficient terms need a factor of weight 3) and is not needed: `E` for `k = 0` is `∫|A|² ≤ K² Vol`.
Next: the integrated leading terms (A1a, A1b, A2, B-top of the plan above) and the assembly of the local
inequality.
In progress (2026-11-17): `Extension/LocalWeight` (`locWeight ρ 𝔣 φ x = ρ x ^ 2 * 𝔣 (jp φ x)`: globally smooth,
compactly supported, `fderiv_locWeight`, `fderiv_fderiv_locWeight`) and `Extension/EvolWeights` (`sharp`,
`gInner_eq_sum_sharp`, `wSym k = vol • ♯(tSym k)`, `qSym_mul_vol_eq`, `wCoef`, weights of `wSym`, `Dz wSym`,
`Dz (Dz wSym)`). With these the integrated leading terms read
`L = 2 Σ_I ∫ (jet (k+3) ψ + cTop(jet (k+2) ψ))_I · ρ² wSym_I`, and on `supp ρ`:
`jet (k+3) ψ = topPot (k+3) + rPot (k+2) + Dz(jetSym potSym (k+2) − topPot (k+2))` (`JetOfSymbol.Dz_topPot_sub`).
Terms: `topPot (k+3)` → A1a (two integrations by parts, indices `a`, `c`, `integral_jet_insertNth_mul` twice with
weight `locWeight ρ (gg · wSym_I)`), `rPot (k+2)` → A1b (one), `Dz(remainder)` → A2 (move the `Dz` back, odd weight),
`cTop(topPot (k+2))` → B-top (one), `cTop(remainder)` → odd weight directly.
Still needed for A1a: the top part of `Dz (Dz wSym)` (`= vol • ♯ ζ_{k+5}` with the two derivative indices first, up
to weight `k+1`), and the identification of the main term with `gNormSq ginv (jet (k+5) φ)` via `jet_comp_perm`.
Done and verified (2026-11-17): `Extension/EvolWeights`, `Extension/LocalWeight`. 32 files.
In progress: `Extension/IBPBounds` (`IsCutoff ρ Λ`; generic bounds for `∫ jet·locWeight`:
`exists_const_integral_locWeight_odd` (no IBP, symbol of weight `(2k+3, k+2)`),
`exists_const_integral_jet_locWeight` (one IBP, jet of order `k+6`, symbol of weight `(k,k)`),
`exists_const_integral_jet2_locWeight` (two IBPs, jet of order `k+7`, top term
`∫ jet (k+5) φ L · ρ² totalD(totalD 𝔣 e_c) e_a` kept)) and `Extension/WeightTop` (`sliceZ`, `liftTail`,
`Dz_clm_apply`, `wTop`, `isSymbol_Dz_Dz_wSym_sub : Dz (Dz wSym) − wTop ∈ 𝔖(k+1, k+1)`).
The generic bounds take an arbitrary index tuple `L` (jets are symmetric, so the first index can always be the one
integrated by parts); this removes the position bookkeeping from the plan above.
Then: express the leading terms as finite sums of such integrals with `𝔣 = (coefficient symbol)·(wSym coordinate)`,
identify the kept top term of A1a with `−2∫ρ² vol · gNormSq ginv (jet (k+5) φ)` (uses `wTop`, `jet_comp_perm`),
and assemble.
Done and verified (2026-11-17): `Extension/WeightTop`, `Extension/IBPBounds`. 34 files.
Remaining for the local inequality: (i) leading terms as finite sums of the generic integrals, with the kept top
term of A1a identified with `−2∫ρ² vol · gNormSq ginv (jet (k+5) φ)`; (ii) assembly with
`exists_const_dt_eSym_sub_le`, `hasDerivAt_integral_mul_slice`, `exists_const_integral_Om_odd`,
`exists_const_jet_three_orders`.
In progress (2026-11-17): the two halves of the integrated leading terms, both static statements about an
admissible `φ` (smooth, `jp N φ x ∈ admSet n N K` on `ball 0 3`) and a cutoff `ρ` (`IsCutoff ρ Λ`):
- `Extension/LeadingMain`: `exists_const_main_le`:
  `∫ρ²·2 Σ_I topPot (k+3) p I · wSym k p I ≤ −2 ((1+K²)⁻¹)^(k+5) ∫ρ²‖jet (k+5) φ‖² + ε∫_{B₂}‖jet (k+5) φ‖² + C(1 + energy3 (k+1) 3 φ)`.
- `Extension/LeadingLower`: `exists_const_lower_le`: the groups `rPot (k+2)`, `Dz(jetSym potSym (k+2) − topPot (k+2))`,
  `cTop(topPot (k+2))`, `cTop(remainder)` are bounded by `ε∫_{B₂}‖jet (k+5) φ‖² + ε·energy3 (k+2) 3 φ + C(1 + energy3 (k+1) 3 φ)`.
Then the assembly: on `ball 0 3`, `jet (k+3) ψ + cTop(jet (k+2) ψ) = topPot (k+3) + rPot (k+2) + Dz(rem) + cTop(topPot (k+2)) + cTop(rem)`
(`Dz_topPot_sub`, `GraphEvol.jet_dt_eq`), `qSym_mul_vol_eq`, `exists_const_dt_eSym_sub_le`,
`hasDerivAt_integral_mul_slice`, `exists_const_integral_Om_odd`, and `exists_const_jet_three_orders` to remove the
order `k+4` part of `energy3 (k+1)`.
Done and verified (2026-11-17): `Extension/LeadingLower` (`exists_const_group2..5_le`, `exists_const_lower_le`),
`Extension/LeadingMain` (`exists_const_main_le`; helper `lm_jet_eq_of_count`: tuples with the same index counts
give the same jet coordinate). 36 files, 10236 lines.
In progress: `Extension/LocalEvolution`, `exists_const_local_evolution` (blueprint Prop. 5.16 in `ℂⁿ`, for
`1 ≤ k`, `k + 7 ≤ N`): for `GraphEvol N K 3 T Φ`, `IsCutoff ρ Λ`, `t ∈ T`,
`d/dt ∫ρ² eSym k ≤ −2((1+K²)⁻¹)^(k+5) ∫ρ²‖jet (k+5) φ‖² + ε∫_{B₂}‖jet (k+5) φ‖² + ε·energy3 (k+2) 3 φ + C(1 + energy3 (k+1) 3 φ)`.
After it: P1 (general immersions: `C`, `∇^k C`, `|A|`, chart-free `E_k`, and that in graph coordinates these are the
symbols), the bridge `flowPot J (graph φ) = potSym ∘ jp φ` and `GraphEvol` from an `IsFlow` in an adapted chart,
P2 (first variation), P3 (graph radius, covers, partition of unity), P7 (global inequality), P8 (conclusion).
Done and verified (2026-11-17): `Extension/LocalEvolution`, **`exists_const_local_evolution`** (blueprint
Prop. 5.16 in `ℂⁿ`, one graph chart, `1 ≤ k`, `k + 7 ≤ N`), axioms `propext, Classical.choice, Quot.sound`.
The PDE core of Section 4 for a single chart is complete.

### Geometric side of tier 1 (design fixed 2026-11-17)

Everything about a general immersion is done in coordinates of the domain only, with the ambient space `V` an
abstract inner product space: `Extension/ImmCoord` (written by the main session, definitions only) has, for
`X : ℝⁿ → V`: `dX`, `ddX`, `gX` (matrix `⟨∂_aX, ∂_bX⟩`), `ginvZ`, `volX`, `gamX` (`Γ^c_{ab} = g^{cd}⟨∂_a∂_bX, ∂_dX⟩`),
`cX J X` (`C_{abc} = ⟨∂_a∂_bX, J∂_cX⟩`), `SX J X k = ∇^k C` by the same recursion as `tSym`
(`curryZ (fderiv S) − actG Γ S`), `eDens J X k = |∇^kC|²_g √det g`, `aNormSq = |C|²_g`, `jacM τ`, `pullZ A T`
(pullback by a matrix in every slot), `gradE`, `IsLagFrame J U` (isometric embedding `U : ℝⁿ → V` onto a
Lagrangian plane), `graphX J U y φ x = y + U x + J U ∇φ(x)`.
Reasons: (1) no coordinates on `V` and no unitary-invariance lemmas are needed, because a graph chart is the map
`graphX` itself; (2) the identification with the symbols (`SX (graphX …) k = tSym k ∘ jp φ`) is a direct
induction; (3) the only substantial tensor computation is reparametrization invariance,
`SX J (X∘τ) k z = pullZ (jacM τ z) (SX J X k (τ z))`, hence `eDens (X∘τ) z = eDens X (τ z)·|det Dτ|`.
(Considered and rejected: `V`-multilinear tensors `T_k` with tangential projections, for which invariance is
formal but the comparison with `tSym` needs the same product rule over slots plus the multilinear-map API.)
Assigned: `Extension/ImmSmooth` (positivity of `gX`, dependence on the germ, smoothness on open sets,
`SX_succ_apply`), `Extension/GraphBridge` (`gX_graphX = gMat (jet 2 φ)`, `gamX_graphX`, `cX_graphX = jet 3 φ`,
`SX_graphX`, `eDens_graphX = eSym k ∘ jp`, `lagrangian_graphX`), `Extension/PullZ` (`fderiv_pullZ_apply`,
`gNormSq_pullZ_inv`, `sqrt_det_conj`, `actG_pullZ`).
Next: `ImmReparam` (invariance, from `PullZ` + `ImmSmooth` + the transformation law of `gamX`), `ImmPot`
(`flowPot J X = −g^{cd}g^{ab}(SX 1)_{dabc}` for a Lagrangian immersion; `flowVel`; hence
`flowPot J (graphX …) = potSym ∘ jp` and the horizontal velocity `−u g⁻¹∇pot`), `|A|² = aNormSq` when
`dim V = 2n`. Then integration on `M` through a finite atlas and transfer to parametrizations (P1), first
variation (P2), graph radius and covers (P3), persistence and the gauge formula, the global inequality (P7),
conclusion (P8). The differential inequality is only needed at interior times `t₀ ∈ (0,T)`.
Also assigned: `Extension/ImmPot` (`trOf_eq_sum`, `muX`, `muX_eq`, `flowPot_eq_div`, `fderiv_gX_inv`,
`potX`, `flowPot_eq_potX`, `flowVel_eq_sum`).

Design notes for the stages after these (main session, 2026-11-17; not yet assigned):
- **Reparametrization** (`ImmReparam`): for `τ` smooth on open `N`, `τ(N) ⊆ Ω`, `det (jacM τ) ≠ 0`:
  `gX (X∘τ) z = Aᵀ gX X (τ z) A`, `cX` pulls back (uses Lagrangian), `gamX` transforms as in the hypothesis of
  `actG_pullZ` with `D a b c' = ∂_a A_{c' b}`, hence `SX J (X∘τ) k z = pullZ A (SX J X k (τ z))` and
  `eDens J (X∘τ) k z = eDens J X k (τ z)·|det A|`, `aNormSq` invariant.
- **Integration on `M`** without a measure on `M`: `n = finrank E`, `ι = toEuclidean : E ≃L ℝⁿ`; a parametrization
  is `(B, σ, κ)` with `B ⊆ ℝⁿ` open, `σ : ℝⁿ → M` smooth on `B`, `σ(B)` open, `κ` a smooth left inverse on `σ(B)`
  (atlas charts and graph coordinates are instances). A *natural density* is `𝔡 : (ℝⁿ → V) → (ℝⁿ → ℝ) → ℝⁿ → ℝ`
  that is germ-local, vanishes where the scalar argument vanishes near the point, and satisfies
  `𝔡 (X∘τ) (r∘τ) z = 𝔡 X r (τ z)·|det Dτ z|` (examples: `r·eDens`, `r·volX`, `pot·vol·g^{cd}μ_c ∂_d r`).
  `intM F ρ 𝔡 := Σ_i ∫ θ_i(σ_i y) 𝔡 (F∘σ_i) (ρ∘σ_i) y dy` over a finite atlas with a smooth partition of unity;
  the one theorem to prove is the transfer `intM F ρ 𝔡 = ∫_B 𝔡 (F∘σ) (ρ∘σ)` when `tsupport ρ ⊆ σ(B)`
  (change of variables in `ℝⁿ`), plus additivity in `ρ` and positivity. Then `E_k(F) = intM F 1 (r·eDens k)`.
- **Volume is nonincreasing** (needed for the bound `N₀` on the number of charts; the alternative, a multiplicity
  bound, needs more geometry): in the atlas charts and the flow parametrization, pointwise
  `∂_t volX = volX·g^{cd}μ_c ∂_d pot` for the normal velocity `J DX ∇pot`, and the divergence theorem on `M` in
  the form `Σ_i ∫ pot·vol·g^{cd}μ_c ∂_d θ_i = 0` (additivity of `intM` in `ρ` with `Σθ_i = 1`), using
  `∂_d(vol g^{cd}μ_c) = vol·pot` (`flowPot_eq_div`, `fderiv_gX_inv`, Jacobi's formula).
- **Graph radius** (blueprint Prop. 5.4, in `ℂⁿ`): for `F : M → V` with `|A| ≤ c₁`, `p ∈ M`, `y = F p`, `U` a
  Lagrangian frame spanning `dF(T_pM)`: coordinates `κ(q) = Uᵀ(F q − y)`, `v(q) = (JU)ᵀ(F q − y)`; on the open set
  `G` where `|κ| < 6`, `|v| < 1` and the tangent plane is a graph over `U` of slope `< 2c₀`, `κ` is a local
  homeomorphism; in local graph form `F = graphX J U y φ_loc`, and `|A|² = gNormSq (ginvFun u) (jet 3 φ) ≥
  (1+|u|²)⁻³ |D³φ|²` (`aNormSq_graphX`, `le_gNormSq`) gives `|∂(slope)| ≤ c₁(1+|slope|²)^{3/2}` along lifted rays,
  so the slope stays `≤ c₀` and `|v| ≤ 6c₀ < 1`; by compactness of `M` the lifts extend, `radial_lift` gives the
  section `σ` over `B₆`, its image is the component of `p` in `{|κ| < 6, |v| < 1}`, and the Poincaré lemma on
  the ball gives `φ` with `v∘σ = ∇φ`.
- **Persistence and gauge** (interior times only): `χ_t = κ∘Φ_t∘σ`, quantitative inverse function theorem
  (`ApproximatesLinearOn`), `∂_tχ_t = V₁(χ_t)` with `V₁ = −u g⁻¹∇pot` the horizontal part of `flowVel`,
  `∂_tφ = potSym∘jp φ + c(t)`; normalize the constant; extend `φ` globally in `x` by a cutoff (`GraphEvol`
  wants `ContDiffOn Φ (T ×ˢ univ)` and the equation on `ball 0 3`).
Done and verified (2026-11-17): `Extension/ImmCoord` (definitions), `Extension/ImmSmooth`, `Extension/PullZ`,
`Extension/GraphBridge` (`gX_graphX`, `gamX_graphX`, `cX_graphX`, `SX_graphX : SX J (graphX J U y φ) k x =
tSym k (jp N φ x)`, `eDens_graphX`, `aNormSq_graphX`, `lagrangian_graphX`, `injective_fderiv_graphX`; `φ`
globally smooth, use `SX_congr` etc. for germs). 41 files.
In progress: `Extension/ImmPot`, `Extension/ImmReparam` (`dX_comp`, `ddX_comp`, `gX_comp`, `cX_comp`,
`gamX_comp`, `SX_comp`, `eDens_comp`, `aNormSq_comp`), `Interp/BallPotential` (`exists_potential_ball`,
`eqOn_ball_of_fderiv_eq`, `norm_lt_of_fderiv_le_ball`: the slope bound along rays).
Graph radius, plan of proof in three files: (a) local graph representation at a point where the tangent plane is
transversal to `J U` (inverse function theorem, `V = U ⊕ JU` when `dim V = 2n`, Lagrangian ⇒ symmetric derivative ⇒
`exists_potential_ball`); (b) the open set `G` of points with a local graph representation of slope `< 2c₀`,
`κ` a local homeomorphism on it, uniqueness of local representations, closedness of the slope condition
(`‖v-part of L a‖ ≤ c₀ ‖κ-part of L a‖` is closed in `L` and implies transversality); (c) lifting of rays by
open-closed induction with compactness of `M`, `radial_lift`, identification of the component, the global `φ`.
Done and verified (2026-11-17): `Extension/ImmPot` (8 GB to compile: `LEAN_MIN_FREE_MB=300 scripts/compile1.sh`),
`Extension/ImmReparam`, `Interp/BallPotential`. `ImmCoord` now also defines `potX`, `muC`, `velX` (coordinate
`div(JH)`, `μ`, `J∇div(JH)`); downstream files recompiled.

Decisions of 2026-11-17 (main session, Opus) for the rest of tier 1:
- **Light/heavy separation.** Everything under `Extension/` except `ImmPot` imports only light files; the bridge
  from `IsFlow`/`IsLagImmersion` (heavy, `CWFlow.Scalar`/`Weinstein`) to the coordinate statements
  (`flowPot = potX`, `flowVel = velX`, chart readings) is done once, in heavy files at the end. In progress: split
  of `ImmPot` into `ImmDiv` (light: `fderiv_gX_inv`, `SX_one_apply`, `potX_eq_div`) and `ImmPot` (heavy:
  `flowPot_eq_potX`, `flowVel_eq_velX`).
- **Integration on `M`** (`Extension/IntM`, in progress): `ι : ℝⁿ ≃L E`, `IsLagImm ι J F` (light chart version of
  `IsLagImmersion`), `IsParam ι B σ`, natural densities `IsNatDens J e` with `e X h` (map, function), `densOf d`,
  `IntAtlas` (finite atlas + smooth partition of unity), `intM ι A F h e`, transfer `intM_eq_param`.
  `E_k(F) = intM ι A F 1 (densOf (eDens J · k))`, `Vol(F) = intM ι A F 1 (densOf volX)`.
- **Derivative of `E_k` at `t₀`**: with the time-`t₀` adapted cover and `ρ_j²` (`Σρ_j² = 1`, smooth on `M`),
  `E_k(t) = Σ_j ∫ ρ_j²(σ_j y) eDens(Φ_t∘σ_j)(y) dy` for ALL `t` (transfer with the fixed parametrizations `σ_j`
  of time `t₀`), so `E_k` is differentiable with the derivative under the integral. Pointwise at `t₀`:
  `Φ_t∘σ_j = G_t∘χ_t` with `G_t = graphX(φ_t)` (vertical gauge, `GraphEvol`) and `χ_t = horC∘Φ_t∘σ_j`, `χ_{t₀} = id`;
  by `eDens_comp`, `∂_t eDens(Φ_t∘σ_j) = ∂_t eSym(jp φ_t) + div(eSym·V)` at `t₀`, `V = ∂_tχ = horCL(velX)
  = −u g⁻¹∇pot` (weight `(2,2)`); integrated against `ρ_j²` the divergence gives `−∫ eSym V·∇ρ_j²`, bounded by
  `exists_const_integral_locWeight_odd` (weight `(2k+2, k+2) ≤ (2k+3, k+2)`).
- **Graph functions near `t₀`**: `φ(t,x)` from the parametrized inverse of `(t,y) ↦ (t, χ_t(y))` and the explicit
  potential `∫₀¹ ⟨v(t, c + s(x−c)), x−c⟩ ds`; equation `∂_tφ = potSym∘jp φ + c(t)` from `∂_t∇φ = ∇pot`
  (ω-pairing, `velX`); normalize by `−∫c`; globalize in `x` with a cutoff for `GraphEvol`.
- **Limit at `T`** (blueprint step 4): in the time-`t₀` graph coordinates, `∂_tχ = V(χ, t)` with all derivatives of
  `V` bounded on `B₅ × [t₀,T)`; a Euclidean lemma (Gronwall + `norm_iteratedFDeriv_comp_le` + Leibniz) bounds all
  joint derivatives of `χ` on `[t₀,T) × B₄`, then `exists_contDiffOn_closure_of_bounded` gives smoothness up to `T`.
  DifferentialGeometry's Seeley extension and closed-interval flows are for closed manifolds and are not needed.
In progress also: `Extension/GraphLocal` (`horC`, `verC`, `decomp_horC_verC`, `exists_graph_of_proj`: graph
representation over a ball where the horizontal projection is injective with invertible derivative).
Done and verified (2026-11-17): `Extension/ImmDiv` (light: `fderiv_gX_inv`, `SX_one_apply`, `potX_eq_div`),
`Extension/ImmPot` (heavy: `flowPot_eq_potX`, `flowVel_eq_velX`). In progress: `Extension/VolEvol` (Jacobi,
`hasFDerivAt_volX`, `cX_swap23`, `hasDerivAt_volX_slice`, `sum_gX_inv_inner_fderiv_velX`, `sum_fderiv_volX_muC`).
Library facts checked for the limit at `T` (decide when that stage is reached): Mathlib's
`ContDiffAt.iteratedFDeriv_comp_perm` needs analyticity (use `jet_comp_perm` via `ℝ × ℝⁿ ≅ ℝⁿ⁺¹` if a
hand Gronwall is chosen); `norm_iteratedFDeriv_comp_le`, `ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear`
exist; DifferentialGeometry has `borel_interval_extend_param` (Euclidean, extension in time but only on a
neighbourhood of one point in space) and `exists_isLocalFlow_contDiffOn_Ck` (Euclidean local flows of a globally
`C^k` field, no uniform time).
Done and verified (2026-11-17): `Extension/GraphLocal` (`horC`, `verC`, `horCL`, `verCL`, `decomp_horC_verC`,
`exists_graph_of_proj`). In progress: `Interp/RayLift` (`exists_ray_lift`: rays lift through a local homeomorphism
when partial lifts stay in a compact `K ⊆ U`).
Graph radius (blueprint Prop. 5.4) in `ℂⁿ`, design: for `F : M → V` with `IsLagImm ι J F`, `p ∈ M`, Lagrangian frame
`U` with `range U = dF(T_pM)`, `y₀ = F p`: `f = horC U y₀ ∘ F`, `U_open = {q | ‖horC(F q)‖ < 6, ‖verC(F q)‖ < 1,
horCL ∘ dF_q injective}` (open; `f` a local homeomorphism there by the inverse function theorem in charts).
Intrinsic slope of a Lagrangian `L` with invertible horizontal part: `S = verCL∘L∘(horCL∘L)⁻¹` as `Z n 2`
(chart-independent; `= jet 2 φ` for `graphX φ`); closed condition `slopeLE c L : ∀ a, ‖verCL (L a)‖ ≤ c‖horCL (L a)‖`
(implies injectivity of the horizontal part). `K = {q | ‖horC(F q)‖ ≤ ‖v‖, ‖verC(F q)‖ ≤ 6c₀, slopeLE c₀}` compact
`⊆ U_open`. A priori estimate along a partial lift `γ` of `s ↦ s v` (`‖v‖ < 6`): locally `F∘γ(s) = graphX φ_loc (s v)`,
`d/ds S = D³φ_loc[v]`, `‖jet 3 φ‖ ≤ (1+‖jet 2 φ‖²)^{3/2} |A|` (`le_gNormSq`, `ginvFun_quadratic_ge`), so with
`6c₁(1+c₀²)^{3/2} < c₀` the slope stays `< c₀` (1-D `norm_lt_of_fderiv_le_ball`), and `‖verC‖ ≤ 6c₀ < 1`.
Then `exists_ray_lift`, `radial_lift`, and `exists_graph_of_proj` on the section give `φ` on `B₆`.
Done and verified (2026-11-17): `Extension/IntM` (`IsLagImm`, `IsParam`, `isParam_chart`, `IsLagImm.comp_param`,
`IsNatDens`, `densOf`, `IntAtlas`, `exists_intAtlas`, `intM`, `intM_eq_param`, `intM_densOf_sum`,
`intM_densOf_nonneg`, `isNatDens_densOf_eDens`, `isNatDens_densOf_volX`). 48 files.
In progress: `Extension/Slope` (`slopeZ`, `slopeLE`, `slopeZ_comp`, `slopeZ_graphX`, `isClosed_slopeLE`,
`injective_horCL_of_slopeLE`, `slopeLE_of_norm_slopeZ_le`, `continuousAt_slopeZ`, `norm_jet3_sq_le`,
`norm_lt_of_deriv_le_Ico`, `exists_local_graph`).
Done and verified (2026-11-17): `Interp/RayLift` (`exists_ray_lift`). 49 files.
In progress: `Extension/ChartEnergy` (`exists_const_energy3_le_eSym`: chart part of CW Lemma 4.13, admissibility on
`ball 0 (R+1)` so that the `eSym` integrals over `ball 0 R` are integrable). The chart-free half (`∫_{B_R} eSym l ∘ jp φ
≤ E_l(F)` for a graph parametrization) follows from `intM_eq_param` with a cutoff `h ≤ 1` and monotonicity of
`intM` in `h` for nonnegative densities (to add).
Done and verified (2026-11-17): `Extension/ChartEnergy` (`exists_const_energy3_le_eSym`, admissibility on
`ball 0 (R+1)`). 50 files. In progress: `Interp/SupBall` (`exists_const_sup_jet`).
Done and verified (2026-11-17): `Extension/Slope`, `Interp/SupBall` (`exists_const_sup_jet`). 52 files.
In progress: `Extension/GraphRadiusLocal` (`dFq`, `goodSet`, `dFq_eq_comp`, `isOpen_goodSet`,
`isLocalHomeomorphOn_horC_goodSet`, `isClosed_slopeLE_dFq`, `exists_local_graph_M`), `Interp/ParamInverse`
(`exists_param_inverse`), `Extension/VolEvol`.
Next: graph radius assembly (a priori estimate along lifts with `norm_lt_of_deriv_le_Ico` and `norm_jet3_sq_le`,
`exists_ray_lift`, `radial_lift`, `exists_graph_of_proj` on the section; components `σ(B_ρ) =
connectedComponentIn {|horC F| < ρ, |verC F| < 1} p` for `0 < ρ ≤ 6`); `potX_comp`, `velX_comp` (invariance);
time-dependent graph functions near `t₀` (`ξ` from `exists_param_inverse`, `v = verC∘Y∘ξ`, explicit potential
`φ(t,x) = ∫₀¹ ⟨v(t,sx), x⟩ ds`, `∂_t∇φ = ∇potX(graph)` by the ω-pairing, normalize the constant).
Done and verified (2026-11-17): `Extension/VolEvol` (`vv_hasFDerivAt_det` (Jacobi), `hasFDerivAt_volX`, `cX_swap23`,
`hasDerivAt_volX_slice`, `sum_gX_inv_inner_fderiv_velX`, `sum_fderiv_volX_muC`). 53 files.
In progress: `Extension/PotReparam` (`potX_comp`, `muC_comp`, `velX_comp`).
Volume monotonicity on `M` (next, after `PotReparam`): with the atlas readings `X_i(t) = Φ_t∘σ_i`,
`Vol' = Σ_i ∫ θ_i∘σ_i · vol g^{cd}μ_c ∂_d p`; integrate by parts in each chart:
`= −Σ_i ∫ θ_i p² vol − Σ_i ∫_{B_i} D(X_i, θ_i∘σ_i)` with the natural density `D(X, h) = p·vol·g^{dc}μ_c ∂_d h`
(linear in `h`; `IsNatDens` from `potX_comp`, `muC_comp`, `gX_comp`, `volX_comp`, chain rule for `∂h`); each
`∫_{B_i} D(X_i, θ_i∘σ_i) = intM F θ_i D` (transfer, `tsupport θ_i ⊆ σ_i(B_i)`), and `Σ_i intM F θ_i D =
intM F 1 D = 0`. So `Vol' = −intM F 1 (p² vol) ≤ 0`.
Done and verified (2026-11-17): `Extension/GraphRadiusLocal`. 54 files.
In progress: `Extension/GraphRadiusLift` (`exists_radial_section`: a priori estimate along partial lifts, section
`σ` over `B₆` with slope `< c₀`, height `≤ 6c₀`, image = component of `p` in `goodSet 6`).
Then `Extension/GraphRadius` (final): `σ` is `IsParam` (locally `chartInv q ∘ s_loc`), `F∘σ` smooth Lagrangian with
`horC ∘ F ∘ σ = id`, `exists_graph_of_proj` on `B₆` gives `φ` (`ContDiffOn` on `B₆`, `φ 0 = 0`),
`‖jet 2 φ‖ ≤ c₀` from the slope bound (`slopeZ` chart change + `slopeZ_graphX` via a local global extension),
and `σ '' ball 0 ρ = connectedComponentIn {‖horC F‖ < ρ ∧ ‖verC F‖ < 1} p` for `0 < ρ ≤ 6`.
Done and verified (2026-11-17): `Extension/PotReparam` (`potX_comp`, `muC_comp`, `velX_comp`),
`Extension/GraphRadiusLift` (`exists_radial_section`), `Interp/ParamInverse` (`exists_param_inverse`), and
`Extension/FlowM` (main session: `IsFlowM ι J I Φ` (open time set, chart-joint smoothness, `IsLagImm`, velocity
`velX` in every chart), `volM`, `energyM`). 58 files.
In progress: `Extension/GraphRadius` (`graph_radius`, final form of blueprint Prop. 5.4), `Extension/TimeGraph`
(`exists_time_graph`), `Extension/VolChart` (`hasDerivAt_integral_volX`).
Done and verified (2026-11-17): `Extension/TimeGraph` (`exists_time_graph`; uses MM's light
`ShortTime.Analysis.ParamIntegral.contDiffOn_integral_Icc`), **`Extension/GraphRadius` (`graph_radius` = blueprint
Prop. 5.4 in `ℂⁿ`)**, `Extension/VolChart` (`hasDerivAt_integral_volX`). 61 files.
In progress: `Extension/TimeGraphFlow` (`contDiffOn_potX_family`, `contDiffOn_velX_family`,
`exists_time_graph_flow`: exact equation `∂ₜφ = potX`), `Extension/GraphAt` (`exists_lagFrame`, `graph_at`: graph
data at every point with `‖∇φ(x)‖ ≤ c₀‖x‖`, `‖F(σx) − F(σx')‖ ≤ (1+c₀)‖x−x'‖`), `Extension/VolM`
(`hasDerivAt_volM`, `volM_antitoneOn`).
Cover (next, blueprint Prop. 5.5): for points `p_j` with pairwise disjoint `D_{p_j}(1/8)`, cutoffs `χ_j = η∘horC_j∘F`
on `D_{p_j}(1/8)` (smooth on `M`, `Σχ_j ≤ 1`) give `N·vol(B_{1/16}) ≤ Vol(F)` (`volX(graph) ≥ 1`, transfer,
monotonicity of `intM` in `h`); a maximal such family exists; then every `q` lies in some `D_{p_j}(1)`: for
`m ∈ D_q(1/8) ∩ D_{p_j}(1/8)`, `F(D_q(1/8))` is within `(1+c₀)/4` of `F m`, so `D_q(1/8) ⊆ {‖horC_j F‖<1,
‖verC_j F‖<1}`, connected and meeting `D_{p_j}(1)`, which is a component.
Done and verified (2026-11-17): `Extension/GraphAt` (`exists_lagFrame`, `graph_at`). 62 files.
In progress: `Extension/Cover` (`exists_cover`), `Extension/VolM`, `Extension/TimeGraphFlow`.

Design of the global inequality (main session, 2026-11-17). Our index `k` (energy `E_k = ∫|∇^k C|²`, top order of the
local inequality `jet (k+5)`) is the blueprint's `k+1`.
- **Rescaling.** `Φ̃(s) = λΦ(λ⁻⁴s)` is again a flow (`velX(λX) = λ⁻³velX(X)`), `|A|_{λΦ} = λ⁻¹|A|_Φ`; with
  `λ = max 1 (K/c₁)` it suffices to prove the extension theorem when `|A| ≤ c₁` (chart scale 1). Light lemmas
  `velX_smul`, `aNormSq_smul`, `IsFlowM.rescale` (to write).
- **Cover and partition at `t₀`.** `exists_cover` (with `Vol(Φ_{t₀}) ≤ Vol(Φ_0)` by `volM_antitoneOn`, so
  `N ≤ N₀ = Vol(Φ_0)/vol(B_{1/16})`); `η_j = η∘horC_j∘F` on `σ_j(B₆)` (0 elsewhere), `η = 1` on `B₁`, support in
  `B₂`; `ρ_j = η_j/√(Σ_l η_l²)` (`Σ_l η_l² ≥ 1` by the cover). In the graph coordinates of chart `j`, `η_l∘σ_j =
  η∘(U_lᵀ(graphX_j − y_l))` near points where it is nonzero, so `ρ_j∘σ_j` (extended by 0) is `IsCutoff (·) Λ` with
  `Λ = Λ(n, N₀, c₀, c₁, η)` (uses `‖jet 3 φ_j‖ ≤ (1+c₀²)^{3/2}c₁` from `norm_jet3_sq_le`).
- **Energy in the cover.** `E_l(Φ_t) = Σ_j ∫_{B₆} ρ_j²(σ_j x) eDens(Φ_t∘σ_j)(x) dx` for all `t` (transfer with the
  fixed `σ_j`), and `∫_{B_R} eSym l (jp φ_j) ≤ E_l` for `R < 6` (cutoff `h ≤ 1`, `= 1` on `σ_j(B_R)`, monotonicity of
  `intM` in `h`).
- **Chart derivative at `t₀`.** `Y(t,x) = Φ_t(σ_j x)`; `exists_time_graph_flow` gives `φ(t,x)`, `ξ`, with
  `∂ₜφ = potX(graphX φ_t)`; globalize `φ` in `x` by a cutoff (`= 1` on `B₄`) to get `GraphEvol N 2 3 (t₀−δ, t₀+δ) Φ`
  (admissibility with `K = 2` near `t₀` by continuity: at `t₀`, `|φ| ≤ 9c₀`, `|∇φ| ≤ 3c₀`, `|D²φ| ≤ c₀`,
  `|D³φ| ≤ 2c₁`). With `w = ρ_j²∘σ_j`: change variables `x = χ_t(y)`, `∫ w(y) eDens(Y_t)(y) dy =
  ∫ w(ξ(t,x)) eSym k (jp φ_t x) dx`; at `t₀`, `∂ₜξ = −V`, `V = horCL(velX(graphX φ))`, a symbol of weight `(2,2)`
  (`V_c = −Σ g^{ab} ∂_b pot · u_{ac}`). So `d/dt|_{t₀} = (LocalEvolution's D) − ∫ eSym·Dw·V`, and the last term is
  `≤ ε energy3 (k+2) 3 + C` (`exists_const_integral_Om_odd`, weight `(2k+2, k+2)`).
- **Absorption.** With `𝔇 = Σ_j ∫ ρ_j²‖jet (k+5) φ_j‖²`: (G1) `E_k' ≤ −2λ_K 𝔇 + εC(1 + Σ_{l≤k+2}E_l) + C(1 +
  Σ_{l≤k+1}E_l)` (chart Lemma 4.13 `exists_const_energy3_le_eSym` + comparison); (G2) `E_{k+2} ≤ C𝔇 + C(1 +
  Σ_{l≤k+1}E_l)` (`eSym ≤ ‖tSym‖²vol`, `tSym = jet + sSym`, `exists_const_integral_Om_sq`); (G3) `E_{k+1} ≤
  ε̃E_{k+2} + C_ε̃(1 + Σ_{l≤k}E_l)` (`exists_const_jet_three_orders`). Eliminate `E_{k+2}`, `E_{k+1}`:
  `E_k' ≤ C(1 + Σ_{l≤k}E_l)` (Target 3.8, `k ≥ 1`); `E_0 = ∫|A|² ≤ c₁²Vol`.
Done and verified (2026-11-17): `Extension/VolM` (`potSqVol`, `divDens`, `isNatDens_potSqVol`, `isNatDens_divDens`,
`intM_divDens_sum`, `intM_divDens_const`, `hasDerivAt_volM`, `volM_antitoneOn`). 63 files.
In progress: `Extension/Rescale` (`gX_smul`, `cX_smul`, `gamX_smul`, `SX_smul`, `aNormSq_smul`, `potX_smul`,
`velX_smul`, `IsLagImm.smul`, `IsFlowM.rescale`), `Extension/Cover`, `Extension/TimeGraphFlow`.
Done and verified (2026-11-17): `Extension/Rescale` (`potX_smul`, `velX_smul`, `aNormSq_smul`, `IsLagImm.smul`,
`IsFlowM.rescale`). 64 files. In progress: `Extension/EnergyCompare` (`intM_densOf_mono`, `eDens_eq_eSym_of_graph`,
`energyM_eq_sum`, `integral_eSym_le_energyM`), `Extension/Cover`, `Extension/TimeGraphFlow`.
Done and verified (2026-11-17): **`Extension/Cover` (`exists_cover` = blueprint Prop. 5.5)**, `Extension/GraphChart`
(main session: `IsGraphChart`, `exists_graphChart_cover`). 66 files.
In progress: `Extension/Partition` (`exists_partition_cutoff`: `Σρ_j² = 1`, each `ρ_j∘σ_j` an `IsCutoff (·) Λ` with
`Λ = Λ(N₀, c₀, K₃)`), `Extension/EnergyCompare`, `Extension/TimeGraphFlow`.
Note: untracked `bisect.py`, `tf_backup.txt` in the project root (10:45–10:48) are agent scratch, to be removed once
the `TimeGraphFlow` agent has reported.
Done and verified (2026-11-17): `Extension/EnergyCompare` (`intM_densOf_mono`, `eDens_eq_eSym_of_graph`,
`energyM_eq_sum`, `integral_eSym_le_energyM`, helper `ec_eDens_nonneg`). 67 files.
In progress: `Extension/GaugeTerm` (`potX_graphX`, `vSym`, `isSymbol_vSym`, `horCL_velX_graphX`,
`exists_const_gauge_term`), `Extension/Partition`, `Extension/TimeGraphFlow`.
Done and verified (2026-11-17): `Extension/TimeGraphFlow` (`contDiffOn_potX_family`, `contDiffOn_velX_family`,
`exists_time_graph_flow`), `Extension/GaugeTerm` (`potX_graphX`, `vSym`, `isSymbol_vSym`, `horCL_velX_graphX`,
`exists_const_gauge_term`). 69 files.
In progress: `Extension/ChartGraphEvol` (`exists_chart_graphEvol`: the flow in a time-`t₀` graph chart is a
`GraphEvol N 2 3` near `t₀`, with `Ψ(t₀,·) = φ₀` on `B₄` and the reparametrization `ξ`), `Extension/ChartAbsorb`
(`exists_const_eSym_top_le` (G2), `exists_const_eSym_next_le` (G3)), `Extension/Partition`.
Next: `Extension/ChartDeriv` — `HasDerivAt (s ↦ ∫_{B₆} ρ² eDens(Φ_s∘σ)) D t₀` and `D ≤` (LocalEvolution bound) +
gauge term, via `∫ ρ²(y) eDens(Y_t)(y) dy = ∫ ρ²(ξ(t,x)) eSym k (jp Ψ_t x) dx` (change of variables `y = ξ(t,x)`,
`eDens_comp`), `∂ₜξ(t₀,x) = −vSym(jp φ₀ x)` (differentiate `horC(Y(t, ξ(t,x))) = x`, `horCL_velX_graphX`).
Done and verified (2026-11-17): `Extension/ChartAbsorb` (G2 `exists_const_eSym_top_le`, G3
`exists_const_eSym_next_le`). 70 files. In progress: `Interp/EnergyGronwall` (`absorb_le`,
`bounded_of_deriv_le_sum`), `Extension/ChartGraphEvol`, `Extension/Partition`.
Done and verified (2026-11-17): `Interp/EnergyGronwall` (`absorb_le`, `bounded_of_deriv_le_sum`). 71 files.

Limit at `T` (main session, 2026-11-17, preferred route; decide details when reached):
- Restarting needs `Φ` jointly smooth on `[0,T] × M` (the existing gauge theorem for the reversed path
  `s ↦ Φ_{T−s}` needs a smooth family at `s = 0`); spatial `C^∞` convergence alone is not enough (exactness of the
  limit graph would need cohomology on `M`).
- (i) Graph functions in a time-`t₀` chart: `∂ₜφ = potSym∘jp φ_t` on `(t₀,T) × B₅`, all spatial jets bounded
  (pointwise bounds from the energies via `exists_const_sup_jet`, `exists_const_energy3_le_eSym`) and low jets `≤ 1`,
  so `jp N φ_t x` stays in a compact subset of `admSet n N 2`; any `𝔭` smooth on `admSet` is bounded along the
  solution, and `∂ₜ(𝔭∘jp φ_t) = (D𝔭[(0, jetSym potSym)])∘jp φ_t` (`hasDerivAt_symbol_slice`,
  `GraphEvol.jet_dt_eq`), `∂ₓ(𝔭∘jp φ) = totalD 𝔭∘jp φ`. Hence all mixed partials `∂ₜ^a D_x^b φ` are bounded.
  Joint derivatives from mixed partials need the symmetry of `iteratedFDeriv` for `C^∞` maps (Mathlib only has it for
  analytic maps); get it on `ℝ × ℝⁿ` through `ℝ × ℝⁿ ≃ ℝⁿ⁺¹` and `jet_comp_perm`. Then
  `exists_contDiffOn_closure_of_bounded` gives `φ` smooth on `[t₀,T] × B̄`.
- (ii) `χ_t = horC ∘ Φ_t ∘ σ` solves `∂ₜχ = V(t,χ)` with `V = vSym∘jp φ_t` (`horCL_velX_graphX`), smooth up to
  `T` by (i). Spatial derivatives of `χ`: `∂ₜ D^m χ = D^m(V(t,χ_t))`, Leibniz on `D^{m−1}(DV(χ)·Dχ)` separates the
  top term `DV·D^mχ`, the rest is bounded by `norm_iteratedFDeriv_comp_le` and the induction hypothesis; Gronwall.
  Mixed derivatives from the equation; joint from mixed as in (i); closure extension.
- Then `Φ_t(σ y) = graphX(φ_t)(χ_t y)` is smooth on `[t₀,T] × B`, so `Φ` is jointly smooth on `[0,T] × M`; `Φ_T`
  is a Lagrangian immersion with the flow equation by continuity; restart as blueprint step 5 (heavy files:
  gauge theorem for exact isotopies, `ShortTime.solution_continuous_dependence`, Claim 3.3, uniqueness).
Done and verified (2026-11-17): `Extension/ChartGraphEvol` (`exists_chart_graphEvol`). 72 files.
In progress: `Extension/ChartDeriv` (`exists_const_chart_energy_deriv`), `Extension/Partition`.
Then `Extension/GlobalIneq` (Target 3.8): at `t₀ ∈ I`, rescaled flow (`|A| ≤ c₁`), cover + partition at `t₀`,
`E_k(t) = Σ_j ∫_{B₆} ρ_j²∘σ_j · eDens(Φ_t∘σ_j)` for all `t` (`energyM_eq_sum`), derivative by
`exists_const_chart_energy_deriv` per chart, Lemma 4.13 (`exists_const_energy3_le_eSym` on `B₄` with admissibility on
`B₅` + `integral_eSym_le_energyM`), (G2)/(G3) per chart (`ChartAbsorb`) summed, then `absorb_le`.
Done and verified (2026-11-17): `Extension/Partition` (`exists_partition_cutoff`). 73 files.
In progress: `Extension/ChartDeriv`, `Extension/ChartBounds` (`graphChart_jet3_le`, `graphChart_adm`,
`exists_const_energy3_le_energyM` = CW Lemma 4.13 with global energies).
Done and verified (2026-11-17): `Extension/ChartBounds`. 74 modules (incl. `ChartDeriv` in progress).
Build: `CWFlow/Extension/All.lean` (main session) imports the 9 leaf modules of `Extension/` and `Interp/`; build with
`lake build CWFlow.Extension.All` (the root `CWFlow.lean` does not import the new files). Run only when no agent is
compiling (lake does not take the `compile1.sh` lock; `ImmPot` needs ~8 GB).
Done and verified (2026-11-17): `Extension/ChartDeriv` (`exists_const_chart_energy_deriv`). 74 modules.
**Full lake builds (2026-11-17, all successful):** CWFlow root (10206 jobs), `lake build CWFlow.Extension.All`
(8792 jobs), Whitney (3509), WhitneyFlow (10224). Two fixes were needed because `scripts/compile1.sh`
(`../tools/leanjob.py`) runs Lean without the lakefile option `autoImplicit = false`: missing `{n : ℕ}` in
`Interp/SupBound.lean` (section `Induction`) and missing `{N : ℕ}` in `Whitney/Radial.lean` (section `Conformal`;
uncommitted in Whitney). Until the wrapper passes `-DautoImplicit=false`, re-run `lake build CWFlow.Extension.All`
at milestones.
Done and verified (2026-11-17): `Extension/GlobalSetup` (`exists_global_setup`). 75 modules.
In progress: `Extension/GlobalIneq` (`exists_const_energy_ineq` = Target 3.8 in the rescaled setting).
Done and verified (2026-11-17): **`Extension/GlobalIneq` (`exists_const_energy_ineq` = blueprint Target 3.8 / CW
Prop. 4.2, rescaled setting `|A| ≤ c₁`, `Vol ≤ V₀`)**. 76 modules; milestone `lake build CWFlow.Extension.All`
successful (8794 jobs).
In progress: `Extension/EnergyBound` (`energyM_zero_le`, `energyM_bounded`: all `E_k` bounded on `[t₁, T)`),
`Extension/ChartSup` (`exists_const_chart_sup`: pointwise bounds of all jets in every graph chart from energy bounds).
Remaining for Thm 4.1 in `ℂⁿ`: uniform persistence of charts on `[t₀, T)`, limit at `T` (route recorded above),
`Φ` jointly smooth on `[0,T] × M`, restart (heavy: gauge theorem for exact isotopies, continuous dependence,
Claim 3.3, uniqueness), bridge `IsFlow ↔ IsFlowM` and `IsLagImmersion ↔ IsLagImm` (heavy), rescaling back.
Done and verified (2026-11-17): `Extension/EnergyBound` (`energyM_zero_le` (with `IsLagImm` hypothesis: needed for
integrability), `energyM_bounded`), `Extension/ChartSup` (`exists_const_chart_sup`). 78 modules; milestone
`lake build CWFlow.Extension.All` successful (8796 jobs).

Persistence and limit at `T` — refined design (main session, 2026-11-17):
1. **Velocity Lipschitz bound** (`VelBound`): with energies bounded on `[t₁,T)`, there is `C` such that for every
   `t ∈ [t₁,T)`, every parametrization `σ'` (`IsParam`) and `y`: `‖velX(Φ_t∘σ')(y)‖ ≤ C` and
   `‖D(velX(Φ_t∘σ'))(y) v‖ ≤ C‖D(Φ_t∘σ')(y) v‖`. Proof: graph chart of `Φ_t` centred at `σ' y` (`graph_at`),
   `velX(graphX φ)(x) = 𝔳(jp N φ x)` with `𝔳` smooth on `admSet` (`𝔳 = Σ g^{ab}∂_b pot · J(Ue_a + JU u e_a)`),
   jets bounded by `exists_const_chart_sup` ⇒ `𝔳`, `totalD 𝔳` bounded (compact subset of `admSet`); transfer by
   `velX_comp` and `‖D graphX w‖ ≥ ‖w‖`.
2. **Uniform persistence** (`Persist`): in a time-`t₀` graph chart, `Y_t = Φ_t∘σ`, `‖∂ₜ DY_t(y)v‖ ≤ C‖DY_t(y)v‖`
   ⇒ (Gronwall) `‖DY_t − DY_{t₀}‖ ≤ (e^{C(t−t₀)} − 1)(1 + c₀)` and `‖Y_t − Y_{t₀}‖ ≤ C(t − t₀)`; so for
   `t − t₀ ≤ τ₀` (uniform) `‖Dχ_t − I‖ ≤ 1/8`, `‖χ_t 0‖ < 1/4`, slope `≤ 2c₀`, `|verC| ≤ 1/2`. No continuity argument.
3. **Graph functions on the whole interval** (`exists_time_graph` with uniform hypotheses instead of `δ`):
   inverse `ξ` on `[t₀,T) × B₅`, `φ(t,x)` with `∂ₜφ = potSym∘jp φ_t`, slope `≤ 2c₀`.
4. **Jet bounds in the time-`t₀` frame**: version of `exists_const_chart_sup` for uncentred graph pieces (slope
   `≤ 2c₀`, `|φ|, |∇φ| ≤ 1` on `B₅`).
5. **Mixed derivatives / smoothness up to `T`**: time derivatives through the equation (`hasDerivAt_symbol_slice`,
   `GraphEvol.jet_dt_eq`), symmetry of `iteratedFDeriv` for `C^∞` maps on `ℝ × ℝⁿ` (via `jet_comp_perm`),
   `exists_contDiffOn_closure_of_bounded` for `φ`; ODE bounds for `χ` (`∂ₜχ = vSym∘jp φ_t (χ)`); `Φ` smooth on
   `[t₀,T] × M`.
Smoothness up to `T`, simplified (main session, 2026-11-17; supersedes item 5 above): one abstract **tower lemma**
(`Interp/TowerBound`). On an open `U ⊆ ℝ × E`, maps `Z N : U → 𝕁 N` (finite-dim) with `Z N = π_N ∘ Z (N+d)` and
`D Z_N (q) = Λ_N (q.1, Z_{N+d} q)`, `Λ_N` smooth with all derivatives bounded on open `S_{N+d}` containing the values,
`Z_N` bounded: then for every `G` smooth with bounded derivatives on `S_N`, `q ↦ G (q.1, Z_N q)` has all joint
`iteratedFDeriv` bounded on `U`. Proof: `D(G∘(t,Z_N)) = G'∘(t, Z_{N+d})` with `G'(t,z) = DG(t,πz)∘(fst, Λ_N(t,z))`
again in the class; induction on the order, generalizing `N`, `G`. No symmetry of mixed partials, no explicit Faà di
Bruno. Instances: (a) graph functions, `Z_N = jp N F_t x` (`∂ₜ` of jets through `∂ₜF = potSym∘jp F_t`, `D_x` by
shift); (b) the reparametrization, `Z_J = (χ, D_yχ, …, D_y^Jχ)` with `∂ₜ D_y^iχ = G_i(t, Z_i)` built inductively from
`V` (`G_{i+1} = D_z G_i[shift]`), base bounds for `Z_J` by Gronwall using `G_i = DV(t,z₀)·z_i + R_i(t, z_{<i})`.
Then `exists_contDiffOn_closure_of_bounded`.
In progress: `Interp/TowerBound`, `Extension/VelBound`.
Done and verified (2026-11-17): `Interp/TowerBound` (`SmoothBdd`, `tower_bounded`; `E`, `W` in one universe).
79 modules. In progress: `Extension/VelBound`, `Extension/GraphTower` (`graph_iteratedFDeriv_bounded`: tower instance
for graph functions and `vSym∘jp`).
Done and verified (2026-11-17): `Extension/VelBound` (`exists_const_vel_bound`). 80 modules.
In progress: `Extension/Persist` (`exists_persist`: uniform `τ₀`), `Interp/OdeJet` (`OJ`, `ojet`, `exists_ode_jet`:
closed jet ODE `∂ₜ ojet J χ = Θ_J(t, ojet J χ)`, top-linear), `Extension/GraphTower`.
Next: `Interp/OdeTower` (Gronwall base bounds for `ojet J χ` from top-linearity, then `tower_bounded` with
`Z_J = ojet J χ`, `d = 1`), whole-interval graph functions (`exists_time_graph` with the persistence bounds in place of
`exists_param_inverse`'s `δ`), jet bounds for uncentred graph pieces, assembly.
Done and verified (2026-11-17): `Extension/GraphTower` (`graph_iteratedFDeriv_bounded`). 81 modules.
In progress: `Extension/Persist` (amended: also `‖slopeZ‖ ≤ 2c₀` in the Frobenius norm of `Z n 2`, needed for
admissibility `‖jet 2‖ < 2`; `ε₀` depends on `n`), `Interp/OdeJet`, `Extension/TimeGraphUnif`
(`exists_time_graph_unif`: graph functions on a whole interval given uniform `C¹` closeness of `χ_t` to the identity).
Done and verified (2026-11-17): `Interp/OdeJet` (`OJ`, `ojet`, `oj0`, `ojθ`, `ojΘ`, `exists_ode_jet`),
`Extension/TimeGraphUnif` (`exists_time_graph_unif`). 83 modules.

**PAUSED 2026-11-17 at the user's request** (pivot back to the Whitney paper with Jingyi; the full CW paper resumes
later). State at pause: tier 1 is complete through the global inequality (Target 3.8), energy bounds, chart sup
bounds, velocity bound, tower lemma and its graph instance, ODE jet tower, whole-interval graph functions. Agents still
running at pause: `Extension/Persist` (amended with the Frobenius slope bound), `Interp/OdeTower`; verify their files
on return (grep for `sorry`, `scripts/compile1.sh`, then `lake build CWFlow.Extension.All` after adding them to
`Extension/All.lean`). Remaining for Thm 4.1 in `ℂⁿ` after those: jet bounds for uncentred graph pieces (slope
`2c₀`), assembly of smoothness up to `T` (`exists_contDiffOn_closure_of_bounded` for `φ` and `χ`), `Φ_T` and the
flow on `[0,T]`, restart (heavy), bridge `IsFlow ↔ IsFlowM` (heavy), rescaling back. Nothing of tier 1 is committed.
Done and verified (2026-11-17, after the pause): `Extension/Persist` (`exists_persist`, including the Frobenius
slope bound `‖slopeZ‖ ≤ 2c₀`) and `Interp/OdeTower` (`ode_iteratedFDeriv_bounded`, componentwise jet bounds `OjSet`). 85 modules; all leaves are in `Extension/All.lean` (run `lake build CWFlow.Extension.All` at the next build window).

## Resumed 2026-11-18: limit at `T` (blueprint §5 conclusion, step 4)

Design (main session). Fix `t₀ ∈ (T − τ₀, T)` (`τ₀` from `exists_persist`) and a graph chart `(p, U, σ, φ₀)` of
`Φ_{t₀}`; `Y(t, y) = Φ_t(σ y)`, `χ(t, y) = horC(Y(t, y))`.
- `Extension/PieceFlow` (agent): `exists_piece_flow`: on all of `(t₀, T)`, `ξ`, `φ` over `B₅` with
  `Φ_t(σ(ξ(t,x))) = graphX φ_t x`, `∂ₜφ = potSym (jp 4 φ_t)`, `|∇φ_t| ≤ 1/2`, `‖D²φ_t‖ ≤ 2c₀`, `‖D³φ_t‖ ≤ 2c₁`,
  `σ ∘ ξ_t` an `IsParam` on `B₅`, and `∂ₜχ = vSym (jp 5 φ_t) (χ)` where `χ ∈ B₅`.
- `Extension/GraphPiece` (agent): `exists_const_piece_sup`: for a graph piece over `ball x₀ 2` (not centred) with
  `|∇φ| ≤ 1/2`, `‖D²φ‖, ‖D³φ‖ < 2`, energies `≤ B` ⇒ `‖jet m φ x₀‖ ≤ C_m` for `m ≥ 1` (Lemma 4.13 + Sobolev after
  translation and subtracting `φ(x₀)`); `integral_eSym_le_energyM_ball`.
- `Extension/LimitChart` (next): jet 0 by the drift bound `|∂ₜφ| = |potSym| ≤ C` (potSym ignores constants:
  `potX_graphX`, `graphX (φ − c) = graphX φ`; jets in a compact subset of `admSet`), shift `φ̃ = φ − φ(t₂, 0)` with
  `C(T − t₂) ≤ 1/4`; `graph_iteratedFDeriv_bounded` on `(t₂, T) × B₃`; `V = vSym ∘ jp 5 φ̃` is `SmoothBdd`;
  `ode_iteratedFDeriv_bounded` for `χ` on `(t₁, T) × B₂`; `Y = graphX φ̃_t ∘ χ_t` has bounded derivatives
  (`norm_iteratedFDerivWithin_comp_le`); `exists_contDiffOn_closure_of_bounded` ⇒ `Ȳ` smooth on
  `Icc t₁ T ×ˢ closedBall 0 2`.
- `Extension/LimitM` (then): `Φ_T m := lim_{t→T⁻} Φ_t m`; joint smoothness on `Ioc t₁ T × M` in every chart (each
  point of `M` is `σ_j(y)`, `y ∈ B₁`, for a cover chart at `t₀`); `Φ_T` Lagrangian immersion (limit of
  `‖Dχ_t − 1‖ ≤ 1/8`, closed Lagrangian condition), flow equation at `T` one-sided by continuity of `velX` in jets.
Then the restart (blueprint step 5) and the bridge `IsFlowM ↔ IsFlow`.
Restart (blueprint step 5), refined 2026-11-18 (main session):
- The reversed path `Γ_s = Φ_{T−s}` has velocity `−flowVel[Γ_s]`, so U1–U3 need only a constant factor:
  `IsFlowS E J κ T Φ` (old framework, `∂ₜΦ = κ • flowVel`), `IsFlow = IsFlowS 1`. Generalize `Flow/GlobalGauge`
  (uses only smoothness), `GaugeEvolution`, `GaugePotential`, `GaugeGraph` (potential `−κ·flowPotAt`) and the transport
  argument of `Flow/GraphUnique` (`psi_comp_chi`: `ψ_s = χ'_s⁻¹` for the tangential flow `χ'` of the graph family,
  so `ψ_s` is a diffeomorphism with explicit inverse). No general exact isotopies needed.
- `w_s → 0` in MM's covariant `C^∞` sense (`ha` of `solution_continuous_dependence`) from joint smoothness of `w` on
  `[0, δ] × M` and `w_0 = 0` (uniform continuity on a compact set).
- Then: scalar solution with datum `w_s` on `[0, T₁]` ⇒ graph family `G_t`, `G_0 = Φ_{T−s} ∘ ψ_s` ⇒
  `exists_flow_of_normal_family` ⇒ `Θ_t = G_t ∘ χ_t ∘ χ'_s` a flow from `Φ_{T−s}` ⇒ `flow_unique` on `[0, s]` ⇒ glue.
- Bridge: `IsFlow` on `[0, T']` for all `T' < T` ⇒ `IsFlowM` on `Ioo 0 T` (`chartInv ι z = (chart E z).symm ∘ ι`,
  `flowVel_eq_velX`, `Scalar/LinearChange`); `LimitM` output ⇒ `IsFlow E J T Φ̄` (glue `[0, T']` and `[t₁, T]`).
Done and verified (2026-11-18): `Extension/GraphPiece` (`integral_eSym_le_energyM_ball`, `exists_const_piece_sup`;
translation lemmas `gp_eDens_shift`, `gp_jet_shift`, `gp_integral_translate`). 86 modules. In progress: `Extension/PieceFlow`.
Done and verified (2026-11-18): `Extension/PieceFlow` (`exists_piece_flow`). 87 modules.
In progress: `Extension/LimitChart` (`exists_limit_chart`: `Ybar` smooth on `Icc t₁ T ×ˢ closedBall 0 2`),
`Extension/FlowBridge` (`isLagImm_iff_isLagImmersion`, `velX_chartInv_eq_flowVel`, `IsFlow.isFlowM`,
`isFlow_of_chart`).
**Paused 2026-11-18 ~13:30** (user moved compute to another project). Unverified, uncompiled work on disk:
- `Extension/FlowBridge.lean` (agent wrote all four statements, no `sorry`, never compiled: three attempts killed by
  the RAM guard, peak commit ~9.2 GB because it imports both `Flow/` and `Extension/`). Next: compile with apps
  closed, fix first-compile errors (agent's guesses: `simp` closers, `Ioo_subset_Icc_self`, `contMDiffOn_fst`,
  `prodMk_space` names). Helpers `fb_flowVel_comp` etc. (local version of `flowVel_comp_linearEquiv`),
  `fb_contMDiffOn_chartPre` (copy of `Bridge.contMDiffOn_chartPre` without that section's extra instances).
- `Extension/LimitChartAux.lean` (523 lines) + `Extension/LimitChart.lean` (172 lines): agent stopped mid-debugging
  (last fix in progress: a `(1/2:ℝ) < 2` bound); state of compilation unknown. Recompile both; finish
  `exists_limit_chart` (statement in the agent brief: `Ybar` smooth on `Icc t₁ T ×ˢ closedBall 0 2`, agreeing with
  `Φ_t ∘ σ` on `Ioo t₁ T ×ˢ ball 0 2`). Check the statement in the file against that brief first.
Neither is in `Extension/All.lean` yet. Then: `LimitM`, restart (design above).
Resumed 2026-11-18 afternoon. Done and verified: `Extension/FlowBridge` (one fix in `fb_inj_iff`; all four theorems,
axioms clean; compile needs ~9.4 GB commit), `Extension/LimitChartAux` + **`Extension/LimitChart`
(`exists_limit_chart`)** (the agent had finished before it was stopped; statement as briefed). 91 modules; both
leaves added to `Extension/All.lean`. Next: milestone `lake build CWFlow.Extension.All` (user in PowerShell), then
`LimitM` (glue on `M`, `Φ_T` Lagrangian immersion, velocity at `T`; target format `isFlow_of_chart`), restart.
Milestone `lake build CWFlow.Extension.All` successful 2026-11-19 (10277 jobs, includes FlowBridge, LimitChart, LimitM, FlowClosed).
In progress (2026-11-18, one agent): `Extension/LimitT` (`limit_chart_at_T`: immersion bound, Lagrangian, velocity
one-sided at `T`, via DG `borel_interval_extend_param` + `contDiffOn_velX_family` on an open set) and
`Extension/LimitM` (`exists_limit_flow`: `Φbar` on `[t₁, T]` in the `isFlow_of_chart` format, from a cover at `t₀`,
`exists_persist`, `exists_limit_chart`, `Φbar T m = lim_{t→T⁻} Φ t m`).
Done and verified (2026-11-18): `Extension/LimitT` (`limit_chart_at_T`), `Extension/LimitMAux` (`lm_local_rep`,
`lm_local_T`, `lm_chart_T`), **`Extension/LimitM` (`exists_limit_flow`)**: in the rescaled setting the flow extends to
`[t₁, T]` in the `isFlow_of_chart` format. 94 modules; `LimitM` added to `Extension/All.lean`.
Done and verified (2026-11-18): `Extension/LimitScaled` (`exists_limit_flow_of_bound`: any bound `K`, rescaling +
`energyM_bounded`), **`Extension/FlowClosed` (`isFlow_closed_of_bound`)**: an `IsFlow` on `[0, T']` for all `T' < T`
with `|A|² ≤ K²` (in the `ι`-charts) extends to an `IsFlow` on `[0, T]` agreeing on `[0, T)`. Blueprint step 4 done in
`ℂⁿ`. 96 modules; `FlowClosed` added to `Extension/All.lean` (FlowClosed peaks at ~9.5 GB commit).
Remaining for Thm 4.1 in `ℂⁿ`: the restart (design above: `IsFlowS κ`, generalized gauge files, continuous dependence,
`exists_flow_of_normal_family`, `flow_unique`, gluing). This modifies committed `Flow/` files.

## Restart, work packages (2026-11-19, main session)
- R1 (agent, running): `Flow/FlowS.lean` (`IsFlowS E J κ T Φ`, velocity `κ • flowVel`), gauge chain generalized
  (`dtW_gauge_eqS`, `exists_global_gaugeS`, `gaugePot_chartS`, `exists_gauge_graphS`: potential `κ * gaugePot`);
  old statements kept as `κ = 1` corollaries.
- R2 transport for normal families: `Γ` an `IsFlowS κ` (normal velocity), `G'` a smooth family of Lagrangian
  immersions with `Γ_s ∘ ψ_s = G'_s`, `ψ_0 = id`; `χ'` the flow of `tanFieldN E G'` (NormalFlow.lean) from `id` ⇒
  `ψ_s (χ'_s x) = x` (generalize `fderivWithin_psiRep_eRep`, `hasDerivWithinAt_chart_psi_chi`, `psi_comp_chi` from
  GraphUnique: only normality of `∂Γ` is used). Hence `G'_s ∘ χ'_s = Γ_s`. Plus `IsFlow` composed with a fixed
  diffeomorphism is an `IsFlow` (`isLagImmersion_comp_diffeo`, `flowVel_comp'`).
- R3 scalar side: (a) `exists_flow_of_solution`: `exists_flow` (FlowExistence.lean:199) for any datum `u₀`
  (flow from `graphImm (fnOf u₀)`); (b) covariant `C^∞` convergence `scalarTensor w_s → 0` as `s → 0⁺` from joint
  smoothness on `[0, δ] × M` and `w_0 = 0` (look in MM for continuity of `iteratedCovGrad` along `JointlySmoothOn`
  families); (c) `solution_continuous_dependence` with data `w_{s_k}`, `s_k → 0`, around the datum-0 solution on
  `[0, T₁]`.
- R4 `Flow/Restart.lean`: `IsFlow E J T Φ` ⇒ `∃ ε > 0, ∃ Ψ, IsFlow E J (T + ε) Ψ ∧ ∀ t ∈ Icc 0 T, Ψ t = Φ t`.
  Reversed path `Γ_s = Φ_{T−s}` is `IsFlowS (−1)` on `[0, T]` from `Φ_T`; R1 ⇒ `ψ`, `w = −gaugePot`; R2 ⇒
  `Φ_{T−s} = G'_s ∘ χ'_s`; R3 ⇒ for some `s < min(δ, T₁)` a flow `Θ'` on `[0, T₁]` from `G'_s`, so
  `Θ_t = Θ'_t ∘ χ'_s` is a flow from `Φ_{T−s}`; `flow_unique_of_immersion` on `[0, s]` ⇒ `Θ_t = Φ_{T−s+t}`; glue.
- R5 the extension theorem in `ℂⁿ`: `isFlow_closed_of_bound` + R4.
R1 done and verified (2026-11-19): `Flow/FlowS.lean` (`IsFlowS`, `IsFlow.toS`, `IsFlowS.toIsFlow`, `IsFlowS.mono`),
`dtW_gauge_eqS`, `exists_global_gaugeS`, `gaugePot_chartS`, `exists_gauge_graphS` (potential `κ * gaugePot`); old
statements kept verbatim as `κ = 1` wrappers (only the file-internal `flowPot_gaugeSec` now takes `IsFlowS`);
GaugeEvolution needed one fix (rewrite order). ShortUnique/FlowUnique/UniqueMain compile unchanged.
R2 done and verified (2026-11-19): `Flow/NormalTransport.lean` (`psi_comp_chiN`: `ψ_s ∘ χ'_s = id` for `Γ` an
`IsFlowS κ`, `Γ_s ∘ ψ_s = G_s`, `χ'` a flow of `tanFieldN E G T`; `IsFlow.comp_diffeo`). Proof of the transport
equation without `flowVel_comp'`: orthogonality of both sides to `range DG = range DΦ`.
R3 done and verified (2026-11-19): `Flow/RestartScalar.lean` (`exists_flow_of_solution` (takes `hdim`),
`tendsto_scalarFam_zero` via MM's `Vendor.joint_jet_small` applied to `w (t²)`). In progress: R4 `Flow/Restart.lean`.
R4 done and verified (2026-11-19): `Flow/Restart.lean` (`isFlow_restart`: an `IsFlow` on `[0, T]` extends to
`[0, T + ε]`; helpers `rst_reverse`, `rst_shiftR`, `rst_glue`, `rst_transport`, `rst_scalar`).
**R5 done (2026-11-19, main session): `Flow/ExtensionTheorem.lean`, `CWFlow.flow_extends_of_bounded_A` = Chen–Warren
Thm 4.1 in `ℂⁿ`**: a flow on `[0, T)` (`IsFlow` on every `[0, T']`) with `|A|² ≤ K²` (in the `ι`-charts) extends to an
`IsFlow` on `[0, T + ε]` agreeing on `[0, T)`. Axioms clean. Added to `Extension/All.lean`. Tier 1 complete except
the maximal-flow corollary (blueprint Cor. "maximal flow") and the full milestone build.
Milestone builds 2026-11-19: `lake build CWFlow CWFlow.Extension.All` successful (10307 jobs), including the gauge refactor, restart files and `ExtensionTheorem`.
Next (paused 2026-11-19 before any file was written, user needed the machine): maximal-flow corollary,
`Flow/MaximalFlow.lean`, `CWFlow.exists_maximal_flow` with `Tmax : ℝ≥0∞`: `Φ 0 = F₀`; `IsFlow` on every `[0, T]` with
`ofReal T < Tmax`; every flow from `F₀` on `[0, T]` has `ofReal T < Tmax` and agrees with `Φ`; `Tmax ≠ ⊤ →` `|A|`
unbounded on `[0, Tmax)` (`aNormSq` in the `ι`-charts). Plan: sup of existence times, `isFlow_restart` (no maximum),
`flow_unique_of_immersion` (consistency), `flow_extends_of_bounded_A` (blow-up).
Done and verified (2026-11-19): **`Flow/MaximalFlow.lean`, `CWFlow.exists_maximal_flow`** (blueprint Cor. `T:max`):
maximal time `Tmax : ℝ≥0∞`, the maximal flow extends every flow from `F₀`, and `Tmax < ∞` ⇒ `|A|` unbounded.
Added to `Extension/All.lean`. **Tier 1 (`ℂⁿ`) is complete**: Thm 4.1 and the maximal-flow corollary. Next: tier 2
(Section 3 in a compact almost Kähler manifold), see the blueprint.

## Tier 2 decisions (2026-11-19, main session; user delegated the call)
- Weinstein first guess for general `M`: time-one flow of `Σ cᵢ Xᵢ` for finitely many spanning vector fields
  (DG flows with parameters), not `expMap` (DG has `contMDiffAt_expMap` only at a fixed base point, no joint
  smoothness). Primitive: fibrewise radial homotopy formula; Moser as in `Moser/Theorem.lean`.
- Interface: Darboux data `(O ⊆ E × E*, h)`, `J` determined by `h` and `ω_can`; tier-1 statements already use this
  with constant `h`. P9 = model calculus with variable `h`; `Bridge/`, `Flow/` re-instantiated, not rewritten.
- Target `M` through charts: `ω`, `J`, `h` as coordinate fields (no DG bundle-level objects for now).
- Uniform Darboux charts (tier 3): Moser with parameters over a compact family of unitary frames in finitely many
  coordinate charts (blueprint Prop. `prop:unif`(b)); no frame bundle, equivariance or `expMap`.
- No new literature needed.
Tier 2, P9 started (2026-11-19). `AK/Defs.lean` (main session, compiles, narrow imports, 3.5 GB): coordinates
`W = EuclideanSpace ℝ ι`, `AKData` (matrix fields `h`, `J`, `om`; `ω` is a reserved token), `IsAK`, `chr`, `dXi`,
`ddXi`, `gH`, `BH`, `CH`, `muH`, `volH`, `potH` (div form), `velH`, `IsLagH`, `omegaCan` (`fromBlocks 0 1 (-1) 0`),
`IsDarboux`, `graphH`. In progress (agents): `AK/Graph.lean` (graph derivative, Lagrangian, `CH_graphH`,
`vertical_sub_tangent`), `AK/Invariance.lean` (Lemma `lem:inv` (i), (ii), `chr_target`).
Next (main-session design): the scalar operator on jet space for graphs in Darboux data (`potH d (graphH φ) x =
potSymH d (jp 4 φ x)`, top-affine with coefficient `−g^{ap}g^{ij}`, smooth on `{p | (p.1, slot 1) ∈ O}`), reusing
tier-1 jet space `P n N`, `jp`, symbols; then re-instantiate `Bridge/` with it (P12).
AK/Graph done and verified (2026-11-19): `dXi_graphH_inl/inr`, `isLagH_graphH`, `CH_graphH`, `vertical_sub_tangent` (needs `inl` part of `∂_b X` = `e_b`; false for general X, counterexample `X x = (2x, 0)`), `vertical_sub_tangent_graphH`.
Design of the tier-2 scalar operator (2026-11-19, main session). Keep tier 1's Bridge structure
(`Scalar/JetFunction.lean`: `Pjet J Ψ (y, z) = −PotMP J (LOf Ψ y z, TkOf Ψ 2 y z, TkOf Ψ 3 y z)`, jets of
`X = Ψ ∘ graph u` by Faà di Bruno; `neg_flowPot_graphFu_eq_Pjet`, `contDiffAt_Pjet`, `Pjet_add_top`,
`cometric_pos`) and replace only the pointwise potential:
- `PotH d (y, L, Q, R)` = `potH d X x` written as a function of `(X x, DX x, D²X x, D³X x)` (analogue of
  `Scalar/Pointwise.lean` `PotOf`, `flowPot = PotOf (DX) (D²X) (D³X)`), with `potH_eq_PotH` (locality) and
  smoothness where `L` is injective and `y ∈ O`. `PotH` is affine in `R` with the Euclidean principal coefficient
  `−g^{cd} g^{ab} ω(L c, R(d, a, b))` (the extra `h`-terms involve `R` not at all).
- `PjetH d Ψ (y, z) = −PotH d (Ψ (y, z.1), LOf Ψ y z, TkOf Ψ 2 y z, TkOf Ψ 3 y z)`; the tier-1 proofs of
  `neg_flowPot_graphFu_eq_Pjet`, `contDiffAt_Pjet`, `Pjet_add_top` go through with `PotH` for `PotMP`.
- On `M`: `Ψ` maps into `M`; chart readings `Ψ_y` with data `d_y`; independence of the chart of `M` by
  `potH_target` (AK/Invariance), of the chart of `L` by `potH_comp`.
Graphs in Darboux data (`AK/Graph`) are then needed only for the Weinstein step and for tier 3.
AK/Invariance done and verified (2026-11-19): `Invariance`, `InvarianceMatrix` (Jacobi, `d(M⁻¹)`),
`InvarianceTarget` (`chr_target`, `gH/BH/CH/muH/potH/velH_target`; extra hypothesis `hinv`: `DT` invertible, i.e. `T`
a local diffeomorphism, as in the blueprint), `InvarianceDomain` (`dXi/ddXi/gH/BH/CH/muH_comp`),
`InvarianceDiv` (`potH_comp`, `velH_comp`, via the flux `fluxH` and the Piola identity). 2216 lines in `AK/`.
Next: `AK/PotJet.lean` (agent): `fluxJ` on 2-jets, `PotH p R := volJ⁻¹ Σ_a D fluxJ(p)(shifted jets)`,
`potH_eq_PotH` (chain rule), `contDiffAt_PotH`, `PotH_add_top` (principal part `−g^{ab}g^{ce}ω(L e_b, R(e_a,e_c,e_e))`).
AK/PotJet done and verified (2026-11-19): `Jet2`, `gJ`, `BJ`, `CJ`, `muJ`, `volJ`, `fluxJ`, `shiftJ`, `PotH`;
`potH_eq_PotH` (locality), `contDiffAt_PotH`, `PotH_add_top` (principal part `−g^{ab}g^{ce}ω(L e_b, S(e_a,e_c,e_e))`).
Next for tier 2: `PjetH d Ψ (y, z) = −PotH d (Ψ (y, z.1), TkOf jets)` and the re-instantiated Bridge (P12); the
almost Kähler manifold and flow definitions in charts (P10, blueprint Design `des:charts`); Weinstein for general `M`
(P11, spanning vector fields).

## Tier 2: the scalar equation for an abstract chart operator (2026-11-24, main session)
The refactor asked for by the blueprint (§3, "state the scalar equation for an abstract operator"). Decision: a new
generic layer `CWFlow/OpBridge/`, reusing all generic lemmas of `Bridge/` (patches, partition of unity, `cJet`,
`permTop`, `zeroTopC`, `cJQ`, frame sums); tier 1's `Bridge/` stays as committed and is shown to be an instance
(`OpBridge/Tier1.lean`), which validates the interface. Later cleanup may turn `Bridge.cwData` into a wrapper.
- `OpBridge/Defs.lean` (main session, compiles): `trC C B = Σᵢ B(bᵢ, C εᵢ)` (`trOf L = trC (ginvOf L)`, rfl);
  `cometricAtC α x C` (`cometricAt α x L = cometricAtC α x (ginvOf L)`, rfl); `ChartOp E M` = per chart `α`:
  `dom α ⊆ E × E*`, cometric `C α (y, Du, D²u) : E* →L E`, operator `P α (y, Du, …, D⁴u)`; `IsChartOp`:
  `isOpen_dom`, `zero_mem`, `contDiffAt_C`, `contDiffAt_P`, `C_symm`, `C_pos`, `P_add_top` (principal part
  `−tr_C tr_C ζ![a,b,d,c]`, as `Pjet_add_top`), `P_transition` and `C_transition` (chart independence on jets of
  functions, `Dτ ∘ C_α ∘ Dτ* = C_β`). Glued MM fields `good, Fi, Ci, mmDom, mmEf, mmbS, mmb`. The cometric is
  given directly (no inverse inside the interface).
- In progress (agents): `OpBridge/Fields, Smooth, Data` (`opData g hop : MMData`), `OpBridge/Tier1` (`cwOp J F`,
  `isChartOp_cwOp`), `AK/GraphOp` (Darboux graph operator `PD d`, cometric `CD d`, blueprint Prop. `prop:scalar`
  (a)–(c): `potH_graphH_eq_PD`, `contDiffAt_PD/CD`, `CD_symm/pos`, `PD_add_top`).
- Next: `OpBridge/Realizable, Existence, ScalarSolution` (`lam_opData_F`: on jets of functions the MM operator is
  `P α (chart α x, jetOf (chartRep f α))`; `exists_scalar_solution`, `scalar_solution_unique`,
  `hasDerivWithinAt_fnOf`); the tier-2 instance needs P10 (AK manifold in charts) and P11 (Weinstein for general M).
OpBridge DONE (2026-11-24, all recompiled in the main session, no sorry): `Defs`, `Fields`, `Smooth`, `Data`
(`opData g hop : MMData`), `Realizable` (`Fi_covJet`, `Ci_covJet`, `Fi_covJet_indep`, `cometricAtC_chart_indep`,
`mmEf_covJet`, `lam_frameSum_cometricAtC(_eq)`), `Existence` (`lam_opData_F`, `exists_scalar_solution`,
`scalar_solution_unique`, `hasDerivWithinAt_fnOf`, `isSolution_scalarFam`), `Tier1` (`cwOp J F`,
`isChartOp_cwOp`: tier 1 is an instance, no field weakened). Lean hazard met again: `show` on a projection of
`permTop (cJet …)` made the kernel unfold `coordJet` (excessive memory); use `permTop_fst`/`Cz_congr`-style lemmas
stated for a variable jet.
Tier-2 instance design: what the Weinstein step must deliver is only a family of Darboux data on cotangent
charts, compatible under cotangent lifts:
- `toW : E × E* ≃L 𝕎`, `(y, ξ) ↦ graphPt y ξ`; `cotW α β = toW ∘ cotLift (transition α β) ∘ toW⁻¹`
  (`cotLift` from `Weinstein/Glue.lean`).
- `CotDarboux M` (`O α ⊆ 𝕎`, `d α : AKData`), `IsCotDarboux`: `IsDarboux (d α) (O α)`, zero section in `O α`,
  `IsPullback (d α) (d β) (cotW α β)` on `{w ∈ O α | base ∈ overlap, cotW w ∈ O β}`.
- `akOp D : ChartOp` (`dom α = toW⁻¹ (O α)`, `C = CD (d α)`, `P = PD (d α)`), `isChartOp_akOp`:
  `P_transition` by `potH_graphH_eq_PD`, `potH_target` (pullback by `cotW`), `potH_comp` (transition);
  `C_transition` by `gH_target`/`gH_comp`; `P_add_top` from `PD_add_top_CD` plus a change of basis for `trC`.
- Then P11 (Weinstein for general targets) only has to produce an `IsCotDarboux` (pullbacks `Ψ_α*` of the
  ambient data) together with the maps `Ψ_α` for the geometric statement.
AK/GraphOp DONE (2026-11-24, agent, recompiled in main session, 3.8 GB): blueprint Prop. `prop:scalar` (a)–(c) for
graphs in Darboux data. `graphPt`, `graphL`, `vertK`, `graphJet`, `graphTop` (Mathlib slot convention: the new
slot `ebn a` last), `iter1/2/3_graphH`; `PD d (y, z) = PotH d (graphJet y z) (graphTop z₄)`, `gD`, `CD`;
`potH_graphH_eq_PD`, `contDiffAt_PD`, `contDiffAt_CD`, `gD_posDef`, `CD_symm`, `CD_pos` (any `D²φ`),
`PD_add_top` (no symmetry needed; principal part `−Σ g^{ab} g^{ce} ζ(e_a, e_c, e_e, e_b)`), `PD_add_top_CD`.
`OpBridge/TraceBasis.lean` (main session): `trC_eq_sum_basis`.
In progress (agent): `AK/CotDarboux.lean`, `AK/ChartOp.lean` (`akOp D`, `isChartOp_akOp`).
AK/CotDarboux, AK/ChartOp DONE (2026-11-24, agent, recompiled in main session, 660 lines, no sorry):
`toW`/`fromW` (`toWL : E × E* ≃L 𝕎`), `cotW α β`, `ovW`, `CotDarboux n M`, `IsCotDarboux` (exactly `darboux`,
`zero_mem`, `compat : IsPullback (d α) (d β) (cotW α β) (ovW O α β)`, nothing added); locality `potH_congr`,
`gH_congr`, …; `cotW_graphH`, `potH_graphH_transition`, `gH_graphH_transition`; `akOp D`, **`isChartOp_akOp`**
(every field as stated), `exists_akOp_solution`, `akOp_solution_unique`. So: compatible Darboux data on the
cotangent charts ⟹ short-time existence and uniqueness of the scalar equation `φ_t = pot[X_φ]` (tier 2, E1 modulo
Weinstein). Hazard: local notation `𝔼` inside `variable` lines elaborated as `Fin sorry`; write it out there.
Next for tier 2: (P10) almost Kähler target `N` in charts and the Weinstein maps `Ψ_α : O_α → N`; (P11) Weinstein
for general `N` producing `IsCotDarboux` (`d α = Ψ_α*` data) with `Ψ_β ∘ cotLift = Ψ_α`; then the geometric
statement (prop:scalar (d), graphs `Ψ_α(·, dφ_t)` glued, Claim 3.3) and uniqueness (U1–U6) via `OpBridge`.

## Tier 2, P10/P11: target in charts and Weinstein for general targets (2026-11-24)
- `AK/Manifold.lean` (main session, compiles): `AKMfd ι N` (data `d p` in the chart at `p`), `IsAKMfd` (`IsAK` on
  each chart target, `IsPullback` along transitions), `chartMap F α p`, `chartDomF`, `IsLagImmAK A F`,
  `IsWeinsteinFamily A F D Ψ` (the deliverable of the Weinstein step: `Ψ α : 𝕎 → N` continuous on `D.O α`, smooth
  in charts, `F` on the zero section, `IsPullback (D.d α) (A.d p) (chart p ∘ Ψ α)`, `Ψ β ∘ cotW α β = Ψ α`).
- Route (decided): Moser on the cotangent chart itself. With the first guess `Φ₀α : T*(chart α) → N` and
  `Ω_α = Φ₀α*ω` (a 2-form field on `E × E*`, computed in any chart of `N`), apply tier 1's
  `isLocalWeinstein_weinsteinMap` with target `V = E × E*`, `Φ₀ = id`, `F = zero section`, and `β = radialPrim σ`,
  `σ = Ω_α − ω_can`; then `Ψ_α = Φ₀α ∘ moserEnd`, `d α = Ψ_α*(data)`. Naturality: `moserEnd_natural`,
  `lamCan_natural`, `radialPrim_natural` (cotangent lifts are fibrewise linear), and naturality of `Φ₀`.
- Work packages: W1 `AK/Spray.lean` (agent): `e(y, c) = Fl^{X_K}_{c_K} ∘ ⋯ ∘ Fl^{X_1}_{c_1}(y)` for spanning fields
  `X_{k,j} = ψ_k ∂_j^{(k)}` on compact `N` (DG `global_flow_jointContMDiffOn_on_closed_manifold`), chart-level
  derivative at `c = 0` and coefficients. W4 `Weinstein/Radial.lean` (agent): `dil`, `starPart`, `radialPrim`,
  `radialPrim_spec` (`dβ = σ`, `β = 0` on the zero section), `radialPrim_natural`. W2 first guess
  `Φ₀α(y, ξ) = e(F x, coef(F x, J dF g⁻¹ ξ))` in charts, naturality, fibre derivative. W3 `σ_α` closed, zero on the
  zero section (Lagrangian `F`, `ω(dF a, J dF g⁻¹ ξ) = ξ(a)`, fibre isotropy). W5/W6 Moser, `IsCotDarboux`,
  `IsWeinsteinFamily`.
Progress (2026-11-24): `AK/Flow.lean` (main session): `flowRepAK`, `flowDomAK`, `IsFlowAK A T Φ` (blueprint
def:flow in charts). W1 DONE `AK/Spray.lean` (agent, recompiled): `Spray`, `IsSpray` (`e`, `Xp`, `coefIn`,
chart derivative at `c = 0`, `Xp_transition`, `coef_sum`, chart smoothness), `exists_spray` (bump functions,
fields `ψ_k ∂_j`, composition of DG flows); `tangentCoordChange_eq_fderiv`. W4 DONE `Weinstein/Radial.lean`
(agent, recompiled; fibre a general normed space `F` to dodge instance problems): `dil`, `starPart`,
`radialPrim`, `radialPrim_spec`, `radialPrim_natural(_cotLift)`, `isLocalWeinstein_weinsteinMap_radial`.
Sign: tier 1's `omegaCanVal = −ω_can` (blueprint); for `Ψ*ω = ω_can` run Moser with `Ω = −Φ₀*ω`.
In progress: W6a `AK/PullbackData.lean` (`omForm`, closedness, `pullData`, `isAK_pullData`,
`isDarboux_pullData`), W2 `AK/FirstGuess.lean` (`fibVec`, `Φ₀`, `dom0`, derivative at the zero section,
naturality, `Φ₀*ω = ω_can` on the zero section in coordinates).
Remaining after these: W3 the form `Ω_α = Φ₀α*ω` on `E × E*` (chart choice `p = Φ₀ q`, smooth, closed, natural);
W5 Moser (`isLocalWeinstein_weinsteinMap_radial` with target `E × E*`, `Φ₀ = id`, `Ω = −Ω_α`), `moserEnd` natural;
W6 `d α = pullData` at the chart `p = Ψ_α w` (chart independence from `IsAKMfd.compat`), `IsCotDarboux`,
`IsWeinsteinFamily`.
W6a DONE `AK/PullbackData.lean` (agent, recompiled, 3.6 GB): `omForm` (2-form field of `om`), `extDeriv_omForm`
(closed), `closed_of_extDeriv_omForm`, `linv A = (AᵀA)⁻¹Aᵀ`, `pullData`, `isAK_pullData`, `isDarboux_pullData(_of_form)`,
`omForm_pullData` (= `pullback2`), `omCanW` (blueprint sign), `om_eq_omegaCan_iff`.
`AK/Decomp.lean` DONE (agent, recompiled, 3.7 GB): `tanCoef`, `normCoef`, `decomp` (`u = DX(tanCoef u) + J DX(normCoef u)`
for Lagrangian `X`, `card ι = 2n`), `tanCoef_velH = 0`, `normCoef_velH`, `decomp_of_normCoef_eq`,
`normCoef_graphH_vertL` (`= g⁻¹η`), `vertL_eq_velH_add`, `hasDerivAt_graphH_time`, `graph_velocity` (blueprint
prop:scalar (d): `∂ₜφ = pot ⇒ ∂ₜX_φ = vel + DX(tanCoef)`).
W2 DONE (2026-11-24, agent wrote, main session fixed; built by the user in PowerShell): split into
`AK/FibW.lean` (`fibW d X y : E* →L 𝕍`, `= J DX(g⁻¹ξ)`; `contDiffOn_fibW`, `fibW_target`, `fibW_comp`,
`om_dX_fibW`, `om_fibW_fibW`, `hasFDerivAt_of_partials`), `AK/SprayCoef.lean` (least-squares coefficients
`coefLS S p y v = Xᵀ(XXᵀ)⁻¹v` replacing `coefIn`, which is not chart independent: `coefLS_sum`,
`coefLS_transition`, `contDiffOn_coefLS`) and `AK/FirstGuess.lean` (`fibVec`, `coefF`, `Φ₀`, `dom0`,
`coefChart(_eq)`, `isOpen_dom0`, `zero_mem_dom0`, `Φ₀_zero`, `continuousOn_Φ₀`, `contDiffOn_Φ₀`,
`hasFDerivAt_Φ₀` (`D(chart p ∘ Φ₀)(y,0) = DX ∘ fst + fibVec ∘ snd`), `fibVec_natural`, `Φ₀_natural`,
`om_dX_fibVec`, `om_fibVec_fibVec`, `om_dX_dX`). Hazards: in files with `M` and `N` both charted, pin
`(n := n) (ι := ι)` on `chartDomF`, `chartMap`, `IsLagImmAK`, `mem_chartDomF_self` and on every def with `F : M → N`;
`show … ∈ _` gets a stuck `Membership` instance, write the set; `Matrix.mulVec_mulVec`'s first explicit argument
is the vector (use `(M := …)`).
W3 written (2026-11-24, agent; NOT YET COMPILED — machine out of commit, page file too small): `AK/PullForm.lean`
(425 lines): `pullback2_congr`, `pullback2_comp`, `wedge1` (continuous bilinear wedge of 1-forms; Mathlib has no
smoothness lemma for `(ω, L) ↦ ω.compContinuousLinearMap L`), `contDiffOn_wedge1`, `omForm_of_isPullback`,
`pullback2_omForm`, `contDiffOn_pullback2_omForm`, `omPull A F S α` (= Φ₀*ω in the chart at Φ₀ q),
`omPull_eq_chart`, `contDiffOn_omPull`, `extDeriv_omPull`, `omPull_zero` (blueprint ω_can), `neg_omPull_zero`
(= omegaCanVal), `omPull_natural`. Reviewed by hand against Mathlib signatures; build with
`lake build CWFlow.AK.PullForm`.
In progress (agent, blind): W5 `AK/MoserAK.lean` (`omCanForm`, `sigmaAK`, `OAK = starPart`, `isLocalWeinstein_AK`
via `isLocalWeinstein_weinsteinMap_radial` with `V = E × E*`, `Φ₀ = id`, `Ω = −omPull`; `moserAK`, `PsiAK = Φ₀ ∘ moserAK`,
`moserAK_natural` mirroring `weinsteinMap_natural`).
W5 written (2026-11-24, agent; NOT YET COMPILED): `AK/MoserAK.lean` (`omCanForm := extDeriv (toAlt1 lamCan) 0`,
`omegaCanVal_cotLift`, `sigmaAK = −omPull − omCanForm`, `OAK = starPart dom0`, `domAK`, `moserAK`,
`PsiAK = Φ₀ ∘ moserAK`, `isLocalWeinstein_AK`, `moserAK_mem_dom0`, `pullback2_omPull_moserAK` (= blueprint ω_can),
`PsiAK_zero`, `contDiffOn_PsiAK`) and `AK/MoserAKNatural.lean` (`sigmaAK_natural`, `betaAK_natural`,
`moserAK_natural`, `exists_moserCurve_overlap` (closure argument from Global.lean, needs `T2Space M`),
`moserAK_compat`, `PsiAK_compat`: hypotheses exactly those of `ovW`). Build order: PullForm, MoserAK, MoserAKNatural.
W6 written (2026-11-24, agent; NOT YET COMPILED): `AK/WeinsteinAKData.lean` (pointwise pullback `PbAt`,
`pbAt_pullData`, `pbAt_comp`, `pbAt_unique`, `jacW_comp`, `isDarboux_of_local`, `inv_of_symp`, `omCanW_fromW`;
independent of PullForm/MoserAK, can be built first) and `AK/WeinsteinAK.lean` (`domW`, `PsiW`, `dataW` (pullData in the
chart at `PsiW α w`, chosen pointwise), `cotDarbouxAK`, `isPullback_dataW`, `isDarboux_dataW`, `compat_dataW`,
`isCotDarboux_AK`, `isWeinsteinFamily_PsiW`, **`exists_weinstein_AK`**, `exists_weinstein_AK_of_compact` (spray from
`exists_spray`)). Added hypothesis `hdim : Fintype.card ι = n + n`: the blueprint's Lagrangian immersion includes
dim N = 2 dim M, but `IsLagH`/`IsLagImmAK` only record isotropy (a point in ℂ¹ is `IsLagH` with n = 0). Faithful to
the paper, not a weakening; consider moving it into `IsLagImmAK` or `AKMfd` later.
`hdim` APPROVED by the user (2026-11-25).
Build order: WeinsteinAKData, PullForm, MoserAK, MoserAKNatural, WeinsteinAK. Then: geometric statement (graphs
`PsiW α (·, dφ_t)` glued, `graph_velocity`, Claim 3.3 for N) and uniqueness U1–U6 for N.
Compiled (2026-11-25, user builds): WeinsteinAKData, PullForm, MoserAK, MoserAKNatural. Remaining: `lake build CWFlow.AK.WeinsteinAK`.
WeinsteinAK compiled (2026-11-25): `exists_weinstein_AK`, `exists_weinstein_AK_of_compact` done. Weinstein step for general N (P11) complete. Next: graphs glued into a flow on N (Claim 3.3), uniqueness on N.
E3 DONE (2026-11-27, agent, recompiled in main session, 8.3 GB): Claim 3.3 for N. `AK/NormalFamily.lean` (main
session: `IsNormalFamilyAK`), `AK/NormalFlowAKAlg.lean` (`tanCoef_target`, `tanCoef_comp`, `tanCoef_velH_add`),
`AK/NormalFlowAKField.lean` (`eRepAK`, `tanFieldAK`, chart independence), `AK/NormalFlowAKSmooth.lean`,
`AK/NormalFlowAK.lean` (`isLagImmAK_comp_diffeo`, **`exists_flowAK_of_normal_family`**; no `hdim`; `n = 0` separately
because `seeley_time_extend` needs `NeZero (finrank)`). In progress: E2 `AK/GraphFamily.lean`.
E2 DONE (2026-11-27, agent, recompiled in main session, 9.5 GB, needs LEAN_NUM_THREADS=1 LEAN_MIN_FREE_MB=350):
`AK/GraphFamilyLocal.lean` (`CoversAK`, `graphMapAK`, `gf_isLagH_target`, `gf_isLagH_comp`, `gf_isLagH_of_local`),
`AK/GraphFamily.lean` (`graphFamAK`, **`isNormalFamilyAK_graph`**, T' = T). Hazard: `variable {Ψ : M → 𝕎 → N}` with
local notation `𝕎` silently becomes `sorry` (theorems then "Unknown constant"); spell types out in `variable`.
**TARGET T:exist for N DONE (2026-11-27, main session): `AK/ExistenceAK.lean`, `exists_flowAK` (with a spray) and
`exists_flowAK_of_compact`** (compact N, `hdim`, a Riemannian metric `g` on M as auxiliary input). Axioms clean.
Metric removed (2026-12-03): `AK/InducedMetricAK.lean` (agent, recompiled; **`exists_inducedMetricAK`**, the metric
`indFormAK A F` induced by a Lagrangian immersion, glued with DG `smoothMetric_of_localCoeff`). `exists_flowAK` and
`exists_flowAK_of_compact` now take no metric; the version with `g` is `exists_flowAK_of_metric`. Axioms clean.
Next: uniqueness on N (U1–U6, blueprint ss:unique), then tier 3.

## Tier 2: uniqueness on N (blueprint ss:unique, U1–U6) — work packages (2026-12-03, planned, not started)

Each package mirrors a tier-1 file (in parentheses). The Weinstein maps `PsiW`/`dataW` (`AK/WeinsteinAK.lean`) replace
the flat `Ψ`. Statements are for exact isotopies, not only flows (the conclusion section needs the reversed path).
AK builds are heavy (up to ~9.5 GB): one agent at a time, `LEAN_NUM_THREADS=1..2 LEAN_MIN_FREE_MB=350`.
- **UA1 gauge** (`Flow/Gauge.lean`, `Flow/GlobalGauge.lean`): for a smooth family `Γ_t` of AK Lagrangian immersions
  with `Γ_0 = F`, there are `δ > 0`, `ψ_t : M → M` with `ψ_0 = id`, and sections `ξ_t` with
  `Γ_t ∘ ψ_t = PsiW α (·, ξ_t)` on `[0, δ]`: IFT in each cotangent chart, glued by uniqueness of lifts
  (`PsiW` compatibility, `cotW`).
- **UA2 evolution of the section** (`Flow/GaugeEvolution.lean`, `dtW_gauge_eq`): if `∂ₜΓ = velH-type normal part for f_t`
  + tangent, then `∂ₜξ_t = d(f_t ∘ ψ_t)` in the Darboux data `D.d α` (a vertical vector tangent to a Lagrangian graph
  vanishes).
- **UA3 potential** (`Flow/GaugePotential.lean`, `Flow/GaugeGraph.lean`): `ξ_t = d w_t`, `w_t = ∫₀ᵗ f_s ∘ ψ_s`, jointly
  smooth, chart independent.
- **UA4 short uniqueness** (`Flow/ShortUnique.lean`): for a flow, `w` solves the AK scalar equation
  (`OpBridge`/`exists_akOp_solution` data), so `akOp_solution_unique` gives the same `w` on a short interval.
- **UA5 reparametrization determined** (`Flow/GraphUnique.lean`, `Flow/Reparam.lean`, `flow_eq_graph_reparam`):
  `ψ_t ∘ χ_t = id` for the flow `χ` of `tanFieldAK` (`AK/NormalFlowAKField.lean`). Independent of UA1–UA3.
- **UA6 continuation + final** (`Flow/FlowUnique.lean`, `Flow/UniqueMain.lean`): `IsFlowAK.shift`, open–closed
  argument, metric from `exists_inducedMetricAK`; target `flow_uniqueAK`.
Order: UA5 can start any time; UA1 → UA2 → UA3 → UA4 → UA6.
UA5 DONE (2026-12-03, agent, recompiled 38 s / 8.3 GB): `AK/GraphUniqueAK.lean` — `velH_chartMap_comp_local` (no
bijectivity of `φ` needed), `hasDerivWithinAt_chart_psi_chiAK`, `psi_comp_chiAK`, `flow_eq_reparamAK`, `exists_chiAK`,
**`flow_unique_of_reparamAK`** (two flows reparametrizing to the same normal family agree). Axioms clean.
UA1 DONE (2026-12-03, agent, recompiled 35 s + 34 s / 8.1 GB): `AK/GaugeAKLocal.lean` (`injective_fderiv_of_pbAt`,
`exists_local_gaugeAK_flat` = tier-1 `exists_local_gauge` transported through `toWL`, `exists_local_gauge_chartAK`),
`AK/GaugeAK.lean` (**`exists_global_gaugeAK`**: for any smooth family `Γ` with `Γ 0 = F` and a Weinstein family
`(D, Ψ)`, a gauge `ψ`, sections `ξ : ℝ × 𝔼 → 𝔼 →L[ℝ] ℝ` with `Γ_t ∘ ψ_t = Ψ α (graphPt y ξ)`). Axioms clean.
UA2 DONE (2026-12-03, agent, recompiled 44 s / 9.5 GB): `AK/GaugeEvolutionAK.lean` — `IsFlowAKS A κ T Φ` (velocity
`κ • velH`), `IsFlowAK.toS`, `.mono`; **`dtW_gauge_eqAKS`**: `dtW ξ T (t,y) a = κ * D(potH (D.d α) (graphPt · ξ_t)) y a`
(sign `+`, the `vertL_eq_velH_add` convention), `dtW_gauge_eqAK` (κ = 1). Axioms clean.
UA3 DONE (2026-12-03, agent, recompiled 38 s + 35 s / 9.4 GB): `AK/GaugePotentialAK.lean` (`potAtAK`, `gaugePotAK =
∫₀ᵗ potAtAK ∘ ψ_s`, `potH_gaugeSecAK`, `gaugePot_chartAKS`), `AK/GaugeGraphAK.lean` (**`exists_gauge_graphAKS`**,
`exists_gauge_graphAK`: `Φ_t ∘ ψ_t = graphMapAK D Ψ (κ * gaugePotAK t)`, with `CoversAK`). Axioms clean.
UA4 DONE (2026-12-03, agent, recompiled 36 s / 9.5 GB, THREADS=1): `AK/ShortUniqueAK.lean` — `exists_time_graphDomAK`,
`Pf_gaugePotAK`, `isSolution_gaugePotAK`, **`flow_unique_shortAK`** (aux. metric `g`, fixed Weinstein family `(D, Ψ)` of
`F`: two `IsFlowAK` from `F` agree on some `[0, δ]`). κ-version not done (not needed yet). Axioms clean.
UA6 DONE (2026-12-03, agent, recompiled 377 s / 9.4 GB, THREADS=1): `AK/FlowUniqueAK.lean` — `IsFlowAK.shift`,
`flow_uniqueAK_of_metric`, **`flow_uniqueAK`** (spray, no metric), **`flow_uniqueAK_of_compact`** (compact N; extra
`[T2Space N]` for closedness). Axioms clean.
**TIER 2 COMPLETE (2026-12-03): existence (`exists_flowAK_of_compact`) and uniqueness (`flow_uniqueAK_of_compact`) of
the flow of Lagrangian immersions in a compact almost Kähler N, no auxiliary metric.** Next: tier 3.

## Tier 3: extension theorem on a compact almost Kähler N (blueprint P13, P14) — plan (2026-12-03)

Survey of `Extension/` (77 files, 23.5k lines, all flat `ℂⁿ`, nothing uses `AKData`):
(A) reusable as is: symbols/weights (`Symbols*`, `Weights`, `WeightIntegral`, `WeightTop`, `LocalWeight`, `TensorOps`,
`PullZ`, `GNorm`, `Jet*`, `SliceSmooth`, `IBPBounds`), `Interp/*`, `Partition` (mostly), `GraphTower`, `LimitT`.
(B) chart calculus with the flat metric baked in (graph `y₀ + Ux + JU∇φ`, `g = 1 + uuᵀ`): `ImmCoord`, `ImmSmooth`,
`ImmDiv`, `ImmPot`, `ImmReparam`, `PotReparam`, `GraphLocal`, `GraphCoeff`, `GraphBridge`, `GaugeTerm`, `Slope`,
`CovSymbols`, `EnergySymbol`, `EvolWeights`, `EvolPointwise`, `Leading*`, `LocalEvolution`, `Chart*`, `TimeGraph*`,
`VolEvol`, `VolChart`, `GraphPiece`, `PieceFlow`, `Persist`, `LimitChart*`, `LimitScaled`, `Rescale`.
(C) global: `IntM`, `FlowM`, `FlowBridge`, `FlowClosed`, `LimitM*`, `EnergyCompare`, `EnergyBound`, `VolM`,
`GlobalIneq`, `VelBound`, `GraphAt`, `GraphRadius*`, `Cover`, `GraphChart`, `GlobalSetup`.
Seam: `IsGraphChart ι J F c₀ p U σ φ` (`Extension/GraphChart.lean`) and `exists_global_setup` (`GlobalSetup.lean`):
the local analysis consumes `(σ_j, φ_j, U_j, ρ_j)` and chart integrals of `eDens`.

Packages:
- **P13a parametric Moser** (generic, `W` a vector space, parameters `π` in a vector space `P`): `lam_π`, `β_π` jointly
  smooth ⇒ `(π, z) ↦ moserEnd (lam_π) (β_π) O_π z` jointly smooth on an open set, symplectic in each fibre. Route: the
  augmented field `(π, z) ↦ (0, moserField lam_π β_π t z)` on `P × W` with `Moser/Flow.lean`'s `flowAut`, and
  `moserCurve_unique` fibrewise. No new ODE theory.
- **P13b local Darboux family** in one chart of `N`: parameters `(y, v)`, `y ∈ K` compact, `v : 𝕎 → 𝕍` linear with
  `vᵀ om(y) v = ω_can`, `vᵀ h(y) v = 1`; `Υ' z = y + v z`; radial primitive (`Weinstein/Radial.lean`); P13a ⇒
  `φ_{y,v}`, `Υ = Υ' ∘ φ` with `Υ*om = ω_can` on a ball of uniform radius, derivative bounds by compactness.
- **P13c** unitary frames adapted to a Lagrangian subspace (linear algebra for AK data); dilation by `r`;
  (U1)–(U3); the structure `IsUniformDarbouxFamily` and blueprint Prop. `prop:unif`(b).
- **P14** tier 1 with variable `h`: new chart structure replacing `IsGraphChart` (graph over a Lagrangian plane in a
  Darboux chart of the uniform family); group (B) redone with `h`-coefficients (lower-order terms gain factors
  `D^j h`, bounded by `Λ_j`), reusing `AK/GraphOp.lean` (`PD`, `CD`, `potH_graphH_eq_PD`) and `AK/Decomp.lean`; group
  (C) redone on `N`; restart on `N` (needs continuous dependence or a gluing argument); maximal flow on `N`.
  To be split further once P13 is in.
Order: P13a → P13b → P13c; P14 design after P13.
P13a DONE (2026-12-03, agent, recompiled 36 s / 8.1 GB): `Moser/Param.lean` — `isOpen_moserDomParam`,
`contDiffOn_moserEndParam`, `moserEndParam_fderiv_slice` (augmented field + `flowAut`, fibrewise uniqueness).
P13b DONE (2026-12-03, agent, recompiled 33–56 s / 8.2 GB): `Tier3/RadialPoint.lean` (full-dilation radial primitive
`radialPrimP`, `dOne_radialPrimP`), `Tier3/MoserDeriv.lean` (`fderiv_moserEnd_of_zero`: `Dφ(z) = id` at a second-order
zero of `β`), `Tier3/DarbouxFamily.lean`, `Tier3/DarbouxParam.lean` (manual `FiniteDimensional` instance for
`𝒬 →L 𝕍`; one declaration with `maxHeartbeats 4000000` — slow unification of the generic P13a lemmas),
`Tier3/DarbouxMain.lean`: **`exists_darbouxFamily`** — for `IsAK d O` and compact `K ⊆ 𝕍 × (𝒬 →L 𝕍)` of
(point, linear symplectic frame) pairs, a jointly smooth `Υ π` on `K × ball 0 ρ` (uniform `ρ`), `Υ π 0 = y`,
`DΥ π 0 = v`, values in `O`, `pullback2 (omForm d) (Υ π) = omCanForm`. `ι : Type` (universe of the ShortTime
parametric integral). Model `𝒬 = 𝔼 × 𝔼*`; tier-2 Darboux data live on `𝕎` (`toWL`).
P13c (chart level) DONE (2026-12-03, agent, recompiled; `ScaledChart.lean` 115 s, others ~35 s, 8.2 GB):
`Tier3/LagFrame.lean` (`exists_lagFrame`: symplectic, `h`-orthonormal frame horizontal onto a Lagrangian `L`),
`FrameCompact.lean` (`FrameSet`, `isCompact_frameSet`), `ScaleData.lean` (`scaleAK`, `Rm` flips the second block so
`om = omegaCan n`), `UnifInj.lean`, `ScaleBounds.lean`, `ScaledGeom.lean` (`scaledPull d r Υ = pullData (scaleAK r⁻² d) Υ`),
`ScaledChart.lean`: **`exists_scaledCharts`** — for compact `K₀ ⊆ O`: `r₀, c, Λ` with, for all `y ∈ K₀`, Lagrangian `L`
at `y`, `r ≤ r₀`, a chart `Υ : 𝕎 → 𝕍`, `Υ 0 = y`, `DΥ 0 (horizontal) = L`, into `O`, injective and smooth on
`ball 0 10`, `IsDarboux (scaledPull d r Υ) (ball 0 10)`, (U1) entrywise: `|h^Υ − 1| ≤ c r`, `|Dh^Υ| ≤ c r`,
`|D^j h^Υ| ≤ Λ j`. Two declarations use `maxHeartbeats 4000000` (slow topology unification on the concrete parameter
space). Remaining for P13: lift to `N` (finite atlas of compacts), (U2)/(U3) as P14 requires.

### P14 split (2026-12-03, Plan agent, reviewed in main session)
Key decision: a **fixed finite Darboux net** (built once `r` is fixed with `rK ≤ c₁`), not a uniform family. Every
tier-1 `∃ C` (existential constants of `IsSymbol`) is taken per net chart and maximized; no `Λ_j` uniformity, no
rewrite of the symbol layer. Price: charts are only nearly centred (`|Υ_k⁻¹ y| < δ`, slope `< δ`), so the graph-radius
proposition starts at `x_p ∈ B_δ`. (U2) follows from compactness of the finite net; (U3) replaced by counting per
chart. Tier 1 is NOT generalized in place (CovSymbols/ImmCoord/IntM/GraphCoeff feed ~60 files, 10k-job rebuild);
new copies go in `Tier3/`, written against an abstract coefficient package `GraphCoeffPkg`.
Seam: `IsGraphChartAK D k F c₀ σ φ` (graph of `dφ` over `B_6` in net chart `Υ_k`, `comp` field via
`connectedComponentIn`); energy density `eDensAt A F σ l x := eDensH (A.d (F (σ x))) (chart ∘ F ∘ σ) l x`
(chart-independent by `eDensH_target`; `= r^(2l+2−n) • eSymH (D.data k) l (jp φ)` in a net chart);
`exists_global_setupAK`.
Packages (sizes rough; (R) = real mathematical risk):
- P13d `Tier3/DarbouxNet.lean`: `DarbouxNet A r`, `exists_darbouxNet`, `net_transition_bound`.
- P14a AK immersion tensors (`gamH`, `SXH`, `eDensH`, `aNormSqH`; `eDensH_comp`, `eDensH_target`, `eDensH_scaleAK`,
  `potH_scaleAK`, `velH_scaleAK`), mirrors `ImmCoord/ImmSmooth/ImmReparam`.
- P14b integration on `M` (`intAK`, `volAK`, `energyAK`, `IsFlowAKM`), mirrors `IntM`/`FlowM`/`FlowBridge`.
- P14c1 graph symbols with variable `h` (`gSymH … eSymH`, `potSymH`), mirrors `GraphCoeff/CovSymbols/EnergySymbol`.
- P14c2 (R) bridge `SXH d (graphH φ) = tSymH (jp φ)`, `potH (graphH φ) = potSymH (jp φ)`, mirrors `GraphBridge`.
- P14d pointwise evolution (`GraphEvolH`), mirrors `JetOfSymbol/EvolWeights/WeightTop/EvolPointwise`.
- P14e (R) local inequality, mirrors `LeadingMain/LeadingLower/LocalEvolution`.
- P14f chart energy, mirrors `ChartEnergy/ChartAbsorb/ChartSup`.
- P14g (R) graph radius off-centre, mirrors `GraphRadius*`, `GraphAt`, `Slope`.
- P14h cover/partition/setup (count per net chart), mirrors `Cover/GraphChart/Partition/GlobalSetup/ChartBounds`.
- P14i (R) first variation on `N` (`hasDerivAt_volAK`, `volAK_antitoneOn`), mirrors `VolEvol/VolChart/VolM`.
- P14j chart time-graphs, energy derivative (time rescaled by `r⁴`), mirrors `TimeGraph*/PotReparam/ChartGraphEvol/
  GaugeTerm/VelBound/ChartDeriv`.
- P14k global inequality + Grönwall, mirrors `GlobalIneq/EnergyCompare/EnergyBound`.
- P14l persistence + limit, `isFlowAK_closed_of_bound`, mirrors `Persist/GraphPiece/PieceFlow/LimitChart*/LimitM*/
  FlowClosed`.
- P14m restart: MM continuous dependence is generic over `MMData`, so it applies to `opData (isChartOp_akOp hD)`;
  needs `rst_reverseAK`, `IsFlowAK.comp_diffeo`, `rst_glueAK`, κ-version of `GraphUniqueAK` (in place, keep
  wrappers), `GraphFamily` with a general datum `u₀` (in place).
- P14n `flowAK_extends_of_bounded_A`, `exists_maximal_flowAK`.
Order: P14a, P14c1, P14m, P13d can start now; P13d → P14g, P14h; P14b → P14i, P14h; P14c2 → P14d → P14e → P14f;
then P14j → P14k → P14l → P14n.
P14a DONE (2026-12-03, agent, recompiled 17/18/31 s, ≤ 8.1 GB): `Tier3/ImmTensorsAK.lean` (`ginvZH`, `gamH` (tangential
part of `BH`), `cHZ`, `SXH d X k` (`∇^k C`, `k` derivatives), `eDensH = |SXH k|²_g · volH`, `aNormSqH`, smoothness),
`ImmTensorsAKComp.lean` (`SXH_comp`, `eDensH_comp` (`|det Dτ|`), `aNormSqH_comp`, `*_target` under `IsPullback`),
`ImmTensorsAKScale.lean` (`eDensH_scaleAK`: factor `c^(n/2−k−1)`, i.e. `r^(2k+2−n)` for `c = r⁻²`;
`aNormSqH_scaleAK`, `potH_scaleAK` (`c⁻¹`), `velH_scaleAK` (`c⁻²`)). Axioms clean.
P13d DONE (2026-12-03, agent, recompiled 112 s + 34 s / 8.2 GB): `Tier3/DarbouxNetLocal.lean` (`exists_scaledChartsFrame`,
`bijective_fderiv_of_darboux`, `local_cover`), `Tier3/DarbouxNet.lean`: `DarbouxNet n A r` (`K`, `p`, `Υ`), `.data k =
scaledPull (A.d (p k)) r (Υ k)`, `NetProps`/`IsDarbouxNet D c δ` (into chart target, injective, smooth, bijective `DΥ`,
`IsDarboux` on `ball 0 10`, C¹ (U1) bounds, net property: every `y` and Lagrangian `L` (read in any chart `q ∋ y`,
carried by `D(transition q (p k))`) has `k`, `z` with `‖z‖ < δ`, `chart (p k) y = Υ k z`, slope `‖(T0 u).2‖ < δ‖(T0 u).1‖`
for `DΥ_k z u ∈ L'`), **`exists_darbouxNet`**. `net_transition_bound` NOT done (needs higher-derivative bounds on
overlaps; revisit when P14h needs it). Two `maxHeartbeats 4000000` bumps.
P14c1 DONE (2026-12-03, agent, recompiled 17–26 s / 3.8 GB): `Tier3/SymbolsH.lean` (`QH n = ℝⁿ×Z₁×Z₂×Z₃`, `lowH`,
`UH n O`, `isSymbol_compH`, `isSymbol_totalD_compH`, `AdmH O A`; tier-1 `IsSymbol` unchanged since `P n N` carries `x`),
`GraphCoeffH.lean` (`dXq`, `ddXq`, `gQ … volQ` literal copies of `gH … volH`; `gSymH`, `ginvSymH`, `volSymH`, `gamSymH`,
`c0SymH`, `fSymH`), `CovSymbolsH.lean` (`tSymH` (same recursion as `SXH`), `sSymH`, `c0SymH_eq` (Darboux),
`isSymbol_tSymH`, `isSymbol_sSymH` (weight `k−1`, `k ≥ 1`), `potSymH` (tier-1 style `−g^{cd}g^{ab} t₁`),
`isSymbol_potSymH`, `isSymbol_potSymH_sub`), `EnergySymbolH.lean` (`eSymH`, `isSymbol_eSymH`, `eSymH_nonneg`).
Not done: two-sided `eSymH ≍ ‖tSymH‖²` (needs `c⁻¹ ≤ h ≤ c`; P14d/e), `GraphCoeffPkg`.
P14b DONE (2026-12-04, agent, recompiled ~32 s / 8.1 GB): `Tier3/IntAKDens.lean` (`IsNatDensAK` (loc, nat `|det|`,
target `IsPullback`, cont), `isNatDensAK_eDensH`, `isNatDensAK_volH`, `densAtAK`, `densAtAK_eq_chart`,
`continuousOn_densAtAK`, `densAtAK_param_comp`), `IntAK.lean` (`intAK atlas A dens F h` with explicit cut-off `h`,
`intAK_eq_param`, `intAK_densOf_sum`), `IntAKFlow.lean` (`volAK`, `energyAK`, nonnegativity, `IsFlowAKM`,
`IsFlowAK.isFlowAKM` (one direction)). `M` uses `IntM` with `ide n := refl`.
P14c2 DONE (2026-12-04, agent, recompiled 11–20 s / 4.5 GB): `Tier3/GraphBridgeHAlg.lean`, `GraphBridgeH.lean`
(`dXq_lowH_jp`, `gH_graphH`, `ginvZH_graphH`, `volH_graphH`, `gamH_graphH`, `cHZ_graphH`, **`SXH_graphH`**,
**`eDensH_graphH`**, `exists_admH_graphH`), `GraphBridgeHPot.lean` (`potH_eq_SXH` for any `IsLagH` immersion into
`IsAK` data, via `∂g = Γg + gΓ`; **`potH_graphH_eq_potSymH`** (Darboux)). Hypothesis `ContDiff ℝ ∞ φ` global (as tier 1's
`Dz_jp_apply`); local version via cut-off not done.
P14d DONE (2026-12-04, agent, recompiled 34 s / 4.6 GB): `Tier3/EvolPointwiseH.lean` — `admSetH n N K B`,
`exists_admH_of_compact`, `GraphEvolH d N K B R T Φ` (`∂ₜφ = potSymH d (jp φ)`), `GraphEvolH.jet_dt_eq`, `qSymH`, `cTopH`,
`fderiv_eSymH_split`, `evpH_fderiv_le`, `evpH_core`, **`exists_const_dt_eSymH_sub_le`** (Darboux; same shape as tier 1,
leading term `2 qSymH (k+3) (jet_{k+3} ∂ₜφ + cTopH …) (tSymH k) · volSymH`, error `C · Om (2k+3) (k+2) (aJet)`).
Two-sided `eSymH ≍ ‖tSymH‖²` still to do (P14e, from `gQ_posDef` on compact `K`).
P14i DONE (2026-12-04, agent; user's `lake build` verified): `Tier3/VolEvolAK.lean` (`IsLagFlowH`, `ve_compat`,
`hasDerivAt_gH_slice`, `hasDerivAt_volH_slice`, `sum_fderiv_fluxH`, `hasDerivAt_volH_div`), `VolChartAK.lean`
(`hasDerivAt_integral_volH`), `IntAKh.lean` (`IsNatDensAKh`, `densAtAKh`, `intAKh`, `intAKh_eq_param`), `VolAKDens.lean`
(`potSqH`, `pairD`, `fluxH_target`), `VolAK.lean` (**`hasDerivAt_volAK`**: `d/dt volAK = −intAK potSqH`,
**`volAK_antitoneOn`**).
P14e DONE (2026-12-04, agent; user's `lake build` verified): `Tier3/EllipticH.lean` (`exists_ginvQ_bounds`,
`exists_volQ_bounds`, `exists_gNormSq_ginvSymH_bounds`, `exists_eSymH_bounds`), `JetOfSymbolH.lean`, `WeightTopH.lean`,
`IBPBoundsH.lean` (tier-1 `IBPBounds` ported to `AdmH O A`), `LeadingMainH.lean` (`exists_const_main_leH`),
`LeadingLowerH.lean` (`exists_const_lower_leH`), `LocalEvolutionH.lean`: **`exists_const_local_evolutionH`** (tier-1
shape; `(1+K²)⁻¹^(k+5)` replaced by an existential `μ > 0` chosen before `Λ, ε`).
P14f DONE (2026-12-04, agent, recompiled ~23 s / 4.5 GB): `Tier3/ChartEnergyH.lean` (`exists_const_energy3_le_eSymH`),
`ChartAbsorbH.lean` (`exists_const_eSymH_top_le`, `exists_const_eSymH_next_le`), `ChartSupH.lean`
(`exists_const_chart_supH`: stated for a global smooth `φ` with ball energies `∫_{ball 0 4} eSymH ≤ Bn l`; P14h must
transfer `energyAK` to chart energies). Jet bounds replaced by admissibility in `admSetH`.
P14g PARTLY DONE (2026-12-04, agent, recompiled ≤ 61 s / 8.2 GB): flat core done, net assembly remains.
`Tier3/GraphRadiusHLift.lean` (**`graph_radius_off`**: tier-1 graph radius with off-centre start (slope `a₀`, vertical
offset `b₀`), `CompactSpace M` replaced by a properness hypothesis `hprop`), `GraphRadiusHJ0.lean` (`J0`, `U0`),
`GraphRadiusHAlg.lean`, `GraphRadiusHCore.lean`, `GraphRadiusHCmp.lean` (**`aNormSq_flat_le`**: `|A^flat|² ≤
(2|A^h| + C ε)²` at every point when `|h−1|, |Dh| ≤ ε`). Remaining for `graph_radiusAK` (P14g2): (1) restrict to
`W_k = F⁻¹(chart⁻¹ Υ_k(ball 0 10))` as an `Opens` subtype, `IsLagImm` of `G_k = Υ_k⁻¹ ∘ chart ∘ F` there, smooth local
inverse `Υ_k⁻¹` (IFT + `injOn`), `IsLagH` transfer under pullback/scaling; (2) properness from compact `M`; (3) `hA` from
`aNormSq_flat_le` + `aNormSqH_target` + `aNormSqH_scaleAK` + `h_close`/`dh_bound`; (4) start data from the net
property (`slopeLE → ‖slopeZ‖`); (5) `graphX J0 U0 y₀ φ = y₀ + graphH φ` and transport of `IsParam`.
P14m DONE (2026-12-04, agent, recompiled 34–42 s each / 9.4 GB, THREADS=1): `Tier3/NormalFlowAKS.lean`
(`IsNormalFamilyAKS κ`, κ-copies of the Claim 3.3 field lemmas), `GraphUniqueAKS.lean` (κ transport `psi_comp_chiAKS`,
`exists_chiAKS`, `isNormalFamilyAKS_comp`), `GraphFamilyAKU.lean` (graph family from a general datum `u₀`, `U` suffix,
`graphFamAK_zeroU`), `RestartAKScalar.lean` (`rsa_scalar`: MM continuous dependence on `opData (isChartOp_akOp hD)`),
`RestartAKFlow.lean` (`rst_reverseAK`, `IsFlowAK.comp_diffeo`, `rst_glueAK`), `RestartAK.lean`:
**`isFlowAK_restart_of_spray`**, **`isFlowAK_restart`** (compact `N`). No committed file edited.
P14j first half DONE (2026-12-04, agent, recompiled 32–40 s / 8.2 GB): `Tier3/TimeGraphH.lean` (`graphX_J0_U0`,
`lag_J0_of_isLagH`, `exists_time_graphH`), `TimeGraphFlowH.lean` (**`exists_time_graph_flowH`**: `∂ₜY = κ • velH` ⇒ graph
function with `∂ₜφ = κ · potH`), `PotReparamH.lean` (`potH_slice_graphH`, `potH_slice_potSymH`), `GaugeTermH.lean`
(`vSymH`, `horC_velH_graphH`, `exists_const_gauge_termH`), `VelBoundH.lean` (`vbVH`, `velH_graphH`, `vb_graph_boundH`,
`vb_reparamH`), `TimeGraphUnifH.lean` (`exists_time_graph_unifH`). Remaining for P14j (needs the seam): manifold-level
`exists_const_vel_bound`, `ChartGraphEvol`, `ChartDeriv`; `y₀ ≠ 0` variant of `potH_slice_potSymH`.
P14g2 DONE (2026-12-04, agent, recompiled 15–36 s / 8.2 GB): `Tier3/GraphRadiusAKInv.lean` (`exists_smooth_inverse`),
`GraphRadiusAKSlope.lean` (`slopeLE_J0`, `norm_slopeZ_le`), `GraphRadiusAKLocal.lean` (`isLagH_comp_inv`),
`GraphRadiusAKRegion.lean` (`Wset`, `Gmap`, `isLagImm_G`, `region_hA`), `GraphRadiusAKStart.lean` (`region_prop`,
`net_at`, `slope_at`), `GraphRadiusAKParam.lean` (`graphX_J0`, `isParam_val`), `GraphRadiusAK.lean`:
**`graph_radiusAK`** — for compact `M`, `|A| ≤ K` in charts, a net with `IsDarbouxNet D ε δ`, smallness
`nδ + 6 cFlat (1+c₀²)^{3/2} < c₀`, `δ + 6c₀ < 1`: every `p` has a net chart `k`, offset `y₀` (`‖y₀‖ < δ`, horizontal),
`σ`, `φ` with `F ∘ σ = Υ_k(y₀ + graphH φ)` on `ball 0 6`, `‖jet 2 φ‖ ≤ c₀`, `IsParam`, `σ 0 = p`, component description.
Stated with explicit fields; `IsGraphChartAK` wrapper still to write (P14h). P14g complete.
Fix (2026-12-04, main session): `EllipticH.gNormSq_smul` renamed `gNormSq_smul_scalar` (clashed with
`ImmTensorsAKScale.gNormSq_smul`; the two files could not be imported together). Dependents rebuilt.
P14h PARTLY DONE (2026-12-04, agent, recompiled 34–46 s / 8.2 GB): `Tier3/GraphChartAK.lean` (**`IsGraphChartAK`**
`D k F c₀ δ p y₀ σ φ`, `graph_chart_at`), `CoverAKVol.lean` (`exists_vol_lowerAK`: volume density ≥ `c > 0` on a graph
chart), `CoverAK.lean` (**`exists_coverAK`**: `N' ≤ D.K · ⌊C V₀⌋` graph charts whose `σ_j(ball 0 1)` cover `M`; count per
net chart; needs `δ ≤ 1/4`). Remaining (P14h2): (3) partition: reuse `pc_abstract`; per-pair `PcBd` bounds (order ≤ 2)
need **`net_transition_bound`** (`∀ k k', ∃ C₁ C₂, ∀ z, ‖z‖ ≤ 8 → Υ_k z ∈ Υ_{k'}(closedBall 0 4) → ‖D T z‖ ≤ C₁ ∧
‖D²T z‖ ≤ C₂`, `T = Υ_{k'}⁻¹ ∘ Υ_k`; compactness inside the smooth domain via `exists_smooth_inverse`) and a jet-3 bound
`‖jet 3 φ‖ ≤ (1+c₀²)^{3/2} cFlat` (expose the flat bound from `graph_radiusAK`, e.g. `graph_radiusAK3`);
(4) `exists_global_setupAK` via `energyAK_eq_sum` (template `energyM_eq_sum`), `densAtAK_eq_chart`, `eDensH_target`,
`eDensH_scaleAK`, `eDensH_graphH` (+ global-φ cut-off and `y₀`-shift, cf. `volH_shift_graphH`).
P14h2 DONE (2026-12-05, agent; each file recompiled 30–51 s / 8.2 GB, THREADS=2, no sorry, axioms standard): the
partition of unity and the global setup on a compact almost Kähler target.
`Tier3/NetTransitionAK.lean` (`netT D k k' = Υ_{k'}⁻¹ ∘ (chart p_{k'} ∘ (chart p_k)⁻¹) ∘ Υ_k`, **`net_transition_bound`**:
`∀ k k', ∃ C₁ C₂, ∀ z w, ‖z‖ ≤ 8 → ‖w‖ ≤ 4 → (chart p_k)⁻¹ (Υ_k z) = (chart p_{k'})⁻¹ (Υ_{k'} w) → netT z = w ∧
ContDiffAt ∞ netT z ∧ ‖D netT z‖ ≤ C₁ ∧ ‖D² netT z‖ ≤ C₂`; compactness of the pair set, `T2Space N`),
`GraphJet3AK.lean` (**`graph_radiusAK3`**, **`graph_chart_at3`**: `graph_radiusAK` (proof copied) with the extra conjunct
`‖jet 3 φ‖ ≤ (1+c₀²)^{3/2} cFlat n r K ε` on `ball 0 6`, from `region_hA` + `cb_aNormSq_param_le`/`cb_aNormSq_graph`),
`CoverAKJ3.lean` (**`exists_coverAK3`**: `exists_coverAK` (tail copied) with the jet-3 conjunct for every chart),
`PartitionAK.lean` (**`exists_partition_cutoffAK`**: `Λ` depends only on `D, δ, c₀, K₃, N₀`; cut-off
`χ = η ∘ horC U0 y₀ ∘ Gmap` via `cvChi`, `cvP_contMDiff`, `pcA_local_pos/neg`, `pcA_f_bd` (comp_vec twice: through
`netT` then through `y₀ + graphH φ`), then `pc_abstract`), `EnergyAKSum.lean` (**`energyAK_eq_sum`**),
`ChartDensAK.lean` (`eDensH_shift_graphH`, `scaleFacAK_eq`, **`densAtAK_graph_chart`**: along a graph chart
`densAtAK (eDensH · l) F σ x = r^n / r^(2l+2) · eSymH (D.data k) l (jp N' (φ(· − h)) (x + h))`, `h = hpart y₀`; note the
exponent is `n − 2l − 2`, not `2l + 2 − n`), `GlobalSetupAK.lean` (**`exists_global_setupAK`**, `IsFlowAKM`; charts,
jet-3, `IsCutoff … Λ`, chart density at `t₀`, `energyAK l (Φ s) (fun _ => 1) = Σ_j ∫_{ball 0 6} (ρ_j∘σ_j)² · densAtAK …`
for all `s ∈ I`; `N₀ = D.K · ⌊C V₀⌋`). Remaining: transfer of the chart energies to `∫_{ball 0 4} eSymH` for
`exists_const_chart_supH` (translate by `h`: `ball 0 5 ⊆ ball h 6`, plus a global extension of `φ(· − h)`, cf.
`cb_exists_global_eventually`), the ρ-weighted local estimates (P14j) and the global energy inequality.
P14j second half DONE (2026-12-05, agent; each file recompiled 33-45 s / 8.3 GB, THREADS=2; no committed file edited, no sorry, no heartbeat bump):
`Tier3/ChartGraphEvolAKAux.lean` (`KstdH`, `AstdP`, `hpartS`, `potH_shift_graphH`, `cgeA_jet_bounds`), `ChartGraphEvolAKCore.lean`
(`cgeA_core`: flat core with speed `κ`, offset `y₀`), `ChartGraphEvolAKFamily.lean` (`NetChartOKS`, `scPull`, `Yfam`, `GoodSet`,
`cgf_hasDerivAt_Y`: `∂ₜY = ((r²)⁻¹)² • velH (scPull ..) Y`), **`ChartGraphEvolAK.lean`** (`GraphChartDataS`, `graphEvolH_rescale`,
**`exists_chart_graphEvolAK`**: shifted, time-rescaled `Ψ(t₀+s/κ, w−h)` is a `GraphEvolH d N' (KstdH n) 4 3`), `ChartDerivAKAux/Jets/Dens.lean`,
**`ChartDerivAK.lean`** (`exists_const_chart_energy_derivAK`), **`VelBoundAK.lean`** (`exists_const_vel_boundAK`).
BLOCKER FOR THE SEAM: `CWFlow.AK.Jv` is defined in both `AK/Decomp.lean` and `Tier3/LagFrame.lean`, so everything importing `AK.Decomp`
(TimeGraphFlowH, GaugeTermH, VelBoundH, NormalFlowAKAlg, RestartAK*) cannot be imported together with `LagFrame`-world files
(DarbouxNet, ScaledGeom, GraphChartAK, Cover*, GraphRadiusAK*). Fix: rename one `Jv` (3 occurrences in Decomp.lean, then rebuild dependents).
Hence the new files restate the single-chart fields explicitly: `NetChartOKS A r pk Υ` (= `NetProps` fields; from `IsDarbouxNet D ε δ`
with `pk = D.p k`, `Υ = D.Υ k`), `scPull = scaledPull` (rfl), `GraphChartDataS` (from `IsGraphChartAK`), `hpartS = hpart`.
Design: `y₀` is absorbed by translating the graph function (`ψ(·−h)`, `h = hpart y₀`), so constants do not depend on `y₀`; cut-off must satisfy
`tsupport ρ ⊆ ball 0 (7/4)`, `δ ≤ 1/8`; energies on `ball 0 (9/4)`, `ball 0 (7/2)`; factor `κ·(eFacAK)⁻¹`.
Remaining: adapters to `DarbouxNet`/`IsGraphChartAK`, energy transfer for `exists_const_chart_supH` (hypothesis `jet m φ 0 ≤ R` of the vel bound), P14k.
P14 glue (2026-12-07, agent; THREADS=2, ~8.1 GB peak commit, 36-40 s per file; the last two files are WRITTEN BUT NOT YET COMPILED because free RAM stayed below the 2500 MB start gate for 10 min, then the guard killed one try at 650 MB):
- COMPILED: `Tier3/NetAdaptAK.lean` (`netChartOKS_of_isDarbouxNet`, `graphChartDataS_of_isGraphChartAK`, `scaledPull_eq_scPull`, `DarbouxNet.data_eq_scPull`, `hpart_eq_hpartS`; imports only `GraphChartAK`, `CoverAKVol`, `ChartGraphEvolAK`),
  `Tier3/PartitionAK2.lean` (**`exists_partition_cutoffAK'`** = `exists_partition_cutoffAK` (proof copied) + `∀ j, tsupport (ρ_j∘σ_j) ⊆ ball 0 (7/4)`).
- WRITTEN, NOT COMPILED: `Tier3/GlobalSetupAK2.lean` (**`exists_global_setupAK'`**: extra hyps `δ ≤ 1/8`, `c₀ ≤ 1/100`, `(1+c₀²)^{3/2} cFlat ≤ 1`; extra conclusions jet-3 `≤ 1`, ρ-support in `ball 0 (7/4)`, ρ smooth, `Σρ²=1`, cover by `σ_j '' ball 0 1`),
  `Tier3/ChartEnergyTransferAK.lean` (`cet_integral_densAtAK_le_energyAK` chart integral ≤ `energyAK`; `cet_chart_energy_transfer` `∫_{ball 0 4} eSymH (D.data k) l (jp N ψ) ≤ r^(2l+2)/r^n · energyAK l F` for a global ψ extending `φ(·−hpart y₀)`;
  `exists_const_chart_jet_boundAK`, `exists_const_chart_jet_bound_normAK`: `‖jet m (φ−φ 0) 0‖ ≤ R` for `m ≤ 6` from `energyAK l ≤ E l` (`l ≤ 6+n`) and jet-3 `≤ 1`; `R` depends only on the net chart, `c₀, δ, r, E`).
  Note: `jet 0 φ 0 = φ 0` is not controlled by energies, hence the normalization `φ − φ 0` (still an `IsGraphChartAK`, `cet_isGraphChartAK_sub_const`); feed `exists_const_vel_boundAK` with the normalized chart.
- IMPORT CLASH remaining: `CWFlow.AK.graphH_shift` is defined in both `ChartDensAK.lean` and `ChartGraphEvolAKAux.lean`, so `GlobalSetupAK`/`ChartDensAK` cannot be imported together with `ChartDerivAK*`/`VelBoundAK`/`ChartGraphEvolAK*` (P14k file needs both). Fix: rename the one in `ChartDensAK.lean` (used only there, lines 44, 61) and rebuild `ChartDensAK`, `GlobalSetupAK`. `NetAdaptAK` avoids it by importing only the estimate side + `GraphChartAK`.
  `ChartEnergyTransferAK` imports `ChartDensAK` + `ChartSupH` (no clash seen so far, to be confirmed by the compile) and reproves the few jet lemmas it needs (`cet_` prefix).
P14 glue finished (2026-12-07, main session): `ChartDensAK.graphH_shift` renamed `graphH_shift_ptAK` (clashed with
`ChartGraphEvolAKAux.graphH_shift`); `ChartEnergyTransferAK.lean` fixed (three no-op `simp only []`, `lowH_jp_fst`) and
compiled (43 s / 8.3 GB, axioms standard); `GlobalSetupAK2.lean` compiled (user's `lake build`). New
`Tier3/SeamCheckAK.lean` imports `GlobalSetupAK2`, `ChartEnergyTransferAK`, `NetAdaptAK`, `PartitionAK2`, `ChartDerivAK`,
`VelBoundAK` together (compiles: no clashes). Next: P14k (`GlobalIneqAK`, template `Extension/GlobalIneq.lean`).
P14k DONE (2026-12-07, agent; each file compiled 32-48 s / ~8.3 GB peak commit, THREADS=2; no sorry, no heartbeat bump, axioms standard; no committed file edited): the global energy inequality and energy bounds on a compact almost Kähler target.
- `Tier3/ChartDerivAKU.lean`: `exists_const_chart_energy_derivAKU` (= `exists_const_chart_energy_derivAK`, proof copied, quantifiers reordered so that the coercivity `μ` is chosen before `Λ, ε`; needed for `absorb_le`), `exists_const_net_energy_derivAK` (uniform over `kj : Fin D.K`, factor `(eFacAK)⁻¹((r²)⁻¹)²` absorbed into `lam, ε, C`).
- `Tier3/ShiftAK.lean` (`gk_int_up/down/mono`, `gk_energy3_up/down/mono`, `gk_cut_jet`, `gk_cut_dens`: comparison of `φ` on balls around 0 with the shifted global extension `ψ ≈ φ(·−h)`, `‖h‖ ≤ 1/8`), `Tier3/ChartFactsAK.lean` (`gk_adm`, **`gk_chart_all`**: for a graph chart with jet-3 ≤ 1 gives `ψ` with admissibility in `KcetH`, `∫_{B4} eSymH ≤ r^(2l+2)/r^n E_l`, energy3 comparisons, cut-off/density integrals; normalizes `φ − φ 0` internally).
- **`Tier3/Energy3AK.lean`**: `exists_const_energy3_le_energyAK` (`energy3 m (7/2) φ ≤ C (1 + Σ_{l ≤ m} energyAK l F 1)` for every graph chart with jet-3 ≤ 1; `C` depends on `D, c₀, δ, m` only).
- `Tier3/GlobalIneqAKAux.lean`: `exists_const_chart_topAK` (G2), `exists_const_chart_nextAK` (G3), uniform in the net chart; radii 7/2 as in `ChartDerivAK`.
- **`Tier3/GlobalIneqAK.lean`**: **`exists_const_energy_ineqAK`** (hypotheses = those of `exists_global_setupAK'` plus `k ≥ 1`, `V₀`; conclusion `∃ C ≥ 0, ∀ flow, |A|² ≤ K² on I, t₀ ∈ I, volAK ≤ V₀ → ∃ D', HasDerivAt (energyAK k (Φ ·) 1) D' t₀ ∧ D' ≤ C (1 + Σ_{l ≤ k} energyAK l (Φ t₀) 1)`; `gkr_*` = copies of the real-number lemmas `gi_*` of tier 1).
- **`Tier3/EnergyBoundAK.lean`**: `energyAK_zero_le` (E₀ ≤ K² Vol), **`energyAK_bounded`** (flow on `Ioo a T`, `t₁ ∈ Ioo a T`: `∀ k, ∃ B, ∀ t ∈ Ico t₁ T, energyAK k (Φ t) 1 ≤ B`; uses `volAK_antitoneOn`, `bounded_of_deriv_le_sum`).
Remaining for tier 3: the extension theorem proper (continuation past `T` from bounded energies: Sobolev/interpolation to bound `|∇^k A|`, then `isFlowAK_restart`), and wiring `energyAK_bounded` to a hypothesis `|A| ≤ K` (CW Prop. 4.2 assumes it).

P14l-b DONE (2026-12-07, agent; each file compiled 32-51 s, peak commit 8.1-9.5 GB, THREADS=2; no sorry, no heartbeat bump, axioms standard; no committed file edited): graph tower, limit-chart auxiliaries and the limit at `T` on a compact almost Kähler target (Darboux net charts). Tier-1 generic pieces are imported (`gtw_*`, `lc_*`, `lm_local_rep`, `lt_le_at_end`, `lt_inj_of_bound`), only geometry is new.
- `Tier3/GraphTowerAK.lean`: **`graph_iteratedFDeriv_boundedH`** (`hd : IsDarboux d O`, `K` compact `⊆ UH n O`; `∂ₜF = potSymH d (jp 4 F_t)`, `lowH (jp 4 F_t x) ∈ K`, bounded jets ⟹ all joint derivatives of `F` and of `vSymH d (jp 5 F_t ·) c` bounded). `gtA_lowH_jp_eq` (`lowH (jp N φ x)` indep. of `N ≥ 3`), `gtA_potSymH_jp_eq` (`potSymH d (jp N φ x)` indep. of `N ≥ 4`), `gtAΛ`, `gtASp`, `gtA_smoothBdd_Λ`. Time normalized `κ = 1` (an affine time change absorbs the speed, cf. `exists_chart_graphEvolAK`).
- `Tier3/LimitChartAuxAK.lean` (`lcA_`): `lcA_potSymH_sub_const`, `lcA_vSymH_sub_const`, `lcA_lowH_jp_sub_const` (+ `_global`), `lcA_contDiffOn_vSymH`, `lcA_smoothBdd_V`, **`lcA_ode_comp`** (conclusion `SmoothBdd … (fun q => y₀ + graphH (F_q.1) (χ q))`, i.e. `graphX J0 U0 y₀`), **`lcA_shift_bounds`** (no `‖∇φ‖ ≤ 1/2` hypothesis any more: `t₂ = (t₀+T)/2`, the value slot is bounded by the time/space mean-value estimates; hypotheses `hK5 : lowH (jp 4 φ_t x) ∈ K` on `ball 5`, `hCm` jets `m ≥ 1` on `ball 3`).
- `Tier3/LimitTAK.lean`: **`limit_chart_at_T_AK`** (flat Darboux target `𝕎`, `hd : IsAK d O`, closed `K ⊆ O`; slices `Y_t` are `IsLagH d` on `ball 0 2` with values in `K`, `‖L D Y_t − 1‖ ≤ 1/8`, `∂ₜY = κ • velH d Y_t` on `(t₁, T)`; conclusion at `T`: `IsLagH d (Y_T) (ball 0 2)` and for `y ∈ ball 0 2`: `Y (T,y) ∈ K`, the bound, `HasDerivWithinAt … (κ • velH d Y_T y) (Icc t₁ T) T`). New: `ltA_potT`/`ltA_velT` (velocity through the jet formula `PotH`, smooth wherever `Y_t ∈ O` and `DY_t` injective; needed because the Borel extension past `T` is not Lagrangian), `ltA_velH_eq`, `ltA_gH_posdef`, `ltA_ext`, `ltA_isLagH_congr`.
- `Tier3/LimitMAuxAK.lean`: **`lmA_chart_T`** (net-chart `lm_chart_T`: `Y = Yfam Φ σ p Υ`, `GoodSet`, `NetChartOKS`, `hq` on `ball 0 2` for `horC U0 y₀ ∘ Yfam`, conclusion = `limit_chart_at_T_AK` for `scPull (A.d p) r Υ` with `κ = ((r²)⁻¹)²`), **`lmA_local_T`** (transfer to the chart pair `(α, p)`: `∃ N'` open nbhd of `y` with `ContDiffWithinAt (flowRepAK F α p) (Icc t₁ T ×ˢ N') (T,y)`, `IsLagH (A.d p) (chartMap (F T) α p) N'`, `HasDerivWithinAt (flowRepAK F α p (·,y)) (velH (A.d p) (chartMap (F T) α p) y) (Icc t₁ T) T`; hypothesis `chart p (F s (σ y)) = Υ (Y (s,y))`, `F s (σ y) ∈ source`), `lmA_isLagH_unscale`, `lmA_isLagH_congr`.
- `Tier3/LimitAKSeamCheck.lean`: the four files import together with `EnergyBoundAK` and `SeamCheckAK` (no clashes).
Remaining for P14l (`LimitChartAK`, `LimitMAK`, `LimitScaledAK`, `FlowClosedAK`): (i) `exists_limit_chartAK` (as tier-1 `exists_limit_chart`: `exists_chart_graphEvolAK` + `exists_time_graph_unifH` give the graph function `φ`; apply `graph_iteratedFDeriv_boundedH` on `(t₂, T) × ball 3` to `φ − c₂` after the time rescaling `κ`, `lcA_shift_bounds`, `lcA_ode_comp`, `exists_contDiffOn_closure_of_bounded`); the values `Y_t` must stay in a closed `K ⊆ ball 0 10` (from `‖verC‖ ≤ 1/2` and the small offset); (ii) the glue `lm_glue`-analogue (extended `Φbar`, `Φbar T m = lim Φ s m` via `chart p.symm ∘ Υ ∘ Ybar`), including the change of the target chart `p → p'` for `IsLagImmAK`/`vel` (`IsAKMfd.compat`, `velH_target`) and a flow predicate on `[t₁, T]` (IsFlowAK is `[0,T]`-based).
P14l-a PARTLY DONE (2026-12-07, agent; THREADS=2, each file 18-54 s, peak commit 8.2-8.4 GB (GraphPieceAK 4.5 GB); no sorry, axioms standard; no committed file edited; one `maxHeartbeats 1000000` on `exists_persistAK`):
- `Tier3/NetTransitionAK8.lean`: `net_transition_bound8` (= `net_transition_bound` with both radii `8`; needed for `D netT k' k` at a point of norm ≤ 4 mapping to norm ≤ 8 and for inverse-direction bounds).
- `Tier3/PersistAKAbs.lean`: `psA_hasFDerivAt_slice`, `psA_hasDerivAt_dY`, `psA_flow_estimates` (Gronwall on an arbitrary open `S ⊆ ℝ×𝔼`, pointwise in `y`).
- `Tier3/PersistAKVel.lean`: **`psA_vel_bound`** (uniform bound of `∂ₜ Y_k` and `D_y ∂ₜ Y_k ≤ C ‖D_y Y_k‖` at `(s,y) ∈ GoodSet` with `‖Y_k‖ ≤ 8`, in ANY net chart `k`: graph chart of `Φ s` at `σ y` in some chart `k'` via `graph_chart_at3` + `exists_const_vel_boundAK`, transported by `netT`). Helpers `psA_Y_spec`, `psA_Y_eq_netT` (`Y_k = netT k' k ∘ Y_k'`), `psA_hasDerivAt_W`.
- `Tier3/PersistAKBoot.lean`: `psA_limit_good`, **`psA_bootstrap`** (continuous induction: `(s,y) ∈ GoodSet`, `‖Y(s,y)‖ ≤ 15/2` for `s ∈ [t₀,t]` while `C(t-t₀) ≤ 1/8`; the family is only defined where the flow lies in the net chart).
- `Tier3/PersistAK.lean`: **`exists_persistAK`** (hyps = those of `exists_const_energy_ineqAK` (hε hsm hK0 hc₀ hδ hδ4 hδ8 hc₀1 hcF hb hsmall) + `B`; `∃ τ₀ > 0, ∀ flow (IsFlowAKM A (Ioo a T) Φ, aNormSqH ≤ K², energyAK l (Φ t) 1 ≤ B l), t₀ ∈ Ioo a T, IsGraphChartAK D k (Φ t₀) c₀ δ p y₀ σ φ₀, t ∈ Ico t₀ (t₀+τ₀), t < T`: (i) `∀ y ∈ ball 0 6, (t,y) ∈ GoodSet (Ioo a T) (ball 0 6) Φ σ (D.p k) (D.Υ k) ∧ ‖Gmap (Φ t) (D.p k) (D.Υ k) (σ y)‖ ≤ 15/2`; (ii) `∀ y ∈ ball 0 (11/2)`: `‖D(horC U0 y₀ ∘ Gmap (Φ t) ∘ σ) y − id‖ ≤ 1/8`, `‖horC U0 y₀ (Gmap ..(σ y)) − y‖ ≤ 1/8`, `‖verC J0 U0 y₀ (..)‖ ≤ 1/2`, `slopeLE J0 U0 (2c₀) (D(Gmap ∘ σ) y)`, `‖slopeZ J0 U0 (..)‖ ≤ 2c₀`). Same shape as tier-1 `exists_persist` (4 conjuncts of (ii) are the old ones; GoodSet membership is new).
- `Tier3/PieceFlowAKAux.lean`: `pfA_isParam` (abstract `pf_isParam`).  `Tier3/PieceFlowAK.lean`: `pfA_continuousOn_Gmap`, **`exists_piece_flowAK`** (hyps: flow, `t₀ ∈ Ioo a T`, graph chart at `t₀`, `hgood : ∀ t ∈ Ioo t₀ T, ∀ y ∈ ball 0 6, (t,y) ∈ GoodSet ..`, `hpers` = (ii) without `slopeLE`; gives `ξ, φ`, `ContDiffOn φ`, per `t`: `IsParam (ide n) (ball 0 5) (σ ∘ ξ_t)`, `Gmap (Φ t)(σ(ξ(t,x))) = y₀ + graphH φ_t x`, `∂ₜφ = ((r²)⁻¹)² · potSymH (D.data k) (jp 4 (φ_t(· − hpartS y₀)) (x + hpartS y₀))`, `‖gradE φ_t‖ ≤ 1/2`, `‖jet 2 φ_t‖ ≤ 2c₀`, and `∂ₜ(horC ∘ Gmap (Φ s) ∘ σ)(y)_c = horCL U0 (κ • velH (D.data k) Y_t y) c` with the left-inverse property).
- `Tier3/GraphPieceAK.lean`: `gpA_exists_const_chart_supH` (= `exists_const_chart_supH` with radii `(2, 5/2, 7/2, 9/2)`, i.e. jets on `ball 0 2` from chart energies on `ball 0 (7/2)` and admissibility on `ball 0 (9/2)`; applies to the pieces over `ball 0 5` with `ψ = φ(· − h)`, `‖h‖ ≤ 1/8`).
REMAINING for P14l-a: (1) `‖jet 3 φ_t‖` bound in `exists_piece_flowAK` (tier 1: from `aNormSq` of a param of the piece; AK: copy lines 100-180 of `GraphJet3AK` with a subtype-valued param `σ ∘ ξ_t : 𝔼 → Wset`); (2) energy transfer for a piece over `ball 0 5` (`cet_integral_densAtAK_le_energyAK` with `6 → R₂`, `densAtAK_graph_chart` for a param over `ball 0 5` instead of an `IsGraphChartAK`), giving `∫_{ball 0 (7/2)} eSymH (D.data k) l (jp N ψ) ≤ r^(2l+2)/r^n · energyAK l (Φ t) 1` for a global extension `ψ` of `φ_t(· − h)`; (3) `exists_const_piece_supAK` = (2) + `gpA_exists_const_chart_supH` with `K = KcetH n` and the normalization `φ_t − φ_t(0)` (jet 0 is not controlled); (4) conversion `horCL U0 (velH ..) c = vSymH d (jp 5 φ_t(· − h) (x+h)) c` (`horC_velH_graphH` as in `ChartDerivAK`), for the ODE tower in `LimitChart`. Note for the `LimitM` port: the cover is by `σ_j '' ball 0 1` (`exists_coverAK`), so the limit chart is only needed on `ball 0 1`; the AK sup bound gives jets on `ball 0 (2 − 1/8)`, which suffices.

P14l-c2 DONE (2026-12-07, agent; all five files compiled 36-53 s, peak commit 9.5-9.8 GB, no sorry, no heartbeat bump, axioms standard; no committed file edited): gluing the limit at T and the flow-closure step, plugged into `exists_limit_chartAK` (radius 7/4).
- `Tier3/TargetChangeAK.lean`: `tcA_hinv`, `tcA_isAK_mono`, `LocalAtT`, **`tcA_change`** (local limit statement chart (alpha,p) -> (alpha,p') via `IsAKMfd.compat`, `gf_isLagH_target`, `velH_target`), `tcA_cont`.
- `Tier3/LimitGlueAKFlow.lean`: `IsFlowAKI A t1 T Phi` (flow on [t1,T]), `IsFlowAKI.toFlowAK` (`IsFlowAK A (T-t1) (fun t => Phi (t+t1))`), `lgA_isLagH_of_local`, **`lgA_flow_of_atT`** (`lm_glue`).
- `Tier3/LimitGlueAKRad.lean`: radius-rho copies `lgA_limit_chart_at_T`, `lgA_chart_T`, `lgA_local_T` (rho a parameter; the latter takes x0 in ball 0 1, 1 <= rho, and also returns that F stays in the chart source on N').
- `Tier3/LimitGlueAK.lean`: `LimChartAK` (per-chart data), `lgA_chart_all`, `lgA_exists_ext`, **`lgA_glue`** (cover by `sigma_j '' ball 0 1`, finite family of `LimChartAK` => `exists t1, Phibar`, `Phibar = Phi` off `T`, `IsFlowAKI A t1 T Phibar`).
- `Tier3/FlowClosedAK.lean`: `fcA_glue` (`rst_glueAK` with explicit glued family), `fcA_isFlowAKM_mono`, `fcA_isFlowAKM_of_forall`, `fcA_constants` (r small, c0 = 1/100, delta; also the `2*c0` smallness of `exists_limit_chartAK`), **`isFlowAK_closed_of_bound`**.
Remaining for tier 3: the extension theorem proper (restart `isFlowAK_restart` from the closed flow with bounded |A| => bounds on all |nabla^k A| / Thm 3.4 assembly; the |A| bound itself is CW Prop 4.2's hypothesis).
P14n DONE (2026-12-07, main session; user's `lake build` verified): `Tier3/ExtensionAK.lean` — `IsFlowAK.congr_Icc`,
**`flowAK_extends_of_bounded_A`** (Chen–Warren Thm 3.4 on compact almost Kähler `N`: a flow on `[0, T)` with
`aNormSqH ≤ K²` extends to `[0, T + ε]`; `isFlowAK_closed_of_bound` + `isFlowAK_restart`), **`exists_maximal_flowAK`**
(maximal time `Tmax ∈ (0, ∞]`, every flow from `F₀` inside it, `|A|` unbounded if `Tmax < ∞`; existence
`exists_flowAK_of_compact`, uniqueness `flow_uniqueAK_of_compact`). TIER 3 COMPLETE.

Tier 4(b) DONE (2026-12-07, agent; six files in `CWFlow/Angle/`, each compiled 15-33 s, peak commit 8.0 GB, THREADS=2; no sorry, no heartbeat bump, axioms standard; no existing file edited): the Lagrangian angle in `ℂⁿ` and `∂ₜθ = −Δ²θ`, in a chart.
- Setting: `Vn n = EuclideanSpace ℂ (Fin n)`, `Jn n = I•`, `X : ℝⁿ → ℂⁿ` (existing `dX`, `gX`, `volX`, `muX`, `potX`, `velX` calculus with `J = Jn n`). `IsAngle X θ Ω : ∀ x ∈ Ω, det_ℂ(∂ₐXᵢ) = exp(iθ)·√det g`. Design note and sign checks at the top of `Angle/Defs.lean`.
- `Defs.lean`: `sum_conj_mul_eq` (`Σ conj(uᵢ)wᵢ = ⟪u,w⟫ + i⟪Ju,w⟫`), Jacobi `hasDerivAt_det_path`, `angle_deriv_core` (`det A = e^{iθ}v` ⟹ `θ' = Im tr(A⁻¹A')`).
- `Lagr.lean`: `Dᴴ D = g`, `D⁻¹ = g⁻¹ Dᴴ`, `im_trace`, **(b1)** `angle_fderiv_eq : ∂_cθ = −muX (Jn n) X x c` (i.e. `H = J∇θ`), `inner_meanCurv_J_dX : ⟪H, J∂_cX⟫ = ∂_cθ`.
- `Exists.lean`: `norm_detD`, **`exists_local_angle`** (smooth local angle near any point; `log` on the slit plane).
- `LapAlg.lean`, `Lap.lean`: `lapX X φ x = g^{ab}(∂_a∂_bφ − Γ^e_{ab}∂_eφ)`; `sum_inner_fderiv_velX_eq_lapX : Σ g^{ab}⟪J∂_bX, ∂_a velX⟫ = lapX X (potX J X) x`.
- `Flow.lean`: `potX_eq_neg_lapX` (`div(JH) = −Δθ`), `hasDerivAt_dX_slice`, **(b2) `angle_evolution`**: for `Y : ℝ×ℝⁿ → ℂⁿ` smooth on open `O` with Lagrangian immersed slices, `∂ₜY = velX (Jn n) Y_t`, smooth `θ` an angle of every slice: `HasDerivAt (s ↦ θ(s,y)) (−lapX Y_t (lapX Y_t θ_t) y) t`.
Remaining (not done): the vector form `meanCurv = Jn(dX(g⁻¹dθ))` (needs `dim = 2n` to see `V = dX(Tℝⁿ) ⊕ J dX(Tℝⁿ)`; the covector form `⟪JH,∂_cX⟫ = −∂_cθ` is proved); transfer from the chart statement to `IsFlowM`/`IsFlow` on a manifold (needs `θ` globally defined only up to a locally constant 2π-multiple; the chart statement is what the paper uses); Hessian `lapX` agrees with the divergence-form Laplacian (used inside the proof, `lap_alg`).

Tier 4(a) PLAN (2026-12-07): Chen–Warren Lemma 2.2, embedded case, on compact almost Kähler `N` (blueprint Target `T:opt`(a)). New folder `CWFlow/Ham/`, namespace `CWFlow.Ham`.
- P15a `Ham/Extend*.lean`: `exists_extension_of_embedding` — a family of embeddings `Φ_t` (`t ∈ [0,T]`, compact `M`, smooth in charts as in `IsFlowAK.smooth`) and `u` smooth on `[0,T] × M` give `f : ℝ → N → ℝ`, `ContMDiff` on `ℝ × N`, with `f t (Φ t x) = u t x`. Route: Borel extension in time of the chart representations (`borel_interval_extend_param`), inverse function theorem for `(t,y,w) ↦ (t, X̂_t y + Qw)`, compactness + injectivity to localize, smooth partition of unity on `ℝ × N`.
- P15b `Ham/Field*.lean`: `hamV d F z = J h⁻¹ ∇F`, `ω(X_F, ·) = −dF`, `hamFieldAK A f t q` (chart at `q`), chart invariance, smoothness as a section of `TN`, isotopy `ψ_t` (`exists_reparam_flow` on `N`), and `hamV_eq_velH_add` (`d(F∘X) = d potH ⟹ J∇F = velH + DX(tanCoef J∇F)`, from `decomp_of_normCoef_eq`).
- P15d `Ham/Unique*.lean`: forward uniqueness of integral curves of a smooth time-dependent field on a boundaryless T2 manifold on `[a,b]` (one-sided derivatives), from DG `integral_curves_eventuallyEq_zero_of_lipschitz`.
- P15c `Ham/Isotopy*.lean` (after b, d): field `V_t = tanCoef(X_f ∘ Φ_t)` on `M`, its flow `σ_t`, `Φ_t ∘ σ_t` is an integral curve of `X_f`, uniqueness ⟹ `ψ_t ∘ Φ_0 = Φ_t ∘ σ_t`, **`exists_hamiltonian_isotopyAK`** (`ψ_t(Φ_0(M)) = Φ_t(M)`).

### P15b DONE (tier 4(a), part 2): Hamiltonian vector field on an AK manifold and its isotopy

Files (namespace `CWFlow.Ham`), each compiled with exit 0 (`compile1.sh`, LEAN_NUM_THREADS=2, ~30-37 s each, peak commit ~8.0-8.1 GB):
`CWFlow/Ham/FieldAlg.lean` (`hamV`, `hamV_omega`, `hamV_target_pt`, `hamV_eq_velH_add`),
`CWFlow/Ham/FieldChart.lean` (`hamFieldAK`, `fderiv_transition_hamV`, `trivAt_hamFieldAK`, `contMDiff_hamFieldAK`),
`CWFlow/Ham/FieldIsotopy.lean` (`exists_hamIsotopyAK`, `hamV_chart_eq_velH_add`). All `#print axioms` = propext, Classical.choice, Quot.sound.

* `hamV d F z = toLp (d.J z *ᵥ ((d.h z)⁻¹ *ᵥ fun i => fderiv ℝ F z (ebW i)))`.
* `hamV_omega (hd : IsAK d O) (hz : z ∈ O) F v : ∑ k, ∑ l, d.om z k l * hamV d F z k * v l = - fderiv ℝ F z v` (sign as requested: `ι_X ω = −dF`).
* `hamV_target_pt`: pointwise `fderiv T y (hamV d F y) = hamV d' F' (T y)` from the pullback matrix identities, `IsUnit (d'.h (T y)).det`, invertible `jacW T y`, `fderiv F y = (fderiv F' (T y)).comp (fderiv T y)`.
* `hamV_eq_velH_add (hd : IsAK d O) (hX : IsLagH d X U) (hXO) (hx : x ∈ U) (hcard : Fintype.card ι = n + n) (hF : DifferentiableAt ℝ F (X x)) (hFp : fderiv ℝ (F ∘ X) x = fderiv ℝ (potH d X) x) : hamV d F (X x) = velH d X x + fderiv ℝ X x (tanCoef d X x (hamV d F (X x)))`.
* `hamFieldAK A f t q := hamV (A.d q) (fun z => f t ((chart 𝕍 q).symm z)) (chart 𝕍 q q)`.
* `fderiv_transition_hamV`, `trivAt_hamFieldAK (hA) (hf) t (hq : q ∈ (chart 𝕍 p).source) : (trivializationAt 𝕍 (TangentSpace 𝓘(ℝ,𝕍)) p).continuousLinearMapAt ℝ q (hamFieldAK A f t q) = hamV (A.d p) (fun z => f t ((chart 𝕍 p).symm z)) (chart 𝕍 p q)`.
* `contMDiff_hamFieldAK (hA : IsAKMfd A) (hf : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,𝕍)) 𝓘(ℝ,ℝ) ∞ (fun q : ℝ × N => f q.1 q.2)) : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,𝕍)) (𝓘(ℝ,𝕍).prod 𝓘(ℝ,𝕍)) ∞ (fun q : ℝ × N => (TotalSpace.mk' 𝕍 q.2 (hamFieldAK A f q.1 q.2) : TangentBundle 𝓘(ℝ,𝕍) N))`.
* `exists_hamIsotopyAK [CompactSpace N] [T2Space N] (hA) (hf) (hT : 0 ≤ T) : ∃ ψ : ℝ → (N ≃ₘ⟮𝓘(ℝ,𝕍),𝓘(ℝ,𝕍)⟯ N), (∀ q, ψ 0 q = q) ∧ ContMDiffOn … (fun q => ψ q.1 q.2) (Ioo (-1) (T+1) ×ˢ univ) ∧ ContMDiffOn … (fun q => (ψ q.1).symm q.2) (…) ∧ ∀ t ∈ Ioo (-1) (T+1), ∀ q, HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,𝕍) (fun s => ψ s q) t ((1 : ℝ →L[ℝ] ℝ).smulRight (hamFieldAK A f t (ψ t q)))` (no `ι` nonempty hypothesis needed; direct from `exists_reparam_flow`).
* `hamV_chart_eq_velH_add (hA) (hG : IsLagImmAK A G) (hf : ContMDiff 𝓘(ℝ,𝕍) 𝓘(ℝ,ℝ) ∞ f) (hy : y ∈ chartDomF G α p) (hcard : Fintype.card ι = n + n) (hpot : fderiv ℝ (fun y' => f ((chart 𝕍 p).symm (chartMap G α p y'))) y = fderiv ℝ (potH (A.d p) (chartMap G α p)) y)`: `hamV (A.d p) (f ∘ (chart p).symm) (chartMap G α p y) = velH … y + fderiv ℝ (chartMap G α p) y (tanCoef … (hamV …))`. For `hamFieldAK A (fun _ => f)` the chart-`p` reading of the field at `G(...)` is this `hamV` by `trivAt_hamFieldAK`.

### P15d DONE (tier 4(a), part 3): forward uniqueness of integral curves
Files (all compile, exit 0, ~15 s each, peak commit ~3.8 GB; axioms `[propext, Classical.choice, Quot.sound]`):
- `CWFlow/Ham/UniqueFwd.lean`: verbatim copy of DG `.../SmoothInSpace/VariationalODE/ForwardIntegralCurveUniqueness.lean`
  in namespace `CWFlow.Ham.Fwd` (that DG module, and `ManifoldOrbit/*`, `Global/*`, are NOT built in `../MM`'s DG build).
- `CWFlow/Ham/Unique.lean`: `CWFlow.Ham.eqOn_Icc_of_integralCurves` (exact statement from the task, `∞` smoothness,
  no `[I.Boundaryless]`, `CompleteSpace E` omitted). Proof: DG's `forward_integral_curves_eqOn_of_jointC1` on `Icc a c`, `c < b`,
  then continuity at `b` (T2).
- `CWFlow/Ham/UniqueBridge.lean` (`M` charted on `E`): `hasMFDerivWithinAt_of_chart` (as specified) and
  `hasDerivWithinAt_of_hasMFDerivWithinAt` (S, t, v, chart centre p with `γ t ∈ (chartAt E p).source`: gives
  `HasDerivWithinAt (fun s => extChartAt 𝓘(ℝ,E) p (γ s)) (tangentCoordChange 𝓘(ℝ,E) (γ t) p (γ t) v) S t`).

### P15a DONE (tier 4(a), part 1: extension from a moving embedded compact submanifold)
Files `CWFlow/Ham/ExtendEuclid.lean` (`local_extend_euclid`: IFT on `(t,y,w) ↦ (t, Xe t y + w)`, `w` in a complement of
the range of `D Xe`), `ExtendTime.lean` (`local_time_extension`: parametric Borel extension in time on a sub-interval),
`ExtendChart.lean` (`local_chart_data`), `ExtendLocal.lean` (`contMDiffOn_pull_chart`, `local_extension_data`: local
extension plus shrinking via the closed injective graph map), `ExtendGlue.lean` (`exists_extension_of_embedding`:
smooth partition of unity on `ℝ × N` over local pieces and `Γᶜ`). Axioms: `propext, Classical.choice, Quot.sound`.
No extra hypotheses (works for all `n`, incl. 0; only cosmetic `(ι := ι)` added on `chartMap`).
compile1 (LEAN_NUM_THREADS=2): Euclid 38s, Time 31s, Chart 30s, Local 31s, Glue 30s; peak commit about 8.0 GB each.

### P15c DONE (tier 4(a), part 4): the Hamiltonian isotopy carries Φ₀(M) to Φ_t(M)
(2026-12-07, agent; seven files `CWFlow/Ham/Isotopy*.lean`, all compile exit 0 with `compile1.sh`, THREADS=2; no sorry, no heartbeat bump, `#print axioms` = propext, Classical.choice, Quot.sound; no existing file edited.)
Times (s) / peak commit: `IsotopyPot` 52, `IsotopyPotSmooth` 35, `IsotopyField` 34, `IsotopyFieldSmooth` 208 (heavy; shared lock), `IsotopyChain` 39, `IsotopyMain` 34; peak commit about 9.4 GB each.
* `IsotopyPot.lean`: `potH_chartMap_target`, `potH_chartMap_domain` (chart invariance of `potH`), **`potAtAK_chart`**: `potAtAK A Φ t ((chart α).symm y) = potH (A.d p) (chartMap (Φ t) α p) y` for `t ∈ Icc 0 T`, `y ∈ chartDomF (Φ t) α p`.
* `IsotopyPotSmooth.lean`: **`contDiffOn_potAtAK_chart (hA) (hT : 0 < T) (hΦ : IsFlowAK A T Φ) (α) : ContDiffOn ℝ ∞ (fun q : ℝ × 𝔼 => potAtAK A Φ q.1 ((chart 𝔼 α).symm q.2)) (Icc 0 T ×ˢ (chart 𝔼 α).target)`** (local time shift `[a,b] ⊆ [0,T]` + `contDiffOn_potH_family`).
* `IsotopyField.lean`: `hcRepAK` (tangential coefficient of the Hamiltonian field along `Φ_t`), `hamTanAK`, `hamV_transition_pt`, `hcRepAK_chart`, `hcRepAK_transition`, `trivAt_hamTanAK`. `IsotopyFieldSmooth.lean`: `contDiffOn_hcRepAK`, `contMDiffOn_hamTanAK`.
* `IsotopyChain.lean`: `velH_add_hcRepAK_eq_hamV` (step (a), uses `hdim`), `hasDerivWithinAt_reparamHam`, `hasMFDerivWithinAt_hamCurve`.
* `IsotopyMain.lean`: `exists_sigmaAK` (n = 0 handled separately, no `NeZero` hypothesis), **`hamiltonian_isotopy_of_extensionAK`** (`hdim hA hT hΦ hf hfΦ`: `∃ ψ, ψ 0 = id ∧ ContMDiffOn … ∧ HasMFDerivAt … ∧ ∃ σ, σ 0 = id ∧ ∀ t ∈ Icc 0 T, ∀ x, ψ t (Φ 0 x) = Φ t (σ t x)`) and **`hamiltonian_isotopy_image_of_extensionAK`** (`ψ t '' range (Φ 0) = range (Φ t)`). Injectivity of `Φ t` not used.
P15 DONE / TIER 4(a) COMPLETE (2026-12-07, main session; every `CWFlow/Ham/*.lean` file recompiled by me, exit 0, peak commit ≤ 9.5 GB): `Ham/Main.lean`, **`exists_hamiltonian_isotopyAK`** (Chen–Warren Lemma 2.2, embedded case; blueprint Target `T:opt`(a)): `IsFlowAK A T Φ` with `Φ t` injective for `t ∈ [0,T]` (compact `M`, compact almost Kähler `N`, `card ι = n + n`) ⟹ `∃ f` smooth on `ℝ × N` with `f t ∘ Φ t = potAtAK A Φ t` on `[0,T]`, and `ψ : ℝ → N ≃ₘ N` with `ψ 0 = id`, jointly smooth, `∂ₜψ = hamFieldAK A f t ∘ ψ` (`ι_X ω = −df`, `hamV_omega`), `ψ t '' range (Φ 0) = range (Φ t)`. Proof = `exists_extension_of_embedding` (P15a) + `contDiffOn_potAtAK_chart` + `hamiltonian_isotopy_image_of_extensionAK` (P15c). Note: `Ham/UniqueFwd.lean` is a verbatim copy of DG `SmoothInSpace/VariationalODE/ForwardIntegralCurveUniqueness.lean` (not built in ../MM); replace by the DG import once that module is built. ALL OF TIER 4 COMPLETE.

### Tier 4(b) follow-ups DONE (2026-12-08, agent)
Both files compile exit 0 (`compile1.sh`, THREADS=2), no sorry, axioms `[propext, Classical.choice, Quot.sound]`; no existing file edited.
* `CWFlow/Angle/Vector.lean` (39 s, peak commit 8.0 GB): `eq_zero_of_orth` (Lagrangian immersion; `w ⊥ ∂_cX, J∂_cX ∀c ⟹ w = 0`, via `Dᴴ w = 0` and `IsUnit det Dᴴ`, no dimension count) and
  **`meanCurv_eq_J_grad (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ ∞ X Ω) (hinj) (hlag) (hθ : IsAngle X θ Ω) (hx : x ∈ Ω) (hθd : DifferentiableAt ℝ θ x) : meanCurv X x = Jn n (∑ a, ∑ b, ((gX X x)⁻¹ a b * fderiv ℝ θ x (eb b)) • dX X x a)`**.
* `CWFlow/Angle/FlowM.lean` (35 s, peak commit 9.4 GB): `contMDiffOn_chartPreIoo`, and
  **`angle_evolution_flow (hΦ : IsFlow E (Jn n) T Φ) (hU : IsOpen U) (hθs : ContMDiffOn (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,ℝ) ∞ (fun q : ℝ × M => θ q.1 q.2) (Ioo 0 T ×ˢ U)) (hθ : ∀ t ∈ Ioo 0 T, ∀ z, IsAngle (chartRep E (Φ t) z) (fun y => θ t ((chart E z).symm y)) ((chart E z).target ∩ (chart E z).symm ⁻¹' U)) (ht : t ∈ Ioo 0 T) (hx : x ∈ U) (hxz : x ∈ (chart E z).source) : HasDerivAt (fun s => θ s x) (-lapX (chartRep E (Φ t) z) (lapX (chartRep E (Φ t) z) (fun y => θ t ((chart E z).symm y))) (chart E z x)) t`** (`E = EuclideanSpace ℝ (Fin n)`, `M` with `[IsManifold 𝓘(ℝ,E) ∞ M]`; no compactness needed).
