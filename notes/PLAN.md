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
- Claim 3.3: DG `exists_diffeomorph_flow_on_centered_interval` gives χ_t (diffeos, joint smoothness, inverse family,
  `HasMFDerivAt` time derivative); chain rule for `∂ₜ F(t, χ_t x)` DONE (`Flow/Reparam.lean`: `exists_reparam_flow`, `hasDerivAt_comp_curve`).

