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

## Globalization design (2026-11-10)

Work on the **tangent bundle** `TL` (a Mathlib manifold with model `E × E`, so its induced charts are exactly the
coordinate setting `W = E × E` of the files below), not on `T*L` (no cotangent-bundle manifold in Mathlib).
Use `Φ₀(x, v) = F x − J dF(v)` (no `g⁻¹`), i.e. `A = DF` in `Coord.lean`; the base form is
`λ_A(x, v) = g(v, dx)` and `ω = dλ_A` (closed, nondegenerate near the zero section because `DF` is injective).
Graphs of `∇_g u` are `dλ_A`-Lagrangian (`s*λ_A = du`). All coordinate files are now stated for general `A`
(`λ_A(x, w)(a) = ⟨A x w, DF a₁⟩`): the cotangent case is `A = ` metric lift (`λ_A = λ_can`).
Remaining: (1) intrinsic definitions on `TL` of `Φ₀`, `λ_A`, `β` and their chart expressions; (2) the global Moser
field and its flow (cutoff in a compact disc bundle; `X_t = 0` on the zero section), via DifferentialGeometry's
`curveAtDiffeomorph` / autonomization; (3) the variational equation in charts, so that `pullback_const_alt` applies.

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
- Next: (iii) the flow of `X_t` up to `t = 1` near the zero section, with its variational equation; then
  `pullback_const_alt` + `moser_condition` give `Φ = Φ₀ ∘ ψ₁`, `Φ*ω₀ = ω_can`. Old next-item text follows.
- (superseded) the Moser field `X_t = −Ω_t⁻¹β` near the zero section
  (Ω_t = ω_can there; invertibility is open), smooth in `(t, p)`; (iii) the flow.
- Globalization: DifferentialGeometry has smooth flows of time-dependent fields on compact boundaryless manifolds
  (`global_flow_jointContMDiffOn_on_closed_manifold`, short time); Moser needs time 1 near the zero section of the
  noncompact `T*L` — plan: cut off `X_t` and use that `X_t = 0` on the zero section (fixed points) for uniform time.
