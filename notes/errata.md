# Notes on the source (Chen–Warren, arXiv:2403.13997 v2)

1. **Thm 3.4 (uniqueness) is stated literally** (`F₁(x, t₀+τ) = F₂(x, t₀′+τ)` for all `x`), but the proof concludes
   only "up to reparameterization" and `φ₁ = φ₂ + C`. Fix: each solution is `Ψ(·, dφ) ∘ χ_t` with `χ_t` the flow of
   Claim 3.3, whose generating field is determined by `φ`; uniqueness in Claim 3.3 then gives `χ¹ = χ²`.
2. **Uniqueness for the scalar equation (3.12)** is used without citation; it is MM's Theorem B
   (`ShortTime.solution_unique`), which needs parabolicity along both solutions (true: `g` is a metric).
3. **Parabolicity of (3.12)** is asserted ("satisfying conditions required in [MM12]"). Check: principal
   coefficient `g^{ap}g^{ij}`; with pairing `(a,i)(p,j)` it is `tr(g⁻¹ηg⁻¹η) = |η|²_g`, strict Legendre.
4. **Immersed case.** `Ψ⁻¹`, "Ψ restricts to the identity on L", and "Hamiltonian isotopy" are used for
   immersions without definitions; all are fine once everything is phrased on `T*L` (Ψ is a local
   diffeomorphism near the zero section, never inverted globally).
5. The normalization `φ_t = div(JH)` (rather than up to a function of `t`) is chosen silently.

## Section 4 (not formalized yet; notes from reading, 2026-11-16)

6. **Prop. 5.1 (`A-bound`, Appendix), Step 1** assumes an isometric embedding of `M` in Euclidean space (Nash) to bound the
   injectivity radius of `L` from below; the conclusion is printed as `inj(L) ≤ C(K+1)⁻¹` (should be `≥`), and the
   geodesic-loop argument is for embedded `L` while the paper's setting is immersions. None of Step 1 is needed:
   Step 2's estimate (the tangent plane turns by at most `C(K+1)s` along any curve of length `s`, in a chart where
   `h` is `C¹`-close to Euclidean, e.g. a rescaled Darboux chart) holds along arbitrary curves, so the projection of
   the intrinsic ball to `T_pL` is a local diffeomorphism with `dπ` close to an isometry, and path lifting along
   rays (intrinsic balls of compact `L` are complete) gives the graph over `B_{r₀}`. No injectivity radius,
   Gauss equation or Klingenberg estimate, and it covers immersions.
7. **Prop. 4.2, proof.** `d/dt` of the density `|∇^{k-1}A|² dV_g` is computed at fixed `x` in each graph chart and
   summed against the partition of unity. The graph parametrizations of different charts differ from the flow
   parametrization by different tangential motions, so a term `−Σ_α ∫ e_k V_α · Dρ_α²` is missing (`V_α` the
   horizontal component of the flow velocity in chart `α`). It is of lower order (`D⁵φ ∗ D^{k+2}φ ∗ D^{k+2}φ`) and
   is absorbed like the other error terms. (My reading; see blueprint Lemma 5.18.)
8. **Prop. 4.3 (JLS).** Only existence of Darboux charts with uniform bounds is used; the `U(n)`-equivariance and
   the smooth dependence on the frame are not, and the exponential map can be replaced by any chart. Item (2) has a
   stray "(0)".
9. **Prop. 4.4.** Vitali's lemma and the intrinsic metric are avoidable (maximal family of disjoint graph discs).
   The bound on the number of charts needs `Vol(L_t) ≤ Vol(L_0)`, i.e. Section 2; this is not mentioned.
10. **Lemma 4.8.** Parts (1)–(3) all follow from one Hölder inequality with the indicator of the support
    (blueprint Lemma 5.12). In (3), `supp(f)` should be `supp(ξ)`; in Lemma 4.9(3), `m̃` should be `m̄`, `ξ` should be `f`.
11. **Proof of Thm 4.1.** `∫|A|² ≤ K Vol` should be `K² Vol`; `t < max{T, t₀+τ}` should be `min`; the persistence of
    the charts for a uniform time needs a continuity argument; the restart at `T` needs all time derivatives to
    match (true, but the blueprint restarts slightly before `T` instead, using sequential continuous dependence).
12. **Lemma 2.2.** Stated for embedded submanifolds; needs compact `M` for the global flow; the extension of `f` needs
    no condition on normal derivatives.

The full list, with the repaired arguments, is Section 9 of `lit/CW-blueprint-2026-11-16.tex`.
