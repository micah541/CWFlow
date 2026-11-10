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
