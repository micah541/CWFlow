import CWFlow.Hairclip.ModM.FromHyp

/-!
# Unit M (M3), statements only: the hair-form `E0_mod`, `E2_mod` under `ModHyp` + `NumModE0` (review M-5)

`E02S.E0_mod_statement`, `E2_mod_statement` are generic in `CE, C` and take `ModBounds` as a hypothesis (in
`E02Common`); they have no `NumMod`, `NumModE0`, `NlPair` and cannot be proved by unit M as stated. These are the
hair-form targets of M3, at `modC`, `eiC`, `e02C`, under `ModHyp` (which now yields `ModBounds` itself,
`FromHyp.modBounds_holds`), `NumModE0`, the base sups `SupHyp` and the box `EIBox` (as `E02Common`).

**Proof route (M3; not done here).** `ModFine` alone is too weak: it lumps the `E`-loop into `BETA1|α|A`
(`66.5·n₁₂₃ ≈ 437` against `N(α_E) = 38.67`). M3 works from the exact solved system `Assemble.xsys`
(`x = t − (HEᵀ)x`, `t = Lin + H(R^S + R^F) + Ψ`) and the piece bounds of `FromHyp.pieces_of_hyp`:
`⟨χM, w̃⟩ = a⟨χA₁(u), w̃⟩ + b⟨χB₁(u), w̃⟩ − β⟨g₀, w̃⟩ − 2αβ⟨χĥ₂, w̃⟩` (`FromHyp.ipRho_pMod`; the `f₁, f₂` terms vanish
by the constraints), then E0 lemma (i)–(v): (i) `proj123`, (ii) `u3res` + rank-one symmetrisation, (iii) forcing by
Cauchy–Schwarz, (iv) `NumModE0.qfull` + the `Nneed` parts (`E0Facts`), (v) `NumE0T.drift`, `RA2`, `RB2`, `GABN`.
`E2_mod`: `q2lead` for the lead; the rest Cauchy–Schwarz against `D_ρw̃` with `drho`, `nf12`, `g0norm`, `nh2r`.
-/

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

/-- **`E0_mod`, hair form** (statement; target of M3). -/
def E0_mod_hair_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (α a b β : ℝ) (w : ℝ → ℝ) (P : EISup),
    ModHyp S D modC eiC e02C B α a b β w → NumModE0 S D modC → SupHyp w P → EIBox S α w →
      ipRho S (pMod S D α a b β w) (wTilde S w) + ipRho S (pForc S D α) (wTilde S w)
        ≤ rhsE0mod e02C eiC |α| (normsOf S w) P

/-- **`E2_mod`, hair form** (statement; target of M3). -/
def E2_mod_hair_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (α a b β : ℝ) (w : ℝ → ℝ) (P : EISup),
    ModHyp S D modC eiC e02C B α a b β w → NumModE0 S D modC → SupHyp w P → EIBox S α w →
      ipRho S (pMod S D α a b β w) (Drho (wTilde S w)) + ipRho S (pForc S D α) (Drho (wTilde S w))
        ≤ rhsE2mod e02C eiC |α| (normsOf S w) P

#print E0_mod_hair_statement
#print E2_mod_hair_statement
#print NumModE0

end CWFlow.Hairclip.ModM
