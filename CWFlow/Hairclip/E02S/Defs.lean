import CWFlow.Hairclip.E02S.Const
import CWFlow.Hairclip.EIS.Hyp

/-!
# WP-20-S, definitions: the pairings of the E0 and E2 blocks and the class of the spectral facts

`writeup/lean_plan/PLAN_CORE_v2.md`, WP-20. Design record: `writeup/lean_wp/WP20S/WP20S_REPORT.md` (DESIGN).
Statement layer only: definitions, no theorems.

Sources (`v44/` = `writeup/lemmaU/bulk/fix27_texts_v44/`, `V/` = `s1spec/step3nl_v4c/`):

* `v44/E0_LEMMA_v4c_v44.tex:28–36` (setting, the E0 pairing identity), `:113–115` (`D_ρ`, the E2 pairing);
* `step3_proof_v32.tex:120–126` (θ-form coercivity, the constraints), `:67` (`E = A² + εB²`);
* `writeup/lemmaU/bulk/fix5/e0_audit/E0_AUDIT.md` §1, `fix5/e2_audit/E2_AUDIT.md` §1 (the decompositions);
* `V/verifier/rhs_iv.py:232–310` (`rhs_pn`, the E0 and E2 blocks).

Conventions. Half line `x ∈ [0, 32 − σ_tip]`, `⟨·,·⟩_ρ = ipRho`, `‖·‖²_ρ = normRhoSq` (WP-8); `w̃ = χw`; the
state `(α, a, b, β, w)` at one time; `b` is the graph-equation parameter (`M` contains `+bB₁(u)`).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.E02S

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS

variable (S : Shrinker) (D : SlowData)

/-! ### Fixed functions -/

/-- `g₀ = χψ̂₃` (`E0_LEMMA_v4c_v44.tex:29`). -/
def g0 (x : ℝ) : ℝ := S.chi x * D.psi3 x

/-- `D_ρ g = ρ⁻¹(ρg″)″ = g⁗ − 2φ′g‴ + (φ′² − φ″)g″` (`E0_LEMMA_v4c_v44.tex:113`; `E2_AUDIT.md` §1). -/
def Drho (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDeriv 4 g x - 2 * dphi x * iteratedDeriv 3 g x + (dphi x ^ 2 - dphi2 x) * iteratedDeriv 2 g x

/-! ### The class of the spectral facts -/

/-- **The test class** of `Num.Spectral`: `v` is `C³` near `[0, 32 − σ_tip]`, `C⁴` off a finite set with bounded
fourth derivative (so `v ∈ H⁴`; `w̃ = χw` is only `C³` at `σ = 29, 32` since `χ₃₂` is the degree-7 smoothstep),
even and `C⁴` near the tip (the even class `L²_even(ρ)` of `step3_linear_certificate.tex:34`; S2, review N-1: `C⁴`
suffices for the certificates), and `v = 0` from the end of the support of `χ`. Every function of this class is in the domain of the
certificates (`D(L)` on even functions), so each fact below is a restriction of the certified one. -/
structure SpecClass (v : ℝ → ℝ) : Prop where
  c3 : ContDiffOn ℝ 3 v (Ioo (-1) (S.xChi1 + 1))
  c4 : ∃ Bv : Finset ℝ, (∀ x ∈ Ioo (-1 : ℝ) (S.xChi1 + 1), x ∉ Bv → ContDiffAt ℝ 4 v x) ∧
    ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) S.xChi1, x ∉ Bv → |iteratedDeriv 4 v x| ≤ M
  tip : ContDiffOn ℝ 4 v (Ioo (-1) 1)
  even : ∀ x ∈ Ioo (-1 : ℝ) 1, v (-x) = v x
  supp : ∀ x, S.xChi1 ≤ x → v x = 0

/-- `v ⊥ f₁, f₂, f₃` in `L²(ρ)` (the constraint set of `step3_proof_v32.tex:124`). -/
def Perp123 (v : ℝ → ℝ) : Prop :=
  ipRho S v (f1 S) = 0 ∧ ipRho S v (f2 S) = 0 ∧ ipRho S v D.f3 = 0

/-! ### The state at one time -/

section state

variable (α a b β : ℝ) (w : ℝ → ℝ)

/-- `∂_τ w̃ = χ w_τ = χ(Lw + Φ_F + N(w) + M)` (`E0_LEMMA_v4c_v44.tex:33`; `EIS.wRHS1`). -/
def wtTau (x : ℝ) : ℝ := S.chi x * wRHS1 S D α a b β w x

/-- **The E0 pairing** `⟨w̃, ∂_τw̃⟩_ρ = ½ d/dτ A²` (`E0_LEMMA_v4c_v44.tex:33`). -/
def pairE0 : ℝ := ipRho S (wtTau S D α a b β w) (wTilde S w)

/-- **The E2 pairing** `⟨∂_τw̃, D_ρw̃⟩_ρ = ½ d/dτ B²` (`E0_LEMMA_v4c_v44.tex:115`; `E2_AUDIT.md` §1). -/
def pairE2 : ℝ := ipRho S (wtTau S D α a b β w) (Drho (wTilde S w))

/-- **The modulation equations** at one time: `d/dτ ⟨w̃, f_j⟩_ρ = ⟨∂_τw̃, f_j⟩_ρ = 0`, `j = 1, 2, 3` (the constraints
are kept along the flow; `E0_LEMMA_v4c_v44.tex:30`: `x^T(G + E) = R` is this system). They fix `(a, b, β)`. -/
def ModEq : Prop :=
  ipRho S (wtTau S D α a b β w) (f1 S) = 0 ∧ ipRho S (wtTau S D α a b β w) (f2 S) = 0 ∧
    ipRho S (wtTau S D α a b β w) D.f3 = 0

/-! #### The five pieces of `∂_τw̃` (`E0_AUDIT.md` §1, `E2_AUDIT.md` §1) -/

/-- `L w̃`. -/
def pLin (x : ℝ) : ℝ := LAt S (wTilde S w) x
/-- `[L, χ]w = L(χw) − χLw` (so `χLw = Lw̃ − [L,χ]w`). -/
def pComm (x : ℝ) : ℝ := LAt S (wTilde S w) x - S.chi x * LAt S w x
/-- `χM`. -/
def pMod (x : ℝ) : ℝ := S.chi x * MAt S D α a b β (uOf D α w) x
/-- `χΦ_F`. -/
def pForc (x : ℝ) : ℝ := S.chi x * PhiF S D α x
/-- `χN(w)`. -/
def pNl (x : ℝ) : ℝ := S.chi x * NAt S D α w x

end state

/-! ### Region sups of the E0/E2 blocks (the `KREG` regions of `constants.py:17`) -/

/-- The left/right ends of the six near regions `(0,1], (1,2], (2,4], (4,8], (8,12], (12,16.25]` (closed here). -/
def regLo : Fin 6 → ℝ := ![0, 1, 2, 4, 8, 12]
/-- Right ends. -/
def regHi : Fin 6 → ℝ := ![1, 2, 4, 8, 12, 16.25]

/-- Sups of `|w|, |w′|, |w″|` on the six near regions, and of `|w″|` on `[0, 12]` (`supw2` of the E2 block,
`rhs_iv.py:290`). -/
structure E02Sup where
  rs : Fin 6 → Fin 3 → ℝ
  w2tip : ℝ

/-- **Meaning of the region sups.** -/
structure RegSupHyp (w : ℝ → ℝ) (R : E02Sup) : Prop where
  rs : ∀ r : Fin 6, ∀ j : Fin 3, ∀ x ∈ Icc (regLo r) (regHi r), |iteratedDeriv (j : ℕ) w x| ≤ R.rs r j
  w2tip : ∀ x ∈ Icc (0 : ℝ) 12, |iteratedDeriv 2 w x| ≤ R.w2tip

/-- The verifier's Sobolev sups `sset(K) = ((AK(Φ₁A + 2W₁))^{1/2}, (W₁K(Φ₁W₁ + 2B))^{1/2}, (BK(Φ₁B + 2W₃))^{1/2})`
(`rhs_iv.py:244–245`, `gm(a, b) = (ab)^{1/2}`). -/
def sset (CE : EIC) (K : ℝ) (N : EINorms) (j : Fin 3) : ℝ :=
  match j with
  | 0 => Real.sqrt (N.A * (K * (CE.PHX * N.A + 2 * N.W1)))
  | 1 => Real.sqrt (N.W1 * (K * (CE.PHX * N.W1 + 2 * N.B)))
  | 2 => Real.sqrt (N.B * (K * (CE.PHX * N.B + 2 * N.W3)))

/-- The `K_ρ` constant of region `r` (`constants.py:101–102`: `KREG`, the last near region uses the exact
`K_ρ(16.25) = e^{φ(16.25)}`). -/
def Kreg (CE : EIC) : Fin 6 → ℝ := ![CE.KREG01, CE.KREG12, CE.KREG24, CE.KREG48, CE.KREG812, KR16]

/-- The verifier's region sups as an `E02Sup` (`rhs_iv.py:244–246, 290`: `regS`, `supw2 = max(tip[2], mid[2])`,
`tip = sset(K₂)`, `mid = sset(K₁₂)`). -/
def ssetSup (C : E02C) (CE : EIC) (N : EINorms) : E02Sup where
  rs := fun r j => sset CE (Kreg CE r) N j
  w2tip := max (sset CE C.K2 N 2) (sset CE CE.K12 N 2)

end CWFlow.Hairclip.E02S
