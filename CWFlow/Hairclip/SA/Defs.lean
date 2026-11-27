import CWFlow.Hairclip.BSMembers

/-!
# WP-23-S: definitions for the statements of Lemma S(A)

`writeup/lean_plan/PLAN_CORE_v2.md`, WP-23-S. Design record: `writeup/lean_wp/WP23S/WP23S_DESIGN.md`.
Text paths are relative to `/home/claude/s1spec/writeup/`; `v44/` abbreviates `lemmaU/bulk/fix27_texts_v44/`;
`SA:` is `v44/lemmaS_A_v44.tex`, `LU:` is `v44/lemmaU_v44.tex`, `C/` is `lemmaU/bulk/fix13_v37chain/`.

Definitions only (no mathematics is proved here). The objects of WP-8/9 are reused: `energyA`, `sDer`, `shellE`,
`Uprof`, `dProf` (`Defs2Far.lean`), `VSq`, `LamOf`, `SlowData` (`DefsEnergy.lean`), `BSData` (`BSMembers.lean`),
`LemmaO.coefA`, `LemmaO.coefB` (the coefficients `𝔞(V) = (1+V²)⁻²`, `𝔟(V) = −3V(1+V²)⁻³`).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.SA

/-! ### Weights and the integrals of (A) -/

/-- `ε ω = y⁻⁴ (28/y)` at `y = e^s` (`SA:55`). -/
def epsOm (s : ℝ) : ℝ := Real.exp (-(4 * s)) * (28 / Real.exp s)

/-- **The dissipation integral of level `j`**, `∫_{ln 28}^{ln 350} ε ω (z^A_{j+2})² ds`, at fixed `τ`, of the slope
function `v` (`SA:117`, `SA:134`; the integrand of `MemF1`, `BSMembers.lean:199`). -/
def Xd (v : ℝ → ℝ) (j : ℕ) : ℝ :=
  ∫ s in Real.log 28..Real.log 350, epsOm s * sDer (j + 2) v s ^ 2

/-- **The outer `L²` norm** `∫_O (z^A_k)² ds`, `O = [350, 700]`, unweighted (`SA:115`, H-O2′;
`C/t2_A/rigor/outer_L2.py:3`). -/
def outerL2 (v : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ s in Real.log 350..Real.log 700, sDer k v s ^ 2

/-- `a_c = (1 + 0.11²)⁻²` (`SA:122`; `LU:180`). Exact; the chain's `amin_c` is its certified lower bound. -/
def ac : ℝ := ((1 + 0.11 ^ 2) ^ 2)⁻¹

/-- The exported retained fractions `r = (1249/1000, 1249/1000, 1/1000)` (`SA:122`; `AI` `res.tight.r_export`). -/
def rExp : Fin 3 → ℝ := ![1249 / 1000, 1249 / 1000, 1 / 1000]

/-- `28⁻⁴ = ε(28)` (`SA:125`, `C/t2_A/rigor/assembly_rep.py:210` `eps_core`). -/
def e28 : ℝ := ((28 : ℝ) ^ 4)⁻¹

/-- **The coupling** `Σ_{k<j} Ĝ_{jk} 28⁻⁴ E_k` (`SA:125`). With `E = E^A(τ)` this is `coup_j(τ)`; with `E = Ê` it is
the constant `ĉ_j` of `SA:301` and of the chain (`assembly_rep.py:210`). At `j = 0` it is the empty sum `0`. -/
def coupOf (G : Fin 3 → Fin 3 → ℝ) (E : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  ∑ k : Fin 3, if k < j then G j k * e28 * E k else 0

/-- **The outer source** `oh_j = Σ_k κᵒ_{jk} N̄_k²` (`SA:126`). -/
def ohOf (kap : Fin 3 → Fin 3 → ℝ) (N2 : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  ∑ k : Fin 3, kap j k * N2 k

/-- **The rule (R-sup)** of `SA:304`: `A + 2F²/γ′² + 2(F/γ′)(A + F²/γ′²)^{1/2}`, with `F = √F2`
(`assembly_rep.py:216–218`). -/
def rsup (gp F2 A : ℝ) : ℝ :=
  A + 2 * (F2 / gp ^ 2) + 2 * (√F2 / gp) * √(A + F2 / gp ^ 2)

/-! ### The constants of (D1), (D2) -/

/-- **The constants of the level-`j` inequality and of the window bound** (`SA:117–126`, `SA:318`): `γ′_j`, `F_j²`,
the off-diagonal core coupling `Ĝ^core_{jk}` (`k < j`; other entries unused), `κᵒ_{jk}`, the damped data value
`D^src_j = D^src_j(γ′_j)`, the window slope `D^s_j`. Design D-1: the statements are stated for a record `K`, the
target is the record of certified literals `SAlit` (`SA/Consts.lean`). -/
structure SAConsts where
  gp : Fin 3 → ℝ
  F2 : Fin 3 → ℝ
  Gh : Fin 3 → Fin 3 → ℝ
  kap : Fin 3 → Fin 3 → ℝ
  Dsrc : Fin 3 → ℝ
  Ds : Fin 3 → ℝ

namespace SAConsts

variable (K : SAConsts) (N2 HO : Fin 3 → ℝ)

/-- `A_j = E(τ₁) + D^src_j + (ĉ_j + oh_j)/γ′_j` for given lower-level values `E` (`SA:304`). -/
def Aof (E : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  HO j + K.Dsrc j + (coupOf K.Gh E j + ohOf K.kap N2 j) / K.gp j

/-- The `j`-th energy bound, given the vector `E` (only `E k`, `k < j`, is read). -/
def EhStep (E : Fin 3 → ℝ) (j : Fin 3) : ℝ := rsup (K.gp j) (K.F2 j) (K.Aof N2 HO E j)

/-- **`Ê` by the rule of `AI` `EA_of_N2`** (G-A1, (R-sup)), recursively in `j` (`assembly_rep.py:210–219`):
`Ê₀` from no coupling, `Ê₁` with `ĉ₁` from `Ê₀`, `Ê₂` with `ĉ₂` from `Ê₀, Ê₁`. `HO` is the datum `E^A(τ₁)` bound. -/
def EhVec : Fin 3 → ℝ :=
  let e0 := K.EhStep N2 HO (fun _ => 0) 0
  let e1 := K.EhStep N2 HO ![e0, 0, 0] 1
  let e2 := K.EhStep N2 HO ![e0, e1, 0] 2
  ![e0, e1, e2]

/-- **`C0_k = (Ê_k + D^src_k)/(r_k a_c)`** (certified form, design §1, T-1; `assembly_rep.py:235`). -/
def C0of (k : Fin 3) : ℝ := (K.EhVec N2 HO k + K.Dsrc k) / (rExp k * ac)

/-- **`C1_k = (2F_k²/γ′_k + ĉ_k + oh_k + D^s_k)/(r_k a_c)`**, `ĉ_k = Σ_{i<k} Ĝ_{ki} 28⁻⁴ Ê_i` (certified form,
design §1, T-1; `assembly_rep.py:236`). -/
def C1of (k : Fin 3) : ℝ :=
  (2 * K.F2 k / K.gp k + coupOf K.Gh (K.EhVec N2 HO) k + ohOf K.kap N2 k + K.Ds k) / (rExp k * ac)

end SAConsts

/-! ### Core sups (Theorem (c), Lemma z1) -/

/-- `ℓ = ln(60/28)` (`SA:108`). -/
def ellCore : ℝ := Real.log (60 / 28)

/-- `S^v_0(E) = (E^u_0/ℓ + 2√(E^u_0 E^u_1))^{1/2}`, `E^u = (60/28)E` (`SA:331`; `assembly_rep.py`: `conv`, `S0`). -/
def S0core (E : Fin 3 → ℝ) : ℝ :=
  √((60 / 28 * E 0) / ellCore + 2 * √((60 / 28 * E 0) * (60 / 28 * E 1)))

/-- `S^v_1(E) = (E^u_1/ℓ + 2√(E^u_1(E^u_1 + E^u_2)))^{1/2}` (`SA:108`). -/
def S1core (E : Fin 3 → ℝ) : ℝ :=
  √((60 / 28 * E 1) / ellCore + 2 * √((60 / 28 * E 1) * (60 / 28 * E 1 + 60 / 28 * E 2)))

/-! ### Time integrals -/

/-- The damped integral `∫_{τ₁}^{τ} e^{−γ(τ−σ)} g(σ) dσ` (Corollary A:cor:exp, `SA:186`; the measure of `D^src(γ)`,
`SA:301`). -/
def damped (γ : ℝ) (g : ℝ → ℝ) (τ₁ τ : ℝ) : ℝ :=
  ∫ σ in τ₁..τ, Real.exp (-(γ * (τ - σ))) * g σ

/-- `[τ_a, τ_a + T] ⊂ [τ₁, τ′]` (`SA:134`; `LU:184`). -/
def Window (τ₁ τ' τa T : ℝ) : Prop := τ₁ ≤ τa ∧ 0 ≤ T ∧ τa + T ≤ τ'

/-! ### The slope equation -/

/-- `G(V) = 𝔞(V)(V_ss − V_s) + 𝔟(V)V_s²` for a function `V` of `s` (`SA:282`; `C/r3/r3_symcheck.py` (1)). -/
def slopeG (V : ℝ → ℝ) (s : ℝ) : ℝ :=
  LemmaO.coefA (V s) * (iteratedDeriv 2 V s - deriv V s) + LemmaO.coefB (V s) * deriv V s ^ 2

/-- **The far-field slope equation at `(τ, s)`** (`SA:88–92`, `SA:282`): with `V(τ, s)` the full slope at `y = e^s`,
`V_τ = −c V_s − e^{−4s}(∂_s² − 5∂_s + 6) G(V)`, `c = ¼ − a − b·cθ·e^{−s}` (`SA:92`). `a, b` are the modulation
functions at `τ`, `cθ` the constant of the transport term (design D-6). -/
def SlopeEqAt (a b cθ : ℝ) (V : ℝ × ℝ → ℝ) (τ s : ℝ) : Prop :=
  HasDerivAt (fun σ => V (σ, s))
    (-((1 / 4 - a - b * cθ * Real.exp (-s)) * deriv (fun s' => V (τ, s')) s)
      - Real.exp (-(4 * s)) * (iteratedDeriv 2 (slopeG fun s' => V (τ, s')) s
        - 5 * deriv (slopeG fun s' => V (τ, s')) s + 6 * slopeG (fun s' => V (τ, s')) s)) τ

/-! ### Boxes -/

/-- **The coefficient box at `(τ, y)`** (`SA:97–102`): `|f| ≤ M₀`, `|y f_y| ≤ M₁`, `|z^A_0| ≤ Z₀`, `|z^A_1| ≤ Z₁`. -/
def BoxAt (B : BSData) (M0 M1 Z0 Z1 : ℝ) (τ y : ℝ) : Prop :=
  |B.f τ y| ≤ M0 ∧ |B.fD τ y| ≤ M1 ∧ |B.vA τ y| ≤ Z0 ∧ |sDer 1 (B.vA τ) (Real.log y)| ≤ Z1

/-- The strict box (Theorem (d), `SA:136`). -/
def BoxAtStrict (B : BSData) (M0 M1 Z0 Z1 : ℝ) (τ y : ℝ) : Prop :=
  |B.f τ y| < M0 ∧ |B.fD τ y| < M1 ∧ |B.vA τ y| < Z0 ∧ |sDer 1 (B.vA τ) (Real.log y)| < Z1

/-! ### The verifier variable in the arclength `σ` of `S₁` -/

/-- `w′` as a function of `σ = x − yShift` (`chart_lemma_body_v44.tex:19`: `x = σ − σ_tip`, `σ_tip = −yShift`). -/
def wpS (D : SlowData) (B : BSData) (τ σ : ℝ) : ℝ := deriv (B.w D τ) (σ + yShift)

/-- `w′ + d` as a function of `σ` (`chart_lemma_body_v44.tex:19`, `z^A_k ∘ Y = D^k(w′ + d) + χ_k`). -/
def wdS (D : SlowData) (B : BSData) (τ σ : ℝ) : ℝ := wpS D B τ σ + dProf D (B.alpha τ) σ

end CWFlow.Hairclip.Step3.SA
