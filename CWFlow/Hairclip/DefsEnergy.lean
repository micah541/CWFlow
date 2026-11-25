import CWFlow.Hairclip.DefsChart

/-!
# WP-8 (Definitions I): the decomposition `u = α ψ̂₃ + α² ĥ₂ + w` and the energies `E`, `E_I`, `Λ`

`writeup/lean_plan/PLAN.md`, WP-8. Design record: `writeup/lean_wp/WP8/DEFS_DESIGN.md` (ambiguities A6–A9).
Text paths are relative to `/home/claude/s1spec/writeup/`; `v44/` abbreviates `lemmaU/bulk/fix27_texts_v44/`.

Sources.

* `step3_proof_v32/step3_proof_v32.tex:55–63` (§1.2): `u = α ψ̂₃ + α² ĥ₂ + w`; `w̃ = χ₃₂ w`; the constraints
  `⟨w̃, f_j⟩_ρ = 0`, `j = 1, 2, 3`.
* `step3_proof_v32/step3_proof_v32.tex:65–70` (§1.3): `E = ‖w̃‖²_ρ + ε‖w̃″‖²_ρ`, `ε = 10⁻⁵`; `A, W₁, B, W₃, D₄`;
  `v := ζ w′`, `V_j := ‖v^{(j)}‖_W`, `E_I = V₀² + ε_I V₂²`, `ε_I = 3·10⁻⁵`; `Λ = E + μ E_I`, `μ = 0.08`.
* `v44/ei_lemma_v4c_v44.tex:36–40` (the same, in the variable `x` "on the half line (even class)";
  `V_j = ‖v^{(j)}‖_W` on `[10.25, 60]`).
* `v44/step3_v44_main.tex:30` (setting of text v44: the same objects).
* `step3_proof_v32/step3_proof_v32.tex:124` and `step3nl_v4c/BOOTSTRAP.md:12`: `f₁ = χ p`, `f₂ = χ ψ₂`,
  `f₃ = χ F − a η₁ − b η₃`.
* `step4/p2/t9h/h1.py:141–178` (`Lambda`): the certified evaluation of `Λ(τ₁)`; it fixes the conventions the texts
  leave open: the `ρ`-norms are integrals over the half line `x ≥ 0` (cells tile `[0, 60]`; no factor 2), `χ` is
  evaluated at `σ = x + σ_tip`, and `V₀², V₂²` are integrals over `[10.25, 60]`.

The functions `ψ̂₃`, `ĥ₂`, `f₃` are numerically constructed (`step3nl/agent_int/v3/c4fun.py`); here they are data
(`SlowData`), and every property the proofs need from them is a field of `Numerics` (WP-13), not of this file.
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip

namespace Step3

/-! ### Constants -/

/-- `ε = 10⁻⁵`, the weight of `‖w̃″‖²_ρ` in `E` (`step3_proof_v32.tex:67`). -/
def epsE : ℝ := 1 / 100000
/-- `ε_I = 3·10⁻⁵`, the weight of `V₂²` in `E_I` (`step3_proof_v32.tex:68`; `ei_lemma_v4c_v44.tex:40`). -/
def epsI : ℝ := 3 / 100000
/-- `μ = 0.08`, the weight of `E_I` in `Λ` (`step3_proof_v32.tex:69`; `ei_lemma_v4c_v44.tex:40`). -/
def muL : ℝ := 2 / 25
/-- The far-field shift: `y := x − 2.2490776515` (`step3_proof_v32.tex:48`; `lemmaS_A_v44.tex:53`). A fixed decimal,
not `−σ_tip` (which is only enclosed, `σ_tip ∈ [−2.2490776515195, −2.2490776505754]`). -/
def yShift : ℝ := 22490776515 / 10000000000

theorem epsE_eq : epsE = 1e-5 := by norm_num [epsE]
theorem epsI_eq : epsI = 3e-5 := by norm_num [epsI]
theorem muL_eq : muL = 0.08 := by norm_num [muL]
theorem yShift_eq : yShift = 2.2490776515 := by norm_num [yShift]

/-- The far-field variable `y = x − 2.2490776515` (`step3_proof_v32.tex:48`). -/
def yOf (x : ℝ) : ℝ := x - yShift

/-- The inner ramp of the shell (A) is `y ∈ [14, 28]`, i.e. `x ∈ [16.2490776515, 30.2490776515]`; the texts'
"`x ∈ [16.25, 30.25]`" (`step3_proof_v32.tex:80`) is this rounded (`DEFS_DESIGN.md`, ambiguity A1). -/
theorem yOf_xIR1 : yOf xIR1 = 14 + 9223485 / 10000000000 := by norm_num [yOf, xIR1, yShift]

/-! ### Slow-manifold data -/

/-- The numerically constructed functions of the decomposition and of the third constraint.

* `psi3 = ψ̂₃`, the slow eigenfunction, and `h2 = ĥ₂`, the second-order slow-manifold correction, "both in `C⁴`
  versions (`agent_int/v3/c4fun.py`)" (`step3_proof_v32.tex:59`; `ei_lemma_v4c_v44.tex:36`), as even functions of `x`.
* `lamt = λ̃`, the slow eigenvalue in `α_τ = λ̃ α + β` (`step3_proof_v32.tex:52`, `:61`; `λ̃ ≈ −0.2561532`).
* `f3`, the third constraint function `χ F − a η₁ − b η₃` (`step3_proof_v32.tex:124`).

The regularity and evenness fields are those stated for these functions in `U1_regularity_v44.tex:188`
("`ψ̂₃, ĥ₂ ∈ C⁴`") and `step3nl/agent_int/v3/c4fun.py:1–6` (`u′(0) = u‴(0) = 0`). -/
structure SlowData where
  psi3 : ℝ → ℝ
  h2 : ℝ → ℝ
  lamt : ℝ
  f3 : ℝ → ℝ
  psi3_contDiff : ContDiff ℝ 4 psi3
  h2_contDiff : ContDiff ℝ 4 h2
  psi3_even : ∀ x, psi3 (-x) = psi3 x
  h2_even : ∀ x, h2 (-x) = h2 x

/-! ### The decomposition -/

/-- The slow-manifold part `u₀ = α ψ̂₃ + α² ĥ₂` (`ei_lemma_v4c_v44.tex:36`). -/
def u0 (D : SlowData) (α : ℝ) (x : ℝ) : ℝ := α * D.psi3 x + α ^ 2 * D.h2 x

/-- **`w = u − α ψ̂₃ − α² ĥ₂`** (`step3_proof_v32.tex:57`; `bootstrap_v44.tex:36`; `GS_lemma_v44.tex:82`;
`U1_regularity_v44.tex:140`). -/
def wOf (D : SlowData) (α : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ := u x - α * D.psi3 x - α ^ 2 * D.h2 x

/-- `w̃ = χ w`, `χ = χ₃₂` (`step3_proof_v32.tex:59`). -/
def wTilde (S : Shrinker) (w : ℝ → ℝ) (x : ℝ) : ℝ := S.chi x * w x

/-- `v = ζ w′` (`step3_proof_v32.tex:68`; `ei_lemma_v4c_v44.tex:36,40`: `g = w′`, `v = ζ g`). -/
def vOf (w : ℝ → ℝ) (x : ℝ) : ℝ := zeta x * deriv w x

theorem wOf_add_u0 (D : SlowData) (α : ℝ) (u : ℝ → ℝ) (x : ℝ) : u0 D α x + wOf D α u x = u x := by
  simp [u0, wOf]

@[simp] theorem wOf_alpha_zero (D : SlowData) (u : ℝ → ℝ) : wOf D 0 u = u := by
  funext x; simp [wOf]

/-- For `x ≤ 29 − σ_tip`: `w̃ = w` (`ei_lemma_v4c_v44.tex:40`: "`χ = 1` for `σ ≤ 29`, so `w̃ = w` on IR"). -/
theorem wTilde_of_le (S : Shrinker) (w : ℝ → ℝ) {x : ℝ} (h : x ≤ S.xChi0) : wTilde S w x = w x := by
  simp [wTilde, S.chi_of_le h]

theorem wTilde_of_ge (S : Shrinker) (w : ℝ → ℝ) {x : ℝ} (h : S.xChi1 ≤ x) : wTilde S w x = 0 := by
  simp [wTilde, S.chi_of_ge h]

/-- On `Z₁ = [16.25, 57]`: `v = w′`. -/
theorem vOf_Z1 (w : ℝ → ℝ) {x : ℝ} (h : x ∈ Icc (16.25 : ℝ) 57) : vOf w x = deriv w x := by
  simp [vOf, zeta_Z1 h]

theorem vOf_of_le (w : ℝ → ℝ) {x : ℝ} (h : x ≤ 10.25) : vOf w x = 0 := by
  simp [vOf, zeta_of_le h]

theorem vOf_of_ge (w : ℝ → ℝ) {x : ℝ} (h : 60 ≤ x) : vOf w x = 0 := by
  simp [vOf, zeta_of_ge h]

/-! ### The `ρ`-pairing on the half line and the inner energy `E` -/

/-- The `ρ`-pairing `⟨f, g⟩_ρ = ∫₀^{32 − σ_tip} ρ f g dx` on the half line `x ≥ 0` (even class), cut at the end
`x = 32 − σ_tip` of the support of `χ`. For `f` or `g` a multiple of `χ` (as in every use: `w̃`, `f₁`, `f₂`) this is the
half-line integral `∫₀^∞ ρ f g` of `step3_linear_certificate.tex:34, 120` (`H = L²_even(ρ)`; "computed on the half
line (the full-line matrix is twice this)"). -/
def ipRho (S : Shrinker) (f g : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..S.xChi1, rho x * f x * g x

/-- `‖f‖²_ρ = ∫₀^{32 − σ_tip} ρ f² dx` (half line; `step4/p2/t9h/h1.py:160–165`). -/
def normRhoSq (S : Shrinker) (f : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..S.xChi1, rho x * f x ^ 2

/-- `‖w̃^{(j)}‖²_ρ`: the squares of the shape variables `A, W₁, B, W₃, D₄` for `j = 0, …, 4`
(`step3_proof_v32.tex:67`; `ei_lemma_v4c_v44.tex:40`). -/
def shapeRhoSq (S : Shrinker) (w : ℝ → ℝ) (j : ℕ) : ℝ := normRhoSq S (iteratedDeriv j (wTilde S w))

/-- **The inner energy** `E = ‖w̃‖²_ρ + ε‖w̃″‖²_ρ = A² + ε B²`, `ε = 10⁻⁵` (`step3_proof_v32.tex:67`). -/
def energyE (S : Shrinker) (w : ℝ → ℝ) : ℝ := shapeRhoSq S w 0 + epsE * shapeRhoSq S w 2

/-! ### The intermediate energy `E_I` and `Λ` -/

/-- `V_j² = ‖v^{(j)}‖²_W = ∫_{10.25}^{60} W (v^{(j)})² dx`, `v = ζ w′`
(`step3_proof_v32.tex:68`; `ei_lemma_v4c_v44.tex:40`: "`V_j = ‖v^{(j)}‖_W` on `[10.25, 60]`"). For `j = 0` this is
`V0sq wW zeta g 10.25 60 τ` of `EnergyV0Statement.lean` (WP-17) with `g(τ, ·) = w′`. -/
def VSq (w : ℝ → ℝ) (j : ℕ) : ℝ := ∫ x in xIR0..xOR1, wW x * iteratedDeriv j (vOf w) x ^ 2

/-- **The intermediate energy** `E_I = V₀² + ε_I V₂²`, `ε_I = 3·10⁻⁵` (`step3_proof_v32.tex:68`;
`ei_lemma_v4c_v44.tex:40`). -/
def energyEI (w : ℝ → ℝ) : ℝ := VSq w 0 + epsI * VSq w 2

/-- **The Lyapunov functional** `Λ = E + μ E_I`, `μ = 0.08` (`step3_proof_v32.tex:69`; `ei_lemma_v4c_v44.tex:40`;
`step4/p2/t9h/h1.py:177`). -/
def Lam (S : Shrinker) (w : ℝ → ℝ) : ℝ := energyE S w + muL * energyEI w

/-- `Λ` of the decomposition of a graph function `u` at amplitude `α`: `Λ(w)`, `w = u − α ψ̂₃ − α² ĥ₂`. -/
def LamOf (S : Shrinker) (D : SlowData) (α : ℝ) (u : ℝ → ℝ) : ℝ := Lam S (wOf D α u)

/-- `Λ(τ)` for a chart function `u(τ, x)` and an amplitude path `α(τ)` (PLAN R4, "chart function"). -/
def LamAt (S : Shrinker) (D : SlowData) (α : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (τ : ℝ) : ℝ :=
  LamOf S D (α τ) fun x => u (τ, x)

/-- **Time integrals** `J_j = ∫_{τ₁}^{τ} V_j² dτ′` (`j = 0, 1, 2, 4`) for a chart function `u(τ, x)` and an amplitude
path `α(τ)` (`step3_proof_v32.tex:70`). -/
def JInt (D : SlowData) (α : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (j : ℕ) (τ₁ τ : ℝ) : ℝ :=
  ∫ s in τ₁..τ, VSq (wOf D (α s) fun x => u (s, x)) j

/-! ### The constraints -/

/-- The translation mode `ψ₂ = ⟨e₁, ν⟩` (`step3_proof_v32.tex:52`, "`ψ₂ = ±⟨e₁, ν⟩`"; the sign `+` is the one of
`f₂ = χ⟨τ, τ(σ_tip)⟩`, `step3_proof_v32.tex:124`: see `psi2_eq`). -/
def psi2 (S : Shrinker) (x : ℝ) : ℝ := inner ℝ (1 : ℂ) (S.nu x)

/-- `f₁ = χ p` (`step3_proof_v32.tex:124`). -/
def f1 (S : Shrinker) (x : ℝ) : ℝ := S.chi x * S.p x

/-- `f₂ = χ⟨τ, τ(σ_tip)⟩ = χ ψ₂` (`step3_proof_v32.tex:124`; `step3nl_v4c/BOOTSTRAP.md:12`). -/
def f2 (S : Shrinker) (x : ℝ) : ℝ := S.chi x * psi2 S x

/-- **The three constraints** `⟨w̃, f_j⟩_ρ = 0`, `j = 1, 2, 3` (`step3_proof_v32.tex:61`;
`U1_regularity_v44.tex:140`, `c_j(P) = 0`). -/
def Constraints (S : Shrinker) (D : SlowData) (w : ℝ → ℝ) : Prop :=
  ipRho S (wTilde S w) (f1 S) = 0 ∧ ipRho S (wTilde S w) (f2 S) = 0 ∧ ipRho S (wTilde S w) D.f3 = 0

/-- `⟨e₁, ν(x)⟩ = ⟨τ(x), τ(σ_tip)⟩`: the two descriptions of the translation mode agree, with the sign `+`, because
the tangent at the tip is `−i`. -/
theorem psi2_eq (S : Shrinker) (x : ℝ) : psi2 S x = inner ℝ (S.T x) (S.T 0) := by
  simp [psi2, Shrinker.nu, Complex.inner]

/-! ### Sanity lemmas -/

theorem normRhoSq_eq_ipRho (S : Shrinker) (f : ℝ → ℝ) : normRhoSq S f = ipRho S f f := by
  unfold normRhoSq ipRho
  congr 1; funext x; ring

theorem normRhoSq_nonneg (S : Shrinker) (hσ : S.sigmaTip ≤ 32) (f : ℝ → ℝ) : 0 ≤ normRhoSq S f := by
  unfold normRhoSq
  refine intervalIntegral.integral_nonneg (by unfold Shrinker.xChi1; linarith) fun x _ => ?_
  exact mul_nonneg (rho_pos x).le (sq_nonneg _)

theorem VSq_nonneg (w : ℝ → ℝ) (j : ℕ) : 0 ≤ VSq w j := by
  unfold VSq
  refine intervalIntegral.integral_nonneg (by norm_num [xIR0, xOR1]) fun x _ => ?_
  exact mul_nonneg (wW_pos x).le (sq_nonneg _)

theorem energyE_nonneg (S : Shrinker) (hσ : S.sigmaTip ≤ 32) (w : ℝ → ℝ) : 0 ≤ energyE S w :=
  add_nonneg (normRhoSq_nonneg S hσ _) (mul_nonneg (by norm_num [epsE]) (normRhoSq_nonneg S hσ _))

theorem energyEI_nonneg (w : ℝ → ℝ) : 0 ≤ energyEI w :=
  add_nonneg (VSq_nonneg w 0) (mul_nonneg (by norm_num [epsI]) (VSq_nonneg w 2))

theorem Lam_nonneg (S : Shrinker) (hσ : S.sigmaTip ≤ 32) (w : ℝ → ℝ) : 0 ≤ Lam S w :=
  add_nonneg (energyE_nonneg S hσ w) (mul_nonneg (by norm_num [muL]) (energyEI_nonneg w))

/-- `E ≤ Λ` and `μ E_I ≤ Λ`. -/
theorem energyE_le_Lam (S : Shrinker) (w : ℝ → ℝ) : energyE S w ≤ Lam S w :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num [muL]) (energyEI_nonneg w))

/-- `A² ≤ Λ` (used as `A ≤ √Λ`, `step3_proof_v32.tex:102`). -/
theorem shapeRhoSq_zero_le_Lam (S : Shrinker) (hσ : S.sigmaTip ≤ 32) (w : ℝ → ℝ) :
    shapeRhoSq S w 0 ≤ Lam S w :=
  (le_add_of_nonneg_right (mul_nonneg (by norm_num [epsE]) (normRhoSq_nonneg S hσ _))).trans
    (energyE_le_Lam S w)

/-- `ε B² ≤ Λ` ("`Λ ≥ ε B²`", `GS_lemma_v44.tex:98`). -/
theorem epsE_mul_shapeRhoSq_two_le_Lam (S : Shrinker) (hσ : S.sigmaTip ≤ 32) (w : ℝ → ℝ) :
    epsE * shapeRhoSq S w 2 ≤ Lam S w :=
  (le_add_of_nonneg_left (normRhoSq_nonneg S hσ _)).trans (energyE_le_Lam S w)

/-- The zero remainder has zero energy. -/
theorem Lam_zero (S : Shrinker) : Lam S (fun _ => 0) = 0 := by
  have hw : wTilde S (fun _ => 0) = fun _ => 0 := by funext x; simp [wTilde]
  have hv : vOf (fun _ => 0) = fun _ => 0 := by funext x; simp [vOf]
  simp [Lam, energyE, energyEI, shapeRhoSq, normRhoSq, VSq, hw, hv]

end Step3

end CWFlow.Hairclip
