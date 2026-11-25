import CWFlow.Hairclip.Prelude

/-!
# WP-8 (Definitions I): the profile `S₁` as data, and the normal-graph map `Ψ`

`writeup/lean_plan/PLAN.md`, WP-8 and rule R4 ("profile: `structure Shrinker`, fields only"). Design record with the
full text ↔ Lean table and the list of ambiguities: `writeup/lean_wp/WP8/DEFS_DESIGN.md`.

Text paths are relative to `/home/claude/s1spec/writeup/`; `v44/` abbreviates `lemmaU/bulk/fix27_texts_v44/`.

Sources.

* `step3_proof_v32/step3_proof_v32.tex:44–48` (§1.1): the shrinker `S₁` is the even stationary solution
  `κ_ss = ¼⟨Γ, ν⟩`; in arclength `σ`, with `p = ⟨Γ, ν⟩`, `q = ⟨Γ, τ⟩`, `k = κ`, `m = κ_σ`:
  `p′ = −kq, q′ = 1 + kp, k′ = m, m′ = p/4`, `q − σ → 0 (σ → +∞)`; symmetry point `σ_tip`; `x := σ − σ_tip` is the
  arclength from the tip; `y := x − 2.2490776515`.
* `step3_linear_certificate.tex:34`: "arclength `σ` (normalized by `q − σ → 0` at `+∞`)", `x = σ − σ_tip`.
* `v44/GS_lemma_v44.tex:37`, `v44/U1_regularity_v44.tex:123`: `Ψ(x, n) = S₁(x) + n ν_{S₁}(x)`, `x` the arclength
  of `S₁` from its tip, `k = k_{S₁}`.
* `v44/GS_lemma_v44.tex:47`: "unit-speed curve (tangent `T_S`, normal `ν = i T_S`, curvature `k`)".
* `v44/chart_lemma_body_v44.tex:19–23`: `Γ₁ = (q + i p) e^{iθ₁}`, `T₁ = e^{iθ₁}`, `N₁ = i T₁`, `θ₁′ = k`;
  `θ_∞ = lim_{σ→∞} θ₁(σ)`; the ray chart `y = Re(e^{−iθ_∞} Γ)`, `h = Im(e^{−iθ_∞} Γ)`, `f = dh/dy`.
* `v44/GS_lemma_v44.tex:76` and `step4/p2/t9h/s1chart2.py:4`: at the tip the tangent angle is `−π/2`.
* `author_items/author_items.tex:205` (input (S3)): `k(0)`, the distance of the tip from the origin, `k` even, the
  turning of the tangent angle between the tip and `x = X₀ := 8 − σ_tip`.

Conventions fixed here (all agree with `CWFlow.Curve.curv` and `IsCDF`):

* the parameter is `x`, the arclength from the tip (tip at `x = 0`), not the CAPD arclength `σ = x + σ_tip`;
* tangent `T = Γ′`, normal `ν = i T` (so `T′ = k ν`, `ν′ = −k T`), `k = curv Γ = ⟪Γ″, i Γ′⟫`;
* `p = ⟪Γ, ν⟫`, `q = ⟪Γ, T⟫` (real inner product of `ℂ = ℝ²`);
* symmetric about the real axis: `Γ(−x) = conj (Γ x)`; the tangent at the tip is `−i` (tangent angle `−π/2`).
-/

open Set Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip

open CWFlow.Curve

/-- The self-similar profile `S₁` of step 1, as data and properties (PLAN R4; SCOPE2 §1.1). The parameter is the
arclength `x` from the tip. Fields:

* `Γ`, `smooth`, `unit`: a smooth unit-speed plane curve (`step3_proof_v32.tex:44`, "in arclength").
* `sym`: `S₁` is even, i.e. symmetric about the `x`-axis with the tip at `x = 0`
  (`step3_proof_v32.tex:44` "the even stationary solution"; `:48` "symmetry point `σ_tip`"; `author_items.tex:205`).
* `tip_tangent`: the tangent at the tip is `e^{−iπ/2} = −i` (`GS_lemma_v44.tex:76` "`x = 0`, `θ̃ = −π/2`";
  `step4/p2/t9h/s1chart2.py:4`). Together with a positive `k(0)` (a numerical hypothesis, `Num.Tip`) this fixes which
  of the four symmetric copies of the curve is meant.
* `profile`: `κ_ss = ¼⟨Γ, ν⟩`, i.e. `k″ = p/4` (`step3_proof_v32.tex:44–46`: `k′ = m`, `m′ = p/4`).
* `sigmaTip`, `q_asymp`: the CAPD arclength is `σ = x + σ_tip`, normalised by `q − σ → 0` as `σ → +∞`
  (`step3_proof_v32.tex:46`, `step3_linear_certificate.tex:34`). So `σ_tip = lim (q(x) − x)`; the limit is unique,
  hence `sigmaTip` is determined by `Γ`.
* `rayDir`, `rayDir_tendsto`: `e^{iθ_∞}`, the limit of the unit tangent along the arm `x → +∞`
  (`chart_lemma_body_v44.tex:23`); determined by `Γ`. It is the direction of "the `S₁` ray". -/
structure Shrinker where
  /-- the curve, parametrised by arclength `x` from the tip -/
  Γ : ℝ → ℂ
  smooth : ContDiff ℝ ∞ Γ
  unit : ∀ x, ‖deriv Γ x‖ = 1
  sym : ∀ x, Γ (-x) = conj (Γ x)
  tip_tangent : deriv Γ 0 = -Complex.I
  profile : ∀ x, deriv (deriv (curv Γ)) x = 1 / 4 * inner ℝ (Γ x) (Complex.I * deriv Γ x)
  /-- `σ_tip`: the CAPD arclength of the tip, `σ = x + σ_tip` -/
  sigmaTip : ℝ
  q_asymp : Tendsto (fun x => inner ℝ (Γ x) (deriv Γ x) - x) atTop (𝓝 sigmaTip)
  /-- `e^{iθ_∞}`: the limit tangent of the arm `x → +∞` -/
  rayDir : ℂ
  rayDir_tendsto : Tendsto (deriv Γ) atTop (𝓝 rayDir)

namespace Shrinker

variable (S : Shrinker)

/-- Unit tangent `T_S = S₁′` (`GS_lemma_v44.tex:47`; `chart_lemma_body_v44.tex:19`, `T₁ = e^{iθ₁}`). -/
def T (x : ℝ) : ℂ := deriv S.Γ x

/-- Unit normal `ν = i T_S` (`GS_lemma_v44.tex:47`; `chart_lemma_body_v44.tex:23`, `N₁ = i T₁`). -/
def nu (x : ℝ) : ℂ := Complex.I * S.T x

/-- Curvature `k = k_{S₁}` as a function of `x` (`step3_proof_v32.tex:44`, `k = κ`; `GS_lemma_v44.tex:37`). It is
`CWFlow.Curve.curv` of the arclength parametrisation, i.e. `⟪Γ″, i Γ′⟫`. -/
def k (x : ℝ) : ℝ := curv S.Γ x

/-- `m = κ_σ = k′` (`step3_proof_v32.tex:44`). -/
def m (x : ℝ) : ℝ := deriv S.k x

/-- `p = ⟨Γ, ν⟩`, the support function; the scaling mode `ψ₁` (`step3_proof_v32.tex:44`, `:52`). -/
def p (x : ℝ) : ℝ := inner ℝ (S.Γ x) (S.nu x)

/-- `q = ⟨Γ, τ⟩` (`step3_proof_v32.tex:44`). -/
def q (x : ℝ) : ℝ := inner ℝ (S.Γ x) (S.T x)

/-- The normal-graph map `Ψ(x, n) = S₁(x) + n ν_{S₁}(x)` (`GS_lemma_v44.tex:37`; `U1_regularity_v44.tex:123`). -/
def Psi (x n : ℝ) : ℂ := S.Γ x + (n : ℂ) * S.nu x

/-- The CAPD arclength `σ = x + σ_tip` of the point with tip arclength `x` (`step3_proof_v32.tex:48`,
`x := σ − σ_tip`). -/
def sigma (x : ℝ) : ℝ := x + S.sigmaTip

/-- `X₀ := 8 − σ_tip`, the tip arclength of the CAPD point `σ = 8` (`author_items.tex:205`, input (S3)). -/
def X0 : ℝ := 8 - S.sigmaTip

/-- `D`, the distance of the tip from the origin (`author_items.tex:205`; `/home/claude/s1_tight/README.md`). -/
def D : ℝ := ‖S.Γ 0‖

/-- The turning of the tangent angle of `S₁` between the tip and `x = X`: `θ₁(X) − θ₁(0) = ∫₀^X k`
(`chart_lemma_body_v44.tex:21`, `θ₁′ = k`; used at `X = X₀` in `author_items.tex:205`, `:214`). -/
def turning (X : ℝ) : ℝ := ∫ x in (0 : ℝ)..X, S.k x

/-- Ray chart, first coordinate: `y = Re(e^{−iθ_∞} z)` (`chart_lemma_body_v44.tex:23`). -/
def rayY (z : ℂ) : ℝ := (conj S.rayDir * z).re

/-- Ray chart, second coordinate: `h = Im(e^{−iθ_∞} z)` (`chart_lemma_body_v44.tex:23`). -/
def rayH (z : ℂ) : ℝ := (conj S.rayDir * z).im

/-- The point with ray coordinates `(y, h)`: `e^{iθ_∞}(y + i h)` (inverse of `rayY`, `rayH`;
`chart_lemma_body_v44.tex:23`). -/
def rayPt (y h : ℝ) : ℂ := S.rayDir * ((y : ℂ) + (h : ℂ) * Complex.I)

/-! ### Sanity lemmas -/

theorem contDiff_T : ContDiff ℝ ∞ S.T := (contDiff_infty_iff_deriv.mp S.smooth).2

theorem differentiable_Γ : Differentiable ℝ S.Γ := S.smooth.differentiable (by simp)

theorem norm_T (x : ℝ) : ‖S.T x‖ = 1 := S.unit x

theorem norm_nu (x : ℝ) : ‖S.nu x‖ = 1 := by simp [nu, norm_T]

@[simp] theorem Psi_zero (x : ℝ) : S.Psi x 0 = S.Γ x := by simp [Psi]

@[simp] theorem T_zero : S.T 0 = -Complex.I := S.tip_tangent

/-- At the tip the normal is `e₁ = 1`. -/
@[simp] theorem nu_zero : S.nu 0 = 1 := by simp [nu]

/-- The tangent is odd up to conjugation: `T(−x) = −conj T(x)` (derivative of `sym`). -/
theorem T_neg (x : ℝ) : S.T (-x) = -conj (S.T x) := by
  have h1 : HasDerivAt (fun y => S.Γ (-y)) (-S.T (-x)) x := by
    have hg : HasDerivAt (Neg.neg : ℝ → ℝ) (-1) x := hasDerivAt_neg x
    have := HasDerivAt.scomp x (S.differentiable_Γ (-x)).hasDerivAt hg
    simpa [T, Function.comp_def] using this
  have h2 : HasDerivAt (fun y => conj (S.Γ y)) (conj (S.T x)) x := by
    have := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt x
      (S.differentiable_Γ x).hasDerivAt
    simpa [T, Function.comp_def] using this
  have h3 : (fun y => S.Γ (-y)) = fun y => conj (S.Γ y) := funext S.sym
  rw [h3] at h1
  have := h1.unique h2
  rw [← this, neg_neg]

/-- The normal is even up to conjugation: `ν(−x) = conj ν(x)`. -/
theorem nu_neg (x : ℝ) : S.nu (-x) = conj (S.nu x) := by
  simp [nu, T_neg]

/-- `Ψ` is symmetric about the real axis: `Ψ(−x, n) = conj Ψ(x, n)`. -/
theorem Psi_neg (x n : ℝ) : S.Psi (-x) n = conj (S.Psi x n) := by
  simp [Psi, nu_neg, S.sym x]

/-- The tip lies on the real axis. -/
theorem Γ_zero_im : (S.Γ 0).im = 0 := by
  have h := S.sym 0
  rw [neg_zero] at h
  have := congrArg Complex.im h
  simp only [Complex.conj_im] at this
  linarith

/-- `q(0) = 0`: at the tip the position is normal to the curve. -/
theorem q_zero : S.q 0 = 0 := by
  simp [q, Complex.inner, S.Γ_zero_im]

/-- `p(0)` is the (signed) abscissa of the tip. -/
theorem p_zero : S.p 0 = (S.Γ 0).re := by
  simp [p, Complex.inner]

/-- `|p(0)| = D`. -/
theorem abs_p_zero : |S.p 0| = S.D := by
  rw [p_zero, D]
  have h : S.Γ 0 = ((S.Γ 0).re : ℂ) := Complex.ext rfl (by simpa using S.Γ_zero_im)
  conv_rhs => rw [h]
  simp

@[simp] theorem turning_zero : S.turning 0 = 0 := by simp [turning]

theorem sigma_X0 : S.sigma S.X0 = 8 := by simp [sigma, X0]

/-- `rayPt` inverts the ray chart when `|e^{iθ_∞}| = 1`. -/
theorem rayY_rayPt (h1 : ‖S.rayDir‖ = 1) (y h : ℝ) : S.rayY (S.rayPt y h) = y := by
  have hh : conj S.rayDir * S.rayDir = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; simp
  simp [rayY, rayPt, ← mul_assoc, hh]

theorem rayH_rayPt (h1 : ‖S.rayDir‖ = 1) (y h : ℝ) : S.rayH (S.rayPt y h) = h := by
  have hh : conj S.rayDir * S.rayDir = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; simp
  simp [rayH, rayPt, ← mul_assoc, hh]

/-- The limit tangent has norm one (so `rayDir = e^{iθ_∞}` for a real `θ_∞`). -/
theorem norm_rayDir : ‖S.rayDir‖ = 1 := by
  have h := (continuous_norm.tendsto S.rayDir).comp S.rayDir_tendsto
  have h' : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 ‖S.rayDir‖) := by
    refine h.congr fun x => ?_
    simp [Function.comp, S.unit x]
  exact (tendsto_nhds_unique h' tendsto_const_nhds)

end Shrinker

end CWFlow.Hairclip
