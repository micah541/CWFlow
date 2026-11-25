import CWFlow.Hairclip.Prelude

/-!
# Lemma O: definitions (WP-1)

All objects of Lemma O as Lean `def`s, with no proofs. Source: `writeup/lemmaO/lemmaO.tex` (v1) and
`writeup/lemmaO/lemmaO_v2.tex` (v2: cylinder `[-X, X]`), with the sharper `κ` of `lemmaO_v3.tex` §1(a) =
`lemmaO_v32/lemmaO_v32.tex` l.11. The constants are exactly those evaluated by
`lemmaO_v32/lemmaO_v32_interval.py`, function `consts` (the certified numbers that WP-5 checks).
Line references `l.N` are to `lemmaO.tex` unless marked `v2`.

* coefficients `a, b, a', b', c₁, …, c₄` and their sups (l.18, l.44–51);
* the quintic smoothstep `S` and the cutoffs `ζ_{ρ,ω}`, `ζ_p, ζ_q, ζ_E` (l.63–67, v2 l.12–16);
* derivatives on the closed cylinder, the graph operator `G`, the graph CDF and hypotheses (A), (I) (l.16–27);
* the constants `Λ₁`, `f`, `Y_c`, `C₀ … C₃`, `t_j^*` (l.84–113, l.147, (consts) l.155–161; v2 l.20–34, l.47).

Faithfulness notes: `writeup/lean_wp/WP1/WP1_REPORT.md`.
-/

open Set Real MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.LemmaO

/-! ## Coefficients (l.18, Lemma 1 l.44–51). `s = 1 + p²`. -/

/-- `a(p) = (1+p²)⁻²` (l.18). -/
def coefA (p : ℝ) : ℝ := ((1 + p ^ 2) ^ 2)⁻¹
/-- `b(p) = −3p(1+p²)⁻³` (l.18). -/
def coefB (p : ℝ) : ℝ := -3 * p * ((1 + p ^ 2) ^ 3)⁻¹
/-- `a′ = −4ps⁻³` (l.47). -/
def coefA1 (p : ℝ) : ℝ := -4 * p * ((1 + p ^ 2) ^ 3)⁻¹
/-- `a″ = −4(1−5p²)s⁻⁴` (used in `c₃ = a″ + 5b′`, l.49). -/
def coefA2 (p : ℝ) : ℝ := -4 * (1 - 5 * p ^ 2) * ((1 + p ^ 2) ^ 4)⁻¹
/-- `b′ = −3(1−5p²)s⁻⁴` (l.47). -/
def coefB1 (p : ℝ) : ℝ := -3 * (1 - 5 * p ^ 2) * ((1 + p ^ 2) ^ 4)⁻¹
/-- `c₁ = 2a′ + 2b = −14ps⁻³` (l.47). -/
def coefC1 (p : ℝ) : ℝ := -14 * p * ((1 + p ^ 2) ^ 3)⁻¹
/-- `c₂ = a′ + 2b = −10ps⁻³` (l.47). -/
def coefC2 (p : ℝ) : ℝ := -10 * p * ((1 + p ^ 2) ^ 3)⁻¹
/-- `c₃ = a″ + 5b′ = 19(5p²−1)s⁻⁴` (l.49). -/
def coefC3 (p : ℝ) : ℝ := 19 * (5 * p ^ 2 - 1) * ((1 + p ^ 2) ^ 4)⁻¹
/-- `c₄ = b″ = −18p(5p²−3)s⁻⁵` (l.49). -/
def coefC4 (p : ℝ) : ℝ := -18 * p * (5 * p ^ 2 - 3) * ((1 + p ^ 2) ^ 5)⁻¹

/-- `r = (16/17)³` (l.45). -/
def rr : ℝ := (16 / 17) ^ 3
/-- `a_min = (17/16)⁻² = (16/17)²` (l.45). -/
def aMin : ℝ := (16 / 17) ^ 2
/-- `A₁ = sup|a′| = r` (l.51). -/
def A1 : ℝ := rr
/-- `B₀ = sup|b| = ¾ r` (l.51). -/
def B0 : ℝ := 3 / 4 * rr
/-- `B₁ = sup|b′| = 3` (l.51). -/
def B1 : ℝ := 3
/-- `C₁′ = sup|c₁| = 7/2 r` (l.51; primed in v2 l.34). -/
def CC1 : ℝ := 7 / 2 * rr
/-- `C₂′ = sup|c₂| = 5/2 r` (l.51). -/
def CC2 : ℝ := 5 / 2 * rr
/-- `C₃′ = 19` (l.51). -/
def CC3 : ℝ := 19
/-- `C₄′ = 27/2` (l.51, an upper bound). -/
def CC4 : ℝ := 27 / 2

/-! ## Smoothstep and cutoffs (l.63–67) -/

/-- `S(σ) = 10σ³ − 15σ⁴ + 6σ⁵` on `[0,1]` (l.63). -/
def sPoly (σ : ℝ) : ℝ := 10 * σ ^ 3 - 15 * σ ^ 4 + 6 * σ ^ 5
/-- `S′` on `[0,1]`: `30σ²(1−σ)²`. -/
def sPoly1 (σ : ℝ) : ℝ := 30 * σ ^ 2 * (1 - σ) ^ 2
/-- `S″` on `[0,1]`: `60σ(1−σ)(1−2σ)`. -/
def sPoly2 (σ : ℝ) : ℝ := 60 * σ * (1 - σ) * (1 - 2 * σ)
/-- Projection of `ℝ` onto `[0,1]`. -/
def clamp01 (σ : ℝ) : ℝ := max 0 (min σ 1)
/-- The smoothstep on `ℝ`: `S` on `[0,1]`, `0` for `σ ≤ 0`, `1` for `σ ≥ 1` (l.63). -/
def sstep (σ : ℝ) : ℝ := sPoly (clamp01 σ)
/-- Its derivative on `ℝ` (proved in `Smoothstep.lean`). -/
def sstep1 (σ : ℝ) : ℝ := sPoly1 (clamp01 σ)
/-- Its second derivative on `ℝ` (proved in `Smoothstep.lean`). -/
def sstep2 (σ : ℝ) : ℝ := sPoly2 (clamp01 σ)

/-- `S₁ = max S′ = 15/8` (l.63). -/
def S1 : ℝ := 15 / 8
/-- `S₂ = max |S″| = 10/√3` (l.63). -/
def S2 : ℝ := 10 / √3
/-- `S₁₁ = ∫₀¹ S′² = 10/7` (l.63, l.136). -/
def S11 : ℝ := 10 / 7

/-- `ζ_{ρ,ω}(x) = S((ρ + ω − |x|)/ω)` (l.63); here `wd = ω` (`ω` is a reserved token). -/
def cutoff (ρ wd x : ℝ) : ℝ := sstep ((ρ + wd - |x|) / wd)
/-- Its derivative: `−sign(x) S′((ρ+ω−|x|)/ω)/ω` (sign at `x = 0` irrelevant: `S′ = 0` there when `ρ > 0`) (proved in `Smoothstep.lean` for `ρ > 0`, `wd > 0`). -/
def cutoff1 (ρ wd x : ℝ) : ℝ :=
  (if 0 ≤ x then -1 else 1) * sstep1 ((ρ + wd - |x|) / wd) / wd
/-- Its second derivative: `S″((ρ+ω−|x|)/ω)/ω²`. -/
def cutoff2 (ρ wd x : ℝ) : ℝ := sstep2 ((ρ + wd - |x|) / wd) / wd ^ 2

/-- `w_E = X − 1 − 2w` (v2 l.12; v1 `1 − 2w` is `X = 2`, l.65). -/
def wE (X w : ℝ) : ℝ := X - 1 - 2 * w
/-- `ζ_p = ζ_{1,w}` (l.65). -/
def zetaP (w : ℝ) : ℝ → ℝ := cutoff 1 w
/-- `ζ_q = ζ_{1+w,w}` (l.65). -/
def zetaQ (w : ℝ) : ℝ → ℝ := cutoff (1 + w) w
/-- `ζ = ζ_E = ζ_{1+2w, w_E}` (l.65, v2 l.14). -/
def zetaE (X w : ℝ) : ℝ → ℝ := cutoff (1 + 2 * w) (wE X w)

/-! ## The graph equation and hypotheses (l.16–27) -/

/-- `∂ₓᵏ h(t, x)`: the `k`-th derivative of `h(t, ·)` on the closed interval `[-X, X]` (`h` is smooth up to the
boundary, l.16; `h` is a function of `(t, x)`). -/
def dx (X : ℝ) (h : ℝ × ℝ → ℝ) (k : ℕ) (t x : ℝ) : ℝ :=
  iteratedDerivWithin k (fun y => h (t, y)) (Icc (-X) X) x

/-- `∂ₜ h(t, x)`, the derivative of `h(·, x)` on the closed interval `[0, t₁]`. -/
def dt (t₁ : ℝ) (h : ℝ × ℝ → ℝ) (t x : ℝ) : ℝ :=
  derivWithin (fun s => h (s, x)) (Icc 0 t₁) t

/-- `G(h) = a(h_x) h_xxx + b(h_x) h_xx²` (l.18). -/
def Gop (X : ℝ) (h : ℝ × ℝ → ℝ) (t x : ℝ) : ℝ :=
  coefA (dx X h 1 t x) * dx X h 3 t x + coefB (dx X h 1 t x) * dx X h 2 t x ^ 2

/-- `h` is smooth on `[0, t₁] × [-X, X]` and solves `h_t = −∂ₓ G(h)` there (l.16–19; v2 l.12). -/
structure GraphCDF (X t₁ : ℝ) (h : ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ h (Icc 0 t₁ ×ˢ Icc (-X) X)
  eqn : ∀ t ∈ Icc 0 t₁, ∀ x ∈ Icc (-X) X,
    dt t₁ h t x = -derivWithin (fun y => Gop X h t y) (Icc (-X) X) x

/-- Hypothesis (A) (l.25): for all `t ∈ [0, t₁]`, `|h_x| ≤ ¼`, `|h_xx| ≤ K₂` on `[-X, X]`, `∫ h_xxx² ≤ K₃²`. -/
structure HypA (X t₁ K₂ K₃ : ℝ) (h : ℝ × ℝ → ℝ) : Prop where
  slope : ∀ t ∈ Icc 0 t₁, ∀ x ∈ Icc (-X) X, |dx X h 1 t x| ≤ 1 / 4
  curv : ∀ t ∈ Icc 0 t₁, ∀ x ∈ Icc (-X) X, |dx X h 2 t x| ≤ K₂
  l2 : ∀ t ∈ Icc 0 t₁, ∫ x in (-X)..X, dx X h 3 t x ^ 2 ≤ K₃ ^ 2

/-- Hypothesis (I) (l.26): `|h₀^{(j)}| ≤ M` on `[-X, X]` for `1 ≤ j ≤ 4`, and `∫ (h₀^{(5)})² ≤ M²`. -/
structure HypI (X M : ℝ) (h : ℝ × ℝ → ℝ) : Prop where
  jets : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ x ∈ Icc (-X) X, |dx X h j 0 x| ≤ M
  fifth : ∫ x in (-X)..X, dx X h 5 0 x ^ 2 ≤ M ^ 2

/-! ## Constants (v2 l.12–34 with κ of v3 §1(a); script `consts`) -/

/-- The data `(X, M, K₂, K₃)` and the cutoff width `w`. -/
structure Params where
  X : ℝ
  M : ℝ
  K2 : ℝ
  K3 : ℝ
  w : ℝ

namespace Params

variable (P : Params)

/-- Admissible data: `X > 1`, `0 < w < (X−1)/2` (v2 l.12), `K₃ ≥ 0` (a norm bound, l.25). -/
def Admissible : Prop := 1 < P.X ∧ 0 < P.w ∧ 2 * P.w < P.X - 1 ∧ 0 ≤ P.K3

/-- `λ = √(2X) = |I₀|^{1/2}` (v2 l.12). -/
def lam : ℝ := √(2 * P.X)
/-- `Z = S₁/w_E` (l.67). -/
def Z : ℝ := S1 / wE P.X P.w
/-- `Z₂ = S₂/w_E²` (l.67). -/
def Z2 : ℝ := S2 / wE P.X P.w ^ 2
/-- `m = 2w_E` (l.67). -/
def m : ℝ := 2 * wE P.X P.w
/-- `q = 12Z² + 4Z₂` (l.67). -/
def q : ℝ := 12 * P.Z ^ 2 + 4 * P.Z2
/-- `Z_p = Z_q = S₁/w` (l.67). -/
def Zq : ℝ := S1 / P.w
/-- `κ = K₃ + min(√(2X) M, K₃)` (v3 §1(a) = v3.2 l.11; v2 l.21 had `K₃ + λM`, v1 l.40 `K₃ + 2M`). -/
def kappa : ℝ := P.K3 + min (P.lam * P.M) P.K3
/-- `p₁ = ¼ + M` (l.40). -/
def p1 : ℝ := 1 / 4 + P.M
/-- `k₂ = K₂ + M` (l.40). -/
def k2 : ℝ := P.K2 + P.M
/-- `Γ = K₃ + λB₀K₂²` (v2 l.24; v1 l.40 with `λ = 2`). -/
def Gam : ℝ := P.K3 + P.lam * B0 * P.K2 ^ 2
/-- `ρ₀ = M(1 + C₂′K₂) + B₁K₂³` (l.86, v2 l.26). -/
def rho0 : ℝ := P.M * (1 + CC2 * P.K2) + B1 * P.K2 ^ 3
/-- `β₁` (v2 l.27). -/
def beta1 : ℝ :=
  4 * P.Z * P.k2 * √P.m + P.lam * A1 * P.K2 * P.k2 + 2 * P.Z * A1 * P.K2 * P.p1 * √P.m
    + P.lam * CC2 * P.K2 * P.k2 + 2 * P.Z * P.p1 * CC2 * P.K2 * √P.m
/-- `γ₁` (v2 l.28). -/
def gamma1 : ℝ :=
  2 * (P.Z ^ 2 + P.Z2) * P.p1 * √P.m * P.kappa + 2 * P.X * P.k2 * P.rho0 + 2 * P.Z * P.p1 * P.rho0 * P.m
/-- `Λ₁ = β₁²/(2a_min) + 2γ₁` (l.86, v2 l.26). -/
def Lam1 : ℝ := P.beta1 ^ 2 / (2 * aMin) + 2 * P.gamma1

/-- `Ȳ(u) = 2ZK + K^{1/2}u²`, `K = κ` (l.109). -/
def Ybar (u : ℝ) : ℝ := 2 * P.Z * P.kappa + √P.kappa * u ^ 2
/-- `ω̄(u) = K^{3/2}[(3ZK)^{1/2} + K^{1/4}u]` (l.109). -/
def omBar (u : ℝ) : ℝ := P.kappa * √P.kappa * (√(3 * P.Z * P.kappa) + √(√P.kappa) * u)
/-- `ν₀` (v2 l.32; v1 l.110 at `λ = 2`). -/
def nu0 : ℝ :=
  P.M + CC1 * P.K2 * (P.lam * P.M) + 2 * CC2 * P.lam * P.M ^ 2
    + CC3 * P.K2 ^ 2 * (P.lam * P.M + P.kappa) + P.lam * CC4 * P.K2 ^ 4
/-- `ν̄(u) = ν₀ + C₁′K₂Ȳ(u) + 2C₂′ω̄(u)` (l.110). -/
def nuBar (u : ℝ) : ℝ := P.nu0 + CC1 * P.K2 * P.Ybar u + 2 * CC2 * P.omBar u
/-- `f(u) = −a_min u⁸ + (8ZȲ(u) + qK)u⁴ + (u⁴ + 8ZȲ(u) + qK)ν̄(u)` (l.111). -/
def fPoly (u : ℝ) : ℝ :=
  -aMin * u ^ 8 + (8 * P.Z * P.Ybar u + P.q * P.kappa) * u ^ 4
    + (u ^ 4 + 8 * P.Z * P.Ybar u + P.q * P.kappa) * P.nuBar u

/-- `Cs` bounds `C_* = 2 max_{u ≥ 0} f(u)` from above (l.113). Every constant below is nondecreasing in `Cs`,
so statements for every such `Cs` are equivalent to the statements with `Cs = C_*`. -/
def CsBound (Cs : ℝ) : Prop := ∀ u : ℝ, 0 ≤ u → P.fPoly u ≤ Cs / 2

/-- `Y_c = 2Z_q√Λ₁ + (Λ₁C_*)^{1/4}` (l.147). -/
def Yc (Cs : ℝ) : ℝ := 2 * P.Zq * √P.Lam1 + √(√(P.Lam1 * Cs))
/-- `ℓ = 2 + 2w` (v2 l.24). -/
def ell : ℝ := 2 + 2 * P.w
/-- `C₁ = (min{√Λ₁(Y_c + Z_q√Λ₁), Λ₁/ℓ + 2√Λ₁Y_c})^{1/2}` (v2 l.21; first alternative = l.158). -/
def C1 (Cs : ℝ) : ℝ :=
  √(min (√P.Lam1 * (P.Yc Cs + P.Zq * √P.Lam1)) (P.Lam1 / P.ell + 2 * √P.Lam1 * P.Yc Cs))
/-- `C₂ = (min{Y_c(√C_* + Z_pY_c), Y_c²/ℓ + 2Y_c√C_*})^{1/2}` (v2 l.22; first alternative = l.159). -/
def C2 (Cs : ℝ) : ℝ :=
  √(min (P.Yc Cs * (√Cs + P.Zq * P.Yc Cs)) (P.Yc Cs ^ 2 / P.ell + 2 * P.Yc Cs * √Cs))
/-- `C₃ = C_*` (l.159). -/
def C3 (_ : Params) (Cs : ℝ) : ℝ := Cs
/-- `C₀ = √(2+w)√Λ₁ + ½√(2S₁₁/w) Γ √t₁` (l.157, v2 l.24). -/
def C0 (t₁ : ℝ) : ℝ := √(2 + P.w) * √P.Lam1 + 1 / 2 * √(2 * S11 / P.w) * P.Gam * √t₁

/-- `t₁^* = (fM/C₁)²` (v2 l.47; slack factor `fs`). -/
def tstar1 (fs Cs : ℝ) : ℝ := (fs * P.M / P.C1 Cs) ^ 2
/-- `t₂^* = (fM/C₂)²` (v2 l.47). -/
def tstar2 (fs Cs : ℝ) : ℝ := (fs * P.M / P.C2 Cs) ^ 2
/-- `t₃^* = (√2 fM)²/C₃` (v2 l.47). -/
def tstar3 (fs Cs : ℝ) : ℝ := 2 * (fs * P.M) ^ 2 / P.C3 Cs
/-- `t^* = min(t₁^*, t₂^*, t₃^*)` (v3.2 l.16). -/
def tstar (fs Cs : ℝ) : ℝ := min (P.tstar1 fs Cs) (min (P.tstar2 fs Cs) (P.tstar3 fs Cs))

end Params

end CWFlow.Hairclip.LemmaO
