import CWFlow.Hairclip.DefsEnergy
import CWFlow.Hairclip.LemmaO.Smoothstep

/-!
# WP-9 (Definitions II): the far field — slope variables, shell and window energies, the weights of (A) and of Lemma U

`writeup/lean_plan/PLAN.md`, WP-9. Design record: `writeup/lean_wp/WP9/DEFS2_DESIGN.md`.
Text paths are relative to `/home/claude/s1spec/writeup/`; `v44/` abbreviates `lemmaU/bulk/fix27_texts_v44/`.

Sources.

* `v44/chart_lemma_body_v44.tex:23`: the ray chart `y = Re(e^{−iθ_∞}Γ)`, `h = Im(e^{−iθ_∞}Γ)`, `f = dh/dy`,
  `U(y) = 1.3056 α y^p`, `p = 1.0246`, `z^A_k = D_y^k(f − U)`, `D_y = y d/dy`.
* `v44/lemmaS_A_v44.tex:53–62` (coordinates, weights, cutoffs, energies of (A)), `:65–69` (the variable
  `v_A = f − U(α(τ), y)` and the profile difference `d`), `:312` (the datum: (H2), (H2f) as integrals without cutoff).
* `v44/lemmaU_v44.tex:59` (`s = ln y`), `:65–70` (Definition "one frozen profile": `U₁`, `v = f − U₁`,
  `z_k = ∂_s^k v`), `:92–99` (weight, centres, energies of Lemma U).
* `v44/step3_v44_main.tex:44–47` ((H2), (H2f), (H3)).
* `step4/p2/v33/win_arb.py:4–6`, `step4/p2/v33/h2u_v33.py:4–5`: the certified integrals,
  `E_j = ∫ (28/y) (D^j(f − U))² ds` over the window, the shell `[14, 60]` and `[60, 700]`.

Conventions (see `DEFS2_DESIGN.md` §1).

* The far-field variable `y` is the **ray coordinate** of `DefsChart.IsRayChart` (as in WP-8, ambiguity A3), and
  `s = ln y`. A physical radius `r` is `r = λ y`.
* A "slope function" is a function `v : ℝ → ℝ` of `y`. Its `s`-derivatives are those of `s ↦ v(e^s)`
  (`sDer`), two-sided; the energies are interval integrals in `s`, so they read `v` only on the open `y`-interval.
* The smoothstep `S(t) = t³(10 − 15t + 6t²)` clipped to `[0, 1]` is `LemmaO.sstep` (WP-1); it is the `S` of
  `lemmaS_A_v44.tex:57` and `lemmaU_v44.tex:92` (not the `S₇` of `DefsCutoff.lean`).
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip

namespace Step3

open LemmaO (sstep sstep_nonneg sstep_le_one clamp01_of_nonpos clamp01_of_one_le)

/-! ### Constants and profiles -/

/-- `p = 1.0246`, the exponent of the slow-manifold profile on the ray (`lemmaS_A_v44.tex:55`;
`lemmaU_v44.tex:66`; `chart_lemma_body_v44.tex:23`). -/
def pExp : ℝ := 5123 / 5000
/-- The coefficient `1.3056` of `U = 1.3056 α y^p` (`lemmaS_A_v44.tex:65`; `lemmaU_v44.tex:66`). -/
def cU : ℝ := 816 / 625

theorem pExp_eq : pExp = 1.0246 := by norm_num [pExp]
theorem cU_eq : cU = 1.3056 := by norm_num [cU]

/-- `U(α, y) = 1.3056 α y^p`, the slow-manifold part of the slope on the ray, in the rescaled variable `y`
(`lemmaS_A_v44.tex:65`; `chart_lemma_body_v44.tex:23`). Real power; meant for `y > 0`. -/
def Uprof (α y : ℝ) : ℝ := cU * α * y ^ pExp

/-- **The frozen profile** `U₁(r) = 1.3056 α(τ₁) (r/λ₁)^p`, a function of the physical radius `r`
(`lemmaU_v44.tex:66`, Definition "one frozen profile"; `step3_v44_main.tex:32`). -/
def U1 (α₁ lam1 r : ℝ) : ℝ := cU * α₁ * (r / lam1) ^ pExp

/-- `U₁` in the rescaled variable at scale `λ`: `y ↦ U₁(λ y)` (`lemmaU_v44.tex:70`, `δU = U₁(yλ(τ)) − U(α(τ), y)`). -/
def U1At (α₁ lam1 lam y : ℝ) : ℝ := U1 α₁ lam1 (lam * y)

/-- At the hand-off scale `λ = λ₁` the frozen profile is `U(α(τ₁), y)`
(`lemmaS_A_v44.tex:76`: "at `τ₁`, `U(α(τ₁), y) = U₁`"). -/
theorem U1At_handoff (α₁ : ℝ) {lam1 : ℝ} (h : lam1 ≠ 0) (y : ℝ) : U1At α₁ lam1 lam1 y = Uprof α₁ y := by
  simp [U1At, U1, Uprof, mul_div_cancel_left₀ y h]

/-- The profile difference of B0, `d = v_A − w′ = α(ψ̂₃′ − 1.3056 y^p) + α² ĥ₂′`, as a function of `(α, y)`, with
`ψ̂₃′`, `ĥ₂′` evaluated at `x = y + 2.2490776515` (`lemmaS_A_v44.tex:65–69`; `step4/p2/v33/h2u_v33.py:3`). -/
def dProf (D : SlowData) (α y : ℝ) : ℝ :=
  α * (deriv D.psi3 (y + yShift) - cU * y ^ pExp) + α ^ 2 * deriv D.h2 (y + yShift)

/-! ### `s`-derivatives -/

/-- `z_j = ∂_s^j v = (y ∂_y)^j v` at `s = ln y`: the `j`-th derivative of `s ↦ v(e^s)`
(`lemmaU_v44.tex:68`; `lemmaS_A_v44.tex:61`; `chart_lemma_body_v44.tex:23`). -/
def sDer (j : ℕ) (v : ℝ → ℝ) (s : ℝ) : ℝ := iteratedDeriv j (fun s => v (Real.exp s)) s

@[simp] theorem sDer_zero (v : ℝ → ℝ) (s : ℝ) : sDer 0 v s = v (Real.exp s) := by simp [sDer]

/-- `∂_s v = y v_y` (`D_y = y d/dy`, `chart_lemma_body_v44.tex:23`). -/
theorem sDer_one {v : ℝ → ℝ} {s : ℝ} (hv : DifferentiableAt ℝ v (Real.exp s)) :
    sDer 1 v s = Real.exp s * deriv v (Real.exp s) := by
  have h := (hv.hasDerivAt.comp s (Real.hasDerivAt_exp s)).deriv
  simp only [sDer, iteratedDeriv_one]
  rw [show (fun s => v (Real.exp s)) = v ∘ Real.exp from rfl, h]; ring

/-! ### Shell and window energies with the weight `ω = 28/y` -/

/-- **The `ω`-normalised energy** of level `j` of a slope function `v` on the shell `y ∈ [y₀, y₁]`:
`∫_{ln y₀}^{ln y₁} ω (∂_s^j v)² ds`, `ω = 28/y` (`lemmaS_A_v44.tex:55, 312`;
`step4/p2/v33/win_arb.py:4`: "`E_j = int (28/y) (D^j (f − U))^2 ds`"). No cutoff.

Instances: (H2) is `shellE v j 14 60` and (H2f) is `shellE v j 60 700` for `v = f − U₁`
(`step3_v44_main.tex:44–46`); the windows of (H3) are `shellE v j y_w (1.5 y_w)` (`step3_v44_main.tex:47`). -/
def shellE (v : ℝ → ℝ) (j : ℕ) (y₀ y₁ : ℝ) : ℝ :=
  ∫ s in Real.log y₀..Real.log y₁, 28 / Real.exp s * sDer j v s ^ 2

theorem shellE_nonneg (v : ℝ → ℝ) (j : ℕ) {y₀ y₁ : ℝ} (h0 : 0 < y₀) (h : y₀ ≤ y₁) : 0 ≤ shellE v j y₀ y₁ := by
  unfold shellE
  refine intervalIntegral.integral_nonneg (Real.log_le_log h0 h) fun s _ => ?_
  exact mul_nonneg (div_nonneg (by norm_num) (Real.exp_pos s).le) (sq_nonneg _)

/-! ### The cutoff and the energies of Lemma S(A) -/

/-- The inner-ramp cutoff of (A): `η_in = S(t)`, `y = 14·2^t`, i.e. `t = ln(y/14)/ln 2`; `0` for `y ≤ 14`, `1` for
`y ≥ 28` (`lemmaS_A_v44.tex:59`). -/
def etaIn (y : ℝ) : ℝ := sstep (Real.log (y / 14) / Real.log 2)

/-- The outer-annulus cutoff of (A): `η_o = 1 − S(t)`, `y = 350·2^t`; `1` for `y ≤ 350`, `0` for `y ≥ 700`
(`lemmaS_A_v44.tex:59`). -/
def etaOut (y : ℝ) : ℝ := 1 - sstep (Real.log (y / 350) / Real.log 2)

/-- `η_A = η_in η_o` (`lemmaS_A_v44.tex:60`). -/
def etaA (y : ℝ) : ℝ := etaIn y * etaOut y

theorem sstep_of_nonpos {σ : ℝ} (h : σ ≤ 0) : sstep σ = 0 := by
  simp [sstep, clamp01_of_nonpos h, LemmaO.sPoly]

theorem sstep_of_one_le {σ : ℝ} (h : 1 ≤ σ) : sstep σ = 1 := by
  simp [sstep, clamp01_of_one_le h, LemmaO.sPoly]; norm_num

theorem logRatio_nonpos {t : ℝ} (h0 : 0 < t) (h : t ≤ 1) : Real.log t / Real.log 2 ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos h0.le h) (Real.log_pos (by norm_num)).le

theorem one_le_logRatio {t : ℝ} (h : 2 ≤ t) : 1 ≤ Real.log t / Real.log 2 := by
  rw [le_div_iff₀ (Real.log_pos (by norm_num)), one_mul]
  exact Real.log_le_log (by norm_num) h

theorem etaIn_of_le {y : ℝ} (h0 : 0 < y) (h : y ≤ 14) : etaIn y = 0 :=
  sstep_of_nonpos (logRatio_nonpos (by positivity) (by rw [div_le_one (by norm_num)]; exact h))

theorem etaIn_of_ge {y : ℝ} (h : 28 ≤ y) : etaIn y = 1 :=
  sstep_of_one_le (one_le_logRatio (by rw [le_div_iff₀ (by norm_num)]; linarith))

theorem etaOut_of_le {y : ℝ} (h0 : 0 < y) (h : y ≤ 350) : etaOut y = 1 := by
  simp [etaOut, sstep_of_nonpos (logRatio_nonpos (show 0 < y / 350 by positivity)
    (by rw [div_le_one (by norm_num)]; exact h))]

theorem etaOut_of_ge {y : ℝ} (h : 700 ≤ y) : etaOut y = 0 := by
  simp [etaOut, sstep_of_one_le (one_le_logRatio (show 2 ≤ y / 350 by
    rw [le_div_iff₀ (by norm_num)]; linarith))]

/-- `η_A = 1` on `[28, 350]` (`lemmaS_A_v44.tex:60`). -/
theorem etaA_of_mem {y : ℝ} (h : y ∈ Icc (28 : ℝ) 350) : etaA y = 1 := by
  simp [etaA, etaIn_of_ge h.1, etaOut_of_le (by linarith [h.1]) h.2]

theorem etaA_nonneg (y : ℝ) : 0 ≤ etaA y :=
  mul_nonneg (sstep_nonneg _) (sub_nonneg.mpr (sstep_le_one _))

theorem etaA_le_one (y : ℝ) : etaA y ≤ 1 :=
  mul_le_one₀ (sstep_le_one _) (sub_nonneg.mpr (sstep_le_one _)) (sub_le_self _ (sstep_nonneg _))

/-- **The energies of (A)**: `E^A_j = ∫ ω η_A² (z^A_j)² ds` over `y ∈ [14, 700]`, `z^A_j = ∂_s^j v_A`
(`lemmaS_A_v44.tex:61`; `lemmaU_v44.tex:99`). The argument is the slope function `v_A = f − U(α(τ), ·)`. -/
def energyA (vA : ℝ → ℝ) (j : ℕ) : ℝ :=
  ∫ s in Real.log 14..Real.log 700, 28 / Real.exp s * etaA (Real.exp s) ^ 2 * sDer j vA s ^ 2

theorem energyA_nonneg (vA : ℝ → ℝ) (j : ℕ) : 0 ≤ energyA vA j := by
  unfold energyA
  refine intervalIntegral.integral_nonneg (Real.log_le_log (by norm_num) (by norm_num)) fun s _ => ?_
  exact mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (Real.exp_pos s).le) (sq_nonneg _)) (sq_nonneg _)

/-! ### The weight and the energies of Lemma U -/

/-- `ℓ₁ = ln 1.5` (`lemmaU_v44.tex:93`). -/
def ell1 : ℝ := Real.log (3 / 2)

/-- The window profile `W(σ) = (e^{−μ(σ + a_W)} + 1 + e^{ν(σ − ℓ₁ − a_W)})⁻¹`, `(μ, ν, a_W) = (4, 4, 3/10)`
(`lemmaU_v44.tex:93`). Not the weight `wW` of `E_I`. -/
def WU (σ : ℝ) : ℝ :=
  (Real.exp (-(4 * (σ + 3 / 10))) + 1 + Real.exp (4 * (σ - ell1 - 3 / 10)))⁻¹

/-- `g = 361147` (`lemmaU_v44.tex:94`). -/
def gU : ℝ := 361147
/-- `D(s) = 1 + g e^{−4s}` (`lemmaU_v44.tex:94`). -/
def DU (s : ℝ) : ℝ := 1 + gU * Real.exp (-(4 * s))
/-- `K_b = 10⁻³` (`lemmaU_v44.tex:94`). -/
def Kb : ℝ := 1 / 1000
/-- `φ(s) = exp(K_b e^{−s})` (`lemmaU_v44.tex:94`). -/
def phiU (s : ℝ) : ℝ := Real.exp (Kb * Real.exp (-s))

/-- The inner cutoff of Lemma U, fixed in `s`: `η = S(ln(y/28)/ln 2)`; `0` for `y ≤ 28`, `1` for `y ≥ 56`
(`lemmaU_v44.tex:95`). -/
def etaU (y : ℝ) : ℝ := sstep (Real.log (y / 28) / Real.log 2)

/-- `r_χ = 253 = 379.5/1.5` (`lemmaU_v44.tex:95`). -/
def rChi : ℝ := 253

theorem rChi_mul : (3 / 2 : ℝ) * rChi = 379.5 := by norm_num [rChi]

/-- The outer cutoff of Lemma U, fixed in the physical radius `r`: `χ = 1 − S(t)`, `t = ln(r/(r_χ λ₁))/ℓ₁`;
`1` for `r ≤ r_χ λ₁`, `0` for `r ≥ 379.5 λ₁` (`lemmaU_v44.tex:95`). -/
def chiU (lam1 r : ℝ) : ℝ := 1 - sstep (Real.log (r / (rChi * lam1)) / ell1)

theorem ell1_pos : 0 < ell1 := Real.log_pos (by norm_num)

theorem etaU_of_le {y : ℝ} (h0 : 0 < y) (h : y ≤ 28) : etaU y = 0 :=
  sstep_of_nonpos (logRatio_nonpos (by positivity) (by rw [div_le_one (by norm_num)]; exact h))

theorem etaU_of_ge {y : ℝ} (h : 56 ≤ y) : etaU y = 1 :=
  sstep_of_one_le (one_le_logRatio (by rw [le_div_iff₀ (by norm_num)]; linarith))

theorem chiU_of_le {lam1 r : ℝ} (hl : 0 < lam1) (h0 : 0 < r) (h : r ≤ rChi * lam1) : chiU lam1 r = 1 := by
  have hpos : 0 < rChi * lam1 := mul_pos (by norm_num [rChi]) hl
  have : Real.log (r / (rChi * lam1)) / ell1 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos (div_pos h0 hpos).le ((div_le_one hpos).mpr h)) ell1_pos.le
  simp [chiU, sstep_of_nonpos this]

theorem chiU_of_ge {lam1 r : ℝ} (hl : 0 < lam1) (h : 379.5 * lam1 ≤ r) : chiU lam1 r = 0 := by
  have hpos : 0 < rChi * lam1 := mul_pos (by norm_num [rChi]) hl
  have h32 : (3 / 2 : ℝ) ≤ r / (rChi * lam1) := by
    rw [le_div_iff₀ hpos]; have := rChi_mul; nlinarith
  have : 1 ≤ Real.log (r / (rChi * lam1)) / ell1 := by
    rw [le_div_iff₀ ell1_pos, one_mul]; exact Real.log_le_log (by norm_num) h32
  simp [chiU, sstep_of_one_le this]

theorem WU_pos (σ : ℝ) : 0 < WU σ := by
  unfold WU; positivity

theorem WU_le_one (σ : ℝ) : WU σ ≤ 1 := by
  unfold WU
  exact inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (-(4 * (σ + 3 / 10))), Real.exp_pos (4 * (σ - ell1 - 3 / 10))])

/-- `W` is symmetric about `σ = ℓ₁/2` (`lemmaU_v44.tex:93`). -/
theorem WU_symm (σ : ℝ) : WU (ell1 - σ) = WU σ := by
  unfold WU
  have e1 : -(4 * (ell1 - σ + 3 / 10)) = 4 * (σ - ell1 - 3 / 10) := by ring
  have e2 : 4 * (ell1 - σ - ell1 - 3 / 10) = -(4 * (σ + 3 / 10)) := by ring
  rw [e1, e2]; ring_nf

/-- **The weight of Lemma U** for the centre `ρ` (a physical radius) at scale `λ = λ(τ)`:
`Ψ_ρ(s, τ) = η²(s) χ²(s + ln λ) W(s − s_ρ) D(s) φ(s)`, `s_ρ = ln(ρ/λ)` (`lemmaU_v44.tex:96–97`).
`χ` is evaluated at the physical radius `r = λ e^s`. -/
def PsiU (lam1 lam ρ s : ℝ) : ℝ :=
  etaU (Real.exp s) ^ 2 * chiU lam1 (lam * Real.exp s) ^ 2 * WU (s - Real.log (ρ / lam)) * DU s * phiU s

theorem PsiU_nonneg (lam1 lam ρ s : ℝ) : 0 ≤ PsiU lam1 lam ρ s := by
  unfold PsiU DU phiU gU
  have := (WU_pos (s - Real.log (ρ / lam))).le
  positivity

/-- **The energies of Lemma U**: `𝔈^ρ_j(τ) = ∫ Ψ_ρ z_j² ds`, `z_j = ∂_s^j v`, `v = f − U₁`
(`lemmaU_v44.tex:98`). The support of `Ψ_ρ` is in `{y ≥ 28, r ≤ 379.5 λ₁}` (`lemmaU_v44.tex:102`), so the integral
is taken over `s ∈ [ln 28, ln(379.5 λ₁/λ)]`. -/
def energyU (lam1 lam ρ : ℝ) (v : ℝ → ℝ) (j : ℕ) : ℝ :=
  ∫ s in Real.log 28..Real.log (379.5 * lam1 / lam), PsiU lam1 lam ρ s * sDer j v s ^ 2

/-- A centre `ρ ∈ (0, r_χ λ₁]` is **launched** at time `τ`: `τ_ρ ≤ τ`, where `τ_ρ = τ₁` if `ρ ≥ 56 λ₁` (present
centres) and otherwise `ρ = 56 λ(τ_ρ)` (late centres) (`lemmaU_v44.tex:96`). `lam` is the scale path `τ ↦ λ(τ)`. -/
def Launched (lam1 : ℝ) (lam : ℝ → ℝ) (τ₁ τ ρ : ℝ) : Prop :=
  0 < ρ ∧ ρ ≤ rChi * lam1 ∧ (56 * lam1 ≤ ρ ∨ ∃ τρ ∈ Icc τ₁ τ, ρ = 56 * lam τρ)

/-- Present centres are launched at every time. -/
theorem Launched.of_present {lam1 : ℝ} {lam : ℝ → ℝ} {τ₁ τ ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ rChi * lam1)
    (h : 56 * lam1 ≤ ρ) : Launched lam1 lam τ₁ τ ρ := ⟨h0, h1, Or.inl h⟩

theorem Launched.mono {lam1 : ℝ} {lam : ℝ → ℝ} {τ₁ τ τ' ρ : ℝ} (h : Launched lam1 lam τ₁ τ ρ) (hτ : τ ≤ τ') :
    Launched lam1 lam τ₁ τ' ρ := by
  obtain ⟨h0, h1, h2 | ⟨τρ, hρ, e⟩⟩ := h
  · exact ⟨h0, h1, Or.inl h2⟩
  · exact ⟨h0, h1, Or.inr ⟨τρ, ⟨hρ.1, hρ.2.trans hτ⟩, e⟩⟩

end Step3

end CWFlow.Hairclip
