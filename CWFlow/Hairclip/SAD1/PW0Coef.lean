import CWFlow.Hairclip.SAD1.PW0Gen
import CWFlow.Hairclip.SAD1.EnergyIdT
import CWFlow.Hairclip.SAD1.HypT

/-!
# D1_PW0 (U3): the coefficient jets `A_i^{(r)}` of (A) at interior points, and their box bounds

Records `writeup/lean_wp/D1_PW0/`. New file. Design `WP23a_DESIGN/DESIGN_D1.md` §2.3; chain
`C/base_ibp/rigor/weights_exact.py` (`build_At_sym`, `ab_honest`): with `V_k = ∂_s^k V`, `V = f(τ, e^s)`, `U = U(α, e^s)`,

* `A₂ = 𝔞(V)`, `A₂′ = 𝔞′V₁`, `A₂″ = 𝔞″V₁² + 𝔞′V₂`;
* `A₁ = −𝔞 + 𝔟(V₁ + pU)`, `A₁′ = −𝔞′V₁ + 𝔟′V₁(V₁ + pU) + 𝔟(V₂ + p²U)`;
* `A₀ = Δ̄𝔞·(p² − p)U + Δ̄𝔟·p²U²` with `Δ̄𝔞 = ∫₀¹ 𝔞′(W_θ)`, `W_θ = U + θ(V − U)`, and its first two derivatives by
  differentiation under `∫₀¹` (`GA0..2`, `GB0..2`).

The box hypotheses `|V| ≤ M₀`, `|V₁| ≤ M₁` (`|f| ≤ M₀`, `|y f_y| ≤ M₁`; the latter through `abs_V1_le`, which also
covers the points `y > Ymax` where `f = f_y = 0`), `|U| ≤ U_m ≤ M₀`, `pU_m ≤ M₁` and the sups `a k ≥ |𝔞^{(k)}|`,
`b k ≥ |𝔟^{(k)}|` on `|q| ≤ M₀` give `|A_i^{(r)}| ≤ Ab_{ir} (+ At_{ir} |z₂|)` with the chain's formulas
(`Ab20 … At22`, `coef_bounds`); `V₂ = z₂ + p²U` (`Vk_eq`). Also `𝔞(V) ≥ (1 + M₀²)⁻²`.
-/

open Set Real MeasureTheory intervalIntegral Filter Topology
open scoped ContDiff Interval

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.PW0

open LemmaO (coefA coefB coefA1 coefA2 coefB1 coefC4 hasDerivAt_coefA hasDerivAt_coefB hasDerivAt_coefA1
  hasDerivAt_coefB1)

local notation "lo" => Real.log 14
local notation "hi" => Real.log 700

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}

/-! ### The jets of `V` -/

/-- `V_k = ∂_s^k V`, `V(s) = f(τ, e^s)`. -/
def Vk (B : BSData) (τ : ℝ) (k : ℕ) : ℝ → ℝ := iteratedDeriv k (Vsl B τ)

theorem Vk_hasDerivAt (h : SAReg B τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') (k : ℕ) {s : ℝ} (hs : s ∈ Ioo lo hi) :
    HasDerivAt (Vk B τ k) (Vk B τ (k + 1) s) s :=
  hasDerivAt_iteratedDeriv_of_Icc (Vsl_smooth_IccR h hτ) k hs

theorem Vk_zero (B : BSData) (τ s : ℝ) : Vk B τ 0 s = Vsl B τ s := by simp [Vk]

theorem Vsl_eq_add (B : BSData) (τ : ℝ) : Vsl B τ = usl B τ + Usl B τ := by
  funext s; simp only [Vsl, usl, Usl, BSData.vA, Pi.add_apply]; ring

theorem iteratedDeriv_Usl (B : BSData) (τ : ℝ) :
    ∀ k : ℕ, ∀ s : ℝ, iteratedDeriv k (Usl B τ) s = pExp ^ k * Usl B τ s
  | 0, s => by simp
  | (k + 1), s => by
    have e : iteratedDeriv k (Usl B τ) = fun x => pExp ^ k * Usl B τ x := funext (iteratedDeriv_Usl B τ k)
    rw [iteratedDeriv_succ, e, ((hasDerivAt_Usl B τ s).const_mul (pExp ^ k)).deriv]; ring

/-- `V_k = z_k + p^k U` at interior points. -/
theorem Vk_eq (h : SAReg B τ') (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') (k : ℕ) {s : ℝ}
    (hs : s ∈ Ioo lo hi) : Vk B τ k s = zJ B τ' τ k s + pExp ^ k * Usl B τ s := by
  have hu : ContDiffAt ℝ k (usl B τ) s :=
    ((slice_smoothR h hτ).contDiffAt (Icc_mem_nhds hs.1 hs.2)).of_le (by exact_mod_cast le_top)
  have hU : ContDiffAt ℝ k (Usl B τ) s := ((Usl_contDiff B τ).contDiffAt).of_le (by exact_mod_cast le_top)
  unfold Vk
  rw [Vsl_eq_add, iteratedDeriv_add hu hU, iteratedDeriv_Usl]
  have e : iteratedDeriv k (usl B τ) s = sDer k (B.vA τ) s := rfl
  rw [e, zeta_eqR h hlt hτ k hs]; rfl

/-! ### The box gives `|V| ≤ M₀`, `|V₁| ≤ M₁` -/

theorem exp_mem_of {s : ℝ} (hs : s ∈ Ioo lo hi) : Real.exp s ∈ Ioo (14 : ℝ) 700 := by
  have h1 := Real.exp_lt_exp.2 hs.1; have h2 := Real.exp_lt_exp.2 hs.2
  rw [Real.exp_log (by norm_num)] at h1 h2; exact ⟨h1, h2⟩

theorem abs_V0_le {M0 M1 Z0 Z1 τ s : ℝ} (hb : BoxAt B M0 M1 Z0 Z1 τ (Real.exp s)) : |Vk B τ 0 s| ≤ M0 := by
  rw [Vk_zero]; exact hb.1

/-- **`|V₁| ≤ M₁` from the box** (`|y f_y| ≤ M₁`): for `y ≤ Ymax` the within-derivative is the derivative; for
`y > Ymax`, `f = 0` near `y`. -/
theorem abs_V1_le (h : SAReg B τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') {s : ℝ} (hs : s ∈ Ioo lo hi)
    {M0 M1 Z0 Z1 : ℝ} (hb : BoxAt B M0 M1 Z0 Z1 τ (Real.exp s)) (hM1 : 0 ≤ M1) : |Vk B τ 1 s| ≤ M1 := by
  have hy := exp_mem_of hs
  set y := Real.exp s with hydef
  have hy0 : 0 < y := Real.exp_pos s
  have hVd : DifferentiableAt ℝ (Vsl B τ) s :=
    ((Vsl_smooth_IccR h hτ).contDiffAt (Icc_mem_nhds hs.1 hs.2)).differentiableAt (by simp)
  -- `f = V ∘ log` near `y`
  have hfe : B.f τ =ᶠ[𝓝 y] fun y' => Vsl B τ (Real.log y') :=
    Filter.eventually_of_mem (Ioi_mem_nhds hy0) fun y' hy' => by
      simp only [Vsl, Real.exp_log (mem_Ioi.1 hy')]
  have hlog : Real.log y = s := Real.log_exp s
  have hfd : DifferentiableAt ℝ (B.f τ) y := by
    have : DifferentiableAt ℝ (fun y' => Vsl B τ (Real.log y')) y :=
      (hlog ▸ hVd).comp y (Real.differentiableAt_log hy0.ne')
    exact this.congr_of_eventuallyEq hfe
  have hV1 : Vk B τ 1 s = deriv (B.f τ) y * y := by
    rw [Vk, iteratedDeriv_one]
    have : HasDerivAt (fun x => B.f τ (Real.exp x)) (deriv (B.f τ) y * Real.exp s) s :=
      hfd.hasDerivAt.comp s (Real.hasDerivAt_exp s)
    exact this.deriv
  have hbD := hb.2.1
  simp only [BSData.fD, slopeD] at hbD
  rcases le_or_gt y (B.Ymax τ) with hle | hgt
  · have hU : UniqueDiffWithinAt ℝ (Icc yG0 (B.Ymax τ)) y := by
      have h14 : yG0 < B.Ymax τ := by unfold yG0; linarith [hy.1]
      exact uniqueDiffOn_Icc h14 y ⟨by unfold yG0; linarith [hy.1], hle⟩
    have hf' : B.f τ = slopeOf (B.Ymax τ) fun y => B.h (τ, y) := rfl
    rw [← hf', hfd.derivWithin hU] at hbD
    rw [hV1, mul_comm]; exact hbD
  · have hz : B.f τ =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun y' hy' => by
        show slopeOf (B.Ymax τ) (fun y => B.h (τ, y)) y' = 0
        unfold slopeOf
        apply derivWithin_zero_of_notMem_closure
        rw [closure_Icc]
        exact fun hm => absurd hm.2 (not_le.2 (mem_Ioi.1 hy'))
    rw [hV1, hz.deriv_eq, deriv_const, zero_mul, abs_zero]; exact hM1

/-! ### `aJ` at interior points is the two-sided iterated derivative -/

theorem aJ_eq (h : SAReg B τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') (i r : ℕ) {s : ℝ} (hs : s ∈ Ioo lo hi) :
    aJ B τ i r s = iteratedDeriv r (AW B τ i) s := by
  have hc : ContDiffAt ℝ r (AW B τ i) s :=
    ((AW_smoothR h hτ i).contDiffAt (Icc_mem_nhds hs.1 hs.2)).of_le (by exact_mod_cast le_top)
  exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc log14_lt_log700) hc (Ioo_subset_Icc_self hs)

/-! ### `A₂` -/

theorem A2_jets (h : SAReg B τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') {s : ℝ} (hs : s ∈ Ioo lo hi) :
    aJ B τ 2 0 s = coefA (Vk B τ 0 s) ∧ aJ B τ 2 1 s = coefA1 (Vk B τ 0 s) * Vk B τ 1 s ∧
      aJ B τ 2 2 s = coefA2 (Vk B τ 0 s) * Vk B τ 1 s ^ 2 + coefA1 (Vk B τ 0 s) * Vk B τ 2 s := by
  have hV : ∀ x ∈ Ioo lo hi, ∀ k < 3, HasDerivAt (Vk B τ k) (Vk B τ (k + 1) x) x :=
    fun x hx k _ => Vk_hasDerivAt h hτ k hx
  have hg : AW B τ 2 = fun t => Coef.A2j (fun k => Vk B τ k t) 0 := by
    funext t; simp [AW, A2W, Coef.A2j, Vk_zero]
  have d0 : ∀ x ∈ Ioo lo hi, HasDerivAt (AW B τ 2) (Coef.A2j (fun k => Vk B τ k x) 1) x := fun x hx => by
    rw [hg]; exact Coef.hasDerivAt_A2j (V := Vk B τ) (hV x hx) 0 (by norm_num)
  have d1 : ∀ x ∈ Ioo lo hi, HasDerivAt (fun t => Coef.A2j (fun k => Vk B τ k t) 1)
      (Coef.A2j (fun k => Vk B τ k x) 2) x := fun x hx => Coef.hasDerivAt_A2j (V := Vk B τ) (hV x hx) 1 (by norm_num)
  obtain ⟨e1, e2⟩ := iteratedDeriv_one_two_of isOpen_Ioo d0 d1 hs
  refine ⟨?_, ?_, ?_⟩
  · rw [aJ_eq h hτ 2 0 hs, iteratedDeriv_zero, hg]; rfl
  · rw [aJ_eq h hτ 2 1 hs, e1]; rfl
  · rw [aJ_eq h hτ 2 2 hs, e2]; rfl

/-! ### `A₁` -/

/-- The profile jets `U_k = p^k U`. -/
def Uk (B : BSData) (τ : ℝ) (k : ℕ) (t : ℝ) : ℝ := pExp ^ k * Usl B τ t

theorem Uk_hasDerivAt (B : BSData) (τ : ℝ) (k : ℕ) (t : ℝ) : HasDerivAt (Uk B τ k) (Uk B τ (k + 1) t) t := by
  have := (hasDerivAt_Usl B τ t).const_mul (pExp ^ k)
  exact this.congr_deriv (by simp only [Uk]; ring)

theorem A1_jets (h : SAReg B τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') {s : ℝ} (hs : s ∈ Ioo lo hi) :
    aJ B τ 1 0 s = -coefA (Vk B τ 0 s) + coefB (Vk B τ 0 s) * (Vk B τ 1 s + pExp * Usl B τ s) ∧
      aJ B τ 1 1 s = -(coefA1 (Vk B τ 0 s) * Vk B τ 1 s)
        + coefB1 (Vk B τ 0 s) * Vk B τ 1 s * (Vk B τ 1 s + pExp * Usl B τ s)
        + coefB (Vk B τ 0 s) * (Vk B τ 2 s + pExp ^ 2 * Usl B τ s) := by
  have hV : ∀ x ∈ Ioo lo hi, ∀ k < 3, HasDerivAt (Vk B τ k) (Vk B τ (k + 1) x) x :=
    fun x hx k _ => Vk_hasDerivAt h hτ k hx
  have hU : ∀ x, ∀ k < 3, HasDerivAt (Uk B τ k) (Uk B τ (k + 1) x) x := fun x k _ => Uk_hasDerivAt B τ k x
  have hVsd : ∀ x ∈ Ioo lo hi, derivWithin (Vsl B τ) (Icc lo hi) x = Vk B τ 1 x := fun x hx => by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2), Vk, iteratedDeriv_one]
  have hg : ∀ x ∈ Ioo lo hi, AW B τ 1 x = Coef.A1j (fun k => Vk B τ k x) (fun k => Uk B τ k x) 0 := fun x hx => by
    simp only [AW, A1W, Coef.A1j, hVsd x hx, Vk_zero, Uk, pow_one]
  have hev : ∀ x ∈ Ioo lo hi, AW B τ 1 =ᶠ[𝓝 x] fun t => Coef.A1j (fun k => Vk B τ k t) (fun k => Uk B τ k t) 0 :=
    fun x hx => Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) hg
  have d0 : ∀ x ∈ Ioo lo hi, HasDerivAt (AW B τ 1) (Coef.A1j (fun k => Vk B τ k x) (fun k => Uk B τ k x) 1) x :=
    fun x hx => (Coef.hasDerivAt_A1j (V := Vk B τ) (U := Uk B τ) (hV x hx) (hU x) 0 (by norm_num)).congr_of_eventuallyEq
      (hev x hx)
  have d1 : ∀ x ∈ Ioo lo hi, HasDerivAt (fun t => Coef.A1j (fun k => Vk B τ k t) (fun k => Uk B τ k t) 1)
      (Coef.A1j (fun k => Vk B τ k x) (fun k => Uk B τ k x) 2) x :=
    fun x hx => Coef.hasDerivAt_A1j (V := Vk B τ) (U := Uk B τ) (hV x hx) (hU x) 1 (by norm_num)
  obtain ⟨e1, -⟩ := iteratedDeriv_one_two_of isOpen_Ioo d0 d1 hs
  refine ⟨?_, ?_⟩
  · rw [aJ_eq h hτ 1 0 hs, iteratedDeriv_zero, hg s hs]; simp only [Coef.A1j, Uk, pow_one]
  · rw [aJ_eq h hτ 1 1 hs, e1]; simp only [Coef.A1j, Uk, pow_one]

/-! ### `A₀`: the difference quotients under `∫₀¹` -/

theorem dqB_eq_integral (U V : ℝ) : Coef.dqB U V = ∫ θ in (0 : ℝ)..1, coefB1 (U + θ * (V - U)) := by
  have hc : Continuous fun θ : ℝ => coefB1 (U + θ * (V - U)) := Coef.continuous_coefB1.comp (by fun_prop)
  have hd : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun θ => coefB (U + θ * (V - U)))
      (coefB1 (U + θ * (V - U)) * (V - U)) θ := fun θ _ => by
    exact ((hasDerivAt_coefB _).comp θ (((hasDerivAt_id θ).mul_const (V - U)).const_add U)).congr_deriv
      (by simp)
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hc.mul continuous_const).intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const] at hF
  simp only [one_mul, zero_mul, add_zero, add_sub_cancel] at hF
  rcases eq_or_ne V U with h | h
  · subst h
    have hsame : Coef.dqB V V = coefB1 V := by
      have hU := (Coef.sq1_pos V).ne'
      unfold Coef.dqB Coef.qB coefB1; field_simp; ring
    simp [hsame]
  · have h' : V - U ≠ 0 := sub_ne_zero.2 h
    rw [Coef.coefB_sub] at hF
    exact mul_right_cancel₀ h' (by rw [mul_comm (Coef.dqB U V), hF])

/-- `W_θ = U + θ(V − U)` and its first two `s`-derivatives. -/
def Wt (B : BSData) (τ θ t : ℝ) : ℝ := Usl B τ t + θ * (Vk B τ 0 t - Usl B τ t)
def Wd (B : BSData) (τ θ t : ℝ) : ℝ := pExp * Usl B τ t + θ * (Vk B τ 1 t - pExp * Usl B τ t)
def Wdd (B : BSData) (τ θ t : ℝ) : ℝ := pExp ^ 2 * Usl B τ t + θ * (Vk B τ 2 t - pExp ^ 2 * Usl B τ t)

theorem Wt_hasDerivAt (h : SAReg B τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') (θ : ℝ) {t : ℝ} (ht : t ∈ Ioo lo hi) :
    HasDerivAt (Wt B τ θ) (Wd B τ θ t) t := by
  have := (hasDerivAt_Usl B τ t).add (((Vk_hasDerivAt h hτ 0 ht).sub (hasDerivAt_Usl B τ t)).const_mul θ)
  exact this.congr_deriv (by simp only [Wd]; try ring)

theorem Wd_hasDerivAt (h : SAReg B τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') (θ : ℝ) {t : ℝ} (ht : t ∈ Ioo lo hi) :
    HasDerivAt (Wd B τ θ) (Wdd B τ θ t) t := by
  have hU := (hasDerivAt_Usl B τ t).const_mul pExp
  have := hU.add (((Vk_hasDerivAt h hτ 1 ht).sub hU).const_mul θ)
  exact this.congr_deriv (by simp only [Wdd]; try ring)

theorem Vk_continuousOn (h : SAReg B τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') (k : ℕ) :
    ContinuousOn (Vk B τ k) (Ioo lo hi) := fun x hx => (Vk_hasDerivAt h hτ k hx).continuousAt.continuousWithinAt

/-- The `A`-part `∫₀¹ 𝔞′(W_θ)` and its derivatives; `G?0/1/2 fA0 fA1 fA2` for `(𝔞′, 𝔞″, 𝔞‴)` or `(𝔟′, 𝔟″, 𝔟‴)`. -/
def Gq0 (f1 : ℝ → ℝ) (B : BSData) (τ t : ℝ) : ℝ := ∫ θ in (0 : ℝ)..1, f1 (Wt B τ θ t)
def Gq1 (f2 : ℝ → ℝ) (B : BSData) (τ t : ℝ) : ℝ := ∫ θ in (0 : ℝ)..1, f2 (Wt B τ θ t) * Wd B τ θ t
def Gq2 (f2 f3 : ℝ → ℝ) (B : BSData) (τ t : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..1, (f3 (Wt B τ θ t) * Wd B τ θ t ^ 2 + f2 (Wt B τ θ t) * Wdd B τ θ t)

/-- A closed sub-interval of `(lo, hi)` around `s`. -/
theorem sub_Icc {s : ℝ} (hs : s ∈ Ioo lo hi) :
    s ∈ Ioo ((lo + s) / 2) ((s + hi) / 2) ∧ Icc ((lo + s) / 2) ((s + hi) / 2) ⊆ Ioo lo hi :=
  ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, fun x hx => ⟨by linarith [hx.1, hs.1], by linarith [hx.2, hs.2]⟩⟩

theorem Gq0_hasDerivAt (h : SAReg B τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') {f1 f2 : ℝ → ℝ}
    (hf1 : ∀ q, HasDerivAt f1 (f2 q) q) (hf2 : Continuous f2) {s : ℝ} (hs : s ∈ Ioo lo hi) :
    HasDerivAt (Gq0 f1 B τ) (Gq1 f2 B τ s) s := by
  obtain ⟨hs', hsub⟩ := sub_Icc hs
  have hf1c : Continuous f1 := continuous_iff_continuousAt.2 fun q => (hf1 q).continuousAt
  have cV0 := (Vk_continuousOn h hτ 0).mono hsub
  have cV1 := (Vk_continuousOn h hτ 1).mono hsub
  have cU : Continuous (Usl B τ) := (Usl_contDiff B τ).continuous
  refine hasDerivAt_integral01 (F := fun θ t => f1 (Wt B τ θ t)) (F' := fun θ t => f2 (Wt B τ θ t) * Wd B τ θ t)
    hs' (fun t ht => ?_) (fun θ _ t ht => ?_) ?_
  · exact (hf1c.comp (by unfold Wt; fun_prop)).continuousOn
  · exact (hf1 _).comp t (Wt_hasDerivAt h hτ θ (hsub ⟨ht.1.le, ht.2.le⟩))
  · have cW : ContinuousOn (fun q : ℝ × ℝ => Wt B τ q.1 q.2) (Icc 0 1 ×ˢ Icc ((lo + s) / 2) ((s + hi) / 2)) := by
      unfold Wt
      exact (cU.comp continuous_snd).continuousOn.add (continuous_fst.continuousOn.mul
        ((cV0.comp continuous_snd.continuousOn fun q hq => hq.2).sub (cU.comp continuous_snd).continuousOn))
    have cWd : ContinuousOn (fun q : ℝ × ℝ => Wd B τ q.1 q.2) (Icc 0 1 ×ˢ Icc ((lo + s) / 2) ((s + hi) / 2)) := by
      unfold Wd
      exact (continuous_const.mul (cU.comp continuous_snd)).continuousOn.add (continuous_fst.continuousOn.mul
        ((cV1.comp continuous_snd.continuousOn fun q hq => hq.2).sub
          (continuous_const.mul (cU.comp continuous_snd)).continuousOn))
    exact (hf2.comp_continuousOn cW).mul cWd

theorem Gq1_hasDerivAt (h : SAReg B τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') {f2 f3 : ℝ → ℝ}
    (hf2 : ∀ q, HasDerivAt f2 (f3 q) q) (hf3 : Continuous f3) {s : ℝ} (hs : s ∈ Ioo lo hi) :
    HasDerivAt (Gq1 f2 B τ) (Gq2 f2 f3 B τ s) s := by
  obtain ⟨hs', hsub⟩ := sub_Icc hs
  have hf2c : Continuous f2 := continuous_iff_continuousAt.2 fun q => (hf2 q).continuousAt
  have cV0 := (Vk_continuousOn h hτ 0).mono hsub
  have cV1 := (Vk_continuousOn h hτ 1).mono hsub
  have cV2 := (Vk_continuousOn h hτ 2).mono hsub
  have cU : Continuous (Usl B τ) := (Usl_contDiff B τ).continuous
  refine hasDerivAt_integral01 (F := fun θ t => f2 (Wt B τ θ t) * Wd B τ θ t)
    (F' := fun θ t => f3 (Wt B τ θ t) * Wd B τ θ t ^ 2 + f2 (Wt B τ θ t) * Wdd B τ θ t)
    hs' (fun t ht => ?_) (fun θ _ t ht => ?_) ?_
  · have h1 := sub_Icc hs
    have ht' := hsub ⟨ht.1.le, ht.2.le⟩
    have cW : Continuous fun θ => Wt B τ θ t := by unfold Wt; fun_prop
    have cWd : Continuous fun θ => Wd B τ θ t := by unfold Wd; fun_prop
    exact ((hf2c.comp cW).mul cWd).continuousOn
  · have ht' := hsub ⟨ht.1.le, ht.2.le⟩
    have := ((hf2 _).comp t (Wt_hasDerivAt h hτ θ ht')).mul (Wd_hasDerivAt h hτ θ ht')
    exact this.congr_deriv (by simp only [Function.comp]; ring)
  · have cW : ContinuousOn (fun q : ℝ × ℝ => Wt B τ q.1 q.2) (Icc 0 1 ×ˢ Icc ((lo + s) / 2) ((s + hi) / 2)) := by
      unfold Wt
      exact (cU.comp continuous_snd).continuousOn.add (continuous_fst.continuousOn.mul
        ((cV0.comp continuous_snd.continuousOn fun q hq => hq.2).sub (cU.comp continuous_snd).continuousOn))
    have cWd : ContinuousOn (fun q : ℝ × ℝ => Wd B τ q.1 q.2) (Icc 0 1 ×ˢ Icc ((lo + s) / 2) ((s + hi) / 2)) := by
      unfold Wd
      exact (continuous_const.mul (cU.comp continuous_snd)).continuousOn.add (continuous_fst.continuousOn.mul
        ((cV1.comp continuous_snd.continuousOn fun q hq => hq.2).sub
          (continuous_const.mul (cU.comp continuous_snd)).continuousOn))
    have cWdd : ContinuousOn (fun q : ℝ × ℝ => Wdd B τ q.1 q.2)
        (Icc 0 1 ×ˢ Icc ((lo + s) / 2) ((s + hi) / 2)) := by
      unfold Wdd
      exact (continuous_const.mul (cU.comp continuous_snd)).continuousOn.add (continuous_fst.continuousOn.mul
        ((cV2.comp continuous_snd.continuousOn fun q hq => hq.2).sub
          (continuous_const.mul (cU.comp continuous_snd)).continuousOn))
    exact ((hf3.comp_continuousOn cW).mul (cWd.pow 2)).add ((hf2c.comp_continuousOn cW).mul cWdd)

/-- `A₀ = GA0·(p²U − pU) + GB0·(pU)²` (integral forms of `Δ̄𝔞, Δ̄𝔟`). -/
theorem A0W_eq (B : BSData) (τ t : ℝ) :
    AW B τ 0 t = Gq0 coefA1 B τ t * (pExp ^ 2 * Usl B τ t - pExp * Usl B τ t)
      + Gq0 coefB1 B τ t * (pExp * Usl B τ t) ^ 2 := by
  simp only [AW, A0W, Coef.A0pt, Gq0, Wt, Vk_zero, Coef.dqA_eq_integral, dqB_eq_integral]

theorem continuous_coefA3' : Continuous Coef.coefA3 := by
  unfold Coef.coefA3
  exact (by fun_prop : Continuous fun p : ℝ => -24 * p * (5 * p ^ 2 - 3)).mul
    ((by fun_prop : Continuous fun p : ℝ => (1 + p ^ 2) ^ 5).inv₀ fun p => pow_ne_zero _ (Coef.sq1_pos p).ne')

theorem continuous_coefB3' : Continuous Coef.coefB3 := by
  unfold Coef.coefB3
  exact (by fun_prop : Continuous fun p : ℝ => 18 * (35 * p ^ 4 - 42 * p ^ 2 + 3)).mul
    ((by fun_prop : Continuous fun p : ℝ => (1 + p ^ 2) ^ 6).inv₀ fun p => pow_ne_zero _ (Coef.sq1_pos p).ne')

/-- `Q₁ = (p² − p)U`, `Q₂ = (pU)²` and derivatives. -/
theorem A0_jets (h : SAReg B τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') {s : ℝ} (hs : s ∈ Ioo lo hi) :
    let c1 := pExp ^ 2 - pExp
    let U := Usl B τ s
    aJ B τ 0 0 s = Gq0 coefA1 B τ s * (c1 * U) + Gq0 coefB1 B τ s * (pExp ^ 2 * U ^ 2) ∧
    aJ B τ 0 1 s = Gq1 coefA2 B τ s * (c1 * U) + Gq0 coefA1 B τ s * (c1 * (pExp * U))
      + (Gq1 coefC4 B τ s * (pExp ^ 2 * U ^ 2) + Gq0 coefB1 B τ s * (2 * pExp * (pExp ^ 2 * U ^ 2))) ∧
    aJ B τ 0 2 s = Gq2 coefA2 Coef.coefA3 B τ s * (c1 * U) + 2 * (Gq1 coefA2 B τ s * (c1 * (pExp * U)))
      + Gq0 coefA1 B τ s * (c1 * (pExp ^ 2 * U))
      + (Gq2 coefC4 Coef.coefB3 B τ s * (pExp ^ 2 * U ^ 2)
        + 2 * (Gq1 coefC4 B τ s * (2 * pExp * (pExp ^ 2 * U ^ 2)))
        + Gq0 coefB1 B τ s * ((2 * pExp) ^ 2 * (pExp ^ 2 * U ^ 2))) := by
  intro c1 U
  set Q1 : ℝ → ℝ := fun t => c1 * Usl B τ t
  set Q2 : ℝ → ℝ := fun t => pExp ^ 2 * Usl B τ t ^ 2
  have hQ1 : ∀ t, HasDerivAt Q1 (c1 * (pExp * Usl B τ t)) t := fun t => (hasDerivAt_Usl B τ t).const_mul c1
  have hQ1' : ∀ t, HasDerivAt (fun t => c1 * (pExp * Usl B τ t)) (c1 * (pExp ^ 2 * Usl B τ t)) t := fun t =>
    (((hasDerivAt_Usl B τ t).const_mul pExp).const_mul c1).congr_deriv (by ring)
  have hQ2 : ∀ t, HasDerivAt Q2 (2 * pExp * (pExp ^ 2 * Usl B τ t ^ 2)) t := fun t =>
    (((hasDerivAt_Usl B τ t).pow 2).const_mul (pExp ^ 2)).congr_deriv (by simp; ring)
  have hQ2' : ∀ t, HasDerivAt (fun t => 2 * pExp * (pExp ^ 2 * Usl B τ t ^ 2))
      ((2 * pExp) ^ 2 * (pExp ^ 2 * Usl B τ t ^ 2)) t := fun t =>
    ((((hasDerivAt_Usl B τ t).pow 2).const_mul (pExp ^ 2)).const_mul (2 * pExp)).congr_deriv (by simp; ring)
  have hA0 : ∀ x ∈ Ioo lo hi, HasDerivAt (Gq0 coefA1 B τ) (Gq1 coefA2 B τ x) x := fun x hx =>
    Gq0_hasDerivAt h hτ hasDerivAt_coefA1 (Coef.continuous_of_hasDerivAt Coef.hasDerivAt_coefA2) hx
  have hB0 : ∀ x ∈ Ioo lo hi, HasDerivAt (Gq0 coefB1 B τ) (Gq1 coefC4 B τ x) x := fun x hx =>
    Gq0_hasDerivAt h hτ hasDerivAt_coefB1 (Coef.continuous_of_hasDerivAt Coef.hasDerivAt_coefC4) hx
  have hA1 : ∀ x ∈ Ioo lo hi, HasDerivAt (Gq1 coefA2 B τ) (Gq2 coefA2 Coef.coefA3 B τ x) x := fun x hx =>
    Gq1_hasDerivAt h hτ Coef.hasDerivAt_coefA2 continuous_coefA3' hx
  have hB1 : ∀ x ∈ Ioo lo hi, HasDerivAt (Gq1 coefC4 B τ) (Gq2 coefC4 Coef.coefB3 B τ x) x := fun x hx =>
    Gq1_hasDerivAt h hτ Coef.hasDerivAt_coefC4 continuous_coefB3' hx
  have hg : AW B τ 0 = fun t => Gq0 coefA1 B τ t * Q1 t + Gq0 coefB1 B τ t * Q2 t := by
    funext t; rw [A0W_eq]; simp only [Q1, Q2, c1]; ring
  set G1 : ℝ → ℝ := fun t => Gq1 coefA2 B τ t * Q1 t + Gq0 coefA1 B τ t * (c1 * (pExp * Usl B τ t))
      + (Gq1 coefC4 B τ t * Q2 t + Gq0 coefB1 B τ t * (2 * pExp * (pExp ^ 2 * Usl B τ t ^ 2)))
  have d0 : ∀ x ∈ Ioo lo hi, HasDerivAt (AW B τ 0) (G1 x) x := fun x hx => by
    rw [hg]; exact (((hA0 x hx).mul (hQ1 x)).add ((hB0 x hx).mul (hQ2 x))).congr_deriv (by simp only [G1]; try ring)
  have d1 : ∀ x ∈ Ioo lo hi, HasDerivAt G1
      (Gq2 coefA2 Coef.coefA3 B τ x * Q1 x + 2 * (Gq1 coefA2 B τ x * (c1 * (pExp * Usl B τ x)))
        + Gq0 coefA1 B τ x * (c1 * (pExp ^ 2 * Usl B τ x))
        + (Gq2 coefC4 Coef.coefB3 B τ x * Q2 x + 2 * (Gq1 coefC4 B τ x * (2 * pExp * (pExp ^ 2 * Usl B τ x ^ 2)))
          + Gq0 coefB1 B τ x * ((2 * pExp) ^ 2 * (pExp ^ 2 * Usl B τ x ^ 2)))) x := fun x hx => by
    have := ((((hA1 x hx).mul (hQ1 x)).add ((hA0 x hx).mul (hQ1' x))).add
      (((hB1 x hx).mul (hQ2 x)).add ((hB0 x hx).mul (hQ2' x))))
    exact this.congr_deriv (by ring)
  obtain ⟨e1, e2⟩ := iteratedDeriv_one_two_of isOpen_Ioo d0 d1 hs
  refine ⟨?_, ?_, ?_⟩
  · rw [aJ_eq h hτ 0 0 hs, iteratedDeriv_zero, hg]
  · rw [aJ_eq h hτ 0 1 hs, e1]
  · rw [aJ_eq h hτ 0 2 hs, e2]

/-! ### Bounds -/

/-- The chain's jet-free bounds (`weights_exact.ab_exact` with `U_j = p^jU` included, `ab_honest`) and the `z₂`
coefficients `At`, for sups `a k`, `b k` of `𝔞^{(k)}`, `𝔟^{(k)}`, `|V₁| ≤ M₁`, `|U| ≤ Um`. -/
def Ab20 (a : ℕ → ℝ) : ℝ := a 0
def Ab21 (a : ℕ → ℝ) (M1 : ℝ) : ℝ := a 1 * M1
def Ab22 (a : ℕ → ℝ) (M1 Um : ℝ) : ℝ := a 2 * M1 ^ 2 + a 1 * pExp ^ 2 * Um
def At22 (a : ℕ → ℝ) : ℝ := a 1
def Ab10 (a b : ℕ → ℝ) (M1 Um : ℝ) : ℝ := a 0 + b 0 * (M1 + pExp * Um)
def Ab11 (a b : ℕ → ℝ) (M1 Um : ℝ) : ℝ :=
  a 1 * M1 + b 0 * (2 * pExp ^ 2 * Um) + b 1 * M1 * (M1 + pExp * Um)
def At11 (b : ℕ → ℝ) : ℝ := b 0
def Ab00 (a b : ℕ → ℝ) (Um : ℝ) : ℝ := a 1 * (pExp ^ 2 - pExp) * Um + b 1 * pExp ^ 2 * Um ^ 2
def Ab01 (a b : ℕ → ℝ) (M1 Um : ℝ) : ℝ :=
  a 1 * (pExp ^ 2 - pExp) * pExp * Um + b 1 * (2 * pExp) * pExp ^ 2 * Um ^ 2
    + a 2 * M1 * (pExp ^ 2 - pExp) * Um + b 2 * M1 * pExp ^ 2 * Um ^ 2
def Ab02 (a b : ℕ → ℝ) (M1 Um : ℝ) : ℝ :=
  a 1 * (pExp ^ 2 - pExp) * pExp ^ 2 * Um + b 1 * (2 * pExp) ^ 2 * pExp ^ 2 * Um ^ 2
    + 2 * (a 2 * M1 * (pExp ^ 2 - pExp) * pExp * Um + b 2 * M1 * (2 * pExp) * pExp ^ 2 * Um ^ 2)
    + (a 3 * M1 ^ 2 + a 2 * pExp ^ 2 * Um) * (pExp ^ 2 - pExp) * Um
    + (b 3 * M1 ^ 2 + b 2 * pExp ^ 2 * Um) * pExp ^ 2 * Um ^ 2
def At02 (a b : ℕ → ℝ) (Um : ℝ) : ℝ := a 2 * (pExp ^ 2 - pExp) * Um + b 2 * pExp ^ 2 * Um ^ 2

/-- The sup hypotheses on `|q| ≤ M₀`. -/
def SupsA (M0 : ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ q : ℝ, |q| ≤ M0 → |coefA q| ≤ a 0 ∧ |coefA1 q| ≤ a 1 ∧ |coefA2 q| ≤ a 2 ∧ |Coef.coefA3 q| ≤ a 3
def SupsB (M0 : ℝ) (b : ℕ → ℝ) : Prop :=
  ∀ q : ℝ, |q| ≤ M0 → |coefB q| ≤ b 0 ∧ |coefB1 q| ≤ b 1 ∧ |coefC4 q| ≤ b 2 ∧ |Coef.coefB3 q| ≤ b 3

theorem pExp_pos : 0 < pExp := by unfold pExp; norm_num
theorem c1_pos : 0 < pExp ^ 2 - pExp := by unfold pExp; norm_num

theorem abs_convex_le {u v θ M : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (hu : |u| ≤ M) (hv : |v| ≤ M) :
    |u + θ * (v - u)| ≤ M := by
  have e : u + θ * (v - u) = (1 - θ) * u + θ * v := by ring
  rw [e]
  calc |(1 - θ) * u + θ * v| ≤ |(1 - θ) * u| + |θ * v| := abs_add_le _ _
    _ = (1 - θ) * |u| + θ * |v| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hθ.2]), abs_of_nonneg hθ.1]
    _ ≤ (1 - θ) * M + θ * M := add_le_add (mul_le_mul_of_nonneg_left hu (by linarith [hθ.2]))
        (mul_le_mul_of_nonneg_left hv hθ.1)
    _ = M := by ring

/-- The `θ`-integrals under the box. -/
theorem Gq_bounds (h : SAReg B τ') (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') {s : ℝ} (hs : s ∈ Ioo lo hi)
    {M0 M1 Um : ℝ} (hV0 : |Vk B τ 0 s| ≤ M0) (hV1 : |Vk B τ 1 s| ≤ M1) (hU : |Usl B τ s| ≤ Um)
    (hUM0 : Um ≤ M0) (hUM1 : pExp * Um ≤ M1) {f1 f2 f3 : ℝ → ℝ} {c1 c2 c3 : ℝ}
    (hf : ∀ q, |q| ≤ M0 → |f1 q| ≤ c1 ∧ |f2 q| ≤ c2 ∧ |f3 q| ≤ c3) :
    |Gq0 f1 B τ s| ≤ c1 ∧ |Gq1 f2 B τ s| ≤ c2 * M1 ∧
      |Gq2 f2 f3 B τ s| ≤ c3 * M1 ^ 2 + c2 * (pExp ^ 2 * Um + |zJ B τ' τ 2 s|) := by
  have hpU : |pExp * Usl B τ s| ≤ M1 := by
    rw [abs_mul, abs_of_pos pExp_pos]; exact (mul_le_mul_of_nonneg_left hU pExp_pos.le).trans hUM1
  have hW : ∀ θ ∈ Icc (0 : ℝ) 1, |Wt B τ θ s| ≤ M0 := fun θ hθ => abs_convex_le hθ (hU.trans hUM0) hV0
  have hWd : ∀ θ ∈ Icc (0 : ℝ) 1, |Wd B τ θ s| ≤ M1 := fun θ hθ => abs_convex_le hθ hpU hV1
  have hWdd : ∀ θ ∈ Icc (0 : ℝ) 1, |Wdd B τ θ s| ≤ pExp ^ 2 * Um + |zJ B τ' τ 2 s| := by
    intro θ hθ
    have e : Wdd B τ θ s = pExp ^ 2 * Usl B τ s + θ * zJ B τ' τ 2 s := by
      simp only [Wdd, Vk_eq h hlt hτ 2 hs]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (pow_pos pExp_pos 2)]
      exact mul_le_mul_of_nonneg_left hU (by positivity)
    · rw [abs_mul, abs_of_nonneg hθ.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hθ.2
  have hc2 : 0 ≤ c2 := (abs_nonneg _).trans (hf 0 (by simpa using (abs_nonneg _).trans hV0)).2.1
  refine ⟨abs_integral01_le fun θ hθ => (hf _ (hW θ hθ)).1, abs_integral01_le fun θ hθ => ?_,
    abs_integral01_le fun θ hθ => ?_⟩
  · rw [abs_mul]
    exact mul_le_mul (hf _ (hW θ hθ)).2.1 (hWd θ hθ) (abs_nonneg _) hc2
  · obtain ⟨-, h2, h3⟩ := hf _ (hW θ hθ)
    have hc3 : 0 ≤ c3 := (abs_nonneg _).trans h3
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_pow]
      exact mul_le_mul h3 (pow_le_pow_left₀ (abs_nonneg _) (hWd θ hθ) 2) (by positivity) hc3
    · rw [abs_mul]
      exact mul_le_mul h2 (hWdd θ hθ) (abs_nonneg _) hc2

/-- **The coefficient bounds at an interior point under a box.** -/
theorem coef_bounds (h : SAReg B τ') (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') {s : ℝ}
    (hs : s ∈ Ioo lo hi) {M0 M1 Z0 Z1 Um : ℝ} (hb : BoxAt B M0 M1 Z0 Z1 τ (Real.exp s))
    (hU : |Usl B τ s| ≤ Um) (hUM0 : Um ≤ M0) (hUM1 : pExp * Um ≤ M1) (hM1 : 0 ≤ M1)
    {a b : ℕ → ℝ} (ha : SupsA M0 a) (hbb : SupsB M0 b) :
    |aJ B τ 0 0 s| ≤ Ab00 a b Um ∧ |aJ B τ 0 1 s| ≤ Ab01 a b M1 Um ∧
      |aJ B τ 0 2 s| ≤ Ab02 a b M1 Um + At02 a b Um * |zJ B τ' τ 2 s| ∧
      |aJ B τ 1 0 s| ≤ Ab10 a b M1 Um ∧ |aJ B τ 1 1 s| ≤ Ab11 a b M1 Um + At11 b * |zJ B τ' τ 2 s| ∧
      |aJ B τ 2 0 s| ≤ Ab20 a ∧ |aJ B τ 2 1 s| ≤ Ab21 a M1 ∧
      |aJ B τ 2 2 s| ≤ Ab22 a M1 Um + At22 a * |zJ B τ' τ 2 s| ∧
      ((1 + M0 ^ 2) ^ 2)⁻¹ ≤ aJ B τ 2 0 s := by
  have hV0 := abs_V0_le hb
  have hV1 := abs_V1_le h hτ hs hb hM1
  have hV2 : Vk B τ 2 s = zJ B τ' τ 2 s + pExp ^ 2 * Usl B τ s := Vk_eq h hlt hτ 2 hs
  obtain ⟨A20, A21, A22⟩ := A2_jets h hτ hs
  obtain ⟨A10, A11⟩ := A1_jets h hτ hs
  obtain ⟨A00, A01, A02⟩ := A0_jets h hτ hs
  obtain ⟨ha0, ha1, ha2, ha3⟩ := ha _ hV0
  obtain ⟨hb0, hb1, hb2, hb3⟩ := hbb _ hV0
  have hpU : |pExp * Usl B τ s| ≤ pExp * Um := by
    rw [abs_mul, abs_of_pos pExp_pos]; exact mul_le_mul_of_nonneg_left hU pExp_pos.le
  have hUm0 : 0 ≤ Um := (abs_nonneg _).trans hU
  have hp := pExp_pos; have hc1 := c1_pos
  have hU2 : |Usl B τ s| ^ 2 ≤ Um ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hU 2
  have ha0' : 0 ≤ a 0 := (abs_nonneg _).trans ha0
  have ha1' : 0 ≤ a 1 := (abs_nonneg _).trans ha1
  have ha2' : 0 ≤ a 2 := (abs_nonneg _).trans ha2
  have ha3' : 0 ≤ a 3 := (abs_nonneg _).trans ha3
  have hb0' : 0 ≤ b 0 := (abs_nonneg _).trans hb0
  have hb1' : 0 ≤ b 1 := (abs_nonneg _).trans hb1
  have hb2' : 0 ≤ b 2 := (abs_nonneg _).trans hb2
  have hb3' : 0 ≤ b 3 := (abs_nonneg _).trans hb3
  obtain ⟨gA0, gA1, gA2⟩ := Gq_bounds (f1 := coefA1) (f2 := coefA2) (f3 := Coef.coefA3) h hlt hτ hs hV0 hV1 hU
    hUM0 hUM1 fun q hq => ⟨(ha q hq).2.1, (ha q hq).2.2.1, (ha q hq).2.2.2⟩
  obtain ⟨gB0, gB1, gB2⟩ := Gq_bounds (f1 := coefB1) (f2 := coefC4) (f3 := Coef.coefB3) h hlt hτ hs hV0 hV1 hU
    hUM0 hUM1 fun q hq => ⟨(hbb q hq).2.1, (hbb q hq).2.2.1, (hbb q hq).2.2.2⟩
  set U := Usl B τ s
  set z2 := |zJ B τ' τ 2 s|
  have hz2 : 0 ≤ z2 := abs_nonneg _
  -- generic: |g * (k * w)| ≤ G * (k * W)
  have pr : ∀ {g G k w W : ℝ}, |g| ≤ G → 0 ≤ k → |w| ≤ W → |g * (k * w)| ≤ G * (k * W) := by
    intro g G k w W hg hk hw
    rw [abs_mul, abs_mul, abs_of_nonneg hk]
    exact mul_le_mul hg (mul_le_mul_of_nonneg_left hw hk) (by positivity) ((abs_nonneg _).trans hg)
  have t2 : ∀ {x y X Y : ℝ}, |x| ≤ X → |y| ≤ Y → |x + y| ≤ X + Y := fun hx hy => (abs_add_le _ _).trans (add_le_add hx hy)
  have m2 : ∀ {x X : ℝ}, |x| ≤ X → |2 * x| ≤ 2 * X := fun hx => by
    rw [abs_mul, abs_two]; linarith
  have hUU : |U ^ 2| ≤ Um ^ 2 := by rw [abs_pow]; exact hU2
  have hpUa : |pExp * U| ≤ pExp * Um := hpU
  have hp2U : |pExp ^ 2 * U| ≤ pExp ^ 2 * Um := by
    rw [abs_mul, abs_of_pos (pow_pos pExp_pos 2)]; exact mul_le_mul_of_nonneg_left hU (by positivity)
  have hk2 : (0 : ℝ) ≤ pExp ^ 2 := by positivity
  have hk3 : (0 : ℝ) ≤ 2 * pExp * pExp ^ 2 := by positivity
  have hk4 : (0 : ℝ) ≤ (2 * pExp) ^ 2 * pExp ^ 2 := by positivity
  have e2 : ∀ x : ℝ, 2 * pExp * (pExp ^ 2 * x) = 2 * pExp * pExp ^ 2 * x := fun x => by ring
  have e3 : ∀ x : ℝ, (2 * pExp) ^ 2 * (pExp ^ 2 * x) = (2 * pExp) ^ 2 * pExp ^ 2 * x := fun x => by ring
  have hV1U : |Vk B τ 1 s + pExp * U| ≤ M1 + pExp * Um := t2 hV1 hpU
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [A00]
    exact (t2 (pr gA0 hc1.le hU) (pr gB0 hk2 hUU)).trans (le_of_eq (by unfold Ab00; ring))
  · rw [A01, e2]
    exact (t2 (t2 (pr gA1 hc1.le hU) (pr gA0 hc1.le hpUa)) (t2 (pr gB1 hk2 hUU) (pr gB0 hk3 hUU))).trans
      (le_of_eq (by unfold Ab01; ring))
  · rw [A02, e2, e3]
    exact (t2 (t2 (t2 (pr gA2 hc1.le hU) (m2 (pr gA1 hc1.le hpUa))) (pr gA0 hc1.le hp2U))
      (t2 (t2 (pr gB2 hk2 hUU) (m2 (pr gB1 hk3 hUU))) (pr gB0 hk4 hUU))).trans
      (le_of_eq (by unfold Ab02 At02; ring))
  · rw [A10]
    have k : |-coefA (Vk B τ 0 s)| ≤ a 0 := by rw [abs_neg]; exact ha0
    have k2 : |coefB (Vk B τ 0 s) * (Vk B τ 1 s + pExp * U)| ≤ b 0 * (M1 + pExp * Um) := by
      rw [abs_mul]; exact mul_le_mul hb0 hV1U (abs_nonneg _) hb0'
    exact (t2 k k2).trans (le_of_eq (by unfold Ab10; ring))
  · rw [A11, hV2]
    have h2 : |zJ B τ' τ 2 s + pExp ^ 2 * U + pExp ^ 2 * U| ≤ z2 + pExp ^ 2 * Um + pExp ^ 2 * Um :=
      t2 (t2 le_rfl hp2U) hp2U
    have k1 : |-(coefA1 (Vk B τ 0 s) * Vk B τ 1 s)| ≤ a 1 * M1 := by
      rw [abs_neg, abs_mul]; exact mul_le_mul ha1 hV1 (abs_nonneg _) ha1'
    have k2 : |coefB1 (Vk B τ 0 s) * Vk B τ 1 s * (Vk B τ 1 s + pExp * U)| ≤ b 1 * M1 * (M1 + pExp * Um) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hb1 hV1 (abs_nonneg _) hb1') hV1U (abs_nonneg _) (by positivity)
    have k3 : |coefB (Vk B τ 0 s) * (zJ B τ' τ 2 s + pExp ^ 2 * U + pExp ^ 2 * U)|
        ≤ b 0 * (z2 + pExp ^ 2 * Um + pExp ^ 2 * Um) := by
      rw [abs_mul]; exact mul_le_mul hb0 h2 (abs_nonneg _) hb0'
    exact (t2 (t2 k1 k2) k3).trans (le_of_eq (by unfold Ab11 At11; ring))
  · rw [A20]; exact ha0
  · rw [A21, abs_mul]; exact mul_le_mul ha1 hV1 (abs_nonneg _) ha1'
  · rw [A22, hV2]
    have k1 : |coefA2 (Vk B τ 0 s) * Vk B τ 1 s ^ 2| ≤ a 2 * M1 ^ 2 := by
      rw [abs_mul, abs_pow]; exact mul_le_mul ha2 (pow_le_pow_left₀ (abs_nonneg _) hV1 2) (by positivity) ha2'
    have k2 : |coefA1 (Vk B τ 0 s) * (zJ B τ' τ 2 s + pExp ^ 2 * U)| ≤ a 1 * (z2 + pExp ^ 2 * Um) := by
      rw [abs_mul]; exact mul_le_mul ha1 (t2 le_rfl hp2U) (abs_nonneg _) ha1'
    exact (t2 k1 k2).trans (le_of_eq (by unfold Ab22 At22; ring))
  · rw [A20]
    have hq : Vk B τ 0 s ^ 2 ≤ M0 ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hV0 2
    unfold coefA
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW0.abs_V1_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms abs_V1_le
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW0.A0_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms A0_jets
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.PW0.coef_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms coef_bounds

end CWFlow.Hairclip.Step3.SA.D1.PW0
