import CWFlow.Hairclip.U1P.U1E

/-!
# WP-19: Theorem U-1 (b): `½ d/dτ B² = ⟨(ρw̃″)″/ρ, χw_τ⟩_ρ` (no boundary term)

`v44/U1_regularity_v44.tex:169`, proof (b): "For `B²`: `w̃` is supported in `|x| ≤ 34.25`, `w̃‴` is Lipschitz, `ρ` is
smooth, so the same computation … has zero boundary terms; on the half line, the boundary terms at `x = 0` vanish by
evenness (`w̃′, w̃‴, ρ′` odd)". Records `writeup/lean_wp/WP19/`.

Two steps: (1) WP-17 `energyV0_identity` (Lemma U:lem:leib) with `W = ρ`, `ζ = 1`, `g = w̃″ = χ″w + 2χ′w′ + χw″`:
`d/dτ B² = 2∫₀^X ρ w̃″ (χw_τ)″`, `X = 32 − σ_tip`; (2) one flux identity (`K6.integral_eq_of_flux`, exceptional set
`{x_{χ0}, x_{χ1}}`) with `R = A q′ − A′q`, `A = ρw̃″`, `q = χw_τ`: `R(X) = 0` (`χ, χ′` vanish), `R(0) = 0`
(`χ′(0) = 0`, `(w_τ)′(0) = 0`, `ρ′(0) = 0`, `w̃‴(0) = 0`, evenness).
-/

open Set Filter Topology MeasureTheory intervalIntegral
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.U1P

open CWFlow.Curve CWFlow.Hairclip Step3 U1 GraphOp

/-- `χ^{(k)}`. -/
abbrev Xk (S : Shrinker) (k : ℕ) : ℝ → ℝ := iteratedDeriv k S.chi

theorem hasDerivAt_Xk (S : Shrinker) {k : ℕ} (hk : k < 3) (x : ℝ) : HasDerivAt (Xk S k) (Xk S (k + 1) x) x :=
  EI.hasDerivAt_iteratedDeriv_of_contDiffAt (n := 3) (EI.contDiff_chi S).contDiffAt hk

theorem continuous_Xk (S : Shrinker) {k : ℕ} (hk : k ≤ 3) : Continuous (Xk S k) :=
  (EI.contDiff_chi S).continuous_iteratedDeriv k (by exact_mod_cast hk)

theorem Xk_zero (S : Shrinker) : Xk S 0 = S.chi := by simp [Xk]

theorem Xk1_zero (S : Shrinker) (hσ : S.sigmaTip ≤ -2.249) : Xk S 1 0 = 0 := by
  have h0 : (0 : ℝ) < S.xChi0 := by unfold Shrinker.xChi0; linarith
  have hev : S.chi =ᶠ[𝓝 0] fun _ => (1 : ℝ) :=
    Filter.eventually_of_mem (Iio_mem_nhds h0) fun y hy => S.chi_of_le (le_of_lt hy)
  simp only [Xk, iteratedDeriv_one, hev.deriv_eq, deriv_const]

theorem Xk0_zero (S : Shrinker) (hσ : S.sigmaTip ≤ -2.249) : Xk S 0 0 = 1 := by
  rw [Xk_zero]; exact S.chi_of_le (by unfold Shrinker.xChi0; linarith)

namespace PathChart

variable {S : Shrinker} {D : SlowData5} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} {𝒪 : Set P4}
  {Aa Ab Aβ : P4 → ℝ} {t lam xi α : ℝ → ℝ} {τ₁ τ' : ℝ}
  (C : PathChart S D.toSlowData I γ θtip 𝒪 Aa Ab Aβ t lam xi α τ₁ τ')

/-- `w̃″ = χ″w + 2χ′w′ + χw″` in explicit form. -/
def gB (p : ℝ × ℝ) : ℝ := Xk S 2 p.2 * C.wk 0 p + 2 * Xk S 1 p.2 * C.wk 1 p + Xk S 0 p.2 * C.wk 2 p

/-- `(χw_τ)″` in explicit form. -/
def gBτ (p : ℝ × ℝ) : ℝ := Xk S 2 p.2 * C.wkτ 0 p + 2 * Xk S 1 p.2 * C.wkτ 1 p + Xk S 0 p.2 * C.wkτ 2 p

theorem w_eq_wk0 (p : ℝ × ℝ) : C.w p = C.wk 0 p := by simp [wk, wFun, PathChart.w]

theorem wt2_eq {σ : ℝ} (hσ : σ ∈ C.T) :
    iteratedDeriv 2 (wTilde S (C.wsl σ)) = fun x => C.gB (σ, x) := by
  have h0 : wTilde S (C.wsl σ) = fun y => Xk S 0 y * C.wk 0 (σ, y) := by
    funext y; simp only [wTilde, Xk_zero, C.w_eq_wk0]
  have h1 : iteratedDeriv 1 (wTilde S (C.wsl σ)) = fun y => Xk S 1 y * C.wk 0 (σ, y) + Xk S 0 y * C.wk 1 (σ, y) := by
    rw [iteratedDeriv_one, h0]
    funext x
    exact ((hasDerivAt_Xk S (k := 0) (by norm_num) x).mul (C.hasDerivAt_wk_x (k := 0) (by norm_num) hσ x)).deriv
  rw [iteratedDeriv_succ, h1]
  funext x
  have h : HasDerivAt (fun y => Xk S 1 y * C.wk 0 (σ, y) + Xk S 0 y * C.wk 1 (σ, y))
      (Xk S 2 x * C.wk 0 (σ, x) + Xk S 1 x * C.wk (0 + 1) (σ, x)
        + (Xk S 1 x * C.wk 1 (σ, x) + Xk S 0 x * C.wk (1 + 1) (σ, x))) x :=
    ((hasDerivAt_Xk S (k := 1) (by norm_num) x).mul (C.hasDerivAt_wk_x (k := 0) (by norm_num) hσ x)).add
      ((hasDerivAt_Xk S (k := 0) (by norm_num) x).mul (C.hasDerivAt_wk_x (k := 1) (by norm_num) hσ x))
  rw [h.deriv, gB]
  ring

variable (H : U1Hyp S D I γ θtip 𝒪 Aa Ab Aβ t lam xi α τ₁ τ')
include C H

/-- `w_τ(τ, ·)` is even on `[−60, 60]`. -/
theorem tauD_even {τ : ℝ} (hτ : τ ∈ Icc τ₁ τ') {y : ℝ} (hy : y ∈ Icc (-XS) XS) :
    tauD τ₁ τ' C.w (τ, -y) = tauD τ₁ τ' C.w (τ, y) := by
  unfold tauD
  exact derivWithin_congr (fun s hs => C.wsl_even H hs hy) (C.wsl_even H hτ hy)

theorem wkτ1_zero {τ : ℝ} (hτ : τ ∈ Icc τ₁ τ') : C.wkτ 1 (τ, 0) = 0 := by
  rw [← C.dxk_tauD H 1 hτ (contDiffAt_psi3_le4 (by norm_num) 0) (contDiffAt_h2_le4 (by norm_num) 0)]
  have hev : ∀ᶠ y in 𝓝 (0 : ℝ), (fun y => tauD τ₁ τ' C.w (τ, y)) (-y) = (fun y => tauD τ₁ τ' C.w (τ, y)) y :=
    Filter.eventually_of_mem (Icc_mem_nhds (by norm_num [XS]) (by norm_num [XS])) fun y hy => C.tauD_even H hτ hy
  exact iteratedDeriv_odd_zero hev (by decide)

/-- **The flux identity of `B²`** at a fixed `τ`. -/
theorem B_flux {τ : ℝ} (hτ : τ ∈ Icc τ₁ τ') :
    (∫ x in (0 : ℝ)..S.xChi1, rho x * (1 * C.gB (τ, x)) * (1 * C.gBτ (τ, x)))
      = ∫ x in (0 : ℝ)..S.xChi1, deriv (deriv fun y => rho y * iteratedDeriv 2 (wTilde S (C.wsl τ)) y) x
          * (S.chi x * tauD τ₁ τ' C.w (τ, x)) := by
  have hT := C.Icc_T hτ
  have hR := C.eiReg_slice H hτ
  have hσ1 := H.tip.1
  have hσ2 := H.tip.2
  have hX : (0 : ℝ) ≤ S.xChi1 := by unfold Shrinker.xChi1; linarith
  have hX60 : S.xChi1 ≤ 60 := by unfold Shrinker.xChi1; linarith
  set wt := wTilde S (C.wsl τ) with hwt
  have hI : ∀ x ∈ Icc (0 : ℝ) S.xChi1, x ∈ Ioo (-1 : ℝ) 61 := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  -- jets of `w̃`
  have hW2 : ∀ x ∈ Ioo (-1 : ℝ) 61, HasDerivAt (iteratedDeriv 2 wt) (iteratedDeriv 3 wt x) x := fun x hx =>
    EI.hasDerivAt_iteratedDeriv_of_contDiffAt (EI.reg_wt_cd3 S hR hx) (by norm_num)
  have hW3 : ∀ x ∈ Ioo (-1 : ℝ) 61, x ≠ S.xChi0 → x ≠ S.xChi1 →
      HasDerivAt (iteratedDeriv 3 wt) (iteratedDeriv 4 wt x) x := fun x hx h0 h1 =>
    EI.hasDerivAt_iteratedDeriv_of_contDiffAt (EI.reg_wt_cd4 S hR hx h0 h1) (by norm_num)
  have hW2c : ContinuousOn (iteratedDeriv 2 wt) (Icc 0 S.xChi1) := fun x hx =>
    (hW2 x (hI x hx)).continuousAt.continuousWithinAt
  have hW3c : ContinuousOn (iteratedDeriv 3 wt) (Icc 0 S.xChi1) := fun x hx =>
    (EI.continuousAt_iteratedDeriv_of_contDiffAt (EI.reg_wt_cd3 S hR (hI x hx)) le_rfl).continuousWithinAt
  -- `ρ`, `φ′`
  have hρ : ∀ x, HasDerivAt rho (-(dphi x * rho x)) x := EI.hasDerivAt_rho
  have hdφd : Differentiable ℝ dphi := K6.contDiff_dphi.differentiable (by norm_num)
  have hdφc : Continuous dphi := K6.contDiff_dphi.continuous
  have hddφc : Continuous (deriv dphi) := K6.contDiff_dphi.continuous_deriv (by norm_num)
  -- `A = ρ w̃″`, `A₁ = A′`, `A₂ = A₁′` (off `x_{χ0}, x_{χ1}`)
  set A : ℝ → ℝ := fun y => rho y * iteratedDeriv 2 wt y with hA
  set A1 : ℝ → ℝ := fun y => -(dphi y * rho y) * iteratedDeriv 2 wt y + rho y * iteratedDeriv 3 wt y with hA1
  set A2 : ℝ → ℝ := fun y => (-(deriv dphi y * rho y + dphi y * -(dphi y * rho y))) * iteratedDeriv 2 wt y
    + -(dphi y * rho y) * iteratedDeriv 3 wt y + (-(dphi y * rho y) * iteratedDeriv 3 wt y
    + rho y * iteratedDeriv 4 wt y) with hA2
  have hAd : ∀ x ∈ Ioo (-1 : ℝ) 61, HasDerivAt A (A1 x) x := fun x hx => (hρ x).mul (hW2 x hx)
  have hA1d : ∀ x ∈ Ioo (-1 : ℝ) 61, x ≠ S.xChi0 → x ≠ S.xChi1 → HasDerivAt A1 (A2 x) x := by
    intro x hx h0 h1
    have h := (((hdφd x).hasDerivAt.mul (hρ x)).neg.mul (hW2 x hx)).add ((hρ x).mul (hW3 x hx h0 h1))
    exact h
  have hdA : ∀ x ∈ Ioo (-1 : ℝ) 61, deriv A =ᶠ[𝓝 x] A1 := fun x hx =>
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy => (hAd y hy).deriv
  have hddA : ∀ x ∈ Ioo (-1 : ℝ) 61, x ≠ S.xChi0 → x ≠ S.xChi1 → deriv (deriv A) x = A2 x := fun x hx h0 h1 => by
    rw [(hdA x hx).deriv_eq, (hA1d x hx h0 h1).deriv]
  -- `q = χ w_τ` and its jets
  set Q : ℝ → ℝ := fun y => Xk S 0 y * C.wkτ 0 (τ, y) with hQ
  set Q1 : ℝ → ℝ := fun y => Xk S 1 y * C.wkτ 0 (τ, y) + Xk S 0 y * C.wkτ 1 (τ, y) with hQ1
  have hQd : ∀ x, HasDerivAt Q (Q1 x) x := fun x =>
    (hasDerivAt_Xk S (k := 0) (by norm_num) x).mul (C.hasDerivAt_wkτ_x (k := 0) (by norm_num) hT x)
  have hQ1d : ∀ x, HasDerivAt Q1 (C.gBτ (τ, x)) x := by
    intro x
    have h := ((hasDerivAt_Xk S (k := 1) (by norm_num) x).mul (C.hasDerivAt_wkτ_x (k := 0) (by norm_num) hT x)).add
      ((hasDerivAt_Xk S (k := 0) (by norm_num) x).mul (C.hasDerivAt_wkτ_x (k := 1) (by norm_num) hT x))
    refine h.congr_deriv ?_
    simp only [gBτ]; ring
  have hcwτ : ∀ k ≤ 4, Continuous fun x => C.wkτ k (τ, x) := by
    intro k hk
    have h0 : Continuous fun x => pxk k (pt C.uC) (τ, x) :=
      (continuousOn_pxk C.Om_open (pt_smooth C.Om_open C.uC_sm) k).comp_continuous
        (continuous_const.prodMk continuous_id) (fun x => (⟨hT, mem_univ x⟩ : (τ, x) ∈ C.Om))
    show Continuous fun x => pxk k (pt C.uC) (τ, x) - U1Hyp.adot D Aβ t lam xi α τ * iteratedDeriv k D.psi3 x
      - 2 * α τ * U1Hyp.adot D Aβ t lam xi α τ * iteratedDeriv k D.h2 x
    exact (h0.sub (continuous_const.mul (cont_psi3_le4 (D := D) hk))).sub
      (continuous_const.mul (cont_h2_le4 (D := D) hk))
  have hQc : Continuous Q := (continuous_Xk S (by norm_num)).mul (hcwτ 0 (by norm_num))
  have hQ2c : Continuous fun x => C.gBτ (τ, x) :=
    (((continuous_Xk S (by norm_num)).mul (hcwτ 0 (by norm_num))).add
      ((continuous_const.mul (continuous_Xk S (by norm_num))).mul (hcwτ 1 (by norm_num)))).add
      ((continuous_Xk S (by norm_num)).mul (hcwτ 2 (by norm_num)))
  -- the integrands
  have hgB : ∀ x, C.gB (τ, x) = iteratedDeriv 2 wt x := fun x => by rw [hwt, C.wt2_eq hT]
  have hQeq : ∀ x, S.chi x * tauD τ₁ τ' C.w (τ, x) = Q x := fun x => by
    simp only [hQ, Xk_zero, C.tauD_eq H hτ x, wkτ, pxk_zero, iteratedDeriv_zero]
  have hL : (∫ x in (0 : ℝ)..S.xChi1, rho x * (1 * C.gB (τ, x)) * (1 * C.gBτ (τ, x)))
      = ∫ x in (0 : ℝ)..S.xChi1, A x * C.gBτ (τ, x) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [hA, hgB, one_mul]
  have hRt : (∫ x in (0 : ℝ)..S.xChi1, deriv (deriv fun y => rho y * iteratedDeriv 2 wt y) x
          * (S.chi x * tauD τ₁ τ' C.w (τ, x))) = ∫ x in (0 : ℝ)..S.xChi1, deriv (deriv A) x * Q x := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [hQeq]; rfl
  rw [hL, hRt]
  -- the flux
  have hAc : ContinuousOn A (Icc 0 S.xChi1) := EI.continuous_rho.continuousOn.mul hW2c
  have hA1c : ContinuousOn A1 (Icc 0 S.xChi1) :=
    ((hdφc.mul EI.continuous_rho).neg.continuousOn.mul hW2c).add (EI.continuous_rho.continuousOn.mul hW3c)
  have hQ1c : Continuous Q1 :=
    ((continuous_Xk S (by norm_num)).mul (hcwτ 0 (by norm_num))).add
      ((continuous_Xk S (by norm_num)).mul (hcwτ 1 (by norm_num)))
  have hR0 : A 0 * Q1 0 - A1 0 * Q 0 = 0 := by
    have hw3 : iteratedDeriv 3 wt 0 = 0 := (EI.wt_jet_zero_left S hR hσ2).2
    simp only [hA, hA1, hQ1, Xk1_zero S hσ2, Xk0_zero S hσ2, C.wkτ1_zero H hτ, EI.dphi_zero, hw3]
    ring
  have hRX : A S.xChi1 * Q1 S.xChi1 - A1 S.xChi1 * Q S.xChi1 = 0 := by
    have c0 : Xk S 0 S.xChi1 = 0 := EI.chi_jet_zero_right S (by norm_num)
    have c1 : Xk S 1 S.xChi1 = 0 := EI.chi_jet_zero_right S (by norm_num)
    simp only [hQ1, hQ, c0, c1]
    ring
  -- bound of `deriv (deriv A) * Q` off the two corners
  obtain ⟨K4, hK4⟩ := EI.reg_wt4_bound S hR
  set c : ℝ → ℝ := fun y => ((-(deriv dphi y * rho y + dphi y * -(dphi y * rho y))) * iteratedDeriv 2 wt y
    + -(dphi y * rho y) * iteratedDeriv 3 wt y + (-(dphi y * rho y) * iteratedDeriv 3 wt y)) * Q y with hc
  have hcc : ContinuousOn c (Icc 0 S.xChi1) :=
    ((((hddφc.mul EI.continuous_rho).add (hdφc.mul (hdφc.mul EI.continuous_rho).neg)).neg.continuousOn.mul
      hW2c).add ((hdφc.mul EI.continuous_rho).neg.continuousOn.mul hW3c) |>.add
      ((hdφc.mul EI.continuous_rho).neg.continuousOn.mul hW3c)).mul hQc.continuousOn
  obtain ⟨Kc, hKc⟩ := isCompact_Icc.exists_bound_of_continuousOn hcc
  obtain ⟨Kq, hKq⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((EI.continuous_rho.mul hQc).continuousOn : ContinuousOn (fun y => rho y * Q y) (Icc 0 S.xChi1))
  have hgi : IntervalIntegrable (fun x => deriv (deriv A) x * Q x) volume 0 S.xChi1 := by
    refine EI.intervalIntegrable_of_bdd_off (M := Kc + Kq * |K4|) hX
      ((measurable_deriv _).mul hQc.measurable) {S.xChi0, S.xChi1} fun x hx hB => ?_
    have h0 : x ≠ S.xChi0 := fun h => hB (by simp [h])
    have h1 : x ≠ S.xChi1 := fun h => hB (by simp [h])
    rw [hddA x (hI x hx) h0 h1]
    have he : A2 x * Q x = c x + rho x * Q x * iteratedDeriv 4 wt x := by simp only [hA2, hc]; ring
    rw [he]
    have e1 : |c x| ≤ Kc := by simpa [Real.norm_eq_abs] using hKc x hx
    have e2 : |rho x * Q x| ≤ Kq := by simpa [Real.norm_eq_abs] using hKq x hx
    have e3 : |iteratedDeriv 4 wt x| ≤ |K4| := (hK4 x ⟨hx.1, hx.2.trans hX60⟩ h0 h1).trans (le_abs_self _)
    calc |c x + rho x * Q x * iteratedDeriv 4 wt x| ≤ |c x| + |rho x * Q x| * |iteratedDeriv 4 wt x| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ Kc + Kq * |K4| := by gcongr; exact (abs_nonneg _).trans e2
  refine K6.integral_eq_of_flux (R := fun x => A x * Q1 x - A1 x * Q x) hX {S.xChi0, S.xChi1}
    ((hAc.mul hQ1c.continuousOn).sub (hA1c.mul hQc.continuousOn)) hR0 hRX (fun x hx hB => ?_)
    ((hAc.mul hQ2c.continuousOn).intervalIntegrable_of_Icc hX) hgi
  have h0 : x ≠ S.xChi0 := fun h => hB (by simp [h])
  have h1 : x ≠ S.xChi1 := fun h => hB (by simp [h])
  have hx' : x ∈ Ioo (-1 : ℝ) 61 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h := ((hAd x hx').mul (hQ1d x)).sub ((hA1d x hx' h0 h1).mul (hQd x))
  refine h.congr_deriv ?_
  rw [hddA x hx' h0 h1]
  ring

/-- **`½ d/dτ B² = ⟨(ρw̃″)″/ρ, χw_τ⟩_ρ`, continuous** (U1:169). -/
theorem f_B : (∀ τ ∈ Icc τ₁ τ',
    HasDerivWithinAt (fun σ => shapeRhoSq S (fun y => wFun D.toSlowData α C.uC (σ, y)) 2)
      (rhsB S (wFun D.toSlowData α C.uC) (tauD τ₁ τ' (wFun D.toSlowData α C.uC)) τ) (Icc τ₁ τ') τ) ∧
    ContinuousOn (rhsB S (wFun D.toSlowData α C.uC) (tauD τ₁ τ' (wFun D.toSlowData α C.uC))) (Icc τ₁ τ') := by
  have hX : (0 : ℝ) ≤ S.xChi1 := by have := H.tip.2; unfold Shrinker.xChi1; linarith
  have hcz : ∀ k ≤ 3, ContinuousOn (fun p : ℝ × ℝ => Xk S k p.2) (Icc τ₁ τ' ×ˢ Icc 0 S.xChi1) := fun k hk =>
    (continuous_Xk S hk).comp_continuousOn continuousOn_snd
  have hcw : ∀ k ≤ 4, ContinuousOn (C.wk k) (Icc τ₁ τ' ×ˢ Icc 0 S.xChi1) := fun k hk =>
    (C.wk_cont H k (cont_psi3_le4 (D := D) hk).continuousOn (cont_h2_le4 (D := D) hk).continuousOn).mono
      fun p hp => ⟨hp.1, mem_univ _⟩
  have hcwτ : ∀ k ≤ 4, ContinuousOn (C.wkτ k) (Icc τ₁ τ' ×ˢ Icc 0 S.xChi1) := fun k hk =>
    (C.wkτ_cont H k (cont_psi3_le4 (D := D) hk).continuousOn (cont_h2_le4 (D := D) hk).continuousOn).mono
      fun p hp => ⟨hp.1, mem_univ _⟩
  have hgc : ContinuousOn C.gB (Icc τ₁ τ' ×ˢ Icc 0 S.xChi1) :=
    (((hcz 2 (by norm_num)).mul (hcw 0 (by norm_num))).add
      ((continuousOn_const.mul (hcz 1 (by norm_num))).mul (hcw 1 (by norm_num)))).add
      ((hcz 0 (by norm_num)).mul (hcw 2 (by norm_num)))
  have hgτc : ContinuousOn C.gBτ (Icc τ₁ τ' ×ˢ Icc 0 S.xChi1) :=
    (((hcz 2 (by norm_num)).mul (hcwτ 0 (by norm_num))).add
      ((continuousOn_const.mul (hcz 1 (by norm_num))).mul (hcwτ 1 (by norm_num)))).add
      ((hcz 0 (by norm_num)).mul (hcwτ 2 (by norm_num)))
  have hd : ∀ x ∈ Icc (0 : ℝ) S.xChi1, ∀ τ ∈ Ioo τ₁ τ', HasDerivAt (fun s => C.gB (s, x)) (C.gBτ (τ, x)) τ := by
    intro x _ τ hτ
    have hτ' := Ioo_subset_Icc_self hτ
    have h0 := C.hasDerivWithinAt_wk H 0 hτ' x
    have h1 := C.hasDerivWithinAt_wk H 1 hτ' x
    have h2 := C.hasDerivWithinAt_wk H 2 hτ' x
    have h : HasDerivWithinAt (fun s => C.gB (s, x)) (C.gBτ (τ, x)) (Icc τ₁ τ') τ := by
      have := ((h0.const_mul (Xk S 2 x)).add ((h1.const_mul (2 * Xk S 1 x)))).add (h2.const_mul (Xk S 0 x))
      refine this.congr_deriv ?_
      simp only [gBτ]; try ring
    exact C.hasDerivAt_of_within H h hτ
  obtain ⟨hE, hEc⟩ := energyV0_identity rho (fun _ => 1) C.gB C.gBτ 0 S.xChi1 τ₁ τ' hX
    EI.continuous_rho.continuousOn continuousOn_const hgc hgτc hd
  have hV : ∀ σ ∈ Icc τ₁ τ', shapeRhoSq S (fun y => wFun D.toSlowData α C.uC (σ, y)) 2
      = V0sq rho (fun _ => 1) C.gB 0 S.xChi1 σ := by
    intro σ hσ
    simp only [shapeRhoSq, normRhoSq, V0sq, one_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    show rho x * iteratedDeriv 2 (wTilde S (C.wsl σ)) x ^ 2 = _
    rw [C.wt2_eq (C.Icc_T hσ)]
  have hP : ∀ τ ∈ Icc τ₁ τ', rhsB S (wFun D.toSlowData α C.uC) (tauD τ₁ τ' (wFun D.toSlowData α C.uC)) τ
      = 2 * V0pair rho (fun _ => 1) C.gB C.gBτ 0 S.xChi1 τ := by
    intro τ hτ
    unfold rhsB ipRho V0pair
    rw [C.B_flux H hτ]
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hρ : rho x ≠ 0 := (rho_pos x).ne'
    show rho x * (deriv (deriv fun y => rho y * iteratedDeriv 2 (wTilde S (C.wsl τ)) y) x / rho x)
        * (S.chi x * tauD τ₁ τ' C.w (τ, x)) = _
    field_simp
  refine ⟨fun τ hτ => ?_, (continuousOn_const.mul hEc).congr fun τ hτ => hP τ hτ⟩
  rw [hP τ hτ]
  exact (hE τ hτ).congr (fun σ hσ => hV σ hσ) (hV τ hτ)

end PathChart

end CWFlow.Hairclip.U1P
