import CWFlow.Hairclip.ModM.FFields
import CWFlow.Hairclip.E02S.E0Comm

/-!
# Unit M (M1b, review M-4): the G-e and G-f (U-3) pairing fields derived from `NumModFF`

* `EA_of_FF` (`NumMod.EA*`), `EB_of_FF` (`NumMod.EB*`): `A₁(u) + w = −u₀ + (u₀′ + w′)q/α_g`,
  `B₁(u) = (u₀′ + w′)cos θ/α_g`, `α_g = 1 − k(u₀ + w) ≥ AGL` (`agC`, `agS` + `EBox`); the `α`-part pointwise
  (`|u₀| ≤ |α|(|ψ̂₃| + 10⁻³|ĥ₂|)`), the `w′`-part by Cauchy–Schwarz on the core (`χ = 1`, `w̃′ = w′` there) and by the
  strip sup; `FFields.row_core`.
* `SU_of_FF` (`NumMod.SU*`): `[L,χ]w = −Σ_i coef_i w^{(i)}` off `x_χ₀, x_χ₁` (Leibniz, as `E2Comm.pComm_eq`), and
  `coef_i = 0` left of the strip.
-/

open Set MeasureTheory intervalIntegral Filter Topology

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.K6
  CWFlow.Hairclip.Toolkit

variable {S : Shrinker} {D : SlowData}

/-! ### Small facts -/

theorem chi_mem01 (x : ℝ) : 0 ≤ S.chi x ∧ S.chi x ≤ 1 := ⟨chi32_nonneg _, chi32_le_one _⟩

theorem cont_dpsi3 : Continuous (deriv D.psi3) := D.psi3_contDiff.continuous_deriv (by norm_num)
theorem cont_dh2 : Continuous (deriv D.h2) := D.h2_contDiff.continuous_deriv (by norm_num)

theorem deriv_u0_eq (α x : ℝ) : deriv (u0 D α) x = α * deriv D.psi3 x + α ^ 2 * deriv D.h2 x := by
  have h1 : DifferentiableAt ℝ D.psi3 x := D.psi3_contDiff.differentiable (by norm_num) x
  have h2 : DifferentiableAt ℝ D.h2 x := D.h2_contDiff.differentiable (by norm_num) x
  show deriv (fun y => α * D.psi3 y + α ^ 2 * D.h2 y) x = _
  exact ((h1.hasDerivAt.const_mul α).add (h2.hasDerivAt.const_mul (α ^ 2))).deriv

theorem cont_du0 (α : ℝ) : Continuous (deriv (u0 D α)) := by
  have e : deriv (u0 D α) = fun x => α * deriv D.psi3 x + α ^ 2 * deriv D.h2 x := funext (deriv_u0_eq α)
  rw [e]; exact (continuous_const.mul cont_dpsi3).add (continuous_const.mul cont_dh2)

theorem cont_u0' (α : ℝ) : Continuous (u0 D α) := (u0_contDiff D α).continuous

theorem abs_lin_le {α a b : ℝ} (hα : |α| ≤ 1e-3) : |α * a + α ^ 2 * b| ≤ |α| * (|a| + 1e-3 * |b|) := by
  have h1 : |α * a + α ^ 2 * b| ≤ |α| * |a| + |α| ^ 2 * |b| := by
    calc _ ≤ |α * a| + |α ^ 2 * b| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_pow]
  have h2 : |α| ^ 2 * |b| ≤ |α| * (1e-3 * |b|) := by
    have := mul_le_mul_of_nonneg_left hα (abs_nonneg α)
    nlinarith [abs_nonneg b, abs_nonneg α]
  nlinarith

theorem abs_lin_le' {α a b : ℝ} (hα : |α| ≤ 1e-3) : |α * a + α ^ 2 * b| ≤ 1e-3 * |a| + 1e-6 * |b| := by
  have h := abs_lin_le (a := a) (b := b) hα
  have h3 : |α| * (|a| + 1e-3 * |b|) ≤ 1e-3 * (|a| + 1e-3 * |b|) :=
    mul_le_mul_of_nonneg_right hα (by positivity)
  linarith

/-- `α_g ≥ AGL` on `[0, x_χ₁]` (`agC`, `agS`, `EBox`). -/
theorem alG_ge {C : ModC} (F : NumModFF S D C) {α : ℝ} {w : ℝ → ℝ} (he : EBox S α w) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) S.xChi1) : AGL ≤ alG (S.k x) (uOf D α w x) := by
  have hu : |u0 D α x| ≤ 1e-3 * |D.psi3 x| + 1e-6 * |D.h2 x| := abs_lin_le' he.1
  have hk := abs_nonneg (S.k x)
  have key : ∀ η : ℝ, |w x| ≤ η → |S.k x| * (1e-3 * |D.psi3 x| + 1e-6 * |D.h2 x| + η) ≤ 1 - AGL →
      AGL ≤ alG (S.k x) (uOf D α w x) := by
    intro η hw hb
    have : S.k x * (u0 D α x + w x) ≤ |S.k x| * (1e-3 * |D.psi3 x| + 1e-6 * |D.h2 x| + η) := by
      calc S.k x * (u0 D α x + w x) ≤ |S.k x * (u0 D α x + w x)| := le_abs_self _
        _ = |S.k x| * |u0 D α x + w x| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) hk
    unfold alG uOf; linarith
  rcases le_total x S.xChi0 with h | h
  · exact key 0.01 (he.2.1 x ⟨hx.1, h⟩) (F.agC x ⟨hx.1, h⟩)
  · exact key 0.02 (he.2.2 x ⟨h, hx.2⟩) (F.agS x ⟨h, hx.2⟩)

theorem iteratedDeriv_chi_left {x : ℝ} (hx : x < S.xChi0) {k : ℕ} (hk : 1 ≤ k) : iteratedDeriv k S.chi x = 0 := by
  have he : S.chi =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
    Filter.eventuallyEq_of_mem (Iio_mem_nhds hx) fun z hz => S.chi_of_le (le_of_lt hz)
  rw [he.iteratedDeriv_eq k, iteratedDeriv_const, if_neg (by omega)]

theorem deriv_chi_le {x : ℝ} (hx : x ≤ S.xChi0) : deriv S.chi x = 0 := by
  rcases lt_or_eq_of_le hx with hl | he
  · simpa [iteratedDeriv_one] using iteratedDeriv_chi_left hl (k := 1) le_rfl
  · subst he
    have := chi_jet_zero_left (S := S) (k := 1) le_rfl (by norm_num)
    simpa [iteratedDeriv_one] using this

theorem ga_abs {b : ℝ} {f : ℝ → ℝ} (hf : GA b f) : GA b fun x => |f x| := by
  obtain ⟨hm, M, hM⟩ := hf
  refine ⟨?_, M, ?_⟩
  · have := hm.norm; simpa [Real.norm_eq_abs] using this
  · filter_upwards [hM] with x hx; rwa [abs_abs]

/-! ### `W₁` dominates `‖w′‖_{ρ,[0,x_χ₀]}` -/

theorem wl2_dw_le_W1 (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) {w : ℝ → ℝ}
    (h1 : ContDiffOn ℝ 1 w (Ioo (-1) 61)) : wl2 rho 0 S.xChi0 (deriv w) ≤ (normsOf S w).W1 := by
  have hX0 : 0 ≤ S.xChi0 := by unfold Shrinker.xChi0; linarith
  have hX01 : S.xChi0 ≤ S.xChi1 := by unfold Shrinker.xChi0 Shrinker.xChi1; linarith
  have hX1 : S.xChi1 ≤ 34.25 := by unfold Shrinker.xChi1; linarith
  have sub : Icc (0 : ℝ) S.xChi1 ⊆ Ioo (-1) 61 := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hwt : ContDiffOn ℝ 1 (wTilde S w) (Ioo (-1) 61) :=
    ((EI.contDiff_chi S).of_le (by norm_num)).contDiffOn.mul h1
  have cdt : ContinuousOn (iteratedDeriv 1 (wTilde S w)) (Icc 0 S.xChi1) :=
    (EI.continuousOn_iteratedDeriv_of isOpen_Ioo hwt (j := 1) le_rfl).mono sub
  have eq : ∀ x ∈ Icc (0 : ℝ) S.xChi0, iteratedDeriv 1 (wTilde S w) x = deriv w x := by
    intro x hx
    have hxo : x ∈ Ioo (-1 : ℝ) 61 := sub ⟨hx.1, hx.2.trans hX01⟩
    have dw : DifferentiableAt ℝ w x := (h1.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hxo)
    have dc : DifferentiableAt ℝ S.chi x := (EI.contDiff_chi S).differentiable (by norm_num) x
    rw [iteratedDeriv_one]
    show deriv (fun y => S.chi y * w y) x = _
    have hd : HasDerivAt (fun y => S.chi y * w y) (deriv S.chi x * w x + S.chi x * deriv w x) x :=
      dc.hasDerivAt.mul dw.hasDerivAt
    rw [hd.deriv, deriv_chi_le hx.2, S.chi_of_le hx.2]; ring
  have e1 : wl2 rho 0 S.xChi0 (deriv w) = wl2 rho 0 S.xChi0 (iteratedDeriv 1 (wTilde S w)) := by
    unfold wl2; congr 1
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hX0] at hx
    simp only [eq x hx]
  rw [e1]
  have hii : IntervalIntegrable (fun x => rho x * iteratedDeriv 1 (wTilde S w) x ^ 2) volume 0 S.xChi1 :=
    ii_of_cont (xChi1_nonneg' hhi) (continuous_rhoE.continuousOn.mul (cdt.pow 2))
  exact wl2_mono_interval (W := rho) (f := iteratedDeriv 1 (wTilde S w)) (a := 0) (b := S.xChi0) (c := 0)
    (d := S.xChi1) le_rfl hX0 hX01 (fun x _ => (rho_pos' x).le) hii

/-! ### The `E` rows -/

section rows

variable {C : ModC} {CE : EIC} {C2 : E02C} (h : ModArith C CE C2) (F : NumModFF S D C)
  (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (hf3 : Continuous D.f3)

include h F hlo hhi hf3

omit h F hlo hhi in
theorem cont_fJ (j : Fin 3) : Continuous (fJ S D j) := by
  fin_cases j
  · exact cont_chi.mul (EIMod.continuous_p S)
  · exact cont_chi.mul continuous_psi2
  · exact hf3

omit F hlo hhi hf3 in
theorem vec_nn (j : Fin 3) :
    0 ≤ e1V C j ∧ 0 ≤ Pq1V C j ∧ 0 ≤ Pq0V C j ∧ 0 ≤ ISqV C j ∧ 0 ≤ ISqkV C j ∧
      0 ≤ e2V C j ∧ 0 ≤ Pc1V C j ∧ 0 ≤ Pc0V C j ∧ 0 ≤ IScV C j ∧ 0 ≤ ISckV C j := by
  fin_cases j
  · exact ⟨h.e1_0_nn, h.Pq1_0_nn, h.Pq0_0_nn, h.ISq_0_nn, h.ISqk_0_nn, h.e2_0_nn, h.Pc1_0_nn, h.Pc0_0_nn,
      h.ISc_0_nn, h.ISck_0_nn⟩
  · exact ⟨h.e1_1_nn, h.Pq1_1_nn, h.Pq0_1_nn, h.ISq_1_nn, h.ISqk_1_nn, h.e2_1_nn, h.Pc1_1_nn, h.Pc0_1_nn,
      h.ISc_1_nn, h.ISck_1_nn⟩
  · exact ⟨h.e1_2_nn, h.Pq1_2_nn, h.Pq0_2_nn, h.ISq_2_nn, h.ISqk_2_nn, h.e2_2_nn, h.Pc1_2_nn, h.Pc0_2_nn,
      h.ISc_2_nn, h.ISck_2_nn⟩

/-- The common setting of the two rows: `X₀ ≤ X₁`, `w` differentiable on `[0, X₁]`, `α_g ≥ AGL`. -/
theorem row_setting {α : ℝ} {w : ℝ → ℝ} (he : EBox S α w) (h1 : ContDiffOn ℝ 1 w (Ioo (-1) 61)) :
    0 ≤ S.xChi0 ∧ S.xChi0 ≤ S.xChi1 ∧ (∀ x ∈ Icc (0 : ℝ) S.xChi1, DifferentiableAt ℝ w x) ∧
      ContinuousOn w (Icc 0 S.xChi1) ∧ ContinuousOn (deriv w) (Icc 0 S.xChi1) ∧
      ContinuousOn (fun x => alG (S.k x) (uOf D α w x)) (Icc 0 S.xChi1) ∧
      (∀ x ∈ Icc (0 : ℝ) S.xChi1, AGL ≤ alG (S.k x) (uOf D α w x)) := by
  have hX0 : 0 ≤ S.xChi0 := by unfold Shrinker.xChi0; linarith
  have hX01 : S.xChi0 ≤ S.xChi1 := by unfold Shrinker.xChi0 Shrinker.xChi1; linarith
  have hX1 : S.xChi1 ≤ 34.25 := by unfold Shrinker.xChi1; linarith
  have sub : Icc (0 : ℝ) S.xChi1 ⊆ Ioo (-1) 61 := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have cw : ContinuousOn w (Icc 0 S.xChi1) := h1.continuousOn.mono sub
  have cdw : ContinuousOn (deriv w) (Icc 0 S.xChi1) := by
    have := (EI.continuousOn_iteratedDeriv_of isOpen_Ioo h1 (j := 1) le_rfl).mono sub
    simpa [iteratedDeriv_one] using this
  refine ⟨hX0, hX01, fun x hx => (h1.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds (sub hx)),
    cw, cdw, ?_, fun x hx => alG_ge F he hx⟩
  unfold alG uOf
  exact continuousOn_const.sub ((EIMod.continuous_k S).continuousOn.mul ((cont_u0' α).continuousOn.add cw))

omit h F hlo hhi hf3 in
theorem deriv_uOf_eq {α : ℝ} {w : ℝ → ℝ} {x : ℝ} (hw : DifferentiableAt ℝ w x) :
    deriv (uOf D α w) x = deriv (u0 D α) x + deriv w x := by
  have h0 : DifferentiableAt ℝ (u0 D α) x := (u0_contDiff D α).differentiable (by norm_num) x
  show deriv (fun y => u0 D α y + w y) x = _
  exact deriv_add h0 hw

/-- **G-e, row `a`, derived** (`NumMod.EA*` for `j = 0, 1, 2`). -/
theorem EA_of_FF (j : Fin 3) (α : ℝ) (w : ℝ → ℝ) (S0 S1 : ℝ) (he : EBox S α w)
    (h1 : ContDiffOn ℝ 1 w (Ioo (-1) 61)) (hs : ∀ x ∈ Icc S.xChi0 S.xChi1, |w x| ≤ S0 ∧ |deriv w x| ≤ S1) :
    |ipRho S (chiA1 S D α w) (fJ S D j) + ipRho S (wTilde S w) (fJ S D j)|
      ≤ eRow (e1V C j) (Pq1V C j) (Pq0V C j) (ISqV C j) (ISqkV C j) |α| (normsOf S w).W1 (normsOf S w).A S1 S0 := by
  obtain ⟨hX0, hX01, dw, cw, cdw, cg, hg⟩ := row_setting h F hlo hhi hf3 he h1
  have hX1 : 0 ≤ S.xChi1 := hX0.trans hX01
  have cf := (cont_fJ (S := S) hf3 j).continuousOn (s := Icc 0 S.xChi1)
  have cq := (EIMod.continuous_q S).continuousOn (s := Icc 0 S.xChi1)
  have cchi := (cont_chi (S := S)).continuousOn (s := Icc 0 S.xChi1)
  have cr := continuous_rhoE.continuousOn (s := Icc 0 S.xChi1)
  set g : ℝ → ℝ := fun x => alG (S.k x) (uOf D α w x) with hgdef
  have hgne : ∀ x ∈ Icc (0 : ℝ) S.xChi1, g x ≠ 0 := fun x hx => (AGL_pos.trans_le (hg x hx)).ne'
  set pa : ℝ → ℝ := fun x => S.chi x * (-(u0 D α x) + deriv (u0 D α) x * S.q x / g x) with hpadef
  have cpa : ContinuousOn pa (Icc 0 S.xChi1) :=
    cchi.mul ((cont_u0' α).continuousOn.neg.add (((cont_du0 α).continuousOn.mul cq).div cg hgne))
  have cGa : ContinuousOn (GaA S D) (Icc 0 S.xChi1) := by
    have : Continuous (GaA S D) := by
      unfold GaA
      exact ((D.psi3_contDiff.continuous.abs.add (continuous_const.mul D.h2_contDiff.continuous.abs)).add
        (((EIMod.continuous_q S).abs.mul (cont_dpsi3.abs.add (continuous_const.mul cont_dh2.abs))).div_const _))
    exact this.continuousOn
  have hpa : ∀ x ∈ Icc (0 : ℝ) S.xChi1, |pa x| ≤ |α| * GaA S D x := by
    intro x hx
    have hgx := hg x hx
    have gp : 0 < g x := AGL_pos.trans_le hgx
    obtain ⟨c0, c1⟩ := chi_mem01 (S := S) x
    have hu : |u0 D α x| ≤ |α| * (|D.psi3 x| + 1e-3 * |D.h2 x|) := abs_lin_le he.1
    have hu' : |deriv (u0 D α) x| ≤ |α| * (|deriv D.psi3 x| + 1e-3 * |deriv D.h2 x|) := by
      rw [deriv_u0_eq]; exact abs_lin_le he.1
    have hq : |deriv (u0 D α) x * S.q x / g x|
        ≤ |α| * (|deriv D.psi3 x| + 1e-3 * |deriv D.h2 x|) * |S.q x| / AGL := by
      rw [abs_div, abs_mul, abs_of_pos gp]
      calc |deriv (u0 D α) x| * |S.q x| / g x ≤ |deriv (u0 D α) x| * |S.q x| / AGL :=
            div_le_div_of_nonneg_left (by positivity) AGL_pos hgx
        _ ≤ _ := by gcongr; exact AGL_pos.le
    have hin : |-(u0 D α x) + deriv (u0 D α) x * S.q x / g x| ≤ |α| * GaA S D x := by
      calc |-(u0 D α x) + deriv (u0 D α) x * S.q x / g x|
          ≤ |u0 D α x| + |deriv (u0 D α) x * S.q x / g x| := by
            rw [← abs_neg (u0 D α x)]; exact abs_add_le _ _
        _ ≤ |α| * (|D.psi3 x| + 1e-3 * |D.h2 x|) + |α| * (|deriv D.psi3 x| + 1e-3 * |deriv D.h2 x|) * |S.q x| / AGL :=
            add_le_add hu hq
        _ = |α| * GaA S D x := by unfold GaA; ring
    show |S.chi x * (-(u0 D α x) + deriv (u0 D α) x * S.q x / g x)| ≤ _
    rw [abs_mul, abs_of_nonneg c0]
    calc S.chi x * |-(u0 D α x) + deriv (u0 D α) x * S.q x / g x| ≤ 1 * (|α| * GaA S D x) :=
          mul_le_mul c1 hin (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hdw : ∀ x ∈ Icc S.xChi0 S.xChi1, |deriv w x| ≤ S1 := fun x hx => (hs x hx).2
  -- the pairing as one integral
  have ptw : ∀ x ∈ Icc (0 : ℝ) S.xChi1,
      chiA1 S D α w x = pa x + S.chi x * (deriv w x * S.q x / g x) - wTilde S w x := by
    intro x hx
    simp only [chiA1, A1, pa, g, wTilde]
    rw [deriv_uOf_eq (dw x hx)]
    unfold uOf; ring
  have cB : ContinuousOn (fun x => pa x + S.chi x * (deriv w x * S.q x / g x)) (Icc 0 S.xChi1) :=
    cpa.add (cchi.mul ((cdw.mul cq).div cg hgne))
  have cwt : ContinuousOn (wTilde S w) (Icc 0 S.xChi1) := cchi.mul cw
  have cA : ContinuousOn (chiA1 S D α w) (Icc 0 S.xChi1) := (cB.sub cwt).congr fun x hx => ptw x hx
  have hsum : ipRho S (chiA1 S D α w) (fJ S D j) + ipRho S (wTilde S w) (fJ S D j)
      = ∫ x in (0 : ℝ)..S.xChi1, rho x * (pa x + S.chi x * (deriv w x * S.q x / g x)) * fJ S D j x := by
    unfold ipRho
    have i1 : IntervalIntegrable (fun x => rho x * chiA1 S D α w x * fJ S D j x) volume 0 S.xChi1 :=
      ii_of_cont hX1 ((cr.mul cA).mul cf)
    have i2 : IntervalIntegrable (fun x => rho x * wTilde S w x * fJ S D j x) volume 0 S.xChi1 :=
      ii_of_cont hX1 ((cr.mul cwt).mul cf)
    refine (intervalIntegral.integral_add i1 i2).symm.trans ?_
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hX1] at hx
    simp only [ptw x hx]; ring
  rw [hsum]
  have rc := row_core hX0 hX01 AGL_pos cf cpa cq cg cchi cdw cGa hg (fun x _ => chi_mem01 x)
    (fun x hx => S.chi_of_le hx.2) hpa hdw
  obtain ⟨n1, n2, n3, n4, n5, -, -, -, -, -⟩ := vec_nn h j
  have hW1 := wl2_dw_le_W1 hlo hhi h1
  have hP := wl2_le_of_sq_le (W := rho) (a := 0) (b := S.xChi0) (f := fun x => S.q x * fJ S D j x / AGL) n2 (F.pq1 j)
  have hS1 : 0 ≤ S1 := (abs_nonneg _).trans (hdw S.xChi0 ⟨le_rfl, hX01⟩)
  have hS0 : 0 ≤ S0 := (abs_nonneg _).trans (hs S.xChi0 ⟨le_rfl, hX01⟩).1
  have t1 := mul_le_mul_of_nonneg_left (F.e1 j) (abs_nonneg α)
  have t2 := mul_le_mul hW1 hP (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have t3 := mul_le_mul_of_nonneg_left (F.isq j) hS1
  have hA0 : 0 ≤ (normsOf S w).A := Real.sqrt_nonneg _
  have x1 := mul_nonneg n3 (mul_nonneg (abs_nonneg α) hA0)
  have x2 := mul_nonneg n5 (mul_nonneg (abs_nonneg α) hS0)
  unfold eRow
  linarith [mul_comm (e1V C j) |α|, mul_comm (Pq1V C j) (normsOf S w).W1, mul_comm (ISqV C j) S1]


/-- **G-e, row `b`, derived** (`NumMod.EB*`). -/
theorem EB_of_FF (j : Fin 3) (α : ℝ) (w : ℝ → ℝ) (S0 S1 : ℝ) (he : EBox S α w)
    (h1 : ContDiffOn ℝ 1 w (Ioo (-1) 61)) (hs : ∀ x ∈ Icc S.xChi0 S.xChi1, |w x| ≤ S0 ∧ |deriv w x| ≤ S1) :
    |ipRho S (chiB1 S D α w) (fJ S D j)|
      ≤ eRow (e2V C j) (Pc1V C j) (Pc0V C j) (IScV C j) (ISckV C j) |α| (normsOf S w).W1 (normsOf S w).A S1 S0 := by
  obtain ⟨hX0, hX01, dw, cw, cdw, cg, hg⟩ := row_setting h F hlo hhi hf3 he h1
  have hX1 : 0 ≤ S.xChi1 := hX0.trans hX01
  have cf := (cont_fJ (S := S) hf3 j).continuousOn (s := Icc 0 S.xChi1)
  have cc := (EIMod.continuous_cosTh S).continuousOn (s := Icc 0 S.xChi1)
  have cchi := (cont_chi (S := S)).continuousOn (s := Icc 0 S.xChi1)
  have cr := continuous_rhoE.continuousOn (s := Icc 0 S.xChi1)
  set g : ℝ → ℝ := fun x => alG (S.k x) (uOf D α w x) with hgdef
  have hgne : ∀ x ∈ Icc (0 : ℝ) S.xChi1, g x ≠ 0 := fun x hx => (AGL_pos.trans_le (hg x hx)).ne'
  set pb : ℝ → ℝ := fun x => S.chi x * (deriv (u0 D α) x * cosTh S x / g x) with hpbdef
  have cpb : ContinuousOn pb (Icc 0 S.xChi1) := cchi.mul (((cont_du0 α).continuousOn.mul cc).div cg hgne)
  have cGb : ContinuousOn (GaB S D) (Icc 0 S.xChi1) := by
    have : Continuous (GaB S D) := by
      unfold GaB
      exact ((EIMod.continuous_cosTh S).abs.mul (cont_dpsi3.abs.add (continuous_const.mul cont_dh2.abs))).div_const _
    exact this.continuousOn
  have hpb : ∀ x ∈ Icc (0 : ℝ) S.xChi1, |pb x| ≤ |α| * GaB S D x := by
    intro x hx
    have hgx := hg x hx
    have gp : 0 < g x := AGL_pos.trans_le hgx
    obtain ⟨c0, c1⟩ := chi_mem01 (S := S) x
    have hu' : |deriv (u0 D α) x| ≤ |α| * (|deriv D.psi3 x| + 1e-3 * |deriv D.h2 x|) := by
      rw [deriv_u0_eq]; exact abs_lin_le he.1
    have hq : |deriv (u0 D α) x * cosTh S x / g x| ≤ |α| * GaB S D x := by
      rw [abs_div, abs_mul, abs_of_pos gp]
      calc |deriv (u0 D α) x| * |cosTh S x| / g x ≤ |deriv (u0 D α) x| * |cosTh S x| / AGL :=
            div_le_div_of_nonneg_left (by positivity) AGL_pos hgx
        _ ≤ |α| * (|deriv D.psi3 x| + 1e-3 * |deriv D.h2 x|) * |cosTh S x| / AGL := by gcongr; exact AGL_pos.le
        _ = |α| * GaB S D x := by unfold GaB; ring
    show |S.chi x * (deriv (u0 D α) x * cosTh S x / g x)| ≤ _
    rw [abs_mul, abs_of_nonneg c0]
    calc S.chi x * |deriv (u0 D α) x * cosTh S x / g x| ≤ 1 * (|α| * GaB S D x) :=
          mul_le_mul c1 hq (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hdw : ∀ x ∈ Icc S.xChi0 S.xChi1, |deriv w x| ≤ S1 := fun x hx => (hs x hx).2
  have ptw : ∀ x ∈ Icc (0 : ℝ) S.xChi1, chiB1 S D α w x = pb x + S.chi x * (deriv w x * cosTh S x / g x) := by
    intro x hx
    simp only [chiB1, B1, pb, g]
    rw [deriv_uOf_eq (dw x hx)]
    ring
  have hsum : ipRho S (chiB1 S D α w) (fJ S D j)
      = ∫ x in (0 : ℝ)..S.xChi1, rho x * (pb x + S.chi x * (deriv w x * cosTh S x / g x)) * fJ S D j x := by
    unfold ipRho
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hX1] at hx
    simp only [ptw x hx]
  rw [hsum]
  have rc := row_core hX0 hX01 AGL_pos cf cpb cc cg cchi cdw cGb hg (fun x _ => chi_mem01 x)
    (fun x hx => S.chi_of_le hx.2) hpb hdw
  obtain ⟨-, -, -, -, -, n1, n2, n3, n4, n5⟩ := vec_nn h j
  have hW1 := wl2_dw_le_W1 hlo hhi h1
  have hP := wl2_le_of_sq_le (W := rho) (a := 0) (b := S.xChi0) (f := fun x => cosTh S x * fJ S D j x / AGL) n2
    (F.pc1 j)
  have hS1 : 0 ≤ S1 := (abs_nonneg _).trans (hdw S.xChi0 ⟨le_rfl, hX01⟩)
  have hS0 : 0 ≤ S0 := (abs_nonneg _).trans (hs S.xChi0 ⟨le_rfl, hX01⟩).1
  have t1 := mul_le_mul_of_nonneg_left (F.e2 j) (abs_nonneg α)
  have t2 := mul_le_mul hW1 hP (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have t3 := mul_le_mul_of_nonneg_left (F.isc j) hS1
  have hA0 : 0 ≤ (normsOf S w).A := Real.sqrt_nonneg _
  have x1 := mul_nonneg n3 (mul_nonneg (abs_nonneg α) hA0)
  have x2 := mul_nonneg n5 (mul_nonneg (abs_nonneg α) hS0)
  unfold eRow
  linarith [mul_comm (e2V C j) |α|, mul_comm (Pc1V C j) (normsOf S w).W1, mul_comm (IScV C j) S1]

/-- **The six G-e pairing fields of `NumMod`, derived from `NumModFF`** (exactly the field types). -/
theorem Ge_fields_of_FF :
    (∀ α (w : ℝ → ℝ) S0 S1, EBox S α w → ContDiffOn ℝ 1 w (Ioo (-1) 61) → (∀ x ∈ Icc S.xChi0 S.xChi1,
      |w x| ≤ S0 ∧ |deriv w x| ≤ S1) → |ipRho S (chiA1 S D α w) (f1 S) + ipRho S (wTilde S w) (f1 S)|
        ≤ eRow C.e1_0 C.Pq1_0 C.Pq0_0 C.ISq_0 C.ISqk_0 |α| (normsOf S w).W1 (normsOf S w).A S1 S0) ∧
    (∀ α (w : ℝ → ℝ) S0 S1, EBox S α w → ContDiffOn ℝ 1 w (Ioo (-1) 61) → (∀ x ∈ Icc S.xChi0 S.xChi1,
      |w x| ≤ S0 ∧ |deriv w x| ≤ S1) → |ipRho S (chiA1 S D α w) (f2 S) + ipRho S (wTilde S w) (f2 S)|
        ≤ eRow C.e1_1 C.Pq1_1 C.Pq0_1 C.ISq_1 C.ISqk_1 |α| (normsOf S w).W1 (normsOf S w).A S1 S0) ∧
    (∀ α (w : ℝ → ℝ) S0 S1, EBox S α w → ContDiffOn ℝ 1 w (Ioo (-1) 61) → (∀ x ∈ Icc S.xChi0 S.xChi1,
      |w x| ≤ S0 ∧ |deriv w x| ≤ S1) → |ipRho S (chiA1 S D α w) D.f3 + ipRho S (wTilde S w) D.f3|
        ≤ eRow C.e1_2 C.Pq1_2 C.Pq0_2 C.ISq_2 C.ISqk_2 |α| (normsOf S w).W1 (normsOf S w).A S1 S0) ∧
    (∀ α (w : ℝ → ℝ) S0 S1, EBox S α w → ContDiffOn ℝ 1 w (Ioo (-1) 61) → (∀ x ∈ Icc S.xChi0 S.xChi1,
      |w x| ≤ S0 ∧ |deriv w x| ≤ S1) → |ipRho S (chiB1 S D α w) (f1 S)|
        ≤ eRow C.e2_0 C.Pc1_0 C.Pc0_0 C.ISc_0 C.ISck_0 |α| (normsOf S w).W1 (normsOf S w).A S1 S0) ∧
    (∀ α (w : ℝ → ℝ) S0 S1, EBox S α w → ContDiffOn ℝ 1 w (Ioo (-1) 61) → (∀ x ∈ Icc S.xChi0 S.xChi1,
      |w x| ≤ S0 ∧ |deriv w x| ≤ S1) → |ipRho S (chiB1 S D α w) (f2 S)|
        ≤ eRow C.e2_1 C.Pc1_1 C.Pc0_1 C.ISc_1 C.ISck_1 |α| (normsOf S w).W1 (normsOf S w).A S1 S0) ∧
    (∀ α (w : ℝ → ℝ) S0 S1, EBox S α w → ContDiffOn ℝ 1 w (Ioo (-1) 61) → (∀ x ∈ Icc S.xChi0 S.xChi1,
      |w x| ≤ S0 ∧ |deriv w x| ≤ S1) → |ipRho S (chiB1 S D α w) D.f3|
        ≤ eRow C.e2_2 C.Pc1_2 C.Pc0_2 C.ISc_2 C.ISck_2 |α| (normsOf S w).W1 (normsOf S w).A S1 S0) :=
  ⟨EA_of_FF h F hlo hhi hf3 0, EA_of_FF h F hlo hhi hf3 1, EA_of_FF h F hlo hhi hf3 2,
    EB_of_FF h F hlo hhi hf3 0, EB_of_FF h F hlo hhi hf3 1, EB_of_FF h F hlo hhi hf3 2⟩
end rows


/-! ### G-f, U-3 form -/

section strip

open CWFlow.Hairclip.EI

/-- `E2Comm.pComm_eq` with `w ∈ C⁴` only (the class of the `NumMod.SU*` fields). -/
theorem pComm_eq4 {w : ℝ → ℝ} (h4 : ContDiffOn ℝ 4 w (Ioo (-1) 61)) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 61)
    (h0 : x ≠ S.xChi0) (h1 : x ≠ S.xChi1) :
    pComm S w x = -(comAt S comCoef3 x * iteratedDeriv 3 w x + comAt S comCoef2 x * iteratedDeriv 2 w x
      + comAt S comCoef1 x * iteratedDeriv 1 w x + comAt S comCoef0 x * iteratedDeriv 0 w x) := by
  have hc : ContDiffAt ℝ 4 S.chi x := contDiffAt_chi S h0 h1 4
  have hw : ContDiffAt ℝ 4 w x := h4.contDiffAt (isOpen_Ioo.mem_nhds hx)
  have e : wTilde S w = fun y => S.chi y * w y := rfl
  have l1' := iteratedDeriv_fun_mul (n := 1) (hc.of_le (by norm_num)) (hw.of_le (by norm_num))
  have l2' := iteratedDeriv_fun_mul (n := 2) (hc.of_le (by norm_num)) (hw.of_le (by norm_num))
  have l4' := iteratedDeriv_fun_mul (n := 4) hc hw
  norm_num [Finset.sum_range_succ, Nat.choose, iteratedDeriv_one, iteratedDeriv_zero] at l1' l2' l4'
  unfold pComm LAt Lop comAt comCoef0 comCoef1 comCoef2 comCoef3 l1 c0
  simp only [e, iteratedDeriv_one, iteratedDeriv_zero]
  rw [l1', l2', l4']
  ring

end strip

theorem coef_left {x : ℝ} (hx : x < S.xChi0) (i : Fin 4) : coefC S i x = 0 := by
  have h1 := iteratedDeriv_chi_left (S := S) hx (k := 1) le_rfl
  have h2 := iteratedDeriv_chi_left (S := S) hx (k := 2) (by norm_num)
  have h3 := iteratedDeriv_chi_left (S := S) hx (k := 3) (by norm_num)
  have h4 := iteratedDeriv_chi_left (S := S) hx (k := 4) (by norm_num)
  fin_cases i <;> simp [coefC, comAt, comCoef0, comCoef1, comCoef2, comCoef3, h1, h2, h3, h4]

theorem ga_coefC (i : Fin 4) : GA S.xChi1 (coefC S i) := by
  obtain ⟨g3, g2, g1, g0⟩ := ga_comCoef (S := S)
  fin_cases i
  · exact g0
  · exact g1
  · exact g2
  · exact g3

section stripU

variable {C : ModC} {CE : EIC} {C2 : E02C} (h : ModArith C CE C2) (F : NumModFF S D C)
  (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (hf3 : Continuous D.f3)

include h F hlo hhi hf3

/-- **G-f, U-3 form, derived** (`NumMod.SU*`). -/
theorem SU_of_FF (j : Fin 3) (w : ℝ → ℝ) (S0 S1 S2 S3 : ℝ) (h4 : ContDiffOn ℝ 4 w (Ioo (-1) 61))
    (hs : StripSup S w S0 S1 S2 S3) :
    |ipRho S (pComm S w) (fJ S D j)|
      ≤ kapV C j 0 * S0 + kapV C j 1 * S1 + kapV C j 2 * S2 + kapV C j 3 * S3 := by
  have hX0 : 0 ≤ S.xChi0 := by unfold Shrinker.xChi0; linarith
  have hX01 : S.xChi0 ≤ S.xChi1 := by unfold Shrinker.xChi0 Shrinker.xChi1; linarith
  have hX1 : 0 ≤ S.xChi1 := hX0.trans hX01
  have hX1' : S.xChi1 ≤ 34.25 := by unfold Shrinker.xChi1; linarith
  have sub : Icc (0 : ℝ) S.xChi1 ⊆ Ioo (-1) 61 := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have gf : GA S.xChi1 (fJ S D j) := ga_cont_global (cont_fJ (S := S) hf3 j)
  have gr : GA S.xChi1 rho := ga_rho
  have gw : ∀ k ≤ 3, GA S.xChi1 (iteratedDeriv k w) := fun k hk =>
    GA.of_cont ((EI.continuousOn_iteratedDeriv_of isOpen_Ioo h4 (j := k) (by exact_mod_cast (hk.trans (by norm_num)))).mono sub)
  set R : ℝ → ℝ := fun x => -(coefC S 3 x * iteratedDeriv 3 w x + coefC S 2 x * iteratedDeriv 2 w x
      + coefC S 1 x * iteratedDeriv 1 w x + coefC S 0 x * iteratedDeriv 0 w x) with hR
  have gR : GA S.xChi1 R :=
    ((((ga_coefC 3).mul (gw 3 le_rfl)).add ((ga_coefC 2).mul (gw 2 (by norm_num)))).add
      ((ga_coefC 1).mul (gw 1 (by norm_num)))).add ((ga_coefC 0).mul (gw 0 (by norm_num))) |>.neg
  -- the commutator = `R` a.e.
  have hae : ipRho S (pComm S w) (fJ S D j) = ∫ x in (0 : ℝ)..S.xChi1, rho x * R x * fJ S D j x := by
    unfold ipRho
    refine intervalIntegral.integral_congr_ae ?_
    have hc : ({S.xChi0, S.xChi1} : Set ℝ).Countable := (Set.toFinite _).countable
    filter_upwards [hc.ae_notMem volume] with x hxn hx
    rw [uIoc_of_le hX1] at hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hxn
    rw [pComm_eq4 h4 (sub (Ioc_subset_Icc_self hx)) hxn.1 hxn.2]
    rfl
  rw [hae]
  -- pointwise
  have hpt : ∀ x ∈ Icc (0 : ℝ) S.xChi1, |rho x * R x * fJ S D j x|
      ≤ S0 * (rho x * |fJ S D j x| * |coefC S 0 x|) + S1 * (rho x * |fJ S D j x| * |coefC S 1 x|)
        + S2 * (rho x * |fJ S D j x| * |coefC S 2 x|) + S3 * (rho x * |fJ S D j x| * |coefC S 3 x|) := by
    intro x hx
    have hr := rho_pos' x
    have term : ∀ (i : Fin 4) (k : ℕ) (Sk : ℝ), (S.xChi0 ≤ x → |iteratedDeriv k w x| ≤ Sk) →
        |coefC S i x| * |iteratedDeriv k w x| ≤ Sk * |coefC S i x| := by
      intro i k Sk hk
      rcases lt_or_ge x S.xChi0 with hl | hl
      · rw [coef_left hl i, abs_zero, zero_mul, mul_zero]
      · rw [mul_comm Sk]; exact mul_le_mul_of_nonneg_left (hk hl) (abs_nonneg _)
    have hs' := fun (hl : S.xChi0 ≤ x) => hs x ⟨hl, hx.2⟩
    have t0 := term 0 0 S0 fun hl => by simpa using (hs' hl).1
    have t1 := term 1 1 S1 fun hl => by simpa [iteratedDeriv_one] using (hs' hl).2.1
    have t2 := term 2 2 S2 fun hl => (hs' hl).2.2.1
    have t3 := term 3 3 S3 fun hl => (hs' hl).2.2.2
    have hsum : |R x| ≤ |coefC S 3 x| * |iteratedDeriv 3 w x| + |coefC S 2 x| * |iteratedDeriv 2 w x|
        + |coefC S 1 x| * |iteratedDeriv 1 w x| + |coefC S 0 x| * |iteratedDeriv 0 w x| := by
      simp only [R, abs_neg]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (abs_mul _ _).le (abs_mul _ _).le)) (abs_mul _ _).le)) (abs_mul _ _).le)
    rw [abs_mul, abs_mul, abs_of_pos hr]
    have hf := abs_nonneg (fJ S D j x)
    have hRB : |R x| ≤ S0 * |coefC S 0 x| + S1 * |coefC S 1 x| + S2 * |coefC S 2 x| + S3 * |coefC S 3 x| := by
      linarith
    have := mul_le_mul_of_nonneg_left hRB (mul_nonneg hr.le hf)
    calc rho x * |R x| * |fJ S D j x| = rho x * |fJ S D j x| * |R x| := by ring
      _ ≤ rho x * |fJ S D j x| * (S0 * |coefC S 0 x| + S1 * |coefC S 1 x| + S2 * |coefC S 2 x|
          + S3 * |coefC S 3 x|) := this
      _ = _ := by ring
  have gK : ∀ i : Fin 4, GA S.xChi1 fun x => rho x * |fJ S D j x| * |coefC S i x| := fun i =>
    (gr.mul (ga_abs gf)).mul (ga_abs (ga_coefC i))
  have ii := fun i => (gK i).ii hX1
  have iL : IntervalIntegrable (fun x => |rho x * R x * fJ S D j x|) volume 0 S.xChi1 :=
    (ga_abs ((gr.mul gR).mul gf)).ii hX1
  have hS : ∀ {Sk : ℝ} (i : Fin 4) (k : ℕ), (∀ x ∈ Icc S.xChi0 S.xChi1, |iteratedDeriv k w x| ≤ Sk) → 0 ≤ Sk :=
    fun i k hk => (abs_nonneg _).trans (hk S.xChi0 ⟨le_rfl, hX01⟩)
  have s0 : 0 ≤ S0 := hS 0 0 fun x hx => by simpa using (hs x hx).1
  have s1 : 0 ≤ S1 := hS 1 1 fun x hx => by simpa [iteratedDeriv_one] using (hs x hx).2.1
  have s2 : 0 ≤ S2 := hS 2 2 fun x hx => (hs x hx).2.2.1
  have s3 : 0 ≤ S3 := hS 3 3 fun x hx => (hs x hx).2.2.2
  have hint := intervalIntegral.integral_mono_on hX1 iL
    (((((ii 0).const_mul S0).add ((ii 1).const_mul S1)).add ((ii 2).const_mul S2)).add ((ii 3).const_mul S3)) hpt
  rw [intervalIntegral.integral_add ((((ii 0).const_mul S0).add ((ii 1).const_mul S1)).add ((ii 2).const_mul S2))
      ((ii 3).const_mul S3),
    intervalIntegral.integral_add (((ii 0).const_mul S0).add ((ii 1).const_mul S1)) ((ii 2).const_mul S2),
    intervalIntegral.integral_add ((ii 0).const_mul S0) ((ii 1).const_mul S1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hint
  have k0 := mul_le_mul_of_nonneg_left (F.kap j 0) s0
  have k1 := mul_le_mul_of_nonneg_left (F.kap j 1) s1
  have k2 := mul_le_mul_of_nonneg_left (F.kap j 2) s2
  have k3 := mul_le_mul_of_nonneg_left (F.kap j 3) s3
  have habs : |∫ x in (0 : ℝ)..S.xChi1, rho x * R x * fJ S D j x|
      ≤ ∫ x in (0 : ℝ)..S.xChi1, |rho x * R x * fJ S D j x| := intervalIntegral.abs_integral_le_integral_abs hX1
  linarith [mul_comm (kapV C j 0) S0, mul_comm (kapV C j 1) S1, mul_comm (kapV C j 2) S2, mul_comm (kapV C j 3) S3]

/-- **The three U-3 G-f pairing fields of `NumMod`, derived from `NumModFF`** (exactly the field types). -/
theorem Gf_fields_of_FF :
    (∀ (w : ℝ → ℝ) S0 S1 S2 S3, ContDiffOn ℝ 4 w (Ioo (-1) 61) → StripSup S w S0 S1 S2 S3 →
      |ipRho S (pComm S w) (f1 S)| ≤ C.kap0_0 * S0 + C.kap0_1 * S1 + C.kap0_2 * S2 + C.kap0_3 * S3) ∧
    (∀ (w : ℝ → ℝ) S0 S1 S2 S3, ContDiffOn ℝ 4 w (Ioo (-1) 61) → StripSup S w S0 S1 S2 S3 →
      |ipRho S (pComm S w) (f2 S)| ≤ C.kap1_0 * S0 + C.kap1_1 * S1 + C.kap1_2 * S2 + C.kap1_3 * S3) ∧
    (∀ (w : ℝ → ℝ) S0 S1 S2 S3, ContDiffOn ℝ 4 w (Ioo (-1) 61) → StripSup S w S0 S1 S2 S3 →
      |ipRho S (pComm S w) D.f3| ≤ C.kap2_0 * S0 + C.kap2_1 * S1 + C.kap2_2 * S2 + C.kap2_3 * S3) :=
  ⟨SU_of_FF h F hlo hhi hf3 0, SU_of_FF h F hlo hhi hf3 1, SU_of_FF h F hlo hhi hf3 2⟩

end stripU

/-- info: 'CWFlow.Hairclip.ModM.Ge_fields_of_FF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ge_fields_of_FF

/-- info: 'CWFlow.Hairclip.ModM.Gf_fields_of_FF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Gf_fields_of_FF

end CWFlow.Hairclip.ModM
