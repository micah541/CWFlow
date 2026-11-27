import CWFlow.Hairclip.SAD1.ConvCalc

/-!
# WP-23a unit U7, proof part 2: the shift-parametric conversion lemma `ConvCoreStatement`, and `ConvRampStatement2`

Records `writeup/lean_wp/G1_FIX/`. Derivation as in REVIEW_G1 N-1 (`SA:179–186`):

1. change of variables `s = ln Y(σ)` on `(σ_a, σ_b]`, `Y(σ_a) = 14`, `Y(σ_b) = 28` (`cov`), with weight
   `μ = F(Y)Y′/Y`;
2. the table and the weight transfer give `μ σ^{2m} ≤ (1 + ρ) tab_m W(σ + c)` (`mu_table`);
3. the chart identity splits `z_k ∘ Y = A + B`, `A = D^k w′ + Σ_i β_{ki} D^i w′`, `B = D^k d + χ_k` (`chart_split`);
4. Stirling `D^j = Σ_m S(j,m) σ^m ∂^m` + weighted Cauchy–Schwarz give the base bounds (`dom_base`);
5. Leibniz `D^i w′ = D^i v + Σ_l C(i,l)(D^l(1/ζ) − δ_{l0}) D^{i−l} v` on the sliver (`leibniz_split`);
6. Minkowski (`dom_add`, `dom_sum`, `dom_smul`) and `(a + b)² ≤ (1 + η)a² + (1 + η⁻¹)b²` (`integral_le_of_dom`).

No certified number is used: all constants are parameters of `ConvCoreStatement`.
-/

open Set Real MeasureTheory intervalIntegral Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.Conv

/-! ### The chart coefficients as functions -/

/-- `β_{ki}(σ)` as a table of functions (`β₂₂`, `β₃₂`, `β₃₃`, else `0`). -/
def betaF (W : ChartW) : ℕ → ℕ → ℝ → ℝ
  | 2, 2 => W.β22
  | 3, 2 => W.β32
  | 3, 3 => W.β33
  | _, _ => fun _ => 0

theorem betaF_bound (W : ChartW) {σ b22 b32 b33 : ℝ} (h22 : |W.β22 σ| ≤ b22) (h32 : |W.β32 σ| ≤ b32)
    (h33 : |W.β33 σ| ≤ b33) (k i : ℕ) : |betaF W k i σ| ≤ betaKg b22 b32 b33 k i := by
  rcases k with _ | _ | _ | _ | k <;> rcases i with _ | _ | _ | _ | i <;>
    first | exact h22 | exact h32 | exact h33 | exact (le_of_eq (by simp) : |(0 : ℝ)| ≤ 0)

theorem betaKg_nonneg {b22 b32 b33 : ℝ} (h22 : 0 ≤ b22) (h32 : 0 ≤ b32) (h33 : 0 ≤ b33) (k i : ℕ) :
    0 ≤ betaKg b22 b32 b33 k i := by
  rcases k with _ | _ | _ | _ | k <;> rcases i with _ | _ | _ | _ | i <;>
    first | exact h22 | exact h32 | exact h33 | exact (le_refl (0 : ℝ))

/-! ### Small facts -/

theorem ws19_eq : ws19 = 1 / 524288 := rfl

theorem R_sub_O : Icc (14 - ws19) (28 + ws19) ⊆ Ioo (13 : ℝ) 29 := fun σ hσ =>
  ⟨by have := hσ.1; rw [ws19_eq] at this; linarith, by have := hσ.2; rw [ws19_eq] at this; linarith⟩

theorem ii_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun σ => ∑ i ∈ s, f i σ) volume a b := by
  have := IntervalIntegrable.sum s h
  rwa [Finset.sum_fn] at this

/-! ### Step 1: the chart is increasing; change of variables -/

theorem chart_strictMono {Y dY : ℝ → ℝ} {a b : ℝ} (hY : ∀ σ ∈ Icc a b, HasDerivAt Y (dY σ) σ ∧ 0 < dY σ) :
    ContinuousOn Y (Icc a b) ∧ StrictMonoOn Y (Icc a b) := by
  have hc : ContinuousOn Y (Icc a b) := fun σ hσ => (hY σ hσ).1.continuousAt.continuousWithinAt
  refine ⟨hc, strictMonoOn_of_deriv_pos (convex_Icc a b) hc fun x hx => ?_⟩
  rw [interior_Icc] at hx
  have h := hY x (Ioo_subset_Icc_self hx)
  rw [h.1.deriv]; exact h.2

/-- **Change of variables** `s = ln Y(σ)` (Mathlib's one-dimensional Jacobian formula; no continuity of `Y′` and no
integrability of `H` needed). -/
theorem cov {Y dY : ℝ → ℝ} {σa σb : ℝ} (hab : σa < σb) (hY : ∀ σ ∈ Icc σa σb, HasDerivAt Y (dY σ) σ)
    (hmono : StrictMonoOn Y (Icc σa σb)) (hpos : ∀ σ ∈ Icc σa σb, 0 < Y σ) (ha : Y σa = 14) (hb : Y σb = 28)
    (H : ℝ → ℝ) :
    (∫ s in Real.log 14..Real.log 28, H s) = ∫ σ in σa..σb, |dY σ / Y σ| * H (Real.log (Y σ)) := by
  have hcont : ContinuousOn Y (Icc σa σb) := fun σ hσ => (hY σ hσ).continuousAt.continuousWithinAt
  have hφmono : StrictMonoOn (fun σ => Real.log (Y σ)) (Icc σa σb) := fun x hx y hy hxy =>
    Real.log_lt_log (hpos x hx) (hmono hx hy hxy)
  have haI : σa ∈ Icc σa σb := ⟨le_rfl, hab.le⟩
  have hbI : σb ∈ Icc σa σb := ⟨hab.le, le_rfl⟩
  have himg : (fun σ => Real.log (Y σ)) '' Ioc σa σb = Ioc (Real.log 14) (Real.log 28) := by
    apply Subset.antisymm
    · rintro _ ⟨σ, hσ, rfl⟩
      have hσ' : σ ∈ Icc σa σb := Ioc_subset_Icc_self hσ
      have h1 := hφmono haI hσ' hσ.1
      have h2 := hφmono.monotoneOn hσ' hbI hσ.2
      simp only [ha, hb] at h1 h2
      exact ⟨h1, h2⟩
    · have := intermediate_value_Ioc hab.le (hcont.log fun σ hσ => (hpos σ hσ).ne')
      simpa only [ha, hb] using this
  have hderiv : ∀ σ ∈ Ioc σa σb, HasDerivWithinAt (fun σ => Real.log (Y σ)) (dY σ / Y σ) (Ioc σa σb) σ :=
    fun σ hσ => ((hY σ (Ioc_subset_Icc_self hσ)).log (hpos σ (Ioc_subset_Icc_self hσ)).ne').hasDerivWithinAt
  have hinj : InjOn (fun σ => Real.log (Y σ)) (Ioc σa σb) := hφmono.injOn.mono Ioc_subset_Icc_self
  have key := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hderiv hinj H
  rw [himg] at key
  rw [intervalIntegral.integral_of_le (Real.log_le_log (by norm_num) (by norm_num)),
    intervalIntegral.integral_of_le hab.le, key]
  simp only [smul_eq_mul]

/-! ### Step 2: the table and the weight transfer -/

/-- `F(Y)Y′/Y · σ^{2m} ≤ (1 + ρ) tab_m W(σ + c)` from `F(Y)Y^{2m−1}/W(Y + ct) ≤ tab_m` and the weight transfer
`Y′(σ/Y)^{2m} W(Y + ct)/W(σ + c) ≤ 1 + ρ`. -/
theorem mu_table {FY Y dY σ ρ T wa wb : ℝ} (m : ℕ) (hF : 0 ≤ FY) (hY : 0 < Y) (hdY : 0 < dY) (hσ : 0 < σ)
    (hwa : 0 < wa) (hwb : 0 < wb) (htab : FY * Y ^ (2 * (m : ℤ) - 1) / wa ≤ T)
    (htr : dY * (σ / Y) ^ (2 * m) * wa / wb ≤ 1 + ρ) : FY * dY / Y * σ ^ (2 * m) ≤ (1 + ρ) * T * wb := by
  have hz : Y ^ (2 * (m : ℤ) - 1) = Y ^ (2 * m) / Y := by
    rw [zpow_sub₀ hY.ne', zpow_one, show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  rw [hz] at htab
  have hY2 : 0 < Y ^ (2 * m) := pow_pos hY _
  have h1ρ : 0 ≤ 1 + ρ := le_trans (div_nonneg (mul_nonneg (mul_nonneg hdY.le
    (pow_nonneg (div_nonneg hσ.le hY.le) _)) hwa.le) hwb.le) htr
  have A : dY * σ ^ (2 * m) ≤ (1 + ρ) * wb * Y ^ (2 * m) / wa := by
    rw [div_pow, div_le_iff₀ hwb] at htr
    rw [le_div_iff₀ hwa]
    calc dY * σ ^ (2 * m) * wa = (dY * (σ ^ (2 * m) / Y ^ (2 * m)) * wa) * Y ^ (2 * m) := by
          field_simp
      _ ≤ (1 + ρ) * wb * Y ^ (2 * m) := mul_le_mul_of_nonneg_right htr hY2.le
  calc FY * dY / Y * σ ^ (2 * m) = (FY / Y) * (dY * σ ^ (2 * m)) := by ring
    _ ≤ (FY / Y) * ((1 + ρ) * wb * Y ^ (2 * m) / wa) := mul_le_mul_of_nonneg_left A (div_nonneg hF hY.le)
    _ = ((1 + ρ) * wb) * (FY * (Y ^ (2 * m) / Y) / wa) := by ring
    _ ≤ ((1 + ρ) * wb) * T := mul_le_mul_of_nonneg_left htab (mul_nonneg h1ρ hwb.le)
    _ = (1 + ρ) * T * wb := by ring

/-! ### Step 4: the base bound (Stirling + Cauchy–Schwarz) -/

/-- **Base bound**: `‖D^j u‖_{L²(μ)} ≤ √(1+ρ) √(base_j(tab; J))` for `u ∈ C³` on `(13, 29)`, given the table bound
`μ σ^{2m} ≤ (1+ρ) tab_m W(σ + c)` and `∫ W(σ + c)(u^{(m)})² ≤ J_m`, `m ≤ j`. -/
theorem dom_base {σa σb c ρ : ℝ} (hab : σa ≤ σb) {μ u : ℝ → ℝ} {tab J : ℕ → ℝ} {j : ℕ} (hj : j ≤ 3)
    (hu : ContDiffOn ℝ 3 u (Ioo 13 29)) (hsub : ∀ σ ∈ Ioc σa σb, σ ∈ Ioo (13 : ℝ) 29)
    (hμ : ∀ σ ∈ Ioc σa σb, 0 ≤ μ σ)
    (htab : ∀ σ ∈ Ioc σa σb, ∀ m : ℕ, m ≤ j → μ σ * σ ^ (2 * m) ≤ (1 + ρ) * tab m * wW (σ + c))
    (htab0 : ∀ m : ℕ, m ≤ j → 0 ≤ tab m) (hρ : 0 ≤ 1 + ρ)
    (hint : ∀ m : ℕ, m ≤ j → IntervalIntegrable (fun σ => wW (σ + c) * iteratedDeriv m u σ ^ 2) volume σa σb)
    (hJ : ∀ m : ℕ, m ≤ j → (∫ σ in σa..σb, wW (σ + c) * iteratedDeriv m u σ ^ 2) ≤ J m) :
    Dom σa σb μ (fun σ => sDer j u (Real.log σ)) (√(1 + ρ) * √(convBase tab J j)) := by
  have hJ0 : ∀ m : ℕ, m ≤ j → 0 ≤ J m := fun m hm =>
    le_trans (intervalIntegral.integral_nonneg hab fun σ _ => mul_nonneg (wW_pos _).le (sq_nonneg _)) (hJ m hm)
  have hmem : ∀ m ∈ Finset.range (j + 1), m ≤ j := fun m hm => Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hcb : 0 ≤ convBase tab J j := by
    rw [convBase_eq_sum tab J hj]
    exact mul_nonneg (bell_nonneg hj) (Finset.sum_nonneg fun m hm =>
      mul_nonneg (mul_nonneg (stir_nonneg j m) (htab0 m (hmem m hm))) (hJ0 m (hmem m hm)))
  refine dom_of_le (h := fun σ => (1 + ρ) * bell j *
      ∑ m ∈ Finset.range (j + 1), stir j m * tab m * (wW (σ + c) * iteratedDeriv m u σ ^ 2))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ?_ ?_ ?_
  · intro σ hσ
    have hσ0 : 0 < σ := by have := (hsub σ hσ).1; linarith
    rw [sDer_stir isOpen_Ioo hu (hsub σ hσ) hσ0 hj]
    have hcs := sq_sum_le_weighted (Finset.range (j + 1)) (stir j) (fun m => σ ^ m * iteratedDeriv m u σ)
      (fun m _ => stir_nonneg j m)
    rw [← bell_eq_sum hj] at hcs
    have e1 : (∑ m ∈ Finset.range (j + 1), stir j m * σ ^ m * iteratedDeriv m u σ)
        = ∑ m ∈ Finset.range (j + 1), stir j m * (σ ^ m * iteratedDeriv m u σ) :=
      Finset.sum_congr rfl fun m _ => by ring
    rw [e1]
    calc μ σ * (∑ m ∈ Finset.range (j + 1), stir j m * (σ ^ m * iteratedDeriv m u σ)) ^ 2
        ≤ μ σ * (bell j * ∑ m ∈ Finset.range (j + 1), stir j m * (σ ^ m * iteratedDeriv m u σ) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (hμ σ hσ)
      _ = bell j * ∑ m ∈ Finset.range (j + 1), stir j m * ((μ σ * σ ^ (2 * m)) * iteratedDeriv m u σ ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ => by ring
      _ ≤ bell j * ∑ m ∈ Finset.range (j + 1),
            stir j m * (((1 + ρ) * tab m * wW (σ + c)) * iteratedDeriv m u σ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm => ?_) (bell_nonneg hj)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (htab σ hσ m (hmem m hm)) (sq_nonneg _))
            (stir_nonneg j m)
      _ = (1 + ρ) * bell j *
            ∑ m ∈ Finset.range (j + 1), stir j m * tab m * (wW (σ + c) * iteratedDeriv m u σ ^ 2) := by
          rw [mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ => by ring
  · exact (ii_sum _ fun m hm => (hint m (hmem m hm)).const_mul _).const_mul _
  · rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun m hm => (hint m (hmem m hm)).const_mul _]
    have hle : (∑ m ∈ Finset.range (j + 1),
        ∫ σ in σa..σb, stir j m * tab m * (wW (σ + c) * iteratedDeriv m u σ ^ 2))
        ≤ ∑ m ∈ Finset.range (j + 1), stir j m * tab m * J m := by
      refine Finset.sum_le_sum fun m hm => ?_
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hJ m (hmem m hm))
        (mul_nonneg (stir_nonneg j m) (htab0 m (hmem m hm)))
    calc (1 + ρ) * bell j * (∑ m ∈ Finset.range (j + 1),
          ∫ σ in σa..σb, stir j m * tab m * (wW (σ + c) * iteratedDeriv m u σ ^ 2))
        ≤ (1 + ρ) * bell j * ∑ m ∈ Finset.range (j + 1), stir j m * tab m * J m :=
          mul_le_mul_of_nonneg_left hle (mul_nonneg hρ (bell_nonneg hj))
      _ = (√(1 + ρ) * √(convBase tab J j)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hρ, Real.sq_sqrt hcb, convBase_eq_sum tab J hj]; ring

/-! ### The `E_I` variable `v = ζ w′` along the chart -/

section Vt

variable {w : ℝ → ℝ} {c : ℝ}

theorem shift_maps (hc0 : xIR0 ≤ 13 + c) (hc1 : 29 + c ≤ xOR1) :
    MapsTo (fun σ : ℝ => σ + c) (Ioo 13 29) (Ioo xIR0 xOR1) := fun σ hσ =>
  ⟨by have := hσ.1; linarith, by have := hσ.2; linarith⟩

theorem deriv_w_contDiffOn (hw : ContDiffOn ℝ 4 w (Icc xIR0 xOR1)) :
    ContDiffOn ℝ 3 (deriv w) (Ioo xIR0 xOR1) :=
  (hw.mono Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo (by norm_num)

theorem p_contDiffOn (hw : ContDiffOn ℝ 4 w (Icc xIR0 xOR1)) (hc0 : xIR0 ≤ 13 + c) (hc1 : 29 + c ≤ xOR1) :
    ContDiffOn ℝ 3 (fun σ => deriv w (σ + c)) (Ioo 13 29) :=
  (deriv_w_contDiffOn hw).comp (contDiffOn_id.add contDiffOn_const) (shift_maps hc0 hc1)

theorem g_contDiffOn (hc0 : xIR0 ≤ 13 + c) (hc1 : 29 + c ≤ xOR1) :
    ContDiffOn ℝ 3 (fun σ => (Step3.zeta (σ + c))⁻¹) (Ioo 13 29) :=
  ((conv_contDiff_zeta.comp (contDiff_id.add contDiff_const)).contDiffOn).inv fun _ hσ =>
    (zeta_pos (shift_maps hc0 hc1 hσ)).ne'

theorem vt_contDiffOn (hw : ContDiffOn ℝ 4 w (Icc xIR0 xOR1)) (hc0 : xIR0 ≤ 13 + c) (hc1 : 29 + c ≤ xOR1) :
    ContDiffOn ℝ 3 (fun σ => vOf w (σ + c)) (Ioo 13 29) :=
  ((conv_contDiff_zeta.comp (contDiff_id.add contDiff_const)).contDiffOn).mul (p_contDiffOn hw hc0 hc1)

theorem p_eq_g_mul_vt (hc0 : xIR0 ≤ 13 + c) (hc1 : 29 + c ≤ xOR1) :
    EqOn (fun σ => deriv w (σ + c)) (fun σ => (Step3.zeta (σ + c))⁻¹ * vOf w (σ + c)) (Ioo 13 29) := by
  intro σ hσ
  simp only [vOf]
  rw [inv_mul_cancel_left₀ (zeta_pos (shift_maps hc0 hc1 hσ)).ne']

theorem vt_iteratedDeriv (m : ℕ) (σ : ℝ) :
    iteratedDeriv m (fun σ' => vOf w (σ' + c)) σ = iteratedDeriv m (vOf w) (σ + c) := by
  rw [iteratedDeriv_comp_add_const]

theorem vt_int (hw : ContDiffOn ℝ 4 w (Icc xIR0 xOR1)) {σa σb : ℝ} (hab : σa ≤ σb) (ha : xIR0 ≤ σa + c)
    (hb : σb + c ≤ xOR1) {m : ℕ} (hm : m ≤ 3) :
    IntervalIntegrable (fun σ => wW (σ + c) * iteratedDeriv m (fun σ' => vOf w (σ' + c)) σ ^ 2) volume σa σb := by
  simp only [vt_iteratedDeriv]
  have hH := (vSq_integrand_intervalIntegrable hw hm).mono_set (c := σa + c) (d := σb + c) (by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by norm_num [xIR0, xOR1])]
    exact Icc_subset_Icc ha hb)
  exact (IntervalIntegrable.comp_add_right_iff (f := fun x => wW x * iteratedDeriv m (vOf w) x ^ 2)).2 hH

theorem vt_le (hw : ContDiffOn ℝ 4 w (Icc xIR0 xOR1)) {σa σb : ℝ} (hab : σa ≤ σb) (ha : xIR0 ≤ σa + c)
    (hb : σb + c ≤ xOR1) {m : ℕ} (hm : m ≤ 3) :
    (∫ σ in σa..σb, wW (σ + c) * iteratedDeriv m (fun σ' => vOf w (σ' + c)) σ ^ 2) ≤ VSq w m := by
  simp only [vt_iteratedDeriv]
  rw [intervalIntegral.integral_comp_add_right (fun x => wW x * iteratedDeriv m (vOf w) x ^ 2) c]
  refine intervalIntegral.integral_mono_interval ha (by linarith) hb ?_ (vSq_integrand_intervalIntegrable hw hm)
  exact (ae_restrict_iff' measurableSet_Ioc).2
    (Eventually.of_forall fun x _ => mul_nonneg (wW_pos x).le (sq_nonneg _))

end Vt

/-! ### Step 5: Leibniz on the sliver -/

/-- `D^i w′ = D^i v + Σ_l C(i,l)(D^l g − δ_{l0}) D^{i−l} v`, `g = 1/ζ`, `v = ζ w′`, at `σ ∈ (13, 29)`. -/
theorem leibniz_split {w : ℝ → ℝ} {c : ℝ} (hw : ContDiffOn ℝ 4 w (Icc xIR0 xOR1)) (hc0 : xIR0 ≤ 13 + c)
    (hc1 : 29 + c ≤ xOR1) {σ : ℝ} (hσ : σ ∈ Ioo (13 : ℝ) 29) {i : ℕ} (hi : i ≤ 3) :
    sDer i (fun σ' => deriv w (σ' + c)) (Real.log σ)
      = sDer i (fun σ' => vOf w (σ' + c)) (Real.log σ)
        + ∑ l ∈ Finset.range (i + 1), ((i.choose l : ℝ) *
            (sDer l (fun σ' => (Step3.zeta (σ' + c))⁻¹) (Real.log σ) - if l = 0 then 1 else 0))
            * sDer (i - l) (fun σ' => vOf w (σ' + c)) (Real.log σ) := by
  have hσ0 : 0 < σ := by have := hσ.1; linarith
  rw [sDer_congr isOpen_Ioo (p_eq_g_mul_vt hc0 hc1) hσ hσ0,
    sDer_mul isOpen_Ioo (g_contDiffOn hc0 hc1) (vt_contDiffOn hw hc0 hc1) hσ hσ0 hi]
  set b := fun j => sDer j (fun σ' => vOf w (σ' + c)) (Real.log σ)
  set a := fun l => sDer l (fun σ' => (Step3.zeta (σ' + c))⁻¹) (Real.log σ)
  have hδ : (∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) * (if l = 0 then (1 : ℝ) else 0) * b (i - l)) = b i := by
    rw [Finset.sum_range_succ']
    simp
  have e2 : (∑ l ∈ Finset.range (i + 1), ((i.choose l : ℝ) * (a l - if l = 0 then 1 else 0)) * b (i - l))
      = (∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) * a l * b (i - l))
        - ∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) * (if l = 0 then (1 : ℝ) else 0) * b (i - l) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  show (∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) * a l * b (i - l))
    = b i + ∑ l ∈ Finset.range (i + 1), ((i.choose l : ℝ) * (a l - if l = 0 then 1 else 0)) * b (i - l)
  rw [e2, hδ]; ring

/-! ### Step 3: the chart identity, split -/

theorem betaF_00 (W : ChartW) (σ : ℝ) : betaF W 0 0 σ = 0 := rfl
theorem betaF_10 (W : ChartW) (σ : ℝ) : betaF W 1 0 σ = 0 := rfl
theorem betaF_11 (W : ChartW) (σ : ℝ) : betaF W 1 1 σ = 0 := rfl
theorem betaF_20 (W : ChartW) (σ : ℝ) : betaF W 2 0 σ = 0 := rfl
theorem betaF_21 (W : ChartW) (σ : ℝ) : betaF W 2 1 σ = 0 := rfl
theorem betaF_22 (W : ChartW) (σ : ℝ) : betaF W 2 2 σ = W.β22 σ := rfl
theorem betaF_30 (W : ChartW) (σ : ℝ) : betaF W 3 0 σ = 0 := rfl
theorem betaF_31 (W : ChartW) (σ : ℝ) : betaF W 3 1 σ = 0 := rfl
theorem betaF_32 (W : ChartW) (σ : ℝ) : betaF W 3 2 σ = W.β32 σ := rfl
theorem betaF_33 (W : ChartW) (σ : ℝ) : betaF W 3 3 σ = W.β33 σ := rfl

/-- `z_k ∘ Y = A + B`, `A = D^k w′ + Σ_i β_{ki} D^i w′`, `B = D^k d + χ_k`, where `Y(σ) > 14`. -/
theorem chart_split {c : ℝ} {z w d : ℝ → ℝ} {W : ChartW} {σ : ℝ} (k : Fin 4)
    (hp : ContDiffOn ℝ 3 (fun σ' => deriv w (σ' + c)) (Ioo 13 29)) (hd : ContDiffOn ℝ 3 d (Ioo 13 29))
    (hσ : σ ∈ Ioo (13 : ℝ) 29) (hid : ChartIdC c z w d W σ) (h14 : 14 < W.Y σ) :
    sDer k z (Real.log (W.Y σ))
      = (sDer k (fun σ' => deriv w (σ' + c)) (Real.log σ)
          + ∑ i ∈ Finset.range (k + 1), betaF W k i σ * sDer i (fun σ' => deriv w (σ' + c)) (Real.log σ))
        + (sDer k d (Real.log σ) + W.χ k σ) := by
  have hσ0 : 0 < σ := by have := hσ.1; linarith
  obtain ⟨e0, e1, e2, e3⟩ := hid h14
  have hadd : ∀ j : ℕ, j ≤ 3 → sDer j (fun σ' => deriv w (σ' + c) + d σ') (Real.log σ)
      = sDer j (fun σ' => deriv w (σ' + c)) (Real.log σ) + sDer j d (Real.log σ) :=
    fun j hj => sDer_add isOpen_Ioo hp hd hσ hσ0 hj
  rcases k with ⟨_ | _ | _ | _ | k, hk⟩
  · show sDer 0 z (Real.log (W.Y σ)) = (sDer 0 (fun σ' => deriv w (σ' + c)) (Real.log σ)
        + ∑ i ∈ Finset.range (0 + 1), betaF W 0 i σ * sDer i (fun σ' => deriv w (σ' + c)) (Real.log σ))
        + (sDer 0 d (Real.log σ) + W.χ 0 σ)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, betaF_00]
    rw [e0, hadd 0 (by norm_num)]; ring
  · show sDer 1 z (Real.log (W.Y σ)) = (sDer 1 (fun σ' => deriv w (σ' + c)) (Real.log σ)
        + ∑ i ∈ Finset.range (1 + 1), betaF W 1 i σ * sDer i (fun σ' => deriv w (σ' + c)) (Real.log σ))
        + (sDer 1 d (Real.log σ) + W.χ 1 σ)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, betaF_10, betaF_11]
    rw [e1, hadd 1 (by norm_num)]; ring
  · show sDer 2 z (Real.log (W.Y σ)) = (sDer 2 (fun σ' => deriv w (σ' + c)) (Real.log σ)
        + ∑ i ∈ Finset.range (2 + 1), betaF W 2 i σ * sDer i (fun σ' => deriv w (σ' + c)) (Real.log σ))
        + (sDer 2 d (Real.log σ) + W.χ 2 σ)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, betaF_20, betaF_21, betaF_22]
    rw [e2, hadd 2 (by norm_num)]; ring
  · show sDer 3 z (Real.log (W.Y σ)) = (sDer 3 (fun σ' => deriv w (σ' + c)) (Real.log σ)
        + ∑ i ∈ Finset.range (3 + 1), betaF W 3 i σ * sDer i (fun σ' => deriv w (σ' + c)) (Real.log σ))
        + (sDer 3 d (Real.log σ) + W.χ 3 σ)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, betaF_30, betaF_31, betaF_32, betaF_33]
    rw [e3, hadd 3 (by norm_num)]; ring
  · omega

/-! ### The norms -/

theorem sqrt_convK (a J G : ℕ → ℝ) (i : ℕ) (hG : ∀ l : ℕ, l ≤ i → 0 ≤ G l) :
    √(convK a J G i) = √(convBase a J i)
      + ∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) * G l * √(convBase a J (i - l)) := by
  unfold convK
  refine Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun l hl => ?_))
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hG l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))))
    (Real.sqrt_nonneg _)

/-! ### The core lemma -/

/-- **`ConvCoreStatement` holds** (A:lem:conv, shift-parametric). -/
theorem conv_core : ConvCoreStatement := by
  intro c ct ρ b22 b32 b33 dWv X k F tab G η z w d W hc0 hc1 hF0 hFc htab hG hcov hpt hχi hχ hd hdW hw hη
  -- the chart range and its sub-interval `(σa, σb]`
  set R := Icc (14 - ws19) (28 + ws19) with hR
  have hRO : R ⊆ Ioo (13 : ℝ) 29 := R_sub_O
  have hR0 : ∀ σ ∈ R, 0 < σ := fun σ hσ => by have := (hRO hσ).1; linarith
  obtain ⟨hYc, hYm⟩ := chart_strictMono (a := 14 - ws19) (b := 28 + ws19) (Y := W.Y) (dY := W.dY)
    fun σ hσ => ⟨(hpt σ hσ).1, (hpt σ hσ).2.1⟩
  obtain ⟨σa, hσaR, hYa⟩ := hcov 14 ⟨le_rfl, by norm_num⟩
  obtain ⟨σb, hσbR, hYb⟩ := hcov 28 ⟨by norm_num, le_rfl⟩
  have hab : σa < σb := by
    by_contra hcon
    have := hYm.monotoneOn hσbR hσaR (not_lt.mp hcon)
    rw [hYa, hYb] at this; norm_num at this
  have hIcc : Icc σa σb ⊆ R := Icc_subset_Icc hσaR.1 hσbR.2
  have hIoc : ∀ σ ∈ Ioc σa σb, σ ∈ R := fun σ hσ => hIcc (Ioc_subset_Icc_self hσ)
  have hY14 : ∀ σ ∈ Ioc σa σb, 14 < W.Y σ := fun σ hσ => by
    have := hYm hσaR (hIoc σ hσ) hσ.1; rwa [hYa] at this
  have hY28 : ∀ σ ∈ Ioc σa σb, W.Y σ ≤ 28 := fun σ hσ => by
    have := hYm.monotoneOn (hIoc σ hσ) hσbR hσ.2; rwa [hYb] at this
  have hYpos : ∀ σ ∈ Icc σa σb, 0 < W.Y σ := fun σ hσ => by
    have := hYm.monotoneOn hσaR (hIcc hσ) hσ.1; rw [hYa] at this; linarith
  have hsub : ∀ σ ∈ Ioc σa σb, σ ∈ Ioo (13 : ℝ) 29 := fun σ hσ => hRO (hIoc σ hσ)
  -- constants are nonnegative
  have hk3 : (k : ℕ) ≤ 3 := Nat.lt_succ_iff.mp k.isLt
  have htab0 : ∀ m : ℕ, m ≤ k → 0 ≤ tab m := fun m hm =>
    le_trans (div_nonneg (mul_nonneg (hF0 14 ⟨le_rfl, by norm_num⟩) (zpow_nonneg (by norm_num) _))
      (wW_pos _).le) (htab 14 ⟨le_rfl, by norm_num⟩ m hm)
  have hρ : 0 ≤ 1 + ρ := by
    obtain ⟨-, hdY, -, htr, -⟩ := hpt σa hσaR
    refine le_trans ?_ (htr 0 (Nat.zero_le _))
    exact div_nonneg (mul_nonneg (mul_nonneg hdY.le (pow_nonneg (div_nonneg (hR0 σa hσaR).le
      (hYpos σa ⟨le_rfl, hab.le⟩).le) _)) (wW_pos _).le) (wW_pos _).le
  have hG0 : ∀ l : ℕ, l ≤ k → 0 ≤ G l := fun l hl => (abs_nonneg _).trans (hG l hl σa hσaR)
  obtain ⟨-, -, -, -, h22a, h32a, h33a⟩ := hpt σa hσaR
  have hb22 : 0 ≤ b22 := (abs_nonneg _).trans h22a
  have hb32 : 0 ≤ b32 := (abs_nonneg _).trans h32a
  have hb33 : 0 ≤ b33 := (abs_nonneg _).trans h33a
  -- the weight `μ = F(Y)Y′/Y`
  set μ : ℝ → ℝ := fun σ => F (W.Y σ) * W.dY σ / W.Y σ with hμdef
  have hμ : ∀ σ ∈ Ioc σa σb, 0 ≤ μ σ := fun σ hσ =>
    div_nonneg (mul_nonneg (hF0 _ ⟨(hY14 σ hσ).le, hY28 σ hσ⟩) (hpt σ (hIoc σ hσ)).2.1.le)
      (hYpos σ (Ioc_subset_Icc_self hσ)).le
  have hμt : ∀ σ ∈ Ioc σa σb, ∀ m : ℕ, m ≤ k → μ σ * σ ^ (2 * m) ≤ (1 + ρ) * tab m * wW (σ + c) :=
    fun σ hσ m hm => mu_table m (hF0 _ ⟨(hY14 σ hσ).le, hY28 σ hσ⟩) (hYpos σ (Ioc_subset_Icc_self hσ))
      (hpt σ (hIoc σ hσ)).2.1 (hR0 σ (hIoc σ hσ)) (wW_pos _) (wW_pos _)
      (htab _ ⟨(hY14 σ hσ).le, hY28 σ hσ⟩ m hm) ((hpt σ (hIoc σ hσ)).2.2.2.1 m hm)
  -- shifts stay inside `[xIR0, xOR1]`
  have hxa : xIR0 ≤ σa + c := by have := (hRO hσaR).1; linarith
  have hxb : σb + c ≤ xOR1 := by have := (hRO hσbR).2; linarith
  -- the `E_I` part: `‖D^j v‖ ≤ √(1+ρ)√(base_j(tab; V²))`
  set V : ℕ → ℝ := fun m => VSq w m with hV
  have domV : ∀ j : ℕ, j ≤ k →
      Dom σa σb μ (fun σ => sDer j (fun σ' => vOf w (σ' + c)) (Real.log σ)) (√(1 + ρ) * √(convBase tab V j)) :=
    fun j hj => dom_base hab.le (hj.trans hk3) (vt_contDiffOn hw hc0 hc1) hsub hμ
      (fun σ hσ m hm => hμt σ hσ m (hm.trans hj)) (fun m hm => htab0 m (hm.trans hj)) hρ
      (fun m hm => vt_int hw hab.le hxa hxb (hm.trans (hj.trans hk3)))
      (fun m hm => vt_le hw hab.le hxa hxb (hm.trans (hj.trans hk3)))
  -- `‖D^i w′‖ ≤ √(1+ρ)√(convK_i)`
  have domP : ∀ i : ℕ, i ≤ k →
      Dom σa σb μ (fun σ => sDer i (fun σ' => deriv w (σ' + c)) (Real.log σ))
        (√(1 + ρ) * √(convK tab V G i)) := by
    intro i hi
    have hsplit := fun σ (hσ : σ ∈ Ioc σa σb) => (leibniz_split hw hc0 hc1 (hsub σ hσ) (hi.trans hk3)).symm
    refine dom_mono (le_of_eq ?_) (dom_congr hsplit (dom_add hμ (by positivity)
      (Finset.sum_nonneg fun l hl => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (hG0 l ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)).trans hi))) (by positivity))
      (domV i hi) (dom_sum hμ _ _ _ (fun l hl => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (hG0 l ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)).trans hi))) (by positivity))
        fun l hl => dom_smul hμ (mul_nonneg (Nat.cast_nonneg _)
          (hG0 l ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)).trans hi)))
          (fun σ hσ => by
            rw [abs_mul, Nat.abs_cast]
            exact mul_le_mul_of_nonneg_left (hG l ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)).trans hi) σ
              (hIoc σ hσ)) (Nat.cast_nonneg _))
          (domV (i - l) ((Nat.sub_le i l).trans hi)))))
    rw [sqrt_convK tab V G i (fun l hl => hG0 l (hl.trans hi)), mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by ring
  -- `A = D^k w′ + Σ_i β_{ki} D^i w′`
  have domA : Dom σa σb μ (fun σ => sDer k (fun σ' => deriv w (σ' + c)) (Real.log σ)
        + ∑ i ∈ Finset.range (k + 1), betaF W k i σ * sDer i (fun σ' => deriv w (σ' + c)) (Real.log σ))
      (√(1 + ρ) * √(convK tab V G k)
        + ∑ i ∈ Finset.range (k + 1), betaKg b22 b32 b33 k i * (√(1 + ρ) * √(convK tab V G i))) :=
    dom_add hμ (by positivity) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (betaKg_nonneg hb22 hb32 hb33 _ _) (by positivity))
      (domP k le_rfl)
      (dom_sum hμ _ _ _ (fun i _ => mul_nonneg (betaKg_nonneg hb22 hb32 hb33 _ _) (by positivity))
        fun i hi => dom_smul hμ (betaKg_nonneg hb22 hb32 hb33 _ _)
          (fun σ hσ => by
            obtain ⟨-, -, -, -, h22, h32, h33⟩ := hpt σ (hIoc σ hσ)
            exact betaF_bound W h22 h32 h33 _ _)
          (domP i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
  -- `B = D^k d + χ_k`
  have hdcont : ∀ m : ℕ, m ≤ 3 → ContinuousOn (fun σ => wW (σ + c) * iteratedDeriv m d σ ^ 2) R := fun m hm =>
    ((K6.continuous_wW.comp (continuous_id.add continuous_const)).continuousOn).mul
      (((continuousOn_iD isOpen_Ioo hd hm).mono hRO).pow 2)
  have hRle : 14 - ws19 ≤ 28 + ws19 := by rw [ws19_eq]; norm_num
  have domD : Dom σa σb μ (fun σ => sDer k d (Real.log σ)) (√(1 + ρ) * √(convBase tab dWv k)) :=
    dom_base hab.le hk3 hd hsub hμ hμt htab0 hρ
      (fun m hm => ((hdcont m (hm.trans hk3)).mono hIcc).intervalIntegrable_of_Icc hab.le)
      (fun m hm => le_trans (intervalIntegral.integral_mono_interval hσaR.1 hab.le hσbR.2
        ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x _ =>
          mul_nonneg (wW_pos _).le (sq_nonneg _)))
        ((hdcont m (hm.trans hk3)).intervalIntegrable_of_Icc hRle)) (hdW m hm))
  have hX0 : 0 ≤ X k := le_trans (intervalIntegral.integral_nonneg hRle fun σ _ =>
    mul_nonneg (wW_pos _).le (sq_nonneg _)) hχ
  have domX : Dom σa σb μ (fun σ => W.χ k σ) (√(1 + ρ) * √(tab 0 * X k)) := by
    refine dom_of_le (h := fun σ => (1 + ρ) * tab 0 * (wW (σ + c) * W.χ k σ ^ 2)) (by positivity) ?_ ?_ ?_
    · intro σ hσ
      have h0 := hμt σ hσ 0 (Nat.zero_le _)
      simp only [mul_zero, pow_zero, mul_one] at h0
      calc μ σ * W.χ k σ ^ 2 ≤ ((1 + ρ) * tab 0 * wW (σ + c)) * W.χ k σ ^ 2 :=
            mul_le_mul_of_nonneg_right h0 (sq_nonneg _)
        _ = (1 + ρ) * tab 0 * (wW (σ + c) * W.χ k σ ^ 2) := by ring
    · exact (hχi.mono_set (by rw [uIcc_of_le hab.le, uIcc_of_le hRle]; exact hIcc)).const_mul _
    · rw [intervalIntegral.integral_const_mul, mul_pow, Real.sq_sqrt hρ,
        Real.sq_sqrt (mul_nonneg (htab0 0 (Nat.zero_le _)) hX0)]
      have hsubI : (∫ σ in σa..σb, wW (σ + c) * W.χ k σ ^ 2) ≤ X k :=
        le_trans (intervalIntegral.integral_mono_interval hσaR.1 hab.le hσbR.2
          ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x _ =>
            mul_nonneg (wW_pos _).le (sq_nonneg _))) hχi) hχ
      calc (1 + ρ) * tab 0 * (∫ σ in σa..σb, wW (σ + c) * W.χ k σ ^ 2) ≤ (1 + ρ) * tab 0 * X k :=
            mul_le_mul_of_nonneg_left hsubI (mul_nonneg hρ (htab0 0 (Nat.zero_le _)))
        _ = (1 + ρ) * (tab 0 * X k) := by ring
  have domB := dom_add hμ (by positivity) (by positivity) domD domX
  -- change of variables and the final step
  rw [cov hab (fun σ hσ => (hpt σ (hIcc hσ)).1) (hYm.mono hIcc) hYpos hYa hYb]
  refine le_trans (integral_le_of_dom hab.le hη hμ (fun σ hσ => ⟨?_, le_of_eq ?_⟩) domA domB) (le_of_eq ?_)
  · exact mul_nonneg (abs_nonneg _) (mul_nonneg (hF0 _ (by
      rw [Real.exp_log (hYpos σ (Ioc_subset_Icc_self hσ))]; exact ⟨(hY14 σ hσ).le, hY28 σ hσ⟩)) (sq_nonneg _))
  · have hYσ := hYpos σ (Ioc_subset_Icc_self hσ)
    rw [Real.exp_log hYσ, abs_of_pos (div_pos (hpt σ (hIoc σ hσ)).2.1 hYσ),
      chart_split k (p_contDiffOn hw hc0 hc1) hd (hsub σ hσ) (hpt σ (hIoc σ hσ)).2.2.1 (hY14 σ hσ)]
    simp only [hμdef]
    ring
  · have hNA : (√(1 + ρ) * √(convK tab V G k)
          + ∑ i ∈ Finset.range (k + 1), betaKg b22 b32 b33 k i * (√(1 + ρ) * √(convK tab V G i))) ^ 2
        = convWg ρ b22 b32 b33 tab V G k := by
      unfold convWg
      have e : √(1 + ρ) * √(convK tab V G k)
          + ∑ i ∈ Finset.range (k + 1), betaKg b22 b32 b33 k i * (√(1 + ρ) * √(convK tab V G i))
          = √(1 + ρ) * (√(convK tab V G k)
            + ∑ i ∈ Finset.range (k + 1), betaKg b22 b32 b33 k i * √(convK tab V G i)) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e, mul_pow, Real.sq_sqrt hρ]
    have hNB : (√(1 + ρ) * √(convBase tab dWv k) + √(1 + ρ) * √(tab 0 * X k)) ^ 2 = convDg ρ dWv X tab k := by
      unfold convDg
      rw [← mul_add, mul_pow, Real.sq_sqrt hρ]
    rw [hNA, hNB]

/-! ### The corrected statement in the Lean reading -/

/-- **`ConvRampStatement2` holds**: the instance `c = ct = yShift` of `conv_core`, with `RampChartI`, `DProfFacts`
and `dProf_contDiffOn` supplying the chart and `d` hypotheses. -/
theorem conv_ramp2 : ConvRampStatement2 := by
  intro D B τ k F tab G η hF0 hFc htab hG hRC hDP hα hw hη
  obtain ⟨W, hcov, hpt, hX, hXi⟩ := hRC
  have hk3 : (k : ℕ) ≤ 3 := Nat.lt_succ_iff.mp k.isLt
  rw [convW_eq, convD_eq]
  refine conv_core yShift yShift rhoR b22R b32R b33R dW XRamp k F tab G η (B.vA τ) (B.w D τ)
    (dProf D (B.alpha τ)) W (by norm_num [xIR0, yShift]) (by norm_num [xOR1, yShift]) hF0 hFc htab
    (fun i hi σ hσ => hG i (hi.trans hk3) σ hσ) hcov (fun σ hσ => ?_) (hXi k) (hX k)
    ((dProf_contDiffOn D (B.alpha τ)).mono fun y hy => by have := hy.1; show (0 : ℝ) < y; linarith)
    (fun m hm => ?_) hw hη
  · obtain ⟨h1, h2, h3, -, -, h6, -, h8, h9, h10, -⟩ := hpt σ hσ
    exact ⟨h1, h2, (chartIdAt_iff D B τ W σ).1 h3, fun m hm => h6 m (hm.trans hk3), h8, h9, h10⟩
  · have hm4 : m < 4 := by omega
    have := hDP.wnorm (B.alpha τ) hα ⟨m, hm4⟩
    simpa [dW, hm4] using this

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Conv.conv_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms conv_core
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Conv.conv_ramp2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms conv_ramp2

end CWFlow.Hairclip.Step3.SA.D1.Conv
