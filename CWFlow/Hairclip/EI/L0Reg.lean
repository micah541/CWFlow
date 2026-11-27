import CWFlow.Hairclip.EIS.Hyp
import CWFlow.Hairclip.K6.ShapeLink

/-!
# WP-21a: regularity facts used by the level-0 pieces `T₄`, `T₅`, `T₆`

From the regularity hypothesis `EIReg` of the `E_I` statement (`w ∈ C⁴` on `(−1, 61)`; `EIS/Hyp.lean`), and from
`ζ ∈ C³` (`ei:36–38`):

* the jets of `w` on `(−1, 61)`; `ζ⁽ʲ⁾ = zj j` (`j ≤ 3`) continuous, `zj j′ = zj (j+1)`; `zj i = 0` on `Z₁` (`i = 1, 2, 3`);
* Leibniz for `v = ζw′` (`ei:36–40`): `v′ = ζ′w′ + ζw″`, `v″ = ζ″w′ + 2ζ′w″ + ζw‴`; on `Z₁ = [16.25, 57]`: `v = w′`,
  `v′ = w″`, `v″ = w‴` (`ei:133`, "`w″ = v′`, `w‴ = v″`, `w′ = v` on `Z₁`");
* `w̃ = w` near IR (`ei:40`, `χ = 1` for `σ ≤ 29`), so `(w̃)⁽ʲ⁾ = w⁽ʲ⁾` on IR;
* the `ρ`-norms `‖w̃⁽ʲ⁾‖²_ρ` (`j ≤ 4`) are integrals of interval-integrable functions on `[0, 32 − σ_tip]`
  (`χ ∈ C³` is polynomial on `(29, 32)`, so `w̃⁽⁴⁾` is continuous on both pieces).
-/

open Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EI

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.EIS

/-- The open set of `EIReg`. -/
def O61 : Set ℝ := Ioo (-1) 61

theorem isOpen_O61 : IsOpen O61 := isOpen_Ioo

theorem Icc_sub_O61 {a b : ℝ} (ha : -1 < a) (hb : b < 61) : Icc a b ⊆ O61 :=
  fun _ hx => ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩

theorem zone_sub_O61 : Icc xIR0 xOR1 ⊆ O61 := Icc_sub_O61 (by norm_num [xIR0]) (by norm_num [xOR1])

/-! ### Jets of a `Cⁿ` function on an open set -/

theorem hasDerivAt_iteratedDeriv_of {n : ℕ} {u : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O) (hu : ContDiffOn ℝ n u O)
    {y : ℝ} (hy : y ∈ O) {j : ℕ} (hj : j < n) :
    HasDerivAt (iteratedDeriv j u) (iteratedDeriv (j + 1) u y) y := by
  have hd : DifferentiableOn ℝ (iteratedDerivWithin j u O) O :=
    hu.differentiableOn_iteratedDerivWithin (by exact_mod_cast hj) hO.uniqueDiffOn
  have heq : iteratedDerivWithin j u O =ᶠ[𝓝 y] iteratedDeriv j u :=
    Filter.eventuallyEq_of_mem (hO.mem_nhds hy) (iteratedDerivWithin_of_isOpen hO)
  have hda : DifferentiableAt ℝ (iteratedDeriv j u) y :=
    ((hd y hy).differentiableAt (hO.mem_nhds hy)).congr_of_eventuallyEq heq.symm
  rw [iteratedDeriv_succ]
  exact hda.hasDerivAt

theorem continuousOn_iteratedDeriv_of {n : ℕ} {u : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O) (hu : ContDiffOn ℝ n u O)
    {j : ℕ} (hj : j ≤ n) : ContinuousOn (iteratedDeriv j u) O :=
  (hu.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) hO.uniqueDiffOn).congr
    fun _ hx => (iteratedDerivWithin_of_isOpen hO hx).symm

/-! ### The cutoff `ζ` -/

theorem contDiff_zetaL0 : ContDiff ℝ 3 zeta := by
  show ContDiff ℝ 3 fun x => smooth7 ((x - xIR0) / 6) * smooth7 ((xOR1 - x) / 3)
  exact (contDiff_smooth7.comp (by fun_prop)).mul (contDiff_smooth7.comp (by fun_prop))

theorem hasDerivAt_zj {j : ℕ} (hj : j < 3) (x : ℝ) : HasDerivAt (zj j) (zj (j + 1) x) x := by
  have h := (contDiff_zetaL0.differentiable_iteratedDeriv j (by exact_mod_cast hj)) x
  unfold zj
  rw [iteratedDeriv_succ]
  exact h.hasDerivAt

theorem continuous_zj {j : ℕ} (hj : j ≤ 3) : Continuous (zj j) :=
  contDiff_zetaL0.continuous_iteratedDeriv j (by exact_mod_cast hj)

theorem zj_zero : zj 0 = zeta := by funext x; simp [zj]

theorem hasDerivAt_zetaL0 (x : ℝ) : HasDerivAt zeta (zj 1 x) x := by
  have := hasDerivAt_zj (j := 0) (by norm_num) x; rwa [zj_zero] at this

/-- `ζ′ = ζ″ = ζ‴ = 0` on `Z₁ = [16.25, 57]` (`ζ = 1` there). -/
theorem zj_Z1 {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) {x : ℝ} (hx : x ∈ Icc xIR1 xOR0) : zj i x = 0 := by
  have hcl : IsClosed {y : ℝ | zj i y = 0} := isClosed_eq (continuous_zj hi3) continuous_const
  have hsub : Ioo xIR1 xOR0 ⊆ {y : ℝ | zj i y = 0} := by
    intro y hy
    have he : zeta =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
      exact zeta_Z1 ⟨by have := hz.1; norm_num [xIR1] at this ⊢; linarith,
        by have := hz.2; norm_num [xOR0] at this ⊢; linarith⟩
    show iteratedDeriv i zeta y = 0
    rw [he.iteratedDeriv_eq, iteratedDeriv_const, if_neg (by omega)]
  have hc : closure (Ioo xIR1 xOR0) ⊆ {y : ℝ | zj i y = 0} := hcl.closure_subset_iff.2 hsub
  rw [closure_Ioo (by norm_num [xIR1, xOR0])] at hc
  exact hc hx

theorem zeta_Z1' {x : ℝ} (hx : x ∈ Icc xIR1 xOR0) : zeta x = 1 :=
  zeta_Z1 ⟨by have := hx.1; norm_num [xIR1] at this ⊢; linarith, by have := hx.2; norm_num [xOR0] at this ⊢; linarith⟩

/-! ### Jets of `w` and of `v = ζw′` -/

section w

variable {D : SlowData} {B : Finset ℝ} {w : ℝ → ℝ}

theorem hasDerivAt_wj (hw : EIReg D B w) {x : ℝ} (hx : x ∈ O61) {j : ℕ} (hj : j < 4) :
    HasDerivAt (iteratedDeriv j w) (iteratedDeriv (j + 1) w x) x :=
  hasDerivAt_iteratedDeriv_of isOpen_O61 hw.w4 hx hj

theorem continuousOn_wj (hw : EIReg D B w) {j : ℕ} (hj : j ≤ 4) : ContinuousOn (iteratedDeriv j w) O61 :=
  continuousOn_iteratedDeriv_of isOpen_O61 hw.w4 hj

theorem hasDerivAt_w (hw : EIReg D B w) {x : ℝ} (hx : x ∈ O61) : HasDerivAt w (deriv w x) x := by
  have := hasDerivAt_wj hw hx (j := 0) (by norm_num); simpa using this

theorem hasDerivAt_w1 (hw : EIReg D B w) {x : ℝ} (hx : x ∈ O61) :
    HasDerivAt (deriv w) (iteratedDeriv 2 w x) x := by
  have := hasDerivAt_wj hw hx (j := 1) (by norm_num); simpa [iteratedDeriv_one] using this

theorem continuousOn_w (hw : EIReg D B w) : ContinuousOn w O61 := by
  have := continuousOn_wj hw (j := 0) (by norm_num); simpa using this

theorem continuousOn_w1 (hw : EIReg D B w) : ContinuousOn (deriv w) O61 := by
  have := continuousOn_wj hw (j := 1) (by norm_num); simpa [iteratedDeriv_one] using this

/-- `v′` by Leibniz. -/
def vd1 (w : ℝ → ℝ) (x : ℝ) : ℝ := zj 1 x * deriv w x + zeta x * iteratedDeriv 2 w x

/-- `v″` by Leibniz. -/
def vd2 (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  zj 2 x * deriv w x + 2 * zj 1 x * iteratedDeriv 2 w x + zeta x * iteratedDeriv 3 w x

theorem hasDerivAt_v (hw : EIReg D B w) {x : ℝ} (hx : x ∈ O61) : HasDerivAt (vOf w) (vd1 w x) x := by
  have h := (hasDerivAt_zetaL0 x).mul (hasDerivAt_w1 hw hx)
  exact h

theorem deriv_v (hw : EIReg D B w) {x : ℝ} (hx : x ∈ O61) : deriv (vOf w) x = vd1 w x :=
  (hasDerivAt_v hw hx).deriv

theorem hasDerivAt_vd1 (hw : EIReg D B w) {x : ℝ} (hx : x ∈ O61) : HasDerivAt (vd1 w) (vd2 w x) x := by
  have h2 := hasDerivAt_wj hw hx (j := 2) (by norm_num)
  have h := ((hasDerivAt_zj (j := 1) (by norm_num) x).mul (hasDerivAt_w1 hw hx)).add
    ((hasDerivAt_zetaL0 x).mul h2)
  exact h.congr_deriv (by unfold vd2; ring)

theorem deriv_v_eventually (hw : EIReg D B w) {x : ℝ} (hx : x ∈ O61) : deriv (vOf w) =ᶠ[𝓝 x] vd1 w := by
  filter_upwards [isOpen_O61.mem_nhds hx] with y hy
  exact deriv_v hw hy

theorem hasDerivAt_v1 (hw : EIReg D B w) {x : ℝ} (hx : x ∈ O61) :
    HasDerivAt (deriv (vOf w)) (vd2 w x) x :=
  (hasDerivAt_vd1 hw hx).congr_of_eventuallyEq (deriv_v_eventually hw hx)

theorem iteratedDeriv2_v (hw : EIReg D B w) {x : ℝ} (hx : x ∈ O61) : iteratedDeriv 2 (vOf w) x = vd2 w x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_v1 hw hx).deriv

theorem continuousOn_v (hw : EIReg D B w) : ContinuousOn (vOf w) O61 :=
  (continuous_zj (j := 0) (by norm_num)).continuousOn.mul (continuousOn_w1 hw) |>.congr fun x _ => by
    simp [vOf, zj_zero]

theorem continuousOn_v1 (hw : EIReg D B w) : ContinuousOn (deriv (vOf w)) O61 := by
  have c : ContinuousOn (vd1 w) O61 := by
    unfold vd1
    exact ((continuous_zj (j := 1) (by norm_num)).continuousOn.mul (continuousOn_w1 hw)).add
      ((continuous_zj (j := 0) (by norm_num)).continuousOn.mul (continuousOn_wj hw (j := 2) (by norm_num)) |>.congr
        fun x _ => by simp [zj_zero])
  exact c.congr fun x hx => deriv_v hw hx

theorem continuousOn_v2 (hw : EIReg D B w) : ContinuousOn (iteratedDeriv 2 (vOf w)) O61 := by
  have c : ContinuousOn (vd2 w) O61 := by
    unfold vd2
    have z0 : ContinuousOn zeta O61 := by rw [← zj_zero]; exact (continuous_zj (by norm_num)).continuousOn
    exact (((continuous_zj (j := 2) (by norm_num)).continuousOn.mul (continuousOn_w1 hw)).add
      ((continuousOn_const.mul (continuous_zj (j := 1) (by norm_num)).continuousOn).mul
        (continuousOn_wj hw (j := 2) (by norm_num)))).add (z0.mul (continuousOn_wj hw (j := 3) (by norm_num)))
  exact c.congr fun x hx => iteratedDeriv2_v hw hx

/-- On `Z₁`: `v = w′`, `v′ = w″`, `v″ = w‴`. -/
theorem v_Z1 (hw : EIReg D B w) {x : ℝ} (hx : x ∈ Icc xIR1 xOR0) :
    vOf w x = deriv w x ∧ deriv (vOf w) x = iteratedDeriv 2 w x ∧
      iteratedDeriv 2 (vOf w) x = iteratedDeriv 3 w x := by
  have hO : x ∈ O61 := Icc_sub_O61 (by norm_num [xIR1]) (by norm_num [xOR0]) hx
  refine ⟨?_, ?_, ?_⟩
  · simp [vOf, zeta_Z1' hx]
  · rw [deriv_v hw hO]; unfold vd1; rw [zj_Z1 le_rfl (by norm_num) hx, zeta_Z1' hx]; ring
  · rw [iteratedDeriv2_v hw hO]; unfold vd2
    rw [zj_Z1 (i := 2) (by norm_num) (by norm_num) hx, zj_Z1 le_rfl (by norm_num) hx, zeta_Z1' hx]; ring

end w

/-! ### `w̃ = w` near IR; `ρ`-integrability of `w̃⁽ʲ⁾` -/

section tilde

variable (S : Shrinker) {D : SlowData} {B : Finset ℝ} {w : ℝ → ℝ}

theorem iteratedDeriv_wTilde_of_ltL0 {x : ℝ} (hx : x < S.xChi0) (j : ℕ) :
    iteratedDeriv j (wTilde S w) x = iteratedDeriv j w x := by
  refine Filter.EventuallyEq.iteratedDeriv_eq j ?_
  filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
  exact wTilde_of_le S w (le_of_lt hy)

theorem iteratedDeriv_wTilde_IR (hσ : S.sigmaTip ≤ -2.249) {x : ℝ} (hx : x ∈ Icc xIR0 xIR1) (j : ℕ) :
    iteratedDeriv j (wTilde S w) x = iteratedDeriv j w x :=
  iteratedDeriv_wTilde_of_ltL0 S (by unfold Shrinker.xChi0; have := hx.2; norm_num [xIR1] at this; linarith) j

/-- The polynomial form of `χ` on `(29, 32)` (in `σ`). -/
def chiP (x : ℝ) : ℝ := smooth7Poly ((32 - (x + S.sigmaTip)) / 3)

theorem chi_eq_chiP {x : ℝ} (hx : x ∈ Icc S.xChi0 S.xChi1) : S.chi x = chiP S x := by
  unfold Shrinker.chi chi32 chiP Shrinker.sigma
  unfold Shrinker.xChi0 Shrinker.xChi1 at hx
  exact smooth7_of_mem ⟨by linarith [hx.2], by linarith [hx.1]⟩

theorem rho_ii_wTilde (hw : EIReg D B w) (hσ0 : -2.25 ≤ S.sigmaTip) (hσ1 : S.sigmaTip ≤ -2.249) {j : ℕ}
    (hj : j ≤ 4) :
    IntervalIntegrable (fun x => rho x * iteratedDeriv j (wTilde S w) x ^ 2) volume 0 S.xChi1 := by
  have h01 : (0 : ℝ) ≤ S.xChi0 := by unfold Shrinker.xChi0; linarith
  have h12 : S.xChi0 ≤ S.xChi1 := by unfold Shrinker.xChi0 Shrinker.xChi1; linarith
  have hsub1 : Icc 0 S.xChi0 ⊆ O61 := Icc_sub_O61 (by norm_num) (by unfold Shrinker.xChi0; linarith)
  have hsub2 : Icc S.xChi0 S.xChi1 ⊆ O61 :=
    Icc_sub_O61 (by unfold Shrinker.xChi0; linarith) (by unfold Shrinker.xChi1; linarith)
  have crho : Continuous rho := by
    have : Continuous fun x : ℝ => (1 + x ^ 2) ^ (2 / 3 : ℝ) :=
      Continuous.rpow_const (by fun_prop) (fun x => Or.inl (by positivity))
    unfold rho phi; fun_prop
  refine IntervalIntegrable.trans (b := S.xChi0) ?_ ?_
  · -- `w̃ = w` on `(0, xChi0)`
    have c : ContinuousOn (fun x => rho x * iteratedDeriv j w x ^ 2) (Icc 0 S.xChi0) :=
      crho.continuousOn.mul (((continuousOn_wj hw hj).mono hsub1).pow 2)
    refine (c.intervalIntegrable_of_Icc h01).congr_uIoo fun x hx => ?_
    rw [uIoo_of_le h01] at hx
    simp only [iteratedDeriv_wTilde_of_ltL0 S hx.2 j]
  · -- `w̃ = χ_P w` on `(xChi0, xChi1)`
    have hP : ContDiffOn ℝ 4 (fun y => chiP S y * w y) O61 := by
      have : ContDiff ℝ 4 (chiP S) := by unfold chiP smooth7Poly; fun_prop
      exact this.contDiffOn.mul hw.w4
    have c : ContinuousOn (fun x => rho x * iteratedDeriv j (fun y => chiP S y * w y) x ^ 2)
        (Icc S.xChi0 S.xChi1) :=
      crho.continuousOn.mul (((continuousOn_iteratedDeriv_of isOpen_O61 hP hj).mono hsub2).pow 2)
    refine (c.intervalIntegrable_of_Icc h12).congr_uIoo fun x hx => ?_
    rw [uIoo_of_le h12] at hx
    have he : wTilde S w =ᶠ[𝓝 x] fun y => chiP S y * w y := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      simp only [wTilde, chi_eq_chiP S (Ioo_subset_Icc_self hy)]
    simp only [he.iteratedDeriv_eq j]

/-- `∫_IR ρ (w⁽ʲ⁾)² ≤ ‖w̃⁽ʲ⁾‖²_ρ` (`ei:77`: "`g^{(j)} = w̃^{(j+1)}` on IR"). -/
theorem rho_IR_le_shape (hw : EIReg D B w) (hσ0 : -2.25 ≤ S.sigmaTip) (hσ1 : S.sigmaTip ≤ -2.249) {j : ℕ}
    (hj : j ≤ 4) : ∫ x in xIR0..xIR1, rho x * iteratedDeriv j w x ^ 2 ≤ shapeRhoSq S w j :=
  rho_IR_le_half_line S (by linarith) (fun x hx => iteratedDeriv_wTilde_IR S hσ1 hx j)
    (rho_ii_wTilde S hw hσ0 hσ1 hj)

end tilde

end CWFlow.Hairclip.EI
