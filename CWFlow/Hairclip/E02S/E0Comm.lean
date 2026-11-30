import CWFlow.Hairclip.E02S.E2Comm
import CWFlow.Hairclip.E02S.E0CommDefs

/-!
# WP20P: the E0 commutator piece `E0_comm_statement`, proved

`−⟨[L,χ]w, w̃⟩_ρ ≤ (SB + SA)V₀² + 2·IA·K_ρ(16.25)·(Φ_X A² + 2AW₁)` (`rhs_iv.py:283`; `agent_coup/run_coup.py`).

* For `x < x_χ₀` the commutator vanishes (`pComm_zero`); on the open strip `(x_χ₀, x_χ₁)`,
  `−ρ[L,χ]w·w̃ = ρ(A w² + B w′²) + (ρG)′` (`e0comm_identity`, `hasDerivAt_e0G`; `G` from
  `WP20P/tools/e0comm_flux.py`). `G = 0` at both strip ends (`χ′ = χ″ = χ‴ = 0` there), so
  `−⟨[L,χ]w, w̃⟩_ρ = ∫_strip ρ(A w² + B w′²)`.
* `ρB ≤ SB·W` (`NumE0T.comm`), `∫_strip W w′² ≤ V₀²`;
* `ρA ≤ ρA⁺`, Hardy from `16.25`: `w² ≤ 2w(16.25)² + 2Φ(x)V₀²` (`Toolkit.abs_le_hardy`), the fields `IA`, `SA`;
* `w(16.25)² ≤ K_ρ(16.25)(Φ_X A² + 2AW₁)` (`EI.rho_sob`, `NumEIW.PHX`).
-/

open Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.E02S

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.EI CWFlow.Hairclip.K6
  CWFlow.Hairclip.Toolkit

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {w : ℝ → ℝ}

/-- `χ^{(k)}(x_χ₀) = 0` for `1 ≤ k ≤ 3` (`χ = 1` left of `x_χ₀`, `χ ∈ C³`). -/
theorem chi_jet_zero_left {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 3) : iteratedDeriv k S.chi S.xChi0 = 0 := by
  have hcont : ContinuousAt (iteratedDeriv k S.chi) S.xChi0 :=
    ((contDiff_chi S).continuous_iteratedDeriv k (by exact_mod_cast hk)).continuousAt
  have h1 : ∀ y ∈ Iio S.xChi0, iteratedDeriv k S.chi y = 0 := fun y hy => by
    have he : S.chi =ᶠ[𝓝 y] fun _ => (1 : ℝ) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hy) fun z hz => S.chi_of_le (le_of_lt hz)
    rw [he.iteratedDeriv_eq k, iteratedDeriv_const, if_neg (by omega)]
  have ht : Tendsto (iteratedDeriv k S.chi) (𝓝[<] S.xChi0) (𝓝 (iteratedDeriv k S.chi S.xChi0)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have ht0 : Tendsto (iteratedDeriv k S.chi) (𝓝[<] S.xChi0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventuallyEq_nhdsWithin_of_eqOn fun y hy => (h1 y hy).symm)
  exact tendsto_nhds_unique ht ht0

/-- `‖w′‖_{W,[a,b]} ≤ V₀` for `[a, b] ⊆ [16.25, 57]` (`v = w′` there). -/
theorem wl2_deriv_le_V0 (hr : EIReg D B w) {a b : ℝ} (ha : 16.25 ≤ a) (hab : a ≤ b) (hb : b ≤ 57) :
    wl2 wW a b (deriv w) ≤ (normsOf S w).V0 := by
  have e : wl2 wW a b (deriv w) = wl2 wW a b (vOf w) := by
    unfold wl2; congr 1
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    simp only [vOf_Z1 w ⟨ha.trans hx.1, hx.2.trans hb⟩]
  have eV : (normsOf S w).V0 = wl2 wW xIR0 xOR1 (vOf w) := by
    show wl2 wW xIR0 xOR1 (iteratedDeriv 0 (vOf w)) = _
    rw [iteratedDeriv_zero]
  rw [e, eV]
  refine wl2_mono_interval (by unfold xIR0; linarith) hab (by unfold xOR1; linarith) (fun x _ => (wW_pos x).le) ?_
  have := EI2.cont_vj (j := 0) hr (by norm_num)
  rw [iteratedDeriv_zero] at this
  exact Toolkit.ii_W_sq_of_continuousOn (by norm_num [xIR0, xOR1]) K5.continuous_wW.continuousOn this

/-! ### The strip setting (shared hypotheses) -/

section strip

variable (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (hr : EIReg D B w) (ht : E02Tip w)
include hlo hhi

theorem strip_facts : 0 ≤ S.xChi1 ∧ S.xChi0 ≤ S.xChi1 ∧ 31.249 ≤ S.xChi0 ∧ S.xChi1 ≤ 34.25 ∧ 0 ≤ S.xChi0 := by
  refine ⟨xChi1_nonneg hhi, xChi0_lt_xChi1.le, ?_, xChi1_le hlo, ?_⟩ <;> unfold Shrinker.xChi0 <;> linarith

theorem strip_ii {f : ℝ → ℝ} (hf : GA S.xChi1 f) : IntervalIntegrable f volume S.xChi0 S.xChi1 := by
  obtain ⟨hX0, hx0X, -, -, h0x0⟩ := strip_facts hlo hhi
  exact (hf.ii hX0).mono_set (by rw [uIcc_of_le hX0, uIcc_of_le hx0X]; exact Icc_subset_Icc h0x0 le_rfl)

theorem left_ii {f : ℝ → ℝ} (hf : GA S.xChi1 f) : IntervalIntegrable f volume 0 S.xChi0 := by
  obtain ⟨hX0, hx0X, -, -, h0x0⟩ := strip_facts hlo hhi
  exact (hf.ii hX0).mono_set (by rw [uIcc_of_le hX0, uIcc_of_le h0x0]; exact Icc_subset_Icc le_rfl hx0X)

omit hlo hhi in
theorem ga_comA_S : GA S.xChi1 (comAt S comA) := by
  have cP2 : Continuous (iteratedDeriv 1 dphi) := contDiff_dphi.continuous_iteratedDeriv 1 (by norm_num)
  have cP3 : Continuous (iteratedDeriv 2 dphi) := contDiff_dphi.continuous_iteratedDeriv 2 (by norm_num)
  have h := ga_comA_form (ga_cont_global (S := S) (cont_chi (S := S))) (ga_chij (S := S) 0) (ga_chij (S := S) 1)
    (ga_chij (S := S) 2) (ga_chij (S := S) 3) (ga_cont_global (S := S) continuous_dphiE) (ga_cont_global (S := S) cP2)
    (ga_cont_global (S := S) cP3) (ga_cont_global (S := S) (EIMod.continuous_k S))
    (ga_cont_global (S := S) (EIMod.continuous_m S)) (ga_cont_global (S := S) (EIMod.continuous_p S))
    (ga_cont_global (S := S) (EIMod.continuous_q S))
  convert h using 1
  funext x
  exact comA_eq_form _ _ _ _ _ _ _ _ _ _ _ _ _

omit hlo hhi in
theorem ga_comB_S : GA S.xChi1 (comAt S comB) := by
  have e : comAt S comB = fun x => (6 : ℝ) * (iteratedDeriv (0 + 1) S.chi x * iteratedDeriv (0 + 1) S.chi x)
      + (-6 : ℝ) * (dphi x * S.chi x * iteratedDeriv (0 + 1) S.chi x) := by
    funext x; simp only [comAt, comB]; ring
  rw [e]
  have gc1 := ga_chij (S := S) 0
  exact (GA.const_mul _ (gc1.mul gc1)).add
    (GA.const_mul _ (((ga_cont_global (S := S) continuous_dphiE).mul (ga_cont_global (S := S) (cont_chi (S := S)))).mul gc1))

include hr ht in
theorem ga_pComm : GA S.xChi1 (pComm S w) :=
  (ga_LAt hlo fun j hj => ga_vj hlo hhi hr ht j hj).sub
    ((ga_cont_global cont_chi).mul (ga_LAt hlo fun j hj => ga_wj hlo hr j hj))

omit hhi in
include hr in
theorem ga_sq_wj (j : ℕ) (hj : j ≤ 4) : GA S.xChi1 fun x => iteratedDeriv j w x ^ 2 := by
  simpa [sq] using (ga_wj hlo hr j hj).mul (ga_wj hlo hr j hj)

end strip

/-- The flux `ρG` along the state. -/
def e0Gf (S : Shrinker) (w : ℝ → ℝ) (y : ℝ) : ℝ :=
  e0G (S.chi y) (iteratedDeriv 1 S.chi y) (iteratedDeriv 2 S.chi y) (iteratedDeriv 3 S.chi y) (dphi y)
    (iteratedDeriv 1 dphi y) (S.k y) (w y) (iteratedDeriv 1 w y) (iteratedDeriv 2 w y)

/-- **The divergence identity** on the open strip. -/
theorem e0comm_hasDerivAt (hr : EIReg D B w) {x : ℝ} (hx : x ∈ Ioo S.xChi0 S.xChi1) (hlo : -2.25 ≤ S.sigmaTip)
    (hhi : S.sigmaTip ≤ -2.249) :
    HasDerivAt (fun y => rho y * e0Gf S w y)
      (-(rho x * pComm S w x * wTilde S w x)
        - rho x * (comAt S comA x * w x ^ 2 + comAt S comB x * iteratedDeriv 1 w x ^ 2)) x := by
  have hXhi : S.xChi1 ≤ 34.25 := xChi1_le hlo
  have h0x0 : 0 ≤ S.xChi0 := by unfold Shrinker.xChi0; linarith
  have hxO : x ∈ Ioo (-1 : ℝ) 61 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hc : ContDiffAt ℝ 4 S.chi x := contDiffAt_chi S hx.1.ne' hx.2.ne 4
  have hw : ContDiffAt ℝ 4 w x := hr.w4.contDiffAt (isOpen_Ioo.mem_nhds hxO)
  have hd : ContDiffAt ℝ 3 dphi x := contDiff_dphi.contDiffAt
  have h0 : HasDerivAt S.chi (iteratedDeriv 1 S.chi x) x := by
    have := hasDerivAt_iteratedDeriv_of_contDiffAt (m := 0) hc (by norm_num)
    simpa only [iteratedDeriv_zero, zero_add] using this
  have h1' : HasDerivAt (iteratedDeriv 1 S.chi) (iteratedDeriv 2 S.chi x) x :=
    hasDerivAt_iteratedDeriv_of_contDiffAt hc (by norm_num)
  have h2' : HasDerivAt (iteratedDeriv 2 S.chi) (iteratedDeriv 3 S.chi x) x :=
    hasDerivAt_iteratedDeriv_of_contDiffAt hc (by norm_num)
  have h3' : HasDerivAt (iteratedDeriv 3 S.chi) (iteratedDeriv 4 S.chi x) x :=
    hasDerivAt_iteratedDeriv_of_contDiffAt hc (by norm_num)
  have hP1 : HasDerivAt dphi (iteratedDeriv 1 dphi x) x := by
    have := hasDerivAt_iteratedDeriv_of_contDiffAt (m := 0) hd (by norm_num)
    simpa only [iteratedDeriv_zero, zero_add] using this
  have hP2 : HasDerivAt (iteratedDeriv 1 dphi) (iteratedDeriv 2 dphi x) x :=
    hasDerivAt_iteratedDeriv_of_contDiffAt hd (by norm_num)
  have hk := GraphOp.Fr.hasDerivAt_k S x
  have hf0 : HasDerivAt w (iteratedDeriv 1 w x) x := by
    have := hasDerivAt_iteratedDeriv_of_contDiffAt (m := 0) hw (by norm_num)
    simpa only [iteratedDeriv_zero, zero_add] using this
  have hf1 : HasDerivAt (iteratedDeriv 1 w) (iteratedDeriv 2 w x) x :=
    hasDerivAt_iteratedDeriv_of_contDiffAt hw (by norm_num)
  have hf2 : HasDerivAt (iteratedDeriv 2 w) (iteratedDeriv 3 w x) x :=
    hasDerivAt_iteratedDeriv_of_contDiffAt hw (by norm_num)
  have hG := hasDerivAt_e0G (c4F := iteratedDeriv 4 S.chi) (P3F := iteratedDeriv 2 dphi) (mF := S.m)
    (f3F := iteratedDeriv 3 w) h0 h1' h2' h3' hP1 hP2 hk hf0 hf1 hf2
  refine ((EI.hasDerivAt_rho x).mul hG).congr_deriv ?_
  have hid := e0comm_identity (S.chi x) (iteratedDeriv 1 S.chi x) (iteratedDeriv 2 S.chi x)
    (iteratedDeriv 3 S.chi x) (iteratedDeriv 4 S.chi x) (dphi x) (iteratedDeriv 1 dphi x)
    (iteratedDeriv 2 dphi x) (iteratedDeriv 3 dphi x) (S.k x) (S.m x) (S.p x) (S.q x) (w x)
    (iteratedDeriv 1 w x) (iteratedDeriv 2 w x) (iteratedDeriv 3 w x)
  simp only [pComm_eq hr hxO hx.1.ne' hx.2.ne, comAt, iteratedDeriv_zero]
  show _ = -(rho x * _ * (S.chi x * w x)) - _
  linear_combination (-(rho x)) * hid

theorem e0comm_cont (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (hr : EIReg D B w) :
    ContinuousOn (fun y => rho y * e0Gf S w y) (Icc S.xChi0 S.xChi1) := by
  obtain ⟨-, -, -, -, h0x0⟩ := strip_facts hlo hhi
  have hsub : Icc S.xChi0 S.xChi1 ⊆ Icc 0 S.xChi1 := Icc_subset_Icc h0x0 le_rfl
  have cw0 := (cont_w hlo hr).mono hsub
  have cw1 := (cont_wj hlo hr 1 (by norm_num)).mono hsub
  have cw2 := (cont_wj hlo hr 2 (by norm_num)).mono hsub
  have cc1 := ((contDiff_chi S).continuous_iteratedDeriv 1 (by norm_num)).continuousOn (s := Icc S.xChi0 S.xChi1)
  have cc2 := ((contDiff_chi S).continuous_iteratedDeriv 2 (by norm_num)).continuousOn (s := Icc S.xChi0 S.xChi1)
  have cc3 := ((contDiff_chi S).continuous_iteratedDeriv 3 (by norm_num)).continuousOn (s := Icc S.xChi0 S.xChi1)
  have cc0 := (cont_chi (S := S)).continuousOn (s := Icc S.xChi0 S.xChi1)
  have cp1 := continuous_dphiE.continuousOn (s := Icc S.xChi0 S.xChi1)
  have cp2 := (contDiff_dphi.continuous_iteratedDeriv 1 (by norm_num)).continuousOn (s := Icc S.xChi0 S.xChi1)
  have ck := (EIMod.continuous_k S).continuousOn (s := Icc S.xChi0 S.xChi1)
  have cr := continuous_rhoE.continuousOn (s := Icc S.xChi0 S.xChi1)
  simp only [e0Gf, e0G]
  fun_prop

theorem e0Gf_left (w : ℝ → ℝ) : e0Gf S w S.xChi0 = 0 := by
  simp only [e0Gf, chi_jet_zero_left (S := S) (le_refl 1) (by norm_num),
    chi_jet_zero_left (S := S) (by norm_num : 1 ≤ 2) (by norm_num),
    chi_jet_zero_left (S := S) (by norm_num : 1 ≤ 3) (by norm_num), e0G]
  ring

theorem e0Gf_right (w : ℝ → ℝ) : e0Gf S w S.xChi1 = 0 := by
  simp only [e0Gf, chi_jet_zero_right S (k := 1) (by norm_num), chi_jet_zero_right S (k := 2) (by norm_num),
    chi_jet_zero_right S (k := 3) (by norm_num), S.chi_of_ge le_rfl, e0G]
  ring

/-- **Step 1–2**: `−⟨[L,χ]w, w̃⟩_ρ = ∫_strip ρ A w² + ∫_strip ρ B w′²`. -/
theorem e0comm_eq (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (hr : EIReg D B w) (ht : E02Tip w) :
    -ipRho S (pComm S w) (wTilde S w)
      = (∫ x in S.xChi0..S.xChi1, rho x * (comAt S comA x * w x ^ 2))
        + ∫ x in S.xChi0..S.xChi1, rho x * (comAt S comB x * iteratedDeriv 1 w x ^ 2) := by
  obtain ⟨hX0, hx0X, -, -, h0x0⟩ := strip_facts hlo hhi
  have gr : GA S.xChi1 rho := ga_cont_global continuous_rhoE
  have gC := ga_pComm hlo hhi hr ht
  have gwt : GA S.xChi1 (wTilde S w) := GA.of_cont (cont_wTilde hlo hr)
  have h1 : -ipRho S (pComm S w) (wTilde S w)
      = ∫ x in S.xChi0..S.xChi1, (-(rho x * pComm S w x * wTilde S w x)) := by
    unfold ipRho
    rw [← intervalIntegral.integral_add_adjacent_intervals (left_ii hlo hhi ((gr.mul gC).mul gwt))
      (strip_ii hlo hhi ((gr.mul gC).mul gwt))]
    have hL : (∫ x in (0 : ℝ)..S.xChi0, rho x * pComm S w x * wTilde S w x) = 0 := by
      rw [EIJoin.integral_congr_off h0x0 ∅ (g := fun _ => 0) fun x hx _ => by
        simp only [pComm_zero hx.2, mul_zero, zero_mul]]
      simp
    rw [hL, zero_add, intervalIntegral.integral_neg]
  have iQA : IntervalIntegrable (fun x => rho x * (comAt S comA x * w x ^ 2)) volume S.xChi0 S.xChi1 := by
    have := strip_ii hlo hhi (gr.mul (ga_comA_S.mul (ga_sq_wj hlo hr 0 (by norm_num))))
    simpa using this
  have iQB : IntervalIntegrable (fun x => rho x * (comAt S comB x * iteratedDeriv 1 w x ^ 2)) volume
      S.xChi0 S.xChi1 := strip_ii hlo hhi (gr.mul (ga_comB_S.mul (ga_sq_wj hlo hr 1 (by norm_num))))
  have iP : IntervalIntegrable (fun x => -(rho x * pComm S w x * wTilde S w x)) volume S.xChi0 S.xChi1 :=
    strip_ii hlo hhi ((gr.mul gC).mul gwt).neg
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx0X (e0comm_cont hlo hhi hr)
    (fun x hx => e0comm_hasDerivAt hr hx hlo hhi) (iP.sub (iQA.add iQB) |>.congr (fun x _ => by ring))
  rw [e0Gf_left, e0Gf_right] at hFTC
  simp only [mul_zero, sub_zero] at hFTC
  have e : (fun x => -(rho x * pComm S w x * wTilde S w x)
        - rho x * (comAt S comA x * w x ^ 2 + comAt S comB x * iteratedDeriv 1 w x ^ 2))
      = fun x => -(rho x * pComm S w x * wTilde S w x)
        - (rho x * (comAt S comA x * w x ^ 2) + rho x * (comAt S comB x * iteratedDeriv 1 w x ^ 2)) := by
    funext x; ring
  rw [e, intervalIntegral.integral_sub iP (iQA.add iQB), intervalIntegral.integral_add iQA iQB] at hFTC
  rw [h1]; linarith

/-- **(B)**: `∫_strip ρ B w′² ≤ SB·V₀²`. -/
theorem e0comm_B (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (hr : EIReg D B w) {C : E02C}
    (hT : NumE0T S D C) :
    (∫ x in S.xChi0..S.xChi1, rho x * (comAt S comB x * iteratedDeriv 1 w x ^ 2)) ≤ C.SB * (normsOf S w).V0 ^ 2 := by
  obtain ⟨-, hx0X, hx0lo, hXhi, -⟩ := strip_facts hlo hhi
  obtain ⟨hSB, -, -, -⟩ := hT.comm
  have gr : GA S.xChi1 rho := ga_cont_global continuous_rhoE
  have hm : S.xChi0 ∈ Icc S.xChi0 S.xChi1 := ⟨le_rfl, hx0X⟩
  have SB0 : 0 ≤ C.SB :=
    (mul_nonneg (le_max_right _ _) (div_nonneg (rho_pos _).le (wW_pos _).le)).trans (hSB _ hm)
  have iQB : IntervalIntegrable (fun x => rho x * (comAt S comB x * iteratedDeriv 1 w x ^ 2)) volume
      S.xChi0 S.xChi1 := strip_ii hlo hhi (gr.mul (ga_comB_S.mul (ga_sq_wj hlo hr 1 (by norm_num))))
  have iWw1 : IntervalIntegrable (fun x => wW x * iteratedDeriv 1 w x ^ 2) volume S.xChi0 S.xChi1 :=
    strip_ii hlo hhi ((ga_cont_global K5.continuous_wW).mul (ga_sq_wj hlo hr 1 (by norm_num)))
  have hp : ∀ x ∈ Icc S.xChi0 S.xChi1, rho x * (comAt S comB x * iteratedDeriv 1 w x ^ 2)
      ≤ C.SB * (wW x * iteratedDeriv 1 w x ^ 2) := by
    intro x hx
    have hb := hSB x hx
    have hWp := wW_pos x; have hρp := rho_pos x
    have e1 : max (comAt S comB x) 0 * (rho x / wW x) * wW x = max (comAt S comB x) 0 * rho x := by
      field_simp
    have h3 : rho x * comAt S comB x ≤ C.SB * wW x := by
      have h4 := mul_le_mul_of_nonneg_right hb hWp.le
      have h5 := mul_le_mul_of_nonneg_left (le_max_left (comAt S comB x) 0) hρp.le
      linarith
    have := mul_le_mul_of_nonneg_right h3 (sq_nonneg (iteratedDeriv 1 w x))
    linarith
  have hI := intervalIntegral.integral_mono_on hx0X iQB (iWw1.const_mul C.SB) hp
  rw [intervalIntegral.integral_const_mul] at hI
  have hsq : (∫ x in S.xChi0..S.xChi1, wW x * iteratedDeriv 1 w x ^ 2) ≤ (normsOf S w).V0 ^ 2 := by
    rw [← wl2_sq hx0X (fun x _ => (wW_pos x).le)]
    simp only [iteratedDeriv_one]
    exact pow_le_pow_left₀ (wl2_nonneg _ _ _ _) (wl2_deriv_le_V0 hr (by linarith) hx0X (by linarith)) 2
  exact hI.trans (mul_le_mul_of_nonneg_left hsq SB0)

/-- Hardy from `16.25`: `w² ≤ 2w(16.25)² + 2Φ V₀²` on the strip. -/
theorem e0comm_hardy (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (hr : EIReg D B w) {x : ℝ}
    (hx : x ∈ Icc S.xChi0 S.xChi1) :
    w x ^ 2 ≤ 2 * w xIR1 ^ 2 + 2 * PhiH x * (normsOf S w).V0 ^ 2 := by
  obtain ⟨-, hx0X, hx0lo, hXhi, -⟩ := strip_facts hlo hhi
  have hW16 : ∀ t ∈ Icc xIR1 S.xChi1, 0 < wW t := fun t _ => wW_pos t
  have h16 : xIR1 ≤ S.xChi0 := by unfold xIR1; linarith
  have hsub : Icc xIR1 S.xChi1 ⊆ Icc 0 S.xChi1 := Icc_subset_Icc (by unfold xIR1; norm_num) le_rfl
  have hxI : x ∈ Icc xIR1 S.xChi1 := ⟨h16.trans hx.1, hx.2⟩
  have hh := abs_le_hardy (W := wW) (w := w) (g := deriv w) hW16 K5.continuous_wW.continuousOn
    ((cont_w hlo hr).mono hsub) ((cont_w1 hlo hr).mono hsub)
    (fun t ht => ((hr.w4.contDiffAt (isOpen_Ioo.mem_nhds
      (⟨by unfold xIR1 at ht; linarith [ht.1], by linarith [ht.2]⟩ : t ∈ Ioo (-1 : ℝ) 61))).differentiableAt
        (by norm_num)).hasDerivAt) hxI
  have hV := wl2_deriv_le_V0 (S := S) hr (by unfold xIR1; norm_num) (h16.trans hx0X) (by linarith)
  have hPhi : hardyPhi wW xIR1 x = PhiH x := by
    unfold hardyPhi PhiH; simp_rw [one_div]
  have hP0 : 0 ≤ hardyPhi wW xIR1 x := hardyPhi_nonneg hxI.1 fun t _ => wW_pos t
  have hs := Real.sq_sqrt hP0
  have hsq0 : 0 ≤ √(hardyPhi wW xIR1 x) := Real.sqrt_nonneg _
  have hb : |w x| ≤ |w xIR1| + √(hardyPhi wW xIR1 x) * (normsOf S w).V0 :=
    hh.trans (by linarith [mul_le_mul_of_nonneg_left hV hsq0])
  have hab : |w x| ^ 2 ≤ (|w xIR1| + √(hardyPhi wW xIR1 x) * (normsOf S w).V0) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hab
  rw [← hPhi, ← hs]
  nlinarith [sq_nonneg (|w xIR1| - √(hardyPhi wW xIR1 x) * (normsOf S w).V0), sq_abs (w xIR1)]

/-- **(A)**: `∫_strip ρ A w² ≤ 2w(16.25)²·IA + V₀²·SA`. -/
theorem e0comm_A (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (hr : EIReg D B w) {C : E02C}
    (hT : NumE0T S D C) :
    (∫ x in S.xChi0..S.xChi1, rho x * (comAt S comA x * w x ^ 2))
      ≤ 2 * w xIR1 ^ 2 * C.IA + (normsOf S w).V0 ^ 2 * C.SA := by
  obtain ⟨-, hx0X, hx0lo, hXhi, -⟩ := strip_facts hlo hhi
  obtain ⟨-, hIA, hSA, -⟩ := hT.comm
  have gr : GA S.xChi1 rho := ga_cont_global continuous_rhoE
  have gA := ga_comA_S (S := S)
  have hAp : GA S.xChi1 fun x => max (comAt S comA x) 0 := by
    refine ⟨(continuous_id.max continuous_const).comp_aestronglyMeasurable gA.1, ?_⟩
    obtain ⟨M, hM⟩ := gA.2
    refine ⟨M, ?_⟩
    filter_upwards [hM] with x hx
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans hx) ((abs_nonneg _).trans hx)
  have hW16 : ∀ t ∈ Icc xIR1 S.xChi1, 0 < wW t := fun t _ => wW_pos t
  have hcPhi : ContinuousOn PhiH (uIcc S.xChi0 S.xChi1) := by
    rw [uIcc_of_le hx0X]
    have h := continuousOn_hardyPhi (W := wW) (x0 := xIR1) (x1 := S.xChi1) (by unfold xIR1; linarith)
      hW16 K5.continuous_wW.continuousOn
    have e : hardyPhi wW xIR1 = PhiH := by funext x; unfold hardyPhi PhiH; simp_rw [one_div]
    rw [e] at h
    exact h.mono (Icc_subset_Icc (by unfold xIR1; linarith) le_rfl)
  have iQA : IntervalIntegrable (fun x => rho x * (comAt S comA x * w x ^ 2)) volume S.xChi0 S.xChi1 := by
    have := strip_ii hlo hhi (gr.mul (gA.mul (ga_sq_wj hlo hr 0 (by norm_num))))
    simpa using this
  have iAr : IntervalIntegrable (fun x => max (comAt S comA x) 0 * rho x) volume S.xChi0 S.xChi1 :=
    strip_ii hlo hhi (hAp.mul gr)
  have iArP : IntervalIntegrable (fun x => max (comAt S comA x) 0 * rho x * PhiH x) volume S.xChi0 S.xChi1 :=
    iAr.mul_continuousOn hcPhi
  have hp : ∀ x ∈ Icc S.xChi0 S.xChi1, rho x * (comAt S comA x * w x ^ 2)
      ≤ 2 * w xIR1 ^ 2 * (max (comAt S comA x) 0 * rho x)
        + (normsOf S w).V0 ^ 2 * (2 * (max (comAt S comA x) 0 * rho x * PhiH x)) := by
    intro x hx
    have hρp := rho_pos x
    have hmx : 0 ≤ max (comAt S comA x) 0 := le_max_right _ _
    have h1' := mul_le_mul_of_nonneg_right (le_max_left (comAt S comA x) 0) (mul_nonneg hρp.le (sq_nonneg (w x)))
    have h2' := mul_le_mul_of_nonneg_left (e0comm_hardy hlo hhi hr hx) (mul_nonneg hmx hρp.le)
    nlinarith
  have hI := intervalIntegral.integral_mono_on hx0X iQA ((iAr.const_mul _).add ((iArP.const_mul 2).const_mul _)) hp
  rw [intervalIntegral.integral_add (iAr.const_mul _) ((iArP.const_mul 2).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hI
  have h16sq : 0 ≤ 2 * w xIR1 ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hIA h16sq
  have := mul_le_mul_of_nonneg_left hSA (sq_nonneg (normsOf S w).V0)
  linarith

/-- The point value at `16.25`: `w(16.25)² ≤ K_ρ(16.25)(Φ_X A² + 2AW₁)` (`EI.rho_sob`). -/
theorem e0comm_w16 (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (hr : EIReg D B w) {CE : EIC}
    (hN : NumEIW S CE) :
    w xIR1 ^ 2 ≤ KR16 * (CE.PHX * (normsOf S w).A ^ 2 + 2 * ((normsOf S w).A * (normsOf S w).W1)) := by
  obtain ⟨-, -, hx0lo, hXhi, -⟩ := strip_facts hlo hhi
  have hx : xIR1 ∈ Icc (0 : ℝ) S.xChi1 := ⟨by unfold xIR1; norm_num, by unfold xIR1 Shrinker.xChi1; linarith⟩
  have hs := rho_sob S hN hr hlo hhi (j := 0) (by norm_num) hx
    (one_le_KR16_rho (by unfold xIR1; norm_num) (by unfold xIR1; norm_num))
  have he := w_eq_wt (S := S) (w := w) hhi (x := xIR1) (by unfold xIR1; norm_num) 0
  rw [← he] at hs
  simp only [iteratedDeriv_zero] at hs
  have eA : (normsOf S w).A = wl2 rho 0 S.xChi1 (iteratedDeriv 0 (wTilde S w)) := rfl
  have eW1 : (normsOf S w).W1 = wl2 rho 0 S.xChi1 (iteratedDeriv (0 + 1) (wTilde S w)) := rfl
  have hPHX : 0 ≤ CE.PHX := by
    have := hN.PHX 0 ⟨le_rfl, by norm_num⟩; simpa [dphi] using this
  have hA0 : 0 ≤ (normsOf S w).A := Real.sqrt_nonneg _
  have hW10 : 0 ≤ (normsOf S w).W1 := Real.sqrt_nonneg _
  have hK0 : 0 < KR16 := Real.exp_pos _
  rw [iteratedDeriv_zero] at eA
  rw [← eA, ← eW1] at hs
  have hin : 0 ≤ (normsOf S w).A * (KR16 * (CE.PHX * (normsOf S w).A + 2 * (normsOf S w).W1)) := by positivity
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs, Real.sq_sqrt hin] at h2
  linarith [show (normsOf S w).A * (KR16 * (CE.PHX * (normsOf S w).A + 2 * (normsOf S w).W1))
    = KR16 * (CE.PHX * (normsOf S w).A ^ 2 + 2 * ((normsOf S w).A * (normsOf S w).W1)) by ring]

/-- **E0 `comm`** (WP20P). -/
theorem E0_comm : E0_comm_statement := by
  intro S D B CE C α a b β w P R hC hN hT
  have hlo := hC.tipLo; have hhi := hC.tipHi
  obtain ⟨-, hx0X, -, -, -⟩ := strip_facts hlo hhi
  obtain ⟨-, hIA, -, -⟩ := hT.comm
  have IA0 : 0 ≤ C.IA := (intervalIntegral.integral_nonneg hx0X fun x _ =>
    mul_nonneg (le_max_right _ _) (rho_pos x).le).trans hIA
  have hA := e0comm_A hlo hhi hC.reg hT
  have hB := e0comm_B hlo hhi hC.reg hT
  have h16 := mul_le_mul_of_nonneg_left (e0comm_w16 hlo hhi hC.reg hN) (by positivity : (0 : ℝ) ≤ 2 * C.IA)
  unfold stripE0
  rw [e0comm_eq hlo hhi hC.reg hC.tip]
  linarith

/-- info: 'CWFlow.Hairclip.E02S.E0_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms E0_comm

end CWFlow.Hairclip.E02S
