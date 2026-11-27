import CWFlow.Hairclip.EI.ModShape
import CWFlow.Hairclip.EI.ModBoundsA

/-!
# WP-21b, part 9: `T₇ = ζΦ_F′` at level 0

`ei_lemma_v4c_v44.tex:136` (item (viii)): level 0 by (I10), `⟨v, ζΦ_F′⟩_W ≤ F_{nW}(α)(V₁ + κV₀)`,
`κ = max(κ_IR, κ_{Z1}, κ_OR)` (`KAP`); `F_{nW}(α) ≥ ‖Φ_F‖_{W,[10.25,60]}` (field `FNW`, `int_constants_v3.json`).

Regularity of `Φ_F = F(u₀) − λ̃(αψ̂₃ + 2α²ĥ₂)`: `F` (`GraphOp.Fgr`) is a rational function of the jet with the
denominators `al = 1 − ku₀` and `J = (al² + u₀′²)^{1/2}`; `1 − ku₀ ≠ 0` on `[10.25, 60]` (`EIS.kuZero_of`). The jets
`u₀, …, u₀‴` are `C¹` (`u₀ ∈ C⁴`) and `u₀⁗` is differentiable off the finite set `B` (`EIReg.s5`, `ψ̂₃, ĥ₂ ∈ C⁵`
there). So `Φ_F` is continuous on `[10.25, 60]` and differentiable off `B`. The flux identity (I10) needs `ζΦ_F′`
paired with `v` to be integrable; when it is not, the Lean integral is `0` and the bound holds because its right side
is `≥ 0`. (The integrability of `ζΦ_F′` itself is not proved here; see the report.)
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EIMod

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS
  CWFlow.Hairclip.Toolkit

/-! ### Regularity of the graph operator along `x` -/

section Freg

variable {k m p q u0 u1 u2 u3 u4 : ℝ → ℝ} {x : ℝ}

theorem al_aux (hal : 1 - k x * u0 x ≠ 0) :
    (1 - k x * u0 x) ^ 2 + u1 x ^ 2 ≠ 0 ∧ √((1 - k x * u0 x) ^ 2 + u1 x ^ 2) ≠ 0 ∧ 4 * (1 - k x * u0 x) ≠ 0 := by
  have hp : 0 < (1 - k x * u0 x) ^ 2 + u1 x ^ 2 := by
    have := pow_pos (abs_pos.2 hal) 2; rw [sq_abs] at this; positivity
  exact ⟨hp.ne', (Real.sqrt_pos.2 hp).ne', mul_ne_zero (by norm_num) hal⟩

theorem Fgr_continuousAt (hk : ContinuousAt k x) (hm : ContinuousAt m x) (hp : ContinuousAt p x)
    (hq : ContinuousAt q x) (h0 : ContinuousAt u0 x) (h1 : ContinuousAt u1 x) (h2 : ContinuousAt u2 x)
    (h3 : ContinuousAt u3 x) (h4 : ContinuousAt u4 x) (hal : 1 - k x * u0 x ≠ 0) :
    ContinuousAt (fun y => Fgr (k y) (m y) (p y) (q y) (u0 y) (u1 y) (u2 y) (u3 y) (u4 y)) x := by
  obtain ⟨hJ, hJs, h4a⟩ := al_aux (u1 := u1) hal
  unfold Fgr Fcurv Fcore Fquar c000 c100 c010 c001 c110 c200 c300 Jinv Jg alG
  fun_prop (disch := assumption)

theorem Fgr_differentiableAt (hk : DifferentiableAt ℝ k x) (hm : DifferentiableAt ℝ m x)
    (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x) (h0 : DifferentiableAt ℝ u0 x)
    (h1 : DifferentiableAt ℝ u1 x) (h2 : DifferentiableAt ℝ u2 x) (h3 : DifferentiableAt ℝ u3 x)
    (h4 : DifferentiableAt ℝ u4 x) (hal : 1 - k x * u0 x ≠ 0) :
    DifferentiableAt ℝ (fun y => Fgr (k y) (m y) (p y) (q y) (u0 y) (u1 y) (u2 y) (u3 y) (u4 y)) x := by
  obtain ⟨hJ, hJs, h4a⟩ := al_aux (u1 := u1) hal
  unfold Fgr Fcurv Fcore Fquar c000 c100 c010 c001 c110 c200 c300 Jinv Jg alG
  fun_prop (disch := assumption)

end Freg

/-- `iteratedDeriv 4 f` is differentiable at a point where `f` is `C⁵`. -/
theorem differentiableAt_iteratedDeriv4 {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 5 f x) :
    DifferentiableAt ℝ (iteratedDeriv 4 f) x := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn (m := 5) le_rfl (by simp)
  obtain ⟨O, hOu, hO, hxO⟩ := mem_nhds_iff.mp hu
  have hfO : ContDiffOn ℝ 5 f O := hfu.mono hOu
  have hd : DifferentiableOn ℝ (iteratedDerivWithin 4 f O) O :=
    hfO.differentiableOn_iteratedDerivWithin (by norm_num) hO.uniqueDiffOn
  have heq : iteratedDerivWithin 4 f O =ᶠ[nhds x] iteratedDeriv 4 f :=
    Filter.eventuallyEq_of_mem (hO.mem_nhds hxO) (iteratedDerivWithin_of_isOpen hO)
  exact ((hd x hxO).differentiableAt (hO.mem_nhds hxO)).congr_of_eventuallyEq heq.symm

section phi

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : EIC} {α : ℝ} {w : ℝ → ℝ}

theorem PhiF_continuousOn (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) :
    ContinuousOn (PhiF S D α) II := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  have hal := al0_ne (w := w) hT hA hb hx
  have cj : ∀ j ≤ 4, ContinuousAt (iteratedDeriv j (u0 D α)) x := fun j hj =>
    (continuous_u0j D α j hj).continuousAt
  have hF := Fgr_continuousAt (k := S.k) (m := S.m) (p := S.p) (q := S.q) (u0 := u0 D α)
    (u1 := deriv (u0 D α)) (u2 := iteratedDeriv 2 (u0 D α)) (u3 := iteratedDeriv 3 (u0 D α))
    (u4 := iteratedDeriv 4 (u0 D α)) (continuous_k S).continuousAt (continuous_m S).continuousAt
    (continuous_p S).continuousAt (continuous_q S).continuousAt (continuous_u0 D α).continuousAt
    (continuous_u01 D α).continuousAt (cj 2 (by norm_num)) (cj 3 (by norm_num)) (cj 4 le_rfl) hal
  have hl : ContinuousAt (fun y => D.lamt * (α * D.psi3 y + 2 * α ^ 2 * D.h2 y)) x := by
    have := D.psi3_contDiff.continuous; have := D.h2_contDiff.continuous; fun_prop
  exact hF.sub hl

theorem PhiF_hasDerivAt (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w) (hr : EIReg D B w) {x : ℝ}
    (hx : x ∈ Ioo xIR0 xOR1) (hxB : x ∉ B) : HasDerivAt (PhiF S D α) (deriv (PhiF S D α) x) x := by
  refine DifferentiableAt.hasDerivAt ?_
  have hxI := Ioo_subset_Icc_self hx
  have hal := al0_ne (w := w) hT hA hb hxI
  have hO := Icc_sub_Ow hxI
  have h5 := hr.s5 x hO hxB
  have hu5 : ContDiffAt ℝ 5 (u0 D α) x := by
    have e : u0 D α = fun y => α * D.psi3 y + α ^ 2 * D.h2 y := rfl
    rw [e]; exact (contDiffAt_const.mul h5.1).add (contDiffAt_const.mul h5.2)
  have dj : ∀ j < 4, DifferentiableAt ℝ (iteratedDeriv j (u0 D α)) x := fun j hj =>
    (hasDerivAt_iteratedDeriv isOpen_univ (u0_contDiff D α).contDiffOn (mem_univ x) hj).differentiableAt
  have d1 : DifferentiableAt ℝ (deriv (u0 D α)) x := by
    have := dj 1 (by norm_num); rwa [iteratedDeriv_one] at this
  have hF := Fgr_differentiableAt (k := S.k) (m := S.m) (p := S.p) (q := S.q) (u0 := u0 D α)
    (u1 := deriv (u0 D α)) (u2 := iteratedDeriv 2 (u0 D α)) (u3 := iteratedDeriv 3 (u0 D α))
    (u4 := iteratedDeriv 4 (u0 D α)) (Fr.hasDerivAt_k S x).differentiableAt
    (Fr.hasDerivAt_m S x).differentiableAt (Fr.hasDerivAt_p S x).differentiableAt
    (Fr.hasDerivAt_q S x).differentiableAt (u0_hasDerivAt D α x).differentiableAt d1
    (dj 2 (by norm_num)) (dj 3 (by norm_num)) (differentiableAt_iteratedDeriv4 hu5) hal
  have hl : DifferentiableAt ℝ (fun y => D.lamt * (α * D.psi3 y + 2 * α ^ 2 * D.h2 y)) x := by
    have := (psi3_hasDerivAt D x).differentiableAt; have := (h2_hasDerivAt D x).differentiableAt; fun_prop
  exact hF.sub hl

/-- **`T₇`, level 0** (`ei:136`, (I10)): `⟨v, ζΦ_F′⟩_W ≤ F_{nW}(α)(V₁ + κV₀)`. -/
theorem t7_bound (hW : NumEIW S C) (hT : NumEIT S D B C) (hA : EIArith C) (hb : EIBox S α w)
    (hr : EIReg D B w) :
    ∫ x in xIR0..xOR1, wW x * vOf w x * (zeta x * deriv (PhiF S D α) x)
      ≤ FnW C |α| * (wl2 wW xIR0 xOR1 (deriv (vOf w)) + C.KAP * wl2 wW xIR0 xOR1 (vOf w)) := by
  have hab := xIR0_le_xOR1'
  have hFN := hT.FNW α hb.Ba
  have hFn : wl2 wW xIR0 xOR1 (PhiF S D α) ≤ FnW C |α| := by
    unfold FnW; rw [sq_abs]; exact hFN
  have hFn0 : 0 ≤ FnW C |α| := (wl2_nonneg _ _ _ _).trans hFn
  have hKAP0 : 0 ≤ C.KAP := by
    have := hW.KAP xIR0 ⟨le_rfl, hab⟩
    have h1 : 0 ≤ dpsi xIR0 * zeta xIR0 :=
      mul_nonneg (dpsi_nonneg (by norm_num [xIR0])) (zeta_nonneg _)
    linarith [abs_nonneg (zj 1 xIR0)]
  have hR0 : 0 ≤ FnW C |α| * (wl2 wW xIR0 xOR1 (deriv (vOf w)) + C.KAP * wl2 wW xIR0 xOR1 (vOf w)) :=
    mul_nonneg hFn0 (add_nonneg (wl2_nonneg _ _ _ _) (mul_nonneg hKAP0 (wl2_nonneg _ _ _ _)))
  by_cases hI : IntervalIntegrable (fun x => wW x * vOf w x * (zeta x * deriv (PhiF S D α) x)) volume xIR0 xOR1
  swap
  · rw [intervalIntegral.integral_undef hI]; exact hR0
  have cΦ := PhiF_continuousOn hT hA hb
  have cv := cOw (v_contOn hr); have cv1 := cOw (v1_contOn hr)
  have cz := contDiff_zeta.continuous; have cz1 := continuous_zj1
  have cW := continuous_wW; have cP := continuous_dpsi
  have hflux : (∫ x in xIR0..xOR1, wW x * vOf w x * (zeta x * deriv (PhiF S D α) x))
      = ∫ x in xIR0..xOR1, (-(wW x * cutoffDer dpsi zeta (zj 1) (vOf w) (deriv (vOf w)) x * PhiF S D α x)) := by
    refine integral_eq_of_flux hab B (R := fun x => wW x * zeta x * vOf w x * PhiF S D α x) (by fun_prop)
      (by simp [vOf_of_le w (show xIR0 ≤ 10.25 by norm_num [xIR0])])
      (by simp [vOf_of_ge w (show (60 : ℝ) ≤ xOR1 by norm_num [xOR1])]) ?_ hI ?_
    · intro x hx hxB
      have hO : x ∈ Ow := Icc_sub_Ow (Ioo_subset_Icc_self hx)
      have h := (((hasDerivAt_wW x).mul (hasDerivAt_zeta x)).mul (v_hasDerivAt hr hO)).mul
        (PhiF_hasDerivAt hT hA hb hr hx hxB)
      refine h.congr_deriv ?_
      unfold cutoffDer
      rw [deriv_v hr hO]
      simp only [Pi.mul_apply]
      ring
    · exact (ContinuousOn.intervalIntegrable_of_Icc hab (by unfold cutoffDer; fun_prop))
  rw [hflux, intervalIntegral.integral_neg]
  have hk : ∀ x ∈ II, |zj 1 x - dpsi x * zeta x| ≤ C.KAP := fun x hx =>
    abs_sub_le_kappa (mul_nonneg (dpsi_nonneg (by norm_num [xIR0] at hx; linarith [hx.1])) (zeta_nonneg x))
      (hW.KAP x hx)
  have hc := abs_integral_cutoffDer_le hab wW_nonneg_on cW.continuousOn cP.continuousOn cz.continuousOn
    cz1.continuousOn cv cv1 cΦ (fun x _ => abs_zeta_le x) hKAP0 hk
  calc -(∫ x in xIR0..xOR1, wW x * cutoffDer dpsi zeta (zj 1) (vOf w) (deriv (vOf w)) x * PhiF S D α x)
        ≤ |∫ x in xIR0..xOR1, wW x * cutoffDer dpsi zeta (zj 1) (vOf w) (deriv (vOf w)) x * PhiF S D α x| :=
          neg_le_abs _
    _ ≤ (wl2 wW xIR0 xOR1 (deriv (vOf w)) + C.KAP * wl2 wW xIR0 xOR1 (vOf w)) * wl2 wW xIR0 xOR1 (PhiF S D α) :=
          hc
    _ ≤ (wl2 wW xIR0 xOR1 (deriv (vOf w)) + C.KAP * wl2 wW xIR0 xOR1 (vOf w)) * FnW C |α| :=
          mul_le_mul_of_nonneg_left hFn (add_nonneg (wl2_nonneg _ _ _ _) (mul_nonneg hKAP0 (wl2_nonneg _ _ _ _)))
    _ = _ := mul_comm _ _

end phi

end CWFlow.Hairclip.EIMod
