import CWFlow.Hairclip.SAD1.Cutoff

/-!
# WP-23a unit U5 (third part): the third jet `Ξ₃` of the weight `Ξ = ω η_A²`

Design `writeup/lean_wp/WP23a_DESIGN/DESIGN_D1.md` §1 ("`Ξ‴` only occurs as an a.e.-defined coefficient"), §2.4
(`Ξ₃` occurs only inside `C_{j,j+1}`, monomial `(3,2,0)`, never differentiated). Records `lean_wp/WP23a_L2/`.

The quintic smoothstep `S = LemmaO.sstep` is `C²`; `S‴` jumps at `σ = 0, 1`. So `η = S(t)(1 − S(t′))` has a third
derivative off `t, t′ ∈ {0, 1}`, i.e. off the break set `brk = {ln 14, ln 28, ln 350, ln 700}` (`t = (s − ln 14)/ln 2`,
`t′ = (s − ln 350)/ln 2`). Proved here:

* `sstep3 = 1_{(0,1)} · S‴` (`S‴(σ) = 60(1 − 6σ + 6σ²)`), `hasDerivAt_sstep2_off`: `D S″ = sstep3` off `{0, 1}`;
* `eta3`, `hasDerivAt_eta2`: `D η″ = η‴` off `brk`;
* `Xi3`, `hasDerivAt_Xi2`: `D Ξ₂ = Ξ₃` off `brk` (`Ξ₂ = Cut.Xi2`);
* `integrableOn_Xi3`: `Ξ₃` is integrable on every compact interval (it is a continuous function plus continuous
  multiples of the bounded measurable `sstep3 ∘ t`, `sstep3 ∘ t′`; `|sstep3| ≤ 60`).

No value of `Ξ₃` at a break point is used anywhere: it enters only under an integral (`DivCut.lean`).
-/

open Set Real MeasureTheory Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1.Cut

open LemmaO (sstep sstep1 sstep2 sPoly2 hasDerivAt_sstep hasDerivAt_sstep1 continuous_sstep1 continuous_sstep2)

/-- `S‴` on `[0, 1]`: `D (60σ(1 − σ)(1 − 2σ)) = 60(1 − 6σ + 6σ²)`. -/
def sPoly3 (σ : ℝ) : ℝ := 60 * (1 - 6 * σ + 6 * σ ^ 2)

/-- The a.e. third derivative of the smoothstep: `S‴` on `(0, 1)`, `0` elsewhere. -/
def sstep3 : ℝ → ℝ := Set.indicator (Ioo 0 1) sPoly3

theorem hasDerivAt_sPoly2 (σ : ℝ) : HasDerivAt sPoly2 (sPoly3 σ) σ := by
  have h : sPoly2 = fun σ => 60 * σ ^ 1 - 180 * σ ^ 2 + 120 * σ ^ 3 := by
    funext y; unfold LemmaO.sPoly2; ring
  rw [h]
  have := (((hasDerivAt_pow 1 σ).const_mul (60 : ℝ)).sub ((hasDerivAt_pow 2 σ).const_mul (180 : ℝ))).add
    ((hasDerivAt_pow 3 σ).const_mul (120 : ℝ))
  exact this.congr_deriv (by unfold sPoly3; push_cast; ring)

theorem continuous_sPoly3 : Continuous sPoly3 := by unfold sPoly3; fun_prop

theorem measurable_sstep3 : Measurable sstep3 :=
  continuous_sPoly3.measurable.indicator measurableSet_Ioo

theorem abs_sstep3_le (σ : ℝ) : |sstep3 σ| ≤ 60 := by
  unfold sstep3 Set.indicator
  split_ifs with h
  · have h0 := h.1; have h1 := h.2
    unfold sPoly3
    rw [abs_le]; constructor <;> nlinarith
  · simp

/-- **`D S″ = sstep3` off `{0, 1}`.** -/
theorem hasDerivAt_sstep2_off {σ : ℝ} (h0 : σ ≠ 0) (h1 : σ ≠ 1) : HasDerivAt sstep2 (sstep3 σ) σ := by
  rcases lt_or_gt_of_ne h0 with hn | hp
  · have e : sstep3 σ = 0 := by
      unfold sstep3; exact Set.indicator_of_notMem (fun h => absurd h.1 (not_lt.2 hn.le)) _
    rw [e]
    refine (hasDerivAt_const σ (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hn] with y hy
    exact sstep2_le_zero (le_of_lt hy)
  rcases lt_or_gt_of_ne h1 with hl | hg
  · have e : sstep3 σ = sPoly3 σ := by unfold sstep3; exact Set.indicator_of_mem (show σ ∈ Ioo (0 : ℝ) 1 from ⟨hp, hl⟩) _
    rw [e]
    refine (hasDerivAt_sPoly2 σ).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hp hl] with y hy
    simp only [sstep2, LemmaO.clamp01_of_mem hy.1.le hy.2.le]
  · have e : sstep3 σ = 0 := by
      unfold sstep3; exact Set.indicator_of_notMem (fun h => absurd h.2 (not_lt.2 hg.le)) _
    rw [e]
    refine (hasDerivAt_const σ (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hg] with y hy
    exact sstep2_ge_one (le_of_lt hy)

/-! ### The break set -/

/-- `brk = {ln 14, ln 28, ln 350, ln 700}`: where `t` or `t′` is `0` or `1`. -/
def brk : Finset ℝ := {Real.log 14, Real.log 28, Real.log 350, Real.log 700}

theorem log28_eq : Real.log 28 = Real.log 14 + Real.log 2 := by
  rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num

theorem log700_eq : Real.log 700 = Real.log 350 + Real.log 2 := by
  rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num

theorem not_mem_brk {s : ℝ} (hs : s ∉ brk) :
    tin s ≠ 0 ∧ tin s ≠ 1 ∧ tout s ≠ 0 ∧ tout s ≠ 1 := by
  simp only [brk, Finset.mem_insert, Finset.mem_singleton, not_or] at hs
  obtain ⟨h14, h28, h350, h700⟩ := hs
  have hL := log2_pos
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> simp only [tin, tout] at h
  · rw [div_eq_zero_iff] at h
    rcases h with h | h
    · exact h14 (by linarith)
    · exact hL.ne' h
  · rw [div_eq_one_iff_eq hL.ne'] at h; exact h28 (by rw [log28_eq]; linarith)
  · rw [div_eq_zero_iff] at h
    rcases h with h | h
    · exact h350 (by linarith)
    · exact hL.ne' h
  · rw [div_eq_one_iff_eq hL.ne'] at h; exact h700 (by rw [log700_eq]; linarith)

/-! ### `η‴` and `Ξ₃` -/

/-- `η‴` (off `brk`). -/
def eta3 (s : ℝ) : ℝ :=
  (sstep3 (tin s) * (1 - sstep (tout s)) - 3 * sstep2 (tin s) * sstep1 (tout s)
    - 3 * sstep1 (tin s) * sstep2 (tout s) - sstep (tin s) * sstep3 (tout s)) / Real.log 2 ^ 3

/-- **`D η″ = η‴` off `brk`.** -/
theorem hasDerivAt_eta2 {s : ℝ} (hs : s ∉ brk) : HasDerivAt eta2 (eta3 s) s := by
  obtain ⟨a0, a1', b0, b1'⟩ := not_mem_brk hs
  have a := (hasDerivAt_sstep (tin s)).comp s (hasDerivAt_tin s)
  have b := (hasDerivAt_sstep (tout s)).comp s (hasDerivAt_tout s)
  have a1 := (hasDerivAt_sstep1 (tin s)).comp s (hasDerivAt_tin s)
  have b1 := (hasDerivAt_sstep1 (tout s)).comp s (hasDerivAt_tout s)
  have a2 := (hasDerivAt_sstep2_off a0 a1').comp s (hasDerivAt_tin s)
  have b2 := (hasDerivAt_sstep2_off b0 b1').comp s (hasDerivAt_tout s)
  have := (((a2.div_const (Real.log 2 ^ 2)).mul (b.const_sub 1)).sub
    (((a1.div_const (Real.log 2)).const_mul 2).mul (b1.div_const (Real.log 2)))).sub
    (a.mul (b2.div_const (Real.log 2 ^ 2)))
  refine this.congr_deriv ?_
  simp only [eta3, Function.comp]
  have hL := log2_pos.ne'
  field_simp
  ring

/-- `Ξ₃ = −Ξ₂ + ω(2ηη′ − 4η′² − 4ηη″ + 6η′η″ + 2ηη‴)` (off `brk`). -/
def Xi3 (s : ℝ) : ℝ :=
  -Xi2 s + om s * (2 * eta s * eta1 s - 4 * eta1 s ^ 2 - 4 * eta s * eta2 s + 6 * eta1 s * eta2 s
    + 2 * eta s * eta3 s)

/-- **`D Ξ₂ = Ξ₃` off `brk`.** -/
theorem hasDerivAt_Xi2 {s : ℝ} (hs : s ∉ brk) : HasDerivAt Xi2 (Xi3 s) s := by
  have ho := hasDerivAt_om s
  have he := hasDerivAt_eta s
  have he1 := hasDerivAt_eta1 s
  have he2 := hasDerivAt_eta2 hs
  have h := (ho.mul (he.mul he)).add (ho.mul ((((he.const_mul (-4 : ℝ)).mul he1).add
    ((he1.mul he1).const_mul (2 : ℝ))).add ((he.const_mul (2 : ℝ)).mul he2)))
  have e : Xi2 = fun s => om s * (eta s * eta s)
      + om s * (-4 * eta s * eta1 s + 2 * (eta1 s * eta1 s) + 2 * eta s * eta2 s) := by
    funext y; simp only [Xi2, rem2]; ring
  rw [e]
  refine h.congr_deriv ?_
  simp only [Xi3, Xi2, rem2, Pi.mul_apply, Pi.add_apply]; ring

/-! ### Integrability of `Ξ₃` -/

theorem continuous_tin : Continuous tin := by unfold tin; fun_prop
theorem continuous_tout : Continuous tout := by unfold tout; fun_prop

/-- `sstep3 ∘ g` is integrable on compact intervals for continuous `g` (bounded, measurable). -/
theorem integrableOn_sstep3_comp {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) :
    IntegrableOn (fun s => sstep3 (g s)) (Icc a b) volume := by
  refine Measure.integrableOn_of_bounded (M := 60) measure_Icc_lt_top.ne
    (measurable_sstep3.comp hg.measurable).aestronglyMeasurable (ae_of_all _ fun s => ?_)
  simpa [Real.norm_eq_abs] using abs_sstep3_le (g s)

/-- `η‴ = continuous + continuous · sstep3(t) + continuous · sstep3(t′)` (pointwise, every `s`). -/
theorem eta3_split (s : ℝ) : eta3 s =
    (-3 * sstep2 (tin s) * sstep1 (tout s) - 3 * sstep1 (tin s) * sstep2 (tout s)) / Real.log 2 ^ 3
      + (1 - sstep (tout s)) / Real.log 2 ^ 3 * sstep3 (tin s)
      + (-sstep (tin s) / Real.log 2 ^ 3) * sstep3 (tout s) := by
  unfold eta3; ring

theorem integrableOn_eta3 (a b : ℝ) : IntegrableOn eta3 (Icc a b) volume := by
  have hS := LemmaO.contDiff_sstep.continuous
  have ht := continuous_tin; have hu := continuous_tout
  have h1 := continuous_sstep1; have h2 := continuous_sstep2
  have c0 : Continuous fun s => (-3 * sstep2 (tin s) * sstep1 (tout s) - 3 * sstep1 (tin s) * sstep2 (tout s))
      / Real.log 2 ^ 3 := by fun_prop
  have c1 : Continuous fun s => (1 - sstep (tout s)) / Real.log 2 ^ 3 := by fun_prop
  have c2 : Continuous fun s => -sstep (tin s) / Real.log 2 ^ 3 := by fun_prop
  have I := ((c0.continuousOn.integrableOn_compact isCompact_Icc).add
    (IntegrableOn.continuousOn_mul c1.continuousOn (integrableOn_sstep3_comp ht a b) isCompact_Icc)).add
    (IntegrableOn.continuousOn_mul c2.continuousOn (integrableOn_sstep3_comp hu a b) isCompact_Icc)
  refine I.congr_fun (fun s _ => ?_) measurableSet_Icc
  simp only [Pi.add_apply]; rw [eta3_split]

/-- **`Ξ₃` is integrable on every compact interval.** -/
theorem integrableOn_Xi3 (a b : ℝ) : IntegrableOn Xi3 (Icc a b) volume := by
  have := continuous_om; have := continuous_eta; have := continuous_eta1; have := continuous_eta2
  have := continuous_Xi2
  have c0 : Continuous fun s => -Xi2 s + om s * (2 * eta s * eta1 s - 4 * eta1 s ^ 2 - 4 * eta s * eta2 s
      + 6 * eta1 s * eta2 s) := by fun_prop
  have c1 : Continuous fun s => om s * (2 * eta s) := by fun_prop
  have I := (c0.continuousOn.integrableOn_compact isCompact_Icc).add
    (IntegrableOn.continuousOn_mul c1.continuousOn (integrableOn_eta3 a b) isCompact_Icc)
  refine I.congr_fun (fun s _ => ?_) measurableSet_Icc
  simp only [Pi.add_apply, Xi3]; ring

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Cut.hasDerivAt_Xi2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasDerivAt_Xi2
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.Cut.integrableOn_Xi3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms integrableOn_Xi3

end CWFlow.Hairclip.Step3.SA.D1.Cut
