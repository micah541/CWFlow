import CWFlow.Hairclip.E02S.ProofsSpec
import CWFlow.Hairclip.Toolkit.WL2

/-!
# WP-20-S2: the `D_q` bound `‖D_ρv‖_ρ ≤ ‖v⁗‖ + t₂₂‖v‴‖ + t₁₂‖v″‖` (review F-4), proved

Pointwise on `[0, 34.25]`: `2|φ′| ≤ 2.2` and `|φ′² − φ″| ≤ 1.2` (`e2_consts.json` `b_Drho`: 2.16445, 1.16066), from
`φ′ = x/(3t)`, `φ″ = 1/(3t) − 2x²/(9t⁴)`, `t = (1 + x²)^{1/3}` (so `φ′² − φ″ = (t⁵ − t³ − t² − 2)/(9t⁴)`,
`1 ≤ t ≤ 10.6`); then Minkowski in `L²(ρ)` (`Toolkit.wl2_add_le`) on the test class.
-/

open Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.E02S

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.EIS CWFlow.Hairclip.EI CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit

/-- `t = (1 + x²)^{1/3}`: positivity and `t³ = 1 + x²`. -/
theorem cbrt_facts (x : ℝ) :
    0 < (1 + x ^ 2) ^ (1 / 3 : ℝ) ∧ ((1 + x ^ 2) ^ (1 / 3 : ℝ)) ^ 3 = 1 + x ^ 2 := by
  have hu : 0 < 1 + x ^ 2 := by positivity
  refine ⟨Real.rpow_pos_of_pos hu _, ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
  norm_num

theorem dphi_eq (x : ℝ) : dphi x = x / (3 * (1 + x ^ 2) ^ (1 / 3 : ℝ)) := by
  have hu : 0 < 1 + x ^ 2 := by positivity
  unfold dphi
  rw [Real.rpow_neg hu.le]
  field_simp

theorem hasDerivAt_dphi (x : ℝ) :
    HasDerivAt dphi (1 / (3 * (1 + x ^ 2) ^ (1 / 3 : ℝ))
      - 2 * x ^ 2 / (9 * ((1 + x ^ 2) ^ (1 / 3 : ℝ)) ^ 4)) x := by
  have hu : 0 < 1 + x ^ 2 := by positivity
  obtain ⟨ht, ht3⟩ := cbrt_facts x
  set t := (1 + x ^ 2) ^ (1 / 3 : ℝ)
  have hg : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
    have := ((hasDerivAt_id' x).pow 2).const_add 1
    refine this.congr_deriv ?_; simp
  have hr := hg.rpow_const (p := (-(1 / 3) : ℝ)) (Or.inl hu.ne')
  have hp := ((hasDerivAt_id' x).div_const 3).mul hr
  have e1 : (1 + x ^ 2) ^ (-(1 / 3) : ℝ) = t⁻¹ := by rw [Real.rpow_neg hu.le]
  have e2 : (1 + x ^ 2) ^ (-(1 / 3) - 1 : ℝ) = t⁻¹ / (1 + x ^ 2) := by
    rw [Real.rpow_sub hu, Real.rpow_one, e1]
  unfold dphi
  refine hp.congr_deriv ?_
  rw [e1, e2, ← ht3]
  field_simp
  ring

theorem dphi2_eq (x : ℝ) : dphi2 x = 1 / (3 * (1 + x ^ 2) ^ (1 / 3 : ℝ))
      - 2 * x ^ 2 / (9 * ((1 + x ^ 2) ^ (1 / 3 : ℝ)) ^ 4) :=
  (hasDerivAt_dphi x).deriv

/-- **The pointwise bounds** behind `D_q` (`e2_consts.json` `b_Drho`). -/
theorem phi_bounds {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 34.25) :
    |2 * dphi x| ≤ 2.2 ∧ |dphi x ^ 2 - dphi2 x| ≤ 1.2 := by
  obtain ⟨ht, ht3⟩ := cbrt_facts x
  rw [dphi_eq, dphi2_eq]
  set t := (1 + x ^ 2) ^ (1 / 3 : ℝ)
  have hx0 := hx.1
  have hx1 := hx.2
  have ht1 : 1 ≤ t := by nlinarith [sq_nonneg x, sq_nonneg (t - 1), sq_nonneg t]
  have ht2 : t ≤ 10.6 := by nlinarith [sq_nonneg x, sq_nonneg (t - 10.6), sq_nonneg t]
  constructor
  · have h3 : x ≤ 3.3 * t := by
      by_contra hc
      push_neg at hc
      have : (3.3 * t) ^ 3 < x ^ 3 := by
        have h0 : 0 ≤ 3.3 * t := by positivity
        exact pow_lt_pow_left₀ hc h0 (by norm_num)
      nlinarith [sq_nonneg x, mul_nonneg hx0 hx0]
    rw [abs_le]
    constructor
    · have : 0 ≤ x / (3 * t) := by positivity
      linarith
    · rw [show 2 * (x / (3 * t)) = 2 * x / (3 * t) by ring, div_le_iff₀ (by positivity)]
      linarith
  · have hx2 : x ^ 2 = t ^ 3 - 1 := by linarith
    have e : (x / (3 * t)) ^ 2 - (1 / (3 * t) - 2 * x ^ 2 / (9 * t ^ 4))
        = (t ^ 5 - t ^ 3 - t ^ 2 - 2) / (9 * t ^ 4) := by
      field_simp
      linear_combination (9 * t ^ 2 + 18) * hx2
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 9 * t ^ 4), div_le_iff₀ (by positivity), abs_le]
    have ht4 : 0 < t ^ 4 := by positivity
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left ht1 ht4.le, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) ht1 2,
        mul_nonneg (sub_nonneg.mpr ht1) ht4.le, sq_nonneg t]
    · nlinarith [mul_le_mul_of_nonneg_left ht2 ht4.le, sq_nonneg t]

theorem continuous_dphiE : Continuous dphi := by
  unfold dphi
  refine (continuous_id.div_const 3).mul ?_
  exact (continuous_const.add (continuous_pow 2)).rpow_const fun x => Or.inl (show (1 : ℝ) + x ^ 2 ≠ 0 by positivity)

theorem continuous_rhoE : Continuous rho := by
  unfold rho phi
  refine (((continuous_const.add (continuous_pow 2)).rpow_const fun x =>
    Or.inl (show (1 : ℝ) + x ^ 2 ≠ 0 by positivity)).div_const 4).neg.rexp

theorem rho_le_one (x : ℝ) : rho x ≤ 1 := by
  unfold rho
  rw [Real.exp_le_one_iff, neg_nonpos]
  unfold phi; positivity

/-! ### Measurable functions bounded off a finite set on `[0, b]` -/

/-- `h` is measurable and bounded on `[0, b]` off `Bv`. -/
def BM (b : ℝ) (Bv : Finset ℝ) (h : ℝ → ℝ) : Prop :=
  Measurable h ∧ ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) b, x ∉ Bv → |h x| ≤ M

theorem BM.ii {b : ℝ} {Bv : Finset ℝ} {h : ℝ → ℝ} (hb : 0 ≤ b) (hh : BM b Bv h) : IntervalIntegrable h volume 0 b := by
  obtain ⟨hm, M, hM⟩ := hh
  exact intervalIntegrable_of_bdd_off hb hm Bv hM

theorem BM.mul {b : ℝ} {Bv : Finset ℝ} {f g : ℝ → ℝ} (hf : BM b Bv f) (hg : BM b Bv g) :
    BM b Bv fun x => f x * g x := by
  obtain ⟨hfm, Mf, hMf⟩ := hf; obtain ⟨hgm, Mg, hMg⟩ := hg
  refine ⟨hfm.mul hgm, |Mf| * |Mg|, fun x hx hxB => ?_⟩
  rw [abs_mul]
  exact mul_le_mul ((hMf x hx hxB).trans (le_abs_self _)) ((hMg x hx hxB).trans (le_abs_self _)) (abs_nonneg _)
    (abs_nonneg _)

theorem BM.add {b : ℝ} {Bv : Finset ℝ} {f g : ℝ → ℝ} (hf : BM b Bv f) (hg : BM b Bv g) :
    BM b Bv fun x => f x + g x := by
  obtain ⟨hfm, Mf, hMf⟩ := hf; obtain ⟨hgm, Mg, hMg⟩ := hg
  exact ⟨hfm.add hgm, Mf + Mg, fun x hx hxB => (abs_add_le _ _).trans (add_le_add (hMf x hx hxB) (hMg x hx hxB))⟩

theorem BM.const_mul {b : ℝ} {Bv : Finset ℝ} {f : ℝ → ℝ} (c : ℝ) (hf : BM b Bv f) : BM b Bv fun x => c * f x := by
  obtain ⟨hfm, Mf, hMf⟩ := hf
  refine ⟨hfm.const_mul c, |c| * Mf, fun x hx hxB => ?_⟩
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hMf x hx hxB) (abs_nonneg _)

theorem BM.abs {b : ℝ} {Bv : Finset ℝ} {f : ℝ → ℝ} (hf : BM b Bv f) : BM b Bv fun x => |f x| := by
  obtain ⟨hfm, Mf, hMf⟩ := hf
  exact ⟨continuous_abs.measurable.comp hfm, Mf, fun x hx hxB => by simp only [Function.comp, abs_abs]; exact hMf x hx hxB⟩

theorem BM.sq {b : ℝ} {Bv : Finset ℝ} {f : ℝ → ℝ} (hf : BM b Bv f) : BM b Bv fun x => f x ^ 2 := by
  have e : (fun x => f x ^ 2) = fun x => f x * f x := by funext x; ring
  rw [e]; exact hf.mul hf

theorem BM.of_cont {b : ℝ} {Bv : Finset ℝ} {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 b)) (hm : Measurable f) :
    BM b Bv f := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := b)).exists_bound_of_continuousOn hc
  exact ⟨hm, M, fun x hx _ => by simpa [Real.norm_eq_abs] using hM x hx⟩

theorem wl2_abs (W : ℝ → ℝ) (a b : ℝ) (f : ℝ → ℝ) : wl2 W a b (fun x => |f x|) = wl2 W a b f := by
  unfold wl2; congr 1; congr 1; funext x; rw [sq_abs]

/-- **The `D_q` bound** (review F-4): `drho_statement` holds. -/
theorem drho : drho_statement := by
  intro S t22 t12 h22 h12 hlo hhi v hv
  have hb0 : 0 ≤ S.xChi1 := by unfold Shrinker.xChi1; linarith
  have hb34 : S.xChi1 ≤ 34.25 := by unfold Shrinker.xChi1; linarith
  obtain ⟨Bv, -, M4, hM4⟩ := hv.c4
  set b := S.xChi1
  have hsub : Icc (0 : ℝ) b ⊆ Ioo (-1) (b + 1) := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have cj : ∀ j ≤ 3, ContinuousOn (iteratedDeriv j v) (Icc 0 b) := fun j hj =>
    (continuousOn_iteratedDeriv_of isOpen_Ioo hv.c3 (by exact_mod_cast hj)).mono hsub
  have b2 : BM b Bv (iteratedDeriv 2 v) := BM.of_cont (cj 2 (by norm_num)) (measurable_iteratedDeriv_succ v 1)
  have b3 : BM b Bv (iteratedDeriv 3 v) := BM.of_cont (cj 3 (by norm_num)) (measurable_iteratedDeriv_succ v 2)
  have b4 : BM b Bv (iteratedDeriv 4 v) := ⟨measurable_iteratedDeriv_succ v 3, M4, hM4⟩
  have br : BM b Bv rho := BM.of_cont continuous_rhoE.continuousOn continuous_rhoE.measurable
  have bp1 : BM b Bv dphi := BM.of_cont continuous_dphiE.continuousOn continuous_dphiE.measurable
  have bp2 : BM b Bv dphi2 :=
    ⟨measurable_deriv _, 1.2 + 1.21, fun x hx _ => by
      have h := (phi_bounds ⟨hx.1, hx.2.trans hb34⟩)
      have h1 : |dphi x| ≤ 1.1 := by rw [abs_le] at h ⊢; constructor <;> nlinarith [h.1.1, h.1.2]
      have h2 : dphi x ^ 2 ≤ 1.21 := by
        have := abs_le.mp h1; nlinarith [this.1, this.2]
      have := abs_le.mp h.2
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (dphi x)]⟩
  have bD : BM b Bv (Drho v) := by
    have e : Drho v = fun x => iteratedDeriv 4 v x + (-2) * (dphi x * iteratedDeriv 3 v x)
        + (dphi x * dphi x + (-1) * dphi2 x) * iteratedDeriv 2 v x := by
      funext x; unfold Drho; ring
    rw [e]
    exact (b4.add ((bp1.mul b3).const_mul _)).add (((bp1.mul bp1).add (bp2.const_mul _)).mul b2)
  set g4 : ℝ → ℝ := fun x => |iteratedDeriv 4 v x|
  set g3 : ℝ → ℝ := fun x => t22 * |iteratedDeriv 3 v x|
  set g2 : ℝ → ℝ := fun x => t12 * |iteratedDeriv 2 v x|
  have bg4 : BM b Bv g4 := b4.abs
  have bg3 : BM b Bv g3 := b3.abs.const_mul _
  have bg2 : BM b Bv g2 := b2.abs.const_mul _
  have hW : ∀ x ∈ Icc (0 : ℝ) b, 0 ≤ rho x := fun x _ => (rho_pos x).le
  have iiS : ∀ f, BM b Bv f → IntervalIntegrable (fun x => rho x * f x ^ 2) volume 0 b := fun f hf =>
    (br.mul hf.sq).ii hb0
  have iiP : ∀ f g, BM b Bv f → BM b Bv g → IntervalIntegrable (fun x => rho x * f x * g x) volume 0 b :=
    fun f g hf hg => ((br.mul hf).mul hg).ii hb0
  -- pointwise
  have hpt : ∀ x ∈ Icc (0 : ℝ) b, |Drho v x| ≤ |g4 x + g3 x + g2 x| := by
    intro x hx
    have hpb := phi_bounds ⟨hx.1, hx.2.trans hb34⟩
    have hnn : 0 ≤ g4 x + g3 x + g2 x := by
      simp only [g4, g3, g2]; have := abs_nonneg (iteratedDeriv 3 v x); have := abs_nonneg (iteratedDeriv 2 v x)
      positivity
    rw [abs_of_nonneg hnn]
    unfold Drho
    calc |iteratedDeriv 4 v x - 2 * dphi x * iteratedDeriv 3 v x + (dphi x ^ 2 - dphi2 x) * iteratedDeriv 2 v x|
        ≤ |iteratedDeriv 4 v x| + |2 * dphi x| * |iteratedDeriv 3 v x| + |dphi x ^ 2 - dphi2 x| * |iteratedDeriv 2 v x| := by
          rw [← abs_mul, ← abs_mul]
          refine (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ g4 x + g3 x + g2 x := by
          simp only [g4, g3, g2]
          gcongr
          · exact hpb.1.trans h22
          · exact hpb.2.trans h12
  -- Minkowski
  show wl2 rho 0 b (Drho v) ≤ wl2 rho 0 b (iteratedDeriv 4 v) + t22 * wl2 rho 0 b (iteratedDeriv 3 v)
    + t12 * wl2 rho 0 b (iteratedDeriv 2 v)
  have s1 := wl2_le_of_abs_le hb0 hW hpt (iiS _ bD) (iiS _ ((bg4.add bg3).add bg2))
  have s2 := wl2_add_le (f := fun x => g4 x + g3 x) (g := g2) hb0 hW (iiS _ (bg4.add bg3)) (iiS _ bg2)
    (iiP _ _ (bg4.add bg3) bg2)
  have s3 := wl2_add_le (f := g4) (g := g3) hb0 hW (iiS _ bg4) (iiS _ bg3) (iiP _ _ bg4 bg3)
  have e3 : wl2 rho 0 b g3 = t22 * wl2 rho 0 b (iteratedDeriv 3 v) := by
    simp only [g3]; rw [wl2_const_mul, wl2_abs, abs_of_nonneg (by linarith)]
  have e2 : wl2 rho 0 b g2 = t12 * wl2 rho 0 b (iteratedDeriv 2 v) := by
    simp only [g2]; rw [wl2_const_mul, wl2_abs, abs_of_nonneg (by linarith)]
  have e4 : wl2 rho 0 b g4 = wl2 rho 0 b (iteratedDeriv 4 v) := wl2_abs _ _ _ _
  linarith

/-- info: 'CWFlow.Hairclip.E02S.phi_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms phi_bounds
/-- info: 'CWFlow.Hairclip.E02S.drho' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms drho

end CWFlow.Hairclip.E02S
