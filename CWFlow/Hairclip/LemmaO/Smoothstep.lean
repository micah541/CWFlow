import CWFlow.Hairclip.LemmaO.Defs

/-!
# Lemma O: the quintic smoothstep and the cutoffs (WP-1)

Source `writeup/lemmaO/lemmaO.tex` l.63–67 (v2 l.12–16). `S(σ) = 10σ³ − 15σ⁴ + 6σ⁵` on `[0,1]`, `0` below, `1` above:
* `S` is `C²` with `S′ = sstep1`, `S″ = sstep2` everywhere; `0 ≤ S ≤ 1`; nondecreasing;
* `0 ≤ S′ ≤ S₁ = 15/8`, `|S″| ≤ S₂ = 10/√3`, `∫₀¹ S′² = S₁₁ = 10/7`;
* `ζ_{ρ,ω}(x) = S((ρ+ω−|x|)/ω)` (`ρ, ω > 0`): `C²`, derivatives `cutoff1`, `cutoff2`, values in `[0,1]`, even,
  `= 1` on `|x| ≤ ρ`, `= 0` on `|x| ≥ ρ + ω`, `|ζ′| ≤ S₁/ω`, `|ζ″| ≤ S₂/ω²`, `ζ′ ≠ 0 → ρ < |x| < ρ + ω`;
* nesting of `ζ_p, ζ_q, ζ_E` (l.67).
-/

open Set Real Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.LemmaO

/-! ## The clamp -/

theorem clamp01_of_nonpos {σ : ℝ} (h : σ ≤ 0) : clamp01 σ = 0 := by
  unfold clamp01; exact max_eq_left ((min_le_left _ _).trans h)

theorem clamp01_of_one_le {σ : ℝ} (h : 1 ≤ σ) : clamp01 σ = 1 := by
  unfold clamp01; rw [min_eq_right h, max_eq_right zero_le_one]

theorem clamp01_of_mem {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) : clamp01 σ = σ := by
  unfold clamp01; rw [min_eq_left h1, max_eq_right h0]

theorem clamp01_mem (σ : ℝ) : clamp01 σ ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

@[fun_prop] theorem continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_id.min continuous_const)

/-- A polynomial on `[0,1]` with vanishing end slopes, extended by constants, is differentiable everywhere. -/
theorem hasDerivAt_comp_clamp01 {P P' : ℝ → ℝ} (hP : ∀ σ, HasDerivAt P (P' σ) σ) (h0 : P' 0 = 0)
    (h1 : P' 1 = 0) (σ : ℝ) : HasDerivAt (fun σ => P (clamp01 σ)) (P' (clamp01 σ)) σ := by
  have hL : ∀ y ∈ Iic (0 : ℝ), P (clamp01 y) = P 0 := fun y hy => by rw [clamp01_of_nonpos hy]
  have hR : ∀ y ∈ Ici (1 : ℝ), P (clamp01 y) = P 1 := fun y hy => by rw [clamp01_of_one_le hy]
  have hM : ∀ y ∈ Icc (0 : ℝ) 1, P (clamp01 y) = P y := fun y hy => by rw [clamp01_of_mem hy.1 hy.2]
  rcases lt_or_ge σ 0 with hσ | hσ
  · rw [clamp01_of_nonpos hσ.le, h0]
    exact (hasDerivAt_const σ (P 0)).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds hσ) fun y hy => hL y (mem_Iic.2 (mem_Iio.1 hy).le))
  rcases lt_or_ge 1 σ with hσ1 | hσ1
  · rw [clamp01_of_one_le hσ1.le, h1]
    exact (hasDerivAt_const σ (P 1)).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hσ1) fun y hy => hR y (mem_Ici.2 (mem_Ioi.1 hy).le))
  rw [clamp01_of_mem hσ hσ1]
  rcases eq_or_lt_of_le hσ with h | hσ'
  · subst h
    have A : HasDerivWithinAt (fun y => P (clamp01 y)) (P' 0) (Iic 0) 0 := by
      rw [h0]; exact (hasDerivAt_const (0 : ℝ) (P 0)).hasDerivWithinAt.congr hL (hL 0 (mem_Iic.2 le_rfl))
    have B : HasDerivWithinAt (fun y => P (clamp01 y)) (P' 0) (Icc 0 1) 0 :=
      (hP 0).hasDerivWithinAt.congr hM (hM 0 ⟨le_rfl, zero_le_one⟩)
    have hU : Iic (0 : ℝ) ∪ Icc 0 1 = Iic 1 := Iic_union_Icc_eq_Iic zero_le_one
    have := A.union B
    rw [hU] at this
    exact this.hasDerivAt (Iic_mem_nhds zero_lt_one)
  rcases eq_or_lt_of_le hσ1 with h | hσ1'
  · subst h
    have A : HasDerivWithinAt (fun y => P (clamp01 y)) (P' 1) (Ici 1) 1 := by
      rw [h1]; exact (hasDerivAt_const (1 : ℝ) (P 1)).hasDerivWithinAt.congr hR (hR 1 (mem_Ici.2 le_rfl))
    have B : HasDerivWithinAt (fun y => P (clamp01 y)) (P' 1) (Icc 0 1) 1 :=
      (hP 1).hasDerivWithinAt.congr hM (hM 1 ⟨zero_le_one, le_rfl⟩)
    have hU : Icc (0 : ℝ) 1 ∪ Ici 1 = Ici 0 := Icc_union_Ici_eq_Ici zero_le_one
    have := B.union A
    rw [hU] at this
    exact this.hasDerivAt (Ici_mem_nhds zero_lt_one)
  · exact (hP σ).congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhds hσ' hσ1') fun y hy => hM y ⟨hy.1.le, hy.2.le⟩)

/-! ## The smoothstep -/

theorem hasDerivAt_sPoly (σ : ℝ) : HasDerivAt sPoly (sPoly1 σ) σ := by
  have := ((((hasDerivAt_pow 3 σ).const_mul (10 : ℝ)).sub ((hasDerivAt_pow 4 σ).const_mul (15 : ℝ))).add
    ((hasDerivAt_pow 5 σ).const_mul (6 : ℝ)))
  exact this.congr_deriv (by unfold sPoly1; push_cast; ring)

theorem hasDerivAt_sPoly1 (σ : ℝ) : HasDerivAt sPoly1 (sPoly2 σ) σ := by
  have h : sPoly1 = fun σ => 30 * σ ^ 2 - 60 * σ ^ 3 + 30 * σ ^ 4 := by funext y; unfold sPoly1; ring
  rw [h]
  have := ((((hasDerivAt_pow 2 σ).const_mul (30 : ℝ)).sub ((hasDerivAt_pow 3 σ).const_mul (60 : ℝ))).add
    ((hasDerivAt_pow 4 σ).const_mul (30 : ℝ)))
  exact this.congr_deriv (by unfold sPoly2; push_cast; ring)

theorem hasDerivAt_sstep (σ : ℝ) : HasDerivAt sstep (sstep1 σ) σ :=
  hasDerivAt_comp_clamp01 hasDerivAt_sPoly (by simp [sPoly1]) (by simp [sPoly1]) σ

theorem hasDerivAt_sstep1 (σ : ℝ) : HasDerivAt sstep1 (sstep2 σ) σ :=
  hasDerivAt_comp_clamp01 hasDerivAt_sPoly1 (by simp [sPoly2]) (by simp [sPoly2]) σ

theorem continuous_sstep2 : Continuous sstep2 := by
  unfold sstep2 sPoly2; fun_prop

theorem continuous_sstep1 : Continuous sstep1 :=
  continuous_iff_continuousAt.2 fun σ => (hasDerivAt_sstep1 σ).continuousAt

theorem deriv_sstep : deriv sstep = sstep1 := funext fun σ => (hasDerivAt_sstep σ).deriv

theorem deriv_sstep1 : deriv sstep1 = sstep2 := funext fun σ => (hasDerivAt_sstep1 σ).deriv

/-- `S ∈ C²` (l.63). -/
theorem contDiff_sstep : ContDiff ℝ 2 sstep := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun σ => (hasDerivAt_sstep σ).differentiableAt, by simp, ?_⟩
  rw [deriv_sstep, contDiff_one_iff_deriv, deriv_sstep1]
  exact ⟨fun σ => (hasDerivAt_sstep1 σ).differentiableAt, continuous_sstep2⟩

theorem sstep_nonneg (σ : ℝ) : 0 ≤ sstep σ := by
  obtain ⟨h0, h1⟩ := clamp01_mem σ
  unfold sstep sPoly
  have : 10 * clamp01 σ ^ 3 - 15 * clamp01 σ ^ 4 + 6 * clamp01 σ ^ 5
      = clamp01 σ ^ 3 * (6 * clamp01 σ ^ 2 - 15 * clamp01 σ + 10) := by ring
  rw [this]
  exact mul_nonneg (pow_nonneg h0 3) (by nlinarith [sq_nonneg (clamp01 σ - 5 / 4)])

theorem sstep_le_one (σ : ℝ) : sstep σ ≤ 1 := by
  obtain ⟨h0, h1⟩ := clamp01_mem σ
  unfold sstep sPoly
  have : 1 - (10 * clamp01 σ ^ 3 - 15 * clamp01 σ ^ 4 + 6 * clamp01 σ ^ 5)
      = (1 - clamp01 σ) ^ 3 * (6 * clamp01 σ ^ 2 + 3 * clamp01 σ + 1) := by ring
  have h2 : 0 ≤ (1 - clamp01 σ) ^ 3 * (6 * clamp01 σ ^ 2 + 3 * clamp01 σ + 1) :=
    mul_nonneg (pow_nonneg (by linarith) 3) (by positivity)
  linarith

theorem sstep1_nonneg (σ : ℝ) : 0 ≤ sstep1 σ := by
  unfold sstep1 sPoly1; positivity

/-- `max S′ = S₁ = 15/8` (l.63; attained at `σ = ½`). -/
theorem sstep1_le (σ : ℝ) : sstep1 σ ≤ S1 := by
  obtain ⟨h0, h1⟩ := clamp01_mem σ
  unfold sstep1 sPoly1 S1
  set c := clamp01 σ
  have hc : 0 ≤ c * (1 - c) := mul_nonneg h0 (by linarith)
  have hc' : c * (1 - c) ≤ 1 / 4 := by nlinarith [sq_nonneg (c - 1 / 2)]
  have : 30 * c ^ 2 * (1 - c) ^ 2 = 30 * (c * (1 - c)) ^ 2 := by ring
  rw [this]; nlinarith

/-- `max |S″| = S₂ = 10/√3` (l.63; attained at `σ = ½ ∓ 1/(2√3)`). -/
theorem abs_sstep2_le (σ : ℝ) : |sstep2 σ| ≤ S2 := by
  obtain ⟨h0, h1⟩ := clamp01_mem σ
  unfold sstep2 sPoly2 S2
  set c := clamp01 σ
  -- with `d = 1 − 2c`, `y = d²`: `S″ = 15 d (1 − d²)` and `100/3 − S″² = (25/3)(4 − 3y)(3y − 1)²`.
  have hy0 : 0 ≤ (1 - 2 * c) ^ 2 := sq_nonneg _
  have hy1 : (1 - 2 * c) ^ 2 ≤ 1 := by nlinarith
  have key : (60 * c * (1 - c) * (1 - 2 * c)) ^ 2 ≤ 100 / 3 := by
    have e : 100 / 3 - (60 * c * (1 - c) * (1 - 2 * c)) ^ 2
        = 25 / 3 * (4 - 3 * (1 - 2 * c) ^ 2) * (3 * (1 - 2 * c) ^ 2 - 1) ^ 2 := by ring
    have : 0 ≤ 25 / 3 * (4 - 3 * (1 - 2 * c) ^ 2) * (3 * (1 - 2 * c) ^ 2 - 1) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
    linarith
  have h3 : √(100 / 3 : ℝ) = 10 / √3 := by
    rw [Real.sqrt_div (by norm_num), show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← h3]
  exact Real.abs_le_sqrt key

/-- `∫₀¹ S′² = S₁₁ = 10/7` (l.63). -/
theorem integral_sstep1_sq : ∫ σ in (0 : ℝ)..1, sstep1 σ ^ 2 = S11 := by
  have hc : EqOn (fun σ => sstep1 σ ^ 2) (fun σ => sPoly1 σ ^ 2) (uIcc 0 1) := by
    intro σ hσ
    rw [uIcc_of_le zero_le_one] at hσ
    simp only [sstep1, clamp01_of_mem hσ.1 hσ.2]
  rw [intervalIntegral.integral_congr hc]
  let F : ℝ → ℝ := fun σ => 900 * (σ ^ 5 / 5 - 2 * σ ^ 6 / 3 + 6 * σ ^ 7 / 7 - σ ^ 8 / 2 + σ ^ 9 / 9)
  have hF : ∀ σ ∈ uIcc (0 : ℝ) 1, HasDerivAt F (sPoly1 σ ^ 2) σ := by
    intro σ _
    have h5 := (hasDerivAt_pow 5 σ).div_const 5
    have h6 := ((hasDerivAt_pow 6 σ).const_mul 2).div_const 3
    have h7 := ((hasDerivAt_pow 7 σ).const_mul 6).div_const 7
    have h8 := (hasDerivAt_pow 8 σ).div_const 2
    have h9 := (hasDerivAt_pow 9 σ).div_const 9
    have := ((((h5.sub h6).add h7).sub h8).add h9).const_mul (900 : ℝ)
    exact this.congr_deriv (by unfold sPoly1; push_cast; ring)
  have hI : IntervalIntegrable (fun σ => sPoly1 σ ^ 2) volume 0 1 := by
    unfold sPoly1; apply Continuous.intervalIntegrable; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hI]
  simp only [F, S11]; norm_num

/-! ## The cutoffs `ζ_{ρ,ω}` -/

section Cutoff

variable {ρ wd : ℝ}

private lemma phi_ge_one (hw : 0 < wd) {x : ℝ} (hx : |x| ≤ ρ) : 1 ≤ (ρ + wd - |x|) / wd := by
  rw [le_div_iff₀ hw]; linarith

private lemma phi_le_zero (hw : 0 < wd) {x : ℝ} (hx : ρ + wd ≤ |x|) : (ρ + wd - |x|) / wd ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le

theorem cutoff_eq_one (hw : 0 < wd) {x : ℝ} (hx : |x| ≤ ρ) : cutoff ρ wd x = 1 := by
  simp [cutoff, sstep, clamp01_of_one_le (phi_ge_one hw hx), sPoly]; norm_num

theorem cutoff_eq_zero (hw : 0 < wd) {x : ℝ} (hx : ρ + wd ≤ |x|) : cutoff ρ wd x = 0 := by
  simp [cutoff, sstep, clamp01_of_nonpos (phi_le_zero hw hx), sPoly]

theorem cutoff_nonneg (x : ℝ) : 0 ≤ cutoff ρ wd x := sstep_nonneg _
theorem cutoff_le_one (x : ℝ) : cutoff ρ wd x ≤ 1 := sstep_le_one _
theorem cutoff_neg (x : ℝ) : cutoff ρ wd (-x) = cutoff ρ wd x := by simp [cutoff]

private lemma sstep1_phi_eq_zero (hw : 0 < wd) {x : ℝ} (hx : |x| ≤ ρ) : sstep1 ((ρ + wd - |x|) / wd) = 0 := by
  simp [sstep1, clamp01_of_one_le (phi_ge_one hw hx), sPoly1]

private lemma sstep2_phi_eq_zero (hw : 0 < wd) {x : ℝ} (hx : |x| ≤ ρ) : sstep2 ((ρ + wd - |x|) / wd) = 0 := by
  simp [sstep2, clamp01_of_one_le (phi_ge_one hw hx), sPoly2]

private lemma hasDerivAt_phiR (x : ℝ) : HasDerivAt (fun y => (ρ + wd - y) / wd) (-1 / wd) x := by
  simpa using ((hasDerivAt_id x).const_sub (ρ + wd)).div_const wd

private lemma hasDerivAt_phiL (x : ℝ) : HasDerivAt (fun y => (ρ + wd - -y) / wd) (1 / wd) x := by
  simpa using ((hasDerivAt_id x).neg.const_sub (ρ + wd)).div_const wd

/-- `ζ′_{ρ,ω} = cutoff1` everywhere (`ρ, ω > 0`). -/
theorem hasDerivAt_cutoff (hρ : 0 < ρ) (hw : 0 < wd) (x : ℝ) : HasDerivAt (cutoff ρ wd) (cutoff1 ρ wd x) x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have h := (hasDerivAt_sstep _).comp x (hasDerivAt_phiL (ρ := ρ) (wd := wd) x)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds hx) fun y hy => ?_)
    · simp only [cutoff1, if_neg (not_le.2 hx), abs_of_neg hx]; ring
    · simp only [cutoff, Function.comp, abs_of_neg (show y < 0 from hy)]
  · subst hx
    have h0 : cutoff1 ρ wd 0 = 0 := by
      simp only [cutoff1]; rw [sstep1_phi_eq_zero hw (by simp [hρ.le])]; ring
    rw [h0]
    refine (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.2 hρ) hρ) fun y hy => ?_)
    exact cutoff_eq_one hw (abs_le.2 ⟨hy.1.le, hy.2.le⟩)
  · have h := (hasDerivAt_sstep _).comp x (hasDerivAt_phiR (ρ := ρ) (wd := wd) x)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hx) fun y hy => ?_)
    · simp only [cutoff1, if_pos hx.le, abs_of_pos hx]; ring
    · simp only [cutoff, Function.comp, abs_of_pos (show 0 < y from hy)]

/-- `ζ″_{ρ,ω} = cutoff2` everywhere (`ρ, ω > 0`). -/
theorem hasDerivAt_cutoff1 (hρ : 0 < ρ) (hw : 0 < wd) (x : ℝ) :
    HasDerivAt (cutoff1 ρ wd) (cutoff2 ρ wd x) x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have h := ((hasDerivAt_sstep1 _).comp x (hasDerivAt_phiL (ρ := ρ) (wd := wd) x)).const_mul (1 : ℝ)
      |>.div_const wd
    refine (h.congr_deriv ?_).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds hx) fun y hy => ?_)
    · simp only [cutoff2, abs_of_neg hx]; field_simp
    · simp only [cutoff1, Function.comp, if_neg (not_le.2 (show y < 0 from hy)), abs_of_neg (show y < 0 from hy)]
  · subst hx
    have h0 : cutoff2 ρ wd 0 = 0 := by
      simp only [cutoff2]; rw [sstep2_phi_eq_zero hw (by simp [hρ.le])]; ring
    rw [h0]
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.2 hρ) hρ) fun y hy => ?_)
    simp only [cutoff1]; rw [sstep1_phi_eq_zero hw (abs_le.2 ⟨hy.1.le, hy.2.le⟩)]; ring
  · have h := ((hasDerivAt_sstep1 _).comp x (hasDerivAt_phiR (ρ := ρ) (wd := wd) x)).const_mul (-1 : ℝ)
      |>.div_const wd
    refine (h.congr_deriv ?_).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hx) fun y hy => ?_)
    · simp only [cutoff2, abs_of_pos hx]; field_simp
    · simp only [cutoff1, Function.comp, if_pos (show (0 : ℝ) ≤ y from le_of_lt hy), abs_of_pos (show 0 < y from hy)]

theorem continuous_cutoff2 : Continuous (cutoff2 ρ wd) := by
  unfold cutoff2
  exact (continuous_sstep2.comp (by fun_prop)).div_const _

theorem deriv_cutoff (hρ : 0 < ρ) (hw : 0 < wd) : deriv (cutoff ρ wd) = cutoff1 ρ wd :=
  funext fun x => (hasDerivAt_cutoff hρ hw x).deriv

theorem deriv_cutoff1 (hρ : 0 < ρ) (hw : 0 < wd) : deriv (cutoff1 ρ wd) = cutoff2 ρ wd :=
  funext fun x => (hasDerivAt_cutoff1 hρ hw x).deriv

theorem continuous_cutoff1 (hρ : 0 < ρ) (hw : 0 < wd) : Continuous (cutoff1 ρ wd) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_cutoff1 hρ hw x).continuousAt

/-- `ζ_{ρ,ω} ∈ C²` (l.63). -/
theorem contDiff_cutoff (hρ : 0 < ρ) (hw : 0 < wd) : ContDiff ℝ 2 (cutoff ρ wd) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hasDerivAt_cutoff hρ hw x).differentiableAt, by simp, ?_⟩
  rw [deriv_cutoff hρ hw, contDiff_one_iff_deriv, deriv_cutoff1 hρ hw]
  exact ⟨fun x => (hasDerivAt_cutoff1 hρ hw x).differentiableAt, continuous_cutoff2⟩

/-- `|ζ′| ≤ S₁/ω` (l.63). -/
theorem abs_cutoff1_le (hw : 0 < wd) (x : ℝ) : |cutoff1 ρ wd x| ≤ S1 / wd := by
  unfold cutoff1
  have h1 := sstep1_nonneg ((ρ + wd - |x|) / wd)
  have h2 := sstep1_le ((ρ + wd - |x|) / wd)
  rw [abs_div, abs_mul, abs_of_pos hw, abs_of_nonneg h1]
  have : |(if 0 ≤ x then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
  rw [this, one_mul]
  exact div_le_div_of_nonneg_right h2 hw.le

/-- `|ζ″| ≤ S₂/ω²` (l.63). -/
theorem abs_cutoff2_le (hw : 0 < wd) (x : ℝ) : |cutoff2 ρ wd x| ≤ S2 / wd ^ 2 := by
  unfold cutoff2
  rw [abs_div, abs_of_pos (by positivity : 0 < wd ^ 2)]
  exact div_le_div_of_nonneg_right (abs_sstep2_le _) (by positivity)

/-- `{ζ′ ≠ 0} ⊂ {ρ < |x| < ρ + ω}` (so `|{ζ′ ≠ 0}| ≤ 2ω`, l.63). -/
theorem cutoff1_ne_zero (hw : 0 < wd) {x : ℝ} (hx : cutoff1 ρ wd x ≠ 0) : ρ < |x| ∧ |x| < ρ + wd := by
  by_contra hc
  rcases not_and_or.1 hc with h | h
  · exact hx (by simp only [cutoff1]; rw [sstep1_phi_eq_zero hw (not_lt.1 h)]; ring)
  · apply hx
    simp only [cutoff1, sstep1, clamp01_of_nonpos (phi_le_zero hw (not_lt.1 h)), sPoly1]; ring

end Cutoff

/-! ## The three cutoffs (l.65–67, v2 l.14) -/

section Three

variable {X w : ℝ}

theorem zetaE_eq_one (hwX : 2 * w < X - 1) {x : ℝ} (hx : |x| ≤ 1 + 2 * w) : zetaE X w x = 1 :=
  cutoff_eq_one (by unfold wE; linarith) hx

/-- `ζ_E = 0` for `|x| ≥ X`; in particular `ζ_E(±X) = 0` (v2 l.14). -/
theorem zetaE_eq_zero (hwX : 2 * w < X - 1) {x : ℝ} (hx : X ≤ |x|) : zetaE X w x = 0 :=
  cutoff_eq_zero (by unfold wE; linarith) (by unfold wE; linarith)

theorem zetaQ_eq_one (hw : 0 < w) {x : ℝ} (hx : |x| ≤ 1 + w) : zetaQ w x = 1 := cutoff_eq_one hw hx

theorem zetaQ_eq_zero (hw : 0 < w) {x : ℝ} (hx : 1 + 2 * w ≤ |x|) : zetaQ w x = 0 :=
  cutoff_eq_zero hw (by linarith)

theorem zetaP_eq_one (hw : 0 < w) {x : ℝ} (hx : |x| ≤ 1) : zetaP w x = 1 := cutoff_eq_one hw hx

theorem zetaP_eq_zero (hw : 0 < w) {x : ℝ} (hx : 1 + w ≤ |x|) : zetaP w x = 0 := cutoff_eq_zero hw hx

/-- `supp ζ_p ⊂ {ζ_q = 1}` (l.67). -/
theorem zetaQ_eq_one_of_zetaP_ne (hw : 0 < w) {x : ℝ} (hx : zetaP w x ≠ 0) : zetaQ w x = 1 :=
  zetaQ_eq_one hw (le_of_lt (not_le.1 fun h => hx (zetaP_eq_zero hw h)))

/-- `supp ζ_q ⊂ {ζ_E = 1} ⊇ {|x| ≤ r_E}` (l.67). -/
theorem zetaE_eq_one_of_zetaQ_ne (hw : 0 < w) (hwX : 2 * w < X - 1) {x : ℝ} (hx : zetaQ w x ≠ 0) :
    zetaE X w x = 1 :=
  zetaE_eq_one hwX (le_of_lt (not_le.1 fun h => hx (zetaQ_eq_zero hw h)))

end Three

end CWFlow.Hairclip.LemmaO
