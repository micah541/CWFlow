import CWFlow.Hairclip.K6.HairWeight
import CWFlow.Hairclip.EI.SupsCalc

/-!
# WP-21d, part 2: the cutoffs `ζ` and `χ`

`ei_lemma_v4c_v44.tex:38` ("`ζ ∈ C³` with `ζ^{(j)} = 0` (`j = 1, 2, 3`) at `10.25, 16.25, 57, 60` and `ζ⁗` bounded
with jumps there") and `step3_proof_v32.tex:59` (`χ = χ₃₂`). Here: `ζ, χ ∈ C³`; `C^n` for every `n` off the
breakpoints; every jet `ζ^{(k)}`, `χ^{(k)}` is bounded on `ℝ` off the breakpoints (by compactness of the polynomial
pieces; no numerical value is claimed); the jets of order `≤ 3` vanish where the cutoff starts or ends; and `w̃ = w`,
`v = w′` near the points where `χ = 1`, `ζ = 1`.
-/

open Set Filter Topology MeasureTheory

noncomputable section

namespace CWFlow.Hairclip.EI

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6

/-! ### `S₇` -/

theorem contDiff_smooth7Poly {n : WithTop ℕ∞} : ContDiff ℝ n smooth7Poly := by
  unfold smooth7Poly; fun_prop

/-- `S₇` is `C^n` off `{0, 1}`. -/
theorem contDiffAt_smooth7 {t : ℝ} (h0 : t ≠ 0) (h1 : t ≠ 1) (n : ℕ) : ContDiffAt ℝ n smooth7 t := by
  rcases lt_or_gt_of_ne h0 with ht | ht
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with y hy using smooth7_of_nonpos (le_of_lt hy)
  rcases lt_or_gt_of_ne h1 with ht1 | ht1
  · refine contDiff_smooth7Poly.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht ht1] with y hy using smooth7_of_mem ⟨hy.1.le, hy.2.le⟩
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht1] with y hy using smooth7_of_one_le (le_of_lt hy)

/-! ### Regularity of `ζ` and `χ` -/

theorem contDiff_zeta : ContDiff ℝ 3 zeta := by
  unfold zeta
  exact (contDiff_smooth7.comp ((contDiff_id.sub contDiff_const).div_const 6)).mul
    (contDiff_smooth7.comp ((contDiff_const.sub contDiff_id).div_const 3))

theorem contDiff_chi (S : Shrinker) : ContDiff ℝ 3 S.chi := by
  have h : S.chi = fun x => smooth7 ((32 - (x + S.sigmaTip)) / 3) := by
    funext x; rfl
  rw [h]
  exact contDiff_smooth7.comp ((contDiff_const.sub (contDiff_id.add contDiff_const)).div_const 3)

/-- The breakpoints of `ζ`. -/
def ZetaReg (x : ℝ) : Prop := x ≠ 10.25 ∧ x ≠ 16.25 ∧ x ≠ 57 ∧ x ≠ 60

theorem contDiffAt_zeta {x : ℝ} (hx : ZetaReg x) (n : ℕ) : ContDiffAt ℝ n zeta x := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have a1 : (x - xIR0) / 6 ≠ 0 := by unfold xIR0; intro h; apply h1; linarith
  have a2 : (x - xIR0) / 6 ≠ 1 := by unfold xIR0; intro h; apply h2; linarith
  have b1 : (xOR1 - x) / 3 ≠ 0 := by unfold xOR1; intro h; apply h4; linarith
  have b2 : (xOR1 - x) / 3 ≠ 1 := by unfold xOR1; intro h; apply h3; linarith
  unfold zeta
  refine ContDiffAt.mul ?_ ?_
  · exact (contDiffAt_smooth7 a1 a2 n).comp (f := fun y : ℝ => (y - xIR0) / 6) x (by fun_prop)
  · exact (contDiffAt_smooth7 b1 b2 n).comp (f := fun y : ℝ => (xOR1 - y) / 3) x (by fun_prop)

theorem contDiffAt_chi (S : Shrinker) {x : ℝ} (h0 : x ≠ S.xChi0) (h1 : x ≠ S.xChi1) (n : ℕ) :
    ContDiffAt ℝ n S.chi x := by
  have h : S.chi = fun x => smooth7 ((32 - (x + S.sigmaTip)) / 3) := by
    funext x; rfl
  have a1 : (32 - (x + S.sigmaTip)) / 3 ≠ 0 := by unfold Shrinker.xChi1 at h1; intro h; apply h1; linarith
  have a2 : (32 - (x + S.sigmaTip)) / 3 ≠ 1 := by unfold Shrinker.xChi0 at h0; intro h; apply h0; linarith
  rw [h]
  exact (contDiffAt_smooth7 a1 a2 n).comp (f := fun y : ℝ => (32 - (y + S.sigmaTip)) / 3) x (by fun_prop)

/-! ### Bounded jets off the breakpoints -/

theorem exists_bound_iteratedDeriv_Icc {g : ℝ → ℝ} (k : ℕ) (hg : ContDiff ℝ k g) (a b : ℝ) :
    ∃ M : ℝ, ∀ y ∈ Icc a b, |iteratedDeriv k g y| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (hg.continuous_iteratedDeriv k le_rfl).continuousOn
  exact ⟨M, fun y hy => by simpa [Real.norm_eq_abs] using hM y hy⟩

theorem abs_iteratedDeriv_const_le (k : ℕ) (c : ℝ) (y : ℝ) : |iteratedDeriv k (fun _ : ℝ => c) y| ≤ |c| := by
  rw [iteratedDeriv_const]; split_ifs <;> simp

/-- The jets of `ζ` are bounded off the breakpoints (no value claimed). -/
theorem zeta_jet_bound (k : ℕ) : ∃ Z : ℝ, ∀ x, ZetaReg x → |iteratedDeriv k zeta x| ≤ Z := by
  set P1 : ℝ → ℝ := fun y => smooth7Poly ((y - xIR0) / 6)
  set P2 : ℝ → ℝ := fun y => smooth7Poly ((xOR1 - y) / 3)
  obtain ⟨M1, hM1⟩ := exists_bound_iteratedDeriv_Icc k
    (contDiff_smooth7Poly.comp ((contDiff_id.sub contDiff_const).div_const 6) : ContDiff ℝ k P1) 10.25 16.25
  obtain ⟨M2, hM2⟩ := exists_bound_iteratedDeriv_Icc k
    (contDiff_smooth7Poly.comp ((contDiff_const.sub contDiff_id).div_const 3) : ContDiff ℝ k P2) 57 60
  refine ⟨max (max M1 M2) 1, fun x hx => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have c0 : |iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) x| ≤ max (max M1 M2) 1 :=
    (abs_iteratedDeriv_const_le k 0 x).trans (by simp)
  have c1 : |iteratedDeriv k (fun _ : ℝ => (1 : ℝ)) x| ≤ max (max M1 M2) 1 :=
    (abs_iteratedDeriv_const_le k 1 x).trans (by simp)
  rcases lt_or_gt_of_ne h1 with hA | hA
  · -- `x < 10.25`: `ζ = 0`
    rw [Filter.EventuallyEq.iteratedDeriv_eq k (g := fun _ => (0 : ℝ)) ?_]
    · exact c0
    filter_upwards [Iio_mem_nhds hA] with y hy using zeta_of_le (le_of_lt hy)
  rcases lt_or_gt_of_ne h2 with hB | hB
  · -- IR: `ζ = P₁`
    rw [Filter.EventuallyEq.iteratedDeriv_eq k (g := P1) ?_]
    · exact (hM1 x ⟨hA.le, hB.le⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
    filter_upwards [Ioo_mem_nhds hA hB] with y hy
    simp only [P1, zeta, xIR0, xOR1]
    rw [smooth7_of_mem (t := (y - 41 / 4) / 6) ⟨by linarith [hy.1], by linarith [hy.2]⟩,
      smooth7_of_one_le (t := (60 - y) / 3) (by linarith [hy.2]), mul_one]
  rcases lt_or_gt_of_ne h3 with hC | hC
  · -- Z₁: `ζ = 1`
    rw [Filter.EventuallyEq.iteratedDeriv_eq k (g := fun _ => (1 : ℝ)) ?_]
    · exact c1
    filter_upwards [Ioo_mem_nhds hB hC] with y hy using zeta_Z1 ⟨hy.1.le, hy.2.le⟩
  rcases lt_or_gt_of_ne h4 with hD | hD
  · -- OR: `ζ = P₂`
    rw [Filter.EventuallyEq.iteratedDeriv_eq k (g := P2) ?_]
    · exact (hM2 x ⟨hC.le, hD.le⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
    filter_upwards [Ioo_mem_nhds hC hD] with y hy
    simp only [P2, zeta, xIR0, xOR1]
    rw [smooth7_of_mem (t := (60 - y) / 3) ⟨by linarith [hy.2], by linarith [hy.1]⟩,
      smooth7_of_one_le (t := (y - 41 / 4) / 6) (by linarith [hy.1]), one_mul]
  · -- `x > 60`: `ζ = 0`
    rw [Filter.EventuallyEq.iteratedDeriv_eq k (g := fun _ => (0 : ℝ)) ?_]
    · exact c0
    filter_upwards [Ioi_mem_nhds hD] with y hy using zeta_of_ge (le_of_lt hy)

/-- The jets of `χ` are bounded off `{x_{χ0}, x_{χ1}}` (no value claimed). -/
theorem chi_jet_bound (S : Shrinker) (k : ℕ) :
    ∃ Z : ℝ, ∀ x, x ≠ S.xChi0 → x ≠ S.xChi1 → |iteratedDeriv k S.chi x| ≤ Z := by
  set P : ℝ → ℝ := fun y => smooth7Poly ((32 - (y + S.sigmaTip)) / 3)
  obtain ⟨M, hM⟩ := exists_bound_iteratedDeriv_Icc k
    (contDiff_smooth7Poly.comp ((contDiff_const.sub (contDiff_id.add contDiff_const)).div_const 3) :
      ContDiff ℝ k P) S.xChi0 S.xChi1
  refine ⟨max M 1, fun x h0 h1 => ?_⟩
  have hχ : S.chi = fun y => smooth7 ((32 - (y + S.sigmaTip)) / 3) := by funext y; rfl
  rcases lt_or_gt_of_ne h0 with hA | hA
  · rw [Filter.EventuallyEq.iteratedDeriv_eq k (g := fun _ => (1 : ℝ)) ?_]
    · exact (abs_iteratedDeriv_const_le k 1 x).trans (by simp)
    filter_upwards [Iio_mem_nhds hA] with y hy using S.chi_of_le (le_of_lt hy)
  rcases lt_or_gt_of_ne h1 with hB | hB
  · rw [Filter.EventuallyEq.iteratedDeriv_eq k (g := P) ?_]
    · exact (hM x ⟨hA.le, hB.le⟩).trans (le_max_left _ _)
    filter_upwards [Ioo_mem_nhds hA hB] with y hy
    rw [hχ]
    simp only [P]
    unfold Shrinker.xChi0 Shrinker.xChi1 at hy
    rw [smooth7_of_mem ⟨by linarith [hy.2], by linarith [hy.1]⟩]
  · rw [Filter.EventuallyEq.iteratedDeriv_eq k (g := fun _ => (0 : ℝ)) ?_]
    · exact (abs_iteratedDeriv_const_le k 0 x).trans (by simp)
    filter_upwards [Ioi_mem_nhds hB] with y hy using S.chi_of_ge (le_of_lt hy)

/-! ### Vanishing jets at the ends -/

theorem zeta_jet_zero_left {k : ℕ} (hk : k ≤ 3) : iteratedDeriv k zeta xIR0 = 0 :=
  iteratedDeriv_eq_zero_of_Iio ((contDiff_zeta.continuous_iteratedDeriv k (by exact_mod_cast hk)).continuousAt)
    fun y hy => zeta_of_le (by unfold xIR0 at hy; linarith)

theorem zeta_jet_zero_right {k : ℕ} (hk : k ≤ 3) : iteratedDeriv k zeta xOR1 = 0 :=
  iteratedDeriv_eq_zero_of_Ioi ((contDiff_zeta.continuous_iteratedDeriv k (by exact_mod_cast hk)).continuousAt)
    fun y hy => zeta_of_ge (by unfold xOR1 at hy; linarith)

theorem chi_jet_zero_right (S : Shrinker) {k : ℕ} (hk : k ≤ 3) : iteratedDeriv k S.chi S.xChi1 = 0 :=
  iteratedDeriv_eq_zero_of_Ioi ((contDiff_chi S |>.continuous_iteratedDeriv k (by exact_mod_cast hk)).continuousAt)
    fun y hy => S.chi_of_ge (le_of_lt hy)

/-! ### Where the cutoff is `1` -/

/-- `w̃ = w` near every `x < x_{χ0}`. -/
theorem iteratedDeriv_wTilde_of_lt (S : Shrinker) (w : ℝ → ℝ) {x : ℝ} (hx : x < S.xChi0) (k : ℕ) :
    iteratedDeriv k (wTilde S w) x = iteratedDeriv k w x := by
  refine Filter.EventuallyEq.iteratedDeriv_eq k ?_
  filter_upwards [Iio_mem_nhds hx] with y hy
  simp [wTilde, S.chi_of_le (le_of_lt hy)]

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.EI.zeta_jet_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zeta_jet_bound
/-- info: 'CWFlow.Hairclip.EI.chi_jet_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chi_jet_bound
/-- info: 'CWFlow.Hairclip.EI.contDiffAt_zeta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contDiffAt_zeta
/-- info: 'CWFlow.Hairclip.EI.chi_jet_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chi_jet_zero_right

end CWFlow.Hairclip.EI
