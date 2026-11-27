import CWFlow.Hairclip.EIS.DerivedSups
import CWFlow.Hairclip.EI.SupsCut

/-!
# WP-21d, part 3: the jets of `v = ζw′` and `w̃ = χw` under `EIReg`

From the regularity hypothesis `EIReg` of the `E_I` lemma (`EIS/Hyp.lean`; U-1 (a), minimal form):

* `v = ζ w′ ∈ C³` near `[10.25, 60]`, `C⁴` off `B`, with `v⁗` bounded off `B` (Leibniz, `ζ⁗` bounded off the
  breakpoints `⊆ B`, `w⁽⁵⁾` bounded by `EIReg.w5b`): `v ∈ Jet4 [10.25, 60] B` and `W v⁗²` integrable (`V₄ < ∞`);
* `w̃ = χ w ∈ C³` near `[0, x_{χ1}]`, `C⁴` off `{x_{χ0}, x_{χ1}}`, `w̃⁗` bounded there;
* the boundary values: `v = v′ = v″ = 0` at `60`, `v = v″ = 0` at `10.25`, `w̃ = w̃′ = w̃″ = 0` at `x_{χ1}`,
  `w̃′(0) = w̃‴(0) = 0` (even class).
-/

open Set Filter Topology MeasureTheory

noncomputable section

namespace CWFlow.Hairclip.EI

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.EIS

variable {D : SlowData} {B : Finset ℝ} {w : ℝ → ℝ}

theorem vOf_eq (w : ℝ → ℝ) : vOf w = fun y => zeta y * deriv w y := rfl

theorem wTilde_eq (S : Shrinker) (w : ℝ → ℝ) : wTilde S w = fun y => S.chi y * w y := rfl

theorem reg_cd4 (h : EIReg D B w) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 61) : ContDiffAt ℝ 4 w x :=
  h.w4.contDiffAt (Ioo_mem_nhds hx.1 hx.2)

theorem reg_zetaReg (h : EIReg D B w) {x : ℝ} (hx : x ∉ B) : ZetaReg x := by
  obtain ⟨h1, h2, h3, h4⟩ := h.zB
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · exact hx (by convert h1 using 1; norm_num [xIR0])
  · exact hx (by convert h2 using 1; norm_num [xIR1])
  · exact hx (by convert h3 using 1; norm_num [xOR0])
  · exact hx (by convert h4 using 1; norm_num [xOR1])

/-! ### `v = ζ w′` -/

theorem reg_v_cd3 (h : EIReg D B w) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 61) : ContDiffAt ℝ 3 (vOf w) x := by
  rw [vOf_eq]
  have h4 : ContDiffAt ℝ (3 + 1 : ℕ) w x := reg_cd4 h hx
  exact contDiff_zeta.contDiffAt.mul (contDiffAt_deriv_of_succ (by exact_mod_cast h4))

theorem reg_v_cd4 (h : EIReg D B w) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 61) (hB : x ∉ B) :
    ContDiffAt ℝ 4 (vOf w) x := by
  rw [vOf_eq]
  have h5 : ContDiffAt ℝ (4 + 1 : ℕ) w x := by exact_mod_cast h.w5 x hx hB
  exact (contDiffAt_zeta (reg_zetaReg h hB) 4).mul (contDiffAt_deriv_of_succ (by exact_mod_cast h5))

/-- Jets of `w` of order `≤ 5` are bounded on `[0, 60]` off `B`. -/
theorem reg_w_jet_bound (h : EIReg D B w) (j : ℕ) (hj : j ≤ 5) :
    ∃ G : ℝ, ∀ x ∈ Icc (0 : ℝ) 60, x ∉ B → |iteratedDeriv j w x| ≤ G := by
  rcases Nat.lt_or_ge j 5 with hj4 | hj5
  · have hc : ContinuousOn (iteratedDeriv j w) (Icc 0 60) :=
      continuousOn_iteratedDeriv_of_forall (n := 4)
        (fun x hx => reg_cd4 h ⟨by linarith [hx.1], by linarith [hx.2]⟩) (by omega)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact ⟨M, fun x hx _ => by simpa [Real.norm_eq_abs] using hM x hx⟩
  · obtain rfl : j = 5 := le_antisymm hj hj5
    obtain ⟨M, hM⟩ := h.w5b
    exact ⟨M, hM⟩

/-- `v⁗` is bounded on `[10.25, 60]` off `B`. -/
theorem reg_v4_bound (h : EIReg D B w) :
    ∃ K : ℝ, ∀ x ∈ Icc xIR0 xOR1, x ∉ B → |iteratedDeriv 4 (vOf w) x| ≤ K := by
  choose Z hZ using zeta_jet_bound
  have hG : ∀ j : ℕ, ∃ G : ℝ, j ≤ 5 → ∀ x ∈ Icc (0 : ℝ) 60, x ∉ B → |iteratedDeriv j w x| ≤ G := by
    intro j
    by_cases hj : j ≤ 5
    · obtain ⟨G, hG⟩ := reg_w_jet_bound h j hj; exact ⟨G, fun _ => hG⟩
    · exact ⟨0, fun h' => absurd h' hj⟩
  choose G hG using hG
  refine ⟨∑ i ∈ Finset.range (4 + 1), ((4 : ℕ).choose i : ℝ) * Z i * G (4 - i + 1), fun x hx hB => ?_⟩
  have hx' : x ∈ Ioo (-1 : ℝ) 61 := ⟨by unfold xIR0 at hx; linarith [hx.1], by unfold xOR1 at hx; linarith [hx.2]⟩
  have hx0 : x ∈ Icc (0 : ℝ) 60 := ⟨by unfold xIR0 at hx; linarith [hx.1], by unfold xOR1 at hx; linarith [hx.2]⟩
  have h5 : ContDiffAt ℝ (4 + 1 : ℕ) w x := by exact_mod_cast h.w5 x hx' hB
  rw [vOf_eq]
  refine abs_iteratedDeriv_mul_le_of_bounds (contDiffAt_zeta (reg_zetaReg h hB) 4)
    (contDiffAt_deriv_of_succ (by exact_mod_cast h5)) Z (fun i => G (i + 1))
    (fun i _ => hZ i x (reg_zetaReg h hB)) (fun i hi => ?_)
  rw [← iteratedDeriv_succ']
  exact hG (i + 1) (by omega) x hx0 hB

/-- **`v ∈ Jet4([10.25, 60], B)`** (the class of `K6.Jet4`). -/
theorem reg_jet4_v (h : EIReg D B w) :
    Jet4 xIR0 xOR1 B (iteratedDeriv 0 (vOf w)) (iteratedDeriv 1 (vOf w)) (iteratedDeriv 2 (vOf w))
      (iteratedDeriv 3 (vOf w)) (iteratedDeriv 4 (vOf w)) := by
  have hI : ∀ x ∈ Icc xIR0 xOR1, x ∈ Ioo (-1 : ℝ) 61 := fun x hx =>
    ⟨by unfold xIR0 at hx; linarith [hx.1], by unfold xOR1 at hx; linarith [hx.2]⟩
  have hc : ∀ m ≤ 3, ContinuousOn (iteratedDeriv m (vOf w)) (Icc xIR0 xOR1) := fun m hm =>
    continuousOn_iteratedDeriv_of_forall (n := 3) (fun x hx => reg_v_cd3 h (hI x hx)) hm
  have hd : ∀ m < 3, ∀ x ∈ Ioo xIR0 xOR1, HasDerivAt (iteratedDeriv m (vOf w)) (iteratedDeriv (m + 1) (vOf w) x) x :=
    fun m hm x hx => hasDerivAt_iteratedDeriv_of_contDiffAt (reg_v_cd3 h (hI x (Ioo_subset_Icc_self hx))) hm
  obtain ⟨K, hK⟩ := reg_v4_bound h
  exact
    { c0 := hc 0 (by norm_num), c1 := hc 1 (by norm_num), c2 := hc 2 (by norm_num), c3 := hc 3 le_rfl
      d0 := hd 0 (by norm_num), d1 := hd 1 (by norm_num), d2 := hd 2 (by norm_num)
      d3 := fun x hx hB => hasDerivAt_iteratedDeriv_of_contDiffAt
        (reg_v_cd4 h (hI x (Ioo_subset_Icc_self hx)) hB) (by norm_num)
      i4 := intervalIntegrable_of_bdd_off (by norm_num [xIR0, xOR1]) (measurable_iteratedDeriv_succ _ 3) B hK }

/-- `W v⁗²` is integrable on `[10.25, 60]` (`V₄ < ∞`). -/
theorem reg_W_v4_sq (h : EIReg D B w) :
    IntervalIntegrable (fun x => wW x * iteratedDeriv 4 (vOf w) x ^ 2) volume xIR0 xOR1 := by
  obtain ⟨K, hK⟩ := reg_v4_bound h
  obtain ⟨Mw, hMw⟩ := (isCompact_Icc (a := xIR0) (b := xOR1)).exists_bound_of_continuousOn
    continuous_wW.continuousOn
  refine intervalIntegrable_of_bdd_off (M := Mw * K ^ 2) (by norm_num [xIR0, xOR1])
    (continuous_wW.measurable.mul ((measurable_iteratedDeriv_succ _ 3).pow_const 2)) B fun x hx hB => ?_
  have h1 : |wW x| ≤ Mw := by simpa [Real.norm_eq_abs] using hMw x hx
  have h2 := hK x hx hB
  rw [abs_mul, abs_pow]
  exact mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _) h2 2) (by positivity) ((abs_nonneg _).trans h1)

/-! ### Boundary values of `v` -/

theorem v_jet_zero_left (h : EIReg D B w) {k : ℕ} (hk : k ≤ 3) : iteratedDeriv k (vOf w) xIR0 = 0 := by
  have hx : xIR0 ∈ Ioo (-1 : ℝ) 61 := ⟨by norm_num [xIR0], by norm_num [xIR0]⟩
  have h4 : ContDiffAt ℝ (3 + 1 : ℕ) w xIR0 := reg_cd4 h hx
  rw [vOf_eq]
  exact iteratedDeriv_mul_eq_zero (contDiff_zeta.contDiffAt.of_le (by exact_mod_cast hk))
    ((contDiffAt_deriv_of_succ (by exact_mod_cast h4)).of_le (by exact_mod_cast hk))
    fun i hi => zeta_jet_zero_left (hi.trans hk)

theorem v_jet_zero_right (h : EIReg D B w) {k : ℕ} (hk : k ≤ 3) : iteratedDeriv k (vOf w) xOR1 = 0 := by
  have hx : xOR1 ∈ Ioo (-1 : ℝ) 61 := ⟨by norm_num [xOR1], by norm_num [xOR1]⟩
  have h4 : ContDiffAt ℝ (3 + 1 : ℕ) w xOR1 := reg_cd4 h hx
  rw [vOf_eq]
  exact iteratedDeriv_mul_eq_zero (contDiff_zeta.contDiffAt.of_le (by exact_mod_cast hk))
    ((contDiffAt_deriv_of_succ (by exact_mod_cast h4)).of_le (by exact_mod_cast hk))
    fun i hi => zeta_jet_zero_right (hi.trans hk)

/-! ### `w̃ = χ w` on `[0, x_{χ1}]` -/

section wt

variable (S : Shrinker)

theorem reg_wt_cd3 (h : EIReg D B w) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 61) : ContDiffAt ℝ 3 (wTilde S w) x := by
  rw [wTilde_eq]
  exact (contDiff_chi S).contDiffAt.mul ((reg_cd4 h hx).of_le (by norm_num))

theorem reg_wt_cd4 (h : EIReg D B w) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 61) (h0 : x ≠ S.xChi0)
    (h1 : x ≠ S.xChi1) : ContDiffAt ℝ 4 (wTilde S w) x := by
  rw [wTilde_eq]
  exact (contDiffAt_chi S h0 h1 4).mul (reg_cd4 h hx)

/-- `w̃⁗` is bounded on `[0, 60]` off `{x_{χ0}, x_{χ1}}`. -/
theorem reg_wt4_bound (h : EIReg D B w) :
    ∃ K : ℝ, ∀ x ∈ Icc (0 : ℝ) 60, x ≠ S.xChi0 → x ≠ S.xChi1 → |iteratedDeriv 4 (wTilde S w) x| ≤ K := by
  choose Z hZ using chi_jet_bound S
  have hG : ∀ j : ℕ, ∃ G : ℝ, j ≤ 4 → ∀ x ∈ Icc (0 : ℝ) 60, |iteratedDeriv j w x| ≤ G := by
    intro j
    by_cases hj : j ≤ 4
    · have hc : ContinuousOn (iteratedDeriv j w) (Icc 0 60) :=
        continuousOn_iteratedDeriv_of_forall (n := 4)
          (fun x hx => reg_cd4 h ⟨by linarith [hx.1], by linarith [hx.2]⟩) hj
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
      exact ⟨M, fun _ x hx => by simpa [Real.norm_eq_abs] using hM x hx⟩
    · exact ⟨0, fun h' => absurd h' hj⟩
  choose G hG using hG
  refine ⟨∑ i ∈ Finset.range (4 + 1), ((4 : ℕ).choose i : ℝ) * Z i * G (4 - i), fun x hx h0 h1 => ?_⟩
  have hx' : x ∈ Ioo (-1 : ℝ) 61 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [wTilde_eq]
  exact abs_iteratedDeriv_mul_le_of_bounds (contDiffAt_chi S h0 h1 4) (reg_cd4 h hx') Z G
    (fun i _ => hZ i x h0 h1) (fun i hi => hG i hi x hx)

theorem wt_jet_zero_right (h : EIReg D B w) (hσ : -2.25 ≤ S.sigmaTip) (hσ' : S.sigmaTip ≤ -2.249) {k : ℕ}
    (hk : k ≤ 3) : iteratedDeriv k (wTilde S w) S.xChi1 = 0 := by
  have hx : S.xChi1 ∈ Ioo (-1 : ℝ) 61 := ⟨by unfold Shrinker.xChi1; linarith, by unfold Shrinker.xChi1; linarith⟩
  rw [wTilde_eq]
  exact iteratedDeriv_mul_eq_zero ((contDiff_chi S).contDiffAt.of_le (by exact_mod_cast hk))
    ((reg_cd4 h hx).of_le (by exact_mod_cast (hk.trans (by norm_num))))
    fun i hi => chi_jet_zero_right S (hi.trans hk)

theorem wt_jet_zero_left (h : EIReg D B w) (hσ' : S.sigmaTip ≤ -2.249) :
    iteratedDeriv 1 (wTilde S w) 0 = 0 ∧ iteratedDeriv 3 (wTilde S w) 0 = 0 := by
  have h0 : (0 : ℝ) < S.xChi0 := by unfold Shrinker.xChi0; linarith
  rw [iteratedDeriv_wTilde_of_lt S w h0, iteratedDeriv_wTilde_of_lt S w h0, iteratedDeriv_one]
  exact h.even

end wt

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.EI.reg_jet4_v' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reg_jet4_v
/-- info: 'CWFlow.Hairclip.EI.reg_W_v4_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reg_W_v4_sq
/-- info: 'CWFlow.Hairclip.EI.reg_wt4_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reg_wt4_bound
/-- info: 'CWFlow.Hairclip.EI.wt_jet_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wt_jet_zero_right

end CWFlow.Hairclip.EI
