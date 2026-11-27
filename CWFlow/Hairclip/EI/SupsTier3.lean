import CWFlow.Hairclip.EI.SupsDerived

/-!
# WP-21d, part 6: the tier-3 derived sups `s_Z, s_OR, s_{g1}, s_G, S_{1z}, S_{2z}`

`ei_lemma_v4c_v44.tex:42` (`EIS/Expr.lean` `sZ`, `sOR`, `sg1`, `sG`, `S1z`, `S2z`; `rhs_iv.py:130–137`), from the base
sups `P` (`SupHyp w P`), the input box (B-e) `BeBox C w` (`|w′| ≤ S^V_0`, `|y w″| ≤ S^V_1` on `[34.25, 60]`) and the
exact cutoff facts `sup_IR|ζ′| = 35/96`, `sup_OR|ζ′| = 35/48` (`ei:38`), `|ζ″| ≤ Z_{2i}` on IR (`NumEIW.Z2i`):

* `s_Z ≥ sup_{Z₁}|w″|` (`Z₁ = [16.25, 57]`: `w″ = v′` on `[16.25, 34.25]`, `|w″| ≤ S^V_1/y ≤ S^V_1/32` beyond);
* `s_OR ≥ sup_OR|v′|`, `v′ = ζ′w′ + ζw″`, `y ≥ 54.75` on OR;
* `s_{g1} ≥ sup_{[10.25,60]}|w″|`, `s_G ≥ sup_{[10.25,60]}|v′|`;
* `S_{1z} ≥ sup_IR|ζw″|`, `S_{2z} ≥ sup_IR|ζw‴|` (`ζw″ = v′ − ζ′w′`, `ζw‴ = v″ − 2ζ′w″ − ζ″w′`; `|v′|, |v″|` by the
  left-end Sobolev bound with `K_{W,IR} = 1/W(16.25)`, Toolkit `abs_le_left_K`).

These are new statements of this package (`sups_tier3`), not RC1-reviewed.
-/

open Set Filter Topology MeasureTheory

noncomputable section

namespace CWFlow.Hairclip.EI

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.EIS CWFlow.Hairclip.Toolkit

/-! ### `ζ′` exactly -/

theorem s7p1_bounds {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : 0 ≤ s7p1 u ∧ s7p1 u ≤ 35 / 16 := by
  have e : s7p1 u = 140 * (u * (1 - u)) ^ 3 := by unfold s7p1; ring
  have a0 : 0 ≤ u * (1 - u) := mul_nonneg h0 (by linarith)
  have a1 : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have := pow_le_pow_left₀ a0 a1 3
  rw [e]; constructor <;> [positivity; nlinarith]

theorem sm1_bounds (t : ℝ) : 0 ≤ sm1 t ∧ sm1 t ≤ 35 / 16 := by
  unfold sm1 LemmaO.clamp01
  exact s7p1_bounds (le_max_left _ _) (max_le zero_le_one (min_le_right _ _))

theorem sm1_of_one_le {t : ℝ} (h : 1 ≤ t) : sm1 t = 0 := by
  have : LemmaO.clamp01 t = 1 := by unfold LemmaO.clamp01; rw [min_eq_right h]; exact max_eq_right zero_le_one
  simp [sm1, this, s7p1]

theorem hasDerivAt_zeta (x : ℝ) :
    HasDerivAt zeta (sm1 ((x - xIR0) / 6) / 6 * smooth7 ((xOR1 - x) / 3)
      + smooth7 ((x - xIR0) / 6) * (-(sm1 ((xOR1 - x) / 3) / 3))) x := by
  have h1 : HasDerivAt (fun y => smooth7 ((y - xIR0) / 6)) (sm1 ((x - xIR0) / 6) * (1 / 6)) x :=
    (hasDerivAt_smooth7 _).comp x (((hasDerivAt_id x).sub_const xIR0).div_const 6 |>.congr_deriv (by simp))
  have h2 : HasDerivAt (fun y => smooth7 ((xOR1 - y) / 3)) (sm1 ((xOR1 - x) / 3) * (-1 / 3)) x :=
    (hasDerivAt_smooth7 _).comp x (((hasDerivAt_id x).const_sub xOR1).div_const 3 |>.congr_deriv (by simp))
  exact (h1.mul h2).congr_deriv (by ring)

theorem zeta1_IR {x : ℝ} (hx : x ∈ Icc xIR0 xIR1) : |iteratedDeriv 1 zeta x| ≤ 35 / 96 := by
  rw [iteratedDeriv_one, (hasDerivAt_zeta x).deriv]
  have e2 : smooth7 ((xOR1 - x) / 3) = 1 := smooth7_of_one_le (by unfold xOR1; unfold xIR1 at hx; linarith [hx.2])
  have e3 : sm1 ((xOR1 - x) / 3) = 0 := sm1_of_one_le (by unfold xOR1; unfold xIR1 at hx; linarith [hx.2])
  rw [e2, e3]
  obtain ⟨b0, b1⟩ := sm1_bounds ((x - xIR0) / 6)
  rw [abs_le]; constructor <;> nlinarith

theorem zeta1_OR {x : ℝ} (hx : x ∈ Icc xOR0 xOR1) : |iteratedDeriv 1 zeta x| ≤ 35 / 48 := by
  rw [iteratedDeriv_one, (hasDerivAt_zeta x).deriv]
  have e1 : smooth7 ((x - xIR0) / 6) = 1 := smooth7_of_one_le (by unfold xIR0; unfold xOR0 at hx; linarith [hx.1])
  have e3 : sm1 ((x - xIR0) / 6) = 0 := sm1_of_one_le (by unfold xIR0; unfold xOR0 at hx; linarith [hx.1])
  rw [e1, e3]
  obtain ⟨b0, b1⟩ := sm1_bounds ((xOR1 - x) / 3)
  rw [abs_le]; constructor <;> nlinarith

theorem zeta1_Z1 {x : ℝ} (hx : x ∈ Icc xIR1 xOR0) : iteratedDeriv 1 zeta x = 0 := by
  rw [iteratedDeriv_one, (hasDerivAt_zeta x).deriv]
  have e1 : sm1 ((x - xIR0) / 6) = 0 := sm1_of_one_le (by unfold xIR0; unfold xIR1 at hx; linarith [hx.1])
  have e3 : sm1 ((xOR1 - x) / 3) = 0 := sm1_of_one_le (by unfold xOR1; unfold xOR0 at hx; linarith [hx.2])
  rw [e1, e3]; ring

/-! ### `v′`, `v″` by Leibniz -/

section leib

variable {D : SlowData} {B : Finset ℝ} {w : ℝ → ℝ}

theorem v1_formula (h : EIReg D B w) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 61) :
    iteratedDeriv 1 (vOf w) x = zeta x * iteratedDeriv 2 w x + iteratedDeriv 1 zeta x * iteratedDeriv 1 w x := by
  have h4 : ContDiffAt ℝ (1 + 1 : ℕ) w x := (reg_cd4 h hx).of_le (by norm_num)
  rw [vOf_eq, iteratedDeriv_fun_mul (contDiff_zeta.contDiffAt.of_le (by norm_num))
    (contDiffAt_deriv_of_succ (by exact_mod_cast h4))]
  simp [Finset.sum_range_succ, ← iteratedDeriv_succ']

theorem v2_formula (h : EIReg D B w) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 61) :
    iteratedDeriv 2 (vOf w) x = zeta x * iteratedDeriv 3 w x + 2 * (iteratedDeriv 1 zeta x * iteratedDeriv 2 w x)
      + iteratedDeriv 2 zeta x * iteratedDeriv 1 w x := by
  have h4 : ContDiffAt ℝ (2 + 1 : ℕ) w x := (reg_cd4 h hx).of_le (by norm_num)
  rw [vOf_eq, iteratedDeriv_fun_mul (contDiff_zeta.contDiffAt.of_le (by norm_num))
    (contDiffAt_deriv_of_succ (by exact_mod_cast h4))]
  simp [Finset.sum_range_succ, ← iteratedDeriv_succ', Nat.choose]
  ring

end leib

/-! ### `|w″| ≤ S^V_1 / y` beyond `34.25` -/

theorem w2_far {C : EIC} {w : ℝ → ℝ} (hBe : BeBox C w) {x c : ℝ} (hx : x ∈ Icc (34.25 : ℝ) xOR1) (hc : 0 < c)
    (hcx : c ≤ yOf x) : |iteratedDeriv 2 w x| ≤ C.S1V / c := by
  have hb := (hBe x hx).2
  have hy : 0 < yOf x := hc.trans_le hcx
  rw [abs_mul, abs_of_pos hy] at hb
  rw [le_div_iff₀ hc]
  nlinarith [abs_nonneg (iteratedDeriv 2 w x)]

theorem S1V_nonneg {C : EIC} {w : ℝ → ℝ} (hBe : BeBox C w) : 0 ≤ C.S1V :=
  (abs_nonneg _).trans (hBe 34.25 ⟨le_rfl, by norm_num [xOR1]⟩).2

theorem S0V_nonneg {C : EIC} {w : ℝ → ℝ} (hBe : BeBox C w) : 0 ≤ C.S0V :=
  (abs_nonneg _).trans (hBe 34.25 ⟨le_rfl, by norm_num [xOR1]⟩).1

/-! ### The tier-3 sups -/

/-- **Tier-3 derived sups** (`ei:42`): under the base sups `SupHyp w P`, (B-e) and `EIReg`,
`s_Z ≥ sup_{Z₁}|w″|`, `s_OR ≥ sup_OR|v′|`, `s_{g1} ≥ sup|w″|`, `s_G ≥ sup|v′|` (on `[10.25, 60]`),
`S_{1z} ≥ sup_IR|ζw″|`, `S_{2z} ≥ sup_IR|ζw‴|`. -/
theorem sups_tier3 (S : Shrinker) (D : SlowData) (B : Finset ℝ) (C : EIC) (w : ℝ → ℝ) (P : EISup)
    (hN : NumEIW S C) (hreg : EIReg D B w) (hP : SupHyp w P) (hBe : BeBox C w) :
    (∀ x ∈ Icc xIR1 xOR0, |iteratedDeriv 2 w x| ≤ sZ C P) ∧
    (∀ x ∈ Icc xOR0 xOR1, |iteratedDeriv 1 (vOf w) x| ≤ sOR C) ∧
    (∀ x ∈ Icc xIR0 xOR1, |iteratedDeriv 2 w x| ≤ sg1 C P) ∧
    (∀ x ∈ Icc xIR0 xOR1, |iteratedDeriv 1 (vOf w) x| ≤ sG C P) ∧
    (∀ x ∈ Icc xIR0 xIR1, |zeta x * iteratedDeriv 2 w x| ≤ S1z C (normsOf S w) P) ∧
    (∀ x ∈ Icc xIR0 xIR1, |zeta x * iteratedDeriv 3 w x| ≤ S2z C (normsOf S w) P) := by
  have hS1V := S1V_nonneg hBe
  have hS0V := S0V_nonneg hBe
  have mI : ∀ x ∈ Icc xIR0 xOR1, x ∈ Ioo (-1 : ℝ) 61 := fun x hx =>
    ⟨by unfold xIR0 at hx; linarith [hx.1], by unfold xOR1 at hx; linarith [hx.2]⟩
  have hz0 := zeta_nonneg; have hz1 := zeta_le_one
  -- `s_Z`
  have hZ : ∀ x ∈ Icc xIR1 xOR0, |iteratedDeriv 2 w x| ≤ sZ C P := by
    intro x hx
    rcases le_total x 34.25 with hle | hge
    · have e := v1_formula hreg (mI x ⟨by unfold xIR0; unfold xIR1 at hx; linarith [hx.1],
        by unfold xOR1; unfold xOR0 at hx; linarith [hx.2]⟩)
      rw [zeta_Z1 ⟨by unfold xIR1 at hx; linarith [hx.1], by unfold xOR0 at hx; linarith [hx.2]⟩, zeta1_Z1 hx,
        iteratedDeriv_one] at e
      have := hP.sI2r x ⟨hx.1, hle⟩
      rw [e] at this
      exact le_max_of_le_left (by simpa using this)
    · refine le_max_of_le_right (w2_far hBe ⟨hge, by unfold xOR1; unfold xOR0 at hx; linarith [hx.2]⟩
        (by norm_num) ?_)
      unfold yOf yShift; linarith
  -- `s_OR`
  have hOR : ∀ x ∈ Icc xOR0 xOR1, |iteratedDeriv 1 (vOf w) x| ≤ sOR C := by
    intro x hx
    have hx34 : x ∈ Icc (34.25 : ℝ) xOR1 := ⟨by unfold xOR0 at hx; linarith [hx.1], hx.2⟩
    rw [v1_formula hreg (mI x ⟨by unfold xIR0; unfold xOR0 at hx; linarith [hx.1], hx.2⟩)]
    have a1 := w2_far hBe hx34 (c := 54.75) (by norm_num) (by unfold yOf yShift; unfold xOR0 at hx; linarith [hx.1])
    have a2 := zeta1_OR hx
    have a3 : |iteratedDeriv 1 w x| ≤ C.S0V := by simpa using (hBe x hx34).1
    have b1 : |zeta x * iteratedDeriv 2 w x| ≤ C.S1V / 54.75 := by
      rw [abs_mul, abs_of_nonneg (hz0 x)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hz1 x)).trans a1
    have b2 : |iteratedDeriv 1 zeta x * iteratedDeriv 1 w x| ≤ 35 / 48 * C.S0V := by
      rw [abs_mul]; exact mul_le_mul a2 a3 (abs_nonneg _) (by norm_num)
    unfold sOR
    exact (abs_add_le _ _).trans (add_le_add b1 b2)
  -- IR pieces
  have hIRv : ∀ x ∈ Icc xIR0 xIR1, |iteratedDeriv 1 (vOf w) x| ≤ P.S2r + 35 / 96 * P.S1r := by
    intro x hx
    rw [v1_formula hreg (mI x ⟨hx.1, by unfold xOR1; unfold xIR1 at hx; linarith [hx.2]⟩)]
    have b1 : |zeta x * iteratedDeriv 2 w x| ≤ P.S2r := by
      rw [abs_mul, abs_of_nonneg (hz0 x)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hz1 x)).trans (hP.S2r x hx)
    have b2 : |iteratedDeriv 1 zeta x * iteratedDeriv 1 w x| ≤ 35 / 96 * P.S1r := by
      rw [abs_mul]
      exact mul_le_mul (zeta1_IR hx) (by simpa using hP.S1r x hx) (abs_nonneg _) (by norm_num)
    exact (abs_add_le _ _).trans (add_le_add b1 b2)
  refine ⟨hZ, hOR, ?_, ?_, ?_, ?_⟩
  · -- `s_{g1}`
    intro x hx
    unfold sg1
    rcases le_total x xIR1 with h1 | h1
    · exact le_max_of_le_right (hP.S2r x ⟨hx.1, h1⟩)
    rcases le_total x xOR0 with h2 | h2
    · exact le_max_of_le_left (hZ x ⟨h1, h2⟩)
    · refine le_max_of_le_left ((w2_far hBe ⟨by unfold xOR0 at h2; linarith, hx.2⟩ (c := 32) (by norm_num)
        (by unfold yOf yShift; unfold xOR0 at h2; linarith)).trans (le_max_right _ _))
  · -- `s_G`
    intro x hx
    unfold sG
    rcases le_total x xIR1 with h1 | h1
    · exact le_max_of_le_right (hIRv x ⟨hx.1, h1⟩)
    rcases le_total x xOR0 with h2 | h2
    · refine le_max_of_le_left (le_max_of_le_left ?_)
      rw [v1_formula hreg (mI x hx), zeta_Z1 ⟨by unfold xIR1 at h1; linarith, by unfold xOR0 at h2; linarith⟩,
        zeta1_Z1 ⟨h1, h2⟩]
      simpa using hZ x ⟨h1, h2⟩
    · exact le_max_of_le_left (le_max_of_le_right (hOR x ⟨h2, hx.2⟩))
  · -- `S_{1z}`: `ζw″ = v′ − ζ′w′`
    intro x hx
    have hv := reg_jet4_v hreg
    have hK : 1 ≤ C.KWIR * wW x := by
      have h1 := one_le_kwir_mul_wW hx
      have h2 : kwir ≤ C.KWIR := by
        have := hN.KWIR
        rwa [wW_eq (by norm_num [xIR1]) (by norm_num [xIR1]), inv_inv, show (1 + xIR1 ^ 2) ^ 2 = kwir by
          norm_num [kwir, xIR1]] at this
      nlinarith [wW_pos x]
    have hx' : x ∈ Icc xIR0 xOR1 := ⟨hx.1, by unfold xOR1; unfold xIR1 at hx; linarith [hx.2]⟩
    have sob := abs_le_left_K (WJet2.toWJet1 (wJet4_wW xIR0 xOR1).toWJet2) hv.c1 hv.c2 hv.d1
      (v_jet_zero_left hreg (by norm_num)) (fun z hz => dpsi_nonneg (by unfold xIR0 at hz; linarith [hz.1])) hx' hK
    have e := v1_formula hreg (mI x hx')
    have b2 : |iteratedDeriv 1 zeta x * iteratedDeriv 1 w x| ≤ 35 / 96 * P.S1r := by
      rw [abs_mul]
      exact mul_le_mul (zeta1_IR hx) (by simpa using hP.S1r x hx) (abs_nonneg _) (by norm_num)
    have : zeta x * iteratedDeriv 2 w x = iteratedDeriv 1 (vOf w) x - iteratedDeriv 1 zeta x * iteratedDeriv 1 w x := by
      rw [e]; ring
    rw [this]
    refine (abs_sub _ _).trans (add_le_add (sob.trans (le_of_eq ?_)) b2)
    show √(2 * C.KWIR * (wl2 wW xIR0 xOR1 (iteratedDeriv 1 (vOf w)) * wl2 wW xIR0 xOR1 (iteratedDeriv 2 (vOf w))))
      = √(wl2 wW xIR0 xOR1 (iteratedDeriv 1 (vOf w)) * (2 * C.KWIR * wl2 wW xIR0 xOR1 (iteratedDeriv 2 (vOf w))))
    congr 1; ring
  · -- `S_{2z}`: `ζw‴ = v″ − 2ζ′w″ − ζ″w′`
    intro x hx
    have hv := reg_jet4_v hreg
    have hK : 1 ≤ C.KWIR * wW x := by
      have h1 := one_le_kwir_mul_wW hx
      have h2 : kwir ≤ C.KWIR := by
        have := hN.KWIR
        rwa [wW_eq (by norm_num [xIR1]) (by norm_num [xIR1]), inv_inv, show (1 + xIR1 ^ 2) ^ 2 = kwir by
          norm_num [kwir, xIR1]] at this
      nlinarith [wW_pos x]
    have hx' : x ∈ Icc xIR0 xOR1 := ⟨hx.1, by unfold xOR1; unfold xIR1 at hx; linarith [hx.2]⟩
    have sob := abs_le_left_K (WJet2.toWJet1 (wJet4_wW xIR0 xOR1).toWJet2) hv.c2 hv.c3 hv.d2
      (v_jet_zero_left hreg (by norm_num)) (fun z hz => dpsi_nonneg (by unfold xIR0 at hz; linarith [hz.1])) hx' hK
    have e := v2_formula hreg (mI x hx')
    have b2 : |2 * (iteratedDeriv 1 zeta x * iteratedDeriv 2 w x)| ≤ 2 * (35 / 96) * P.S2r := by
      rw [abs_mul, abs_mul, abs_two]
      nlinarith [mul_le_mul (zeta1_IR hx) (hP.S2r x hx) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 35 / 96)]
    have b3 : |iteratedDeriv 2 zeta x * iteratedDeriv 1 w x| ≤ C.Z2i * P.S1r := by
      rw [abs_mul]
      exact mul_le_mul (hN.Z2i x hx) (by simpa using hP.S1r x hx) (abs_nonneg _)
        ((abs_nonneg _).trans (hN.Z2i x hx))
    have : zeta x * iteratedDeriv 3 w x = iteratedDeriv 2 (vOf w) x - 2 * (iteratedDeriv 1 zeta x * iteratedDeriv 2 w x)
        - iteratedDeriv 2 zeta x * iteratedDeriv 1 w x := by
      rw [e]; ring
    rw [this]
    have s1 : √(2 * C.KWIR * (wl2 wW xIR0 xOR1 (iteratedDeriv 2 (vOf w)) * wl2 wW xIR0 xOR1 (iteratedDeriv 3 (vOf w))))
        = √((normsOf S w).V2 * (2 * C.KWIR * (normsOf S w).V3)) := by
      show _ = √(wl2 wW xIR0 xOR1 (iteratedDeriv 2 (vOf w)) * (2 * C.KWIR * wl2 wW xIR0 xOR1 (iteratedDeriv 3 (vOf w))))
      congr 1; ring
    have t1 := abs_sub (iteratedDeriv 2 (vOf w) x - 2 * (iteratedDeriv 1 zeta x * iteratedDeriv 2 w x))
      (iteratedDeriv 2 zeta x * iteratedDeriv 1 w x)
    have t2 := abs_sub (iteratedDeriv 2 (vOf w) x) (2 * (iteratedDeriv 1 zeta x * iteratedDeriv 2 w x))
    unfold S2z
    rw [← s1]
    linarith

/-- info: 'CWFlow.Hairclip.EI.sups_tier3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sups_tier3

end CWFlow.Hairclip.EI
