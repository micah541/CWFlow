import CWFlow.Hairclip.EI2.T5Prim

/-!
# WP-21c: `T₅` on `Z₁` at level 2 (`ei:133`; `rhs_iv.py:170–174`, `NZ`)

`⟨D₂v, ζN_low′⟩_{W,Z₁} ≤ Σ_Z𝒟_V`. On `Z₁ = [16.25, 57]`: `ζ = 1`, `g^{(j)} = v^{(j)}` (`w′ = v`, `w″ = v′`, `w‴ = v″`,
`w⁗ = v‴`); off `B`, `N_low′` is the 12-monomial form (`hasDerivAt_NlowD`); the coefficients are bounded by the far
tables `max(X^{ZA}, X^{ZB})` at the box point `(w, w′)` (boxes (B-c), (B-d)), `|g′| ≤ s_Z` (`sups_tier3`), `D(d₀₀₀)` by
`A₁|g′| + B₀|w| + B₁|g|` (`abs_E0c_le`, the `B₀` sup the Hardy step function of `hd_B0`), `g″²` by (I8) with the global
`s_G`. Each monomial is one summand of `pairD2_sumE`.
-/

open Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EI2

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.Toolkit

section

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : EIC} {α : ℝ} {w : ℝ → ℝ} {P : EISup}

theorem v3_Z1 (hr : EIReg D B w) {x : ℝ} (hx : x ∈ Icc xIR1 xOR0) :
    iteratedDeriv 3 (vOf w) x = iteratedDeriv 4 w x := by
  have hO : x ∈ Ioo (-1 : ℝ) 61 := ⟨by have := hx.1; norm_num [xIR1] at this; linarith,
    by have := hx.2; norm_num [xOR0] at this; linarith⟩
  rw [EIJoin.v3_formula hr hO]
  have z1 : iteratedDeriv 1 zeta x = 0 := EI.zj_Z1 le_rfl (by norm_num) hx
  have z2 : iteratedDeriv 2 zeta x = 0 := EI.zj_Z1 (by norm_num) (by norm_num) hx
  have z3 : iteratedDeriv 3 zeta x = 0 := EI.zj_Z1 (by norm_num) le_rfl hx
  rw [z1, z2, z3, EI.zeta_Z1' hx]; ring

/-- The far zone sup `max(X^{ZA}, X^{ZB})` bounds `X` on `[16.25, 60]` (off `B`). -/
theorem zoneF {y cA cB : ℝ} {x : ℝ} (hA : x ∈ Icc xIR1 34.25 → y ≤ cA)
    (hB : x ∈ Icc 34.25 xOR1 → y ≤ cB) (hx : x ∈ Icc xIR1 xOR1) : y ≤ max cA cB := by
  rcases le_total x 34.25 with h | h
  · exact (hA ⟨hx.1, h⟩).trans (le_max_left _ _)
  · exact (hB ⟨h, hx.2⟩).trans (le_max_right _ _)

theorem mem_A {x : ℝ} (h : x ∈ Icc xIR1 34.25) : x ∈ Icc xIR1 xOR1 := ⟨h.1, h.2.trans (by norm_num [xOR1])⟩
theorem mem_B {x : ℝ} (h : x ∈ Icc (34.25 : ℝ) xOR1) : x ∈ Icc xIR1 xOR1 :=
  ⟨(by norm_num [xIR1] : xIR1 ≤ 34.25).trans h.1, h.2⟩

/-- The far-table bounds of a coefficient at the box point `(w, w′)`. -/
theorem far3 (hT : NumEIT S D B C) (hb : EIBox S α w) (F : Coef9) {cA cAa cAb cB cBa cBb : ℝ}
    (fA : ∀ x ∈ Icc xIR1 34.25, ∀ α ω0 ω1 : ℝ, BoxF x α ω0 ω1 → |atB S D F α x ω0 ω1| ≤ cA)
    (fAa : ∀ x ∈ Icc xIR1 34.25, ∀ α ω0 ω1 : ℝ, BoxF x α ω0 ω1 → |atBa S D F α x ω0 ω1| ≤ cAa)
    (fAb : ∀ x ∈ Icc xIR1 34.25, ∀ α ω0 ω1 : ℝ, BoxF x α ω0 ω1 → |atBb S D F α x ω0 ω1| ≤ cAb)
    (fB : ∀ x ∈ Icc 34.25 xOR1, ∀ α ω0 ω1 : ℝ, BoxF x α ω0 ω1 → |atB S D F α x ω0 ω1| ≤ cB)
    (fBa : ∀ x ∈ Icc 34.25 xOR1, ∀ α ω0 ω1 : ℝ, BoxF x α ω0 ω1 → |atBa S D F α x ω0 ω1| ≤ cBa)
    (fBb : ∀ x ∈ Icc 34.25 xOR1, ∀ α ω0 ω1 : ℝ, BoxF x α ω0 ω1 → |atBb S D F α x ω0 ω1| ≤ cBb)
    {x : ℝ} (hx : x ∈ Icc xIR1 xOR1) :
    |atB S D F α x (w x) (deriv w x)| ≤ max cA cB ∧ |atBa S D F α x (w x) (deriv w x)| ≤ max cAa cBa ∧
      |atBb S D F α x (w x) (deriv w x)| ≤ max cAb cBb :=
  ⟨zoneF (fun h => fA x h α _ _ (EIMod.boxF_of hb (mem_A h))) (fun h => fB x h α _ _ (EIMod.boxF_of hb (mem_B h))) hx,
   zoneF (fun h => fAa x h α _ _ (EIMod.boxF_of hb (mem_A h))) (fun h => fBa x h α _ _ (EIMod.boxF_of hb (mem_B h))) hx,
   zoneF (fun h => fAb x h α _ _ (EIMod.boxF_of hb (mem_A h))) (fun h => fBb x h α _ _ (EIMod.boxF_of hb (mem_B h))) hx⟩

/-- The `Z₁` majorants (`Fin 13`), in the order of `EIS.SigmaZ`'s monomials. -/
def GZ (S : Shrinker) (C : EIC) (P : EISup) (w f : ℝ → ℝ) : Fin 13 → ℝ → ℝ :=
  ![fun x => max C.ZA_d010 C.ZB_d010 * |iteratedDeriv 3 (vOf w) x|,
    fun x => (max C.ZA_d010_a C.ZB_d010_a + max C.ZA_d010_b C.ZB_d010_b * sZ C P + max C.ZA_d100 C.ZB_d100)
      * |iteratedDeriv 2 (vOf w) x|,
    fun x => (max C.ZA_d100_a C.ZB_d100_a + max C.ZA_d100_b C.ZB_d100_b * sZ C P) * |iteratedDeriv 1 (vOf w) x|,
    fun x => 2 * max C.ZA_d200 C.ZB_d200 * sZ C P * |iteratedDeriv 2 (vOf w) x|,
    fun x => (max C.ZA_d200_a C.ZB_d200_a + max C.ZA_d200_b C.ZB_d200_b * sZ C P) * sZ C P
      * |iteratedDeriv 1 (vOf w) x|,
    fun x => (max C.ZA_d110_a C.ZB_d110_a + max C.ZA_d110_b C.ZB_d110_b * sZ C P) * sZ C P
      * |iteratedDeriv 2 (vOf w) x|,
    fun x => 3 * max C.ZA_d300 C.ZB_d300 * sZ C P ^ 2 * |iteratedDeriv 2 (vOf w) x|,
    fun x => (max C.ZA_d300_a C.ZB_d300_a + max C.ZA_d300_b C.ZB_d300_b * sZ C P) * sZ C P ^ 2
      * |iteratedDeriv 1 (vOf w) x|,
    fun x => max C.ZA_A1 C.ZB_A1 * |iteratedDeriv 1 (vOf w) x|,
    fun x => |f x| * |w x|,
    fun x => max C.ZA_B1 C.ZB_B1 * |iteratedDeriv 0 (vOf w) x|,
    fun x => max C.ZA_d110 C.ZB_d110 * iteratedDeriv 2 (vOf w) x ^ 2,
    fun x => max C.ZA_d110 C.ZB_d110 * sZ C P * |iteratedDeriv 3 (vOf w) x|]

theorem t5Z1L2 (hW : NumEIW S C) (hT : NumEIT S D B C) (hA : EIArith C) (hσ0 : -2.25 ≤ S.sigmaTip)
    (hσ1 : S.sigmaTip ≤ -2.249) (hr : EIReg D B w) (hP : SupHyp w P) (hb : EIBox S α w) (hBe : BeBox C w) :
    ∫ x in xIR1..xOR0, wW x * D2v w x * (zeta x * deriv (NlowAt S D α w) x)
      ≤ DV C (normsOf S w) * SigmaZ C (normsOf S w) P := by
  have h1 := EIMod.xIR0_le_xIR1; have h2 := EIMod.xIR1_le_xOR0; have h3 := EIMod.xOR0_le_xOR1
  have hab := EIMod.xIR0_le_xOR1'
  have sZI : Icc xIR1 xOR0 ⊆ Icc xIR0 xOR1 := Icc_subset_Icc h1 h3
  have sZF : Icc xIR1 xOR0 ⊆ Icc xIR1 xOR1 := Icc_subset_Icc le_rfl h3
  have T3 := EI.sups_tier3 S D B C w P hW hr hP hBe
  obtain ⟨f, hf, ifW, ifP, hh, hH⟩ := hT.hd_B0
  have hkA := hA.2.2.2.1; have hkB := hA.2.2.2.2.1
  -- the pointwise bound
  have hpt : ∀ x ∈ Icc xIR1 xOR0, x ∉ B → |zeta x * deriv (NlowAt S D α w) x| ≤ ∑ k, GZ S C P w f k x := by
    intro x hx hB
    have hxI := sZI hx
    have hxF := sZF hx
    have hxo : x ∈ Ioo xIR0 xOR1 := ⟨lt_of_lt_of_le (by norm_num [xIR0, xIR1]) hx.1,
      lt_of_le_of_lt hx.2 (by norm_num [xOR0, xOR1])⟩
    have hal : 1 - S.k x * (u0d D α x 0 + w x) ≠ 0 := by
      have := EIMod.al_ne hT hA hb hxI; simpa [uOf, u0d] using this
    have hal0 : 1 - S.k x * u0d D α x 0 ≠ 0 := by
      have := EIMod.al0_ne (w := w) hT hA hb hxI; simpa [u0d] using this
    rw [(hasDerivAt_NlowD hr hxo hB hal hal0).deriv, EI.zeta_Z1' hx, one_mul]
    have b1 := far3 hT hb d010C hT.ZA_d010 hT.ZA_d010_a hT.ZA_d010_b hT.ZB_d010 hT.ZB_d010_a hT.ZB_d010_b hxF
    have b2 := far3 hT hb d100C hT.ZA_d100 hT.ZA_d100_a hT.ZA_d100_b hT.ZB_d100 hT.ZB_d100_a hT.ZB_d100_b hxF
    have b3 := far3 hT hb d200C hT.ZA_d200 hT.ZA_d200_a hT.ZA_d200_b hT.ZB_d200 hT.ZB_d200_a hT.ZB_d200_b hxF
    have b4 := far3 hT hb d110C hT.ZA_d110 hT.ZA_d110_a hT.ZA_d110_b hT.ZB_d110 hT.ZB_d110_a hT.ZB_d110_b hxF
    have b5 := far3 hT hb d300C hT.ZA_d300 hT.ZA_d300_a hT.ZA_d300_b hT.ZB_d300 hT.ZB_d300_a hT.ZB_d300_b hxF
    have bA : |atB S D A1C α x (w x) (deriv w x)| ≤ max C.ZA_A1 C.ZB_A1 :=
      zoneF (fun h => hT.ZA_A1 x h α _ _ (EIMod.boxF_of hb (mem_A h)))
        (fun h => hT.ZB_A1 x h α _ _ (EIMod.boxF_of hb (mem_B h))) hxF
    have bE : |E0c (S.k x) (S.m x) (S.p x) (S.q x) (u0d D α x 0) (u0d D α x 1) (u0d D α x 2) (u0d D α x 3)
        (u0d D α x 4) (u0d D α x 5) (w x) (deriv w x)| ≤ |f x| * |w x| + max C.ZA_B1 C.ZB_B1 * |deriv w x| := by
      refine abs_E0c_le (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
      · have hbox := EI.boxF_of_EIBox hb hxF hs (le_refl _)
        exact EI.one_sub_ne_of_atKU (zoneF
          (fun h => hT.ZA_kU x h α _ _ (EI.boxF_of_EIBox hb (mem_A h) hs (le_refl _)))
          (fun h => hT.ZB_kU x h α _ _ (EI.boxF_of_EIBox hb (mem_B h) hs (le_refl _))) hxF)
          (max_lt hkA hkB)
      · exact (hf x hx hB α _ _ (EI.boxF_of_EIBox hb hxF hs (le_refl _))).trans (le_abs_self _)
      · have h0 : |(0 : ℝ)| ≤ |w x| := by simp
        have := zoneF (y := |atB1 S D α x 0 s|)
          (fun h => hT.ZA_B1 x h hB α _ _ (EI.boxF_of_EIBox hb (mem_A h) (by simp) hs))
          (fun h => hT.ZB_B1 x h hB α _ _ (EI.boxF_of_EIBox hb (mem_B h) (by simp) hs)) hxF
        simpa [atB1] using this
    have hs := T3.1 x hx
    have core := abs_NlowD_core (w3 := iteratedDeriv 3 w x) (w4 := iteratedDeriv 4 w x) b1.1 b1.2.1 b1.2.2
      b2.1 b2.2.1 b2.2.2 b3.1 b3.2.1 b3.2.2 b4.1 b4.2.1 b4.2.2 b5.1 b5.2.1 b5.2.2 bA bE hs
    obtain ⟨e1, e2, e3⟩ := EI.v_Z1 hr hx
    have e4 := v3_Z1 hr hx
    simp only [GZ, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero,
      iteratedDeriv_one, iteratedDeriv_zero]
    rw [e1, e2, e3, e4]
    have hd4 : |iteratedDeriv 3 w x| * |iteratedDeriv 3 w x| = iteratedDeriv 3 w x ^ 2 := by
      rw [← abs_mul, abs_mul_self, sq]
    have hd5 : max C.ZA_d110 C.ZB_d110 * (|iteratedDeriv 2 w x| * |iteratedDeriv 4 w x|)
        ≤ max C.ZA_d110 C.ZB_d110 * (sZ C P * |iteratedDeriv 4 w x|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (abs_nonneg _)) ((abs_nonneg _).trans b4.1)
    have hd4' : max C.ZA_d110 C.ZB_d110 * (|iteratedDeriv 3 w x| * |iteratedDeriv 3 w x|)
        = max C.ZA_d110 C.ZB_d110 * iteratedDeriv 3 w x ^ 2 := by rw [hd4]
    unfold NlowD
    linarith [core, hd4', hd5]
  -- signs of the constants
  have hx1F : xIR1 ∈ Icc xIR1 xOR1 := ⟨le_rfl, by norm_num [xIR1, xOR1]⟩
  have hx1Z : xIR1 ∈ Icc xIR1 xOR0 := ⟨le_rfl, h2⟩
  have n1 := far3 hT hb d010C hT.ZA_d010 hT.ZA_d010_a hT.ZA_d010_b hT.ZB_d010 hT.ZB_d010_a hT.ZB_d010_b hx1F
  have n2 := far3 hT hb d100C hT.ZA_d100 hT.ZA_d100_a hT.ZA_d100_b hT.ZB_d100 hT.ZB_d100_a hT.ZB_d100_b hx1F
  have n3 := far3 hT hb d200C hT.ZA_d200 hT.ZA_d200_a hT.ZA_d200_b hT.ZB_d200 hT.ZB_d200_a hT.ZB_d200_b hx1F
  have n4 := far3 hT hb d110C hT.ZA_d110 hT.ZA_d110_a hT.ZA_d110_b hT.ZB_d110 hT.ZB_d110_a hT.ZB_d110_b hx1F
  have n5 := far3 hT hb d300C hT.ZA_d300 hT.ZA_d300_a hT.ZA_d300_b hT.ZB_d300 hT.ZB_d300_a hT.ZB_d300_b hx1F
  have p1 := (abs_nonneg _).trans n1.1; have p1a := (abs_nonneg _).trans n1.2.1; have p1b := (abs_nonneg _).trans n1.2.2
  have p2 := (abs_nonneg _).trans n2.1; have p2a := (abs_nonneg _).trans n2.2.1; have p2b := (abs_nonneg _).trans n2.2.2
  have p3 := (abs_nonneg _).trans n3.1; have p3a := (abs_nonneg _).trans n3.2.1; have p3b := (abs_nonneg _).trans n3.2.2
  have p4 := (abs_nonneg _).trans n4.1; have p4a := (abs_nonneg _).trans n4.2.1; have p4b := (abs_nonneg _).trans n4.2.2
  have p5 := (abs_nonneg _).trans n5.1; have p5a := (abs_nonneg _).trans n5.2.1; have p5b := (abs_nonneg _).trans n5.2.2
  have pA : 0 ≤ max C.ZA_A1 C.ZB_A1 := (abs_nonneg _).trans (zoneF
    (fun h => hT.ZA_A1 xIR1 h α _ _ (EIMod.boxF_of hb (mem_A h)))
    (fun h => hT.ZB_A1 xIR1 h α _ _ (EIMod.boxF_of hb (mem_B h))) hx1F)
  obtain ⟨y, hyI, hyB⟩ : (Icc xIR1 (34.25 : ℝ) \ (B : Set ℝ)).Nonempty :=
    ((Set.Icc_infinite (by norm_num [xIR1])).diff B.finite_toSet).nonempty
  have pB : 0 ≤ max C.ZA_B1 C.ZB_B1 :=
    le_max_of_le_left ((abs_nonneg _).trans (hT.ZA_B1 y hyI hyB α 0 0 (EI.boxF_zero hb.Ba)))
  have psZ : 0 ≤ sZ C P := (abs_nonneg _).trans (T3.1 xIR1 hx1Z)
  have psG : 0 ≤ sG C P := (abs_nonneg _).trans (T3.2.2.2.1 xIR0 ⟨le_rfl, hab⟩)
  have hx0 : xIR0 ∈ Icc xIR0 xOR1 := ⟨le_rfl, hab⟩
  have pPS : 0 ≤ C.PSI1 := (dpsi_bounds hW hx0).1.trans (dpsi_bounds hW hx0).2
  -- integrability and nonnegativity of the majorants
  have hv := EI.reg_jet4_v hr
  have cv : ∀ j ≤ 3, ContinuousOn (iteratedDeriv j (vOf w)) (Icc xIR1 xOR0) := fun j hj =>
    (cont_vj hr hj).mono sZI
  have cv0 : ContinuousOn (vOf w) (Icc xIR1 xOR0) := by simpa using cv 0 (by norm_num)
  have cw : ContinuousOn w (Icc xIR1 xOR0) := (EIMod.cOw (EIMod.w_contOn hr)).mono sZI
  have cW := continuous_wW.continuousOn (s := Icc xIR1 xOR0)
  have c1 := cv 1 (by norm_num); have c2 := cv 2 (by norm_num); have c3 := cv 3 le_rfl
  have c0' := cv 0 (by norm_num)
  have hGii : ∀ k, IntervalIntegrable (fun x => wW x * GZ S C P w f k x ^ 2) volume xIR1 xOR0 := by
    intro k
    fin_cases k
    all_goals simp only [GZ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
    all_goals first
      | exact ii_W_sq_of_continuousOn h2 cW (by fun_prop)
      | (have := ifW.continuousOn_mul (g := fun x => w x ^ 2) (by rw [uIcc_of_le h2]; fun_prop)
         convert this using 1; funext x; rw [mul_pow, sq_abs, sq_abs]; ring)
  have hG0 : ∀ k, ∀ x ∈ Icc xIR1 xOR0, 0 ≤ GZ S C P w f k x := by
    intro k x _
    fin_cases k
    all_goals simp only [GZ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
    all_goals positivity
  have main := pairD2_sumE hW hA hr h1 h2 h3 (GZ S C P w f) B hGii hG0 hpt
  -- the norms
  have hW0 : ∀ x ∈ Icc xIR1 xOR0, 0 ≤ wW x := fun x _ => (wW_pos x).le
  have zV : ∀ j ≤ 3, wl2 wW xIR1 xOR0 (iteratedDeriv j (vOf w)) ≤ wl2 wW xIR0 xOR1 (iteratedDeriv j (vOf w)) :=
    fun j hj => wl2_mono_interval h1 h2 h3 EI.wW_nonneg'
      (ii_W_sq_of_continuousOn hab continuous_wW.continuousOn (cont_vj hr hj))
  have z0 := zV 0 (by norm_num); have z1 := zV 1 (by norm_num); have z2 := zV 2 (by norm_num)
  have z3 := zV 3 le_rfl
  simp only [iteratedDeriv_zero] at z0
  -- Hardy for `|f||w|`
  have hHardy : wl2 wW xIR1 xOR0 (fun x => |f x| * |w x|) ≤ C.hB0 * P.sw16 + C.HB0 * (normsOf S w).V0 := by
    have hhB := hA.2.2.2.2.2.2.2.1; have hHB := hA.2.2.2.2.2.2.2.2.1
    have hH0 := wl2_le_hardy (W := wW) (w := w) (g := deriv w) (A := fun x => |f x|)
      (F := fun x => |f x| * |w x|) h2 (fun t _ => wW_pos t) cW cw
      ((EIMod.w1_contOn hr).mono (sZI.trans EIMod.Icc_sub_Ow))
      (fun t ht => EIMod.w_hasDerivAt hr (EIMod.Icc_sub_Ow (sZI (Ioo_subset_Icc_self ht))))
      (fun t _ => abs_nonneg _) (fun t _ => by rw [abs_mul, abs_abs, abs_abs])
      (by simpa only [sq_abs] using ifW) (hGii 9) hhB hHB
      (by simpa only [sq_abs] using hh)
      (by
        have eΦ : ∀ t, hardyPhi wW xIR1 t = PhiH t := fun t => by simp [hardyPhi, PhiH, one_div]
        simpa only [sq_abs, eΦ] using hH)
    have hgv : wl2 wW xIR1 xOR0 (deriv w) = wl2 wW xIR1 xOR0 (vOf w) := by
      unfold wl2
      congr 1
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le h2] at hx
      simp only [(EI.v_Z1 hr hx).1]
    rw [hgv] at hH0
    refine hH0.trans (add_le_add (mul_le_mul_of_nonneg_left hP.sw16 hhB) (mul_le_mul_of_nonneg_left ?_ hHB))
    rw [EIMod.V0_eq]; exact z0
  -- (I8)
  have hI8 : wl2 wW xIR1 xOR0 (fun x => iteratedDeriv 2 (vOf w) x ^ 2)
      ≤ sG C P * (3 * (normsOf S w).V3 + C.PSI1 * (normsOf S w).V2) := by
    have h8 := I8 hab (wJet4_wW xIR0 xOR1).toWJet2 hv.c1 hv.c2 hv.c3 hv.d1 hv.d2
      (EI.v_jet_zero_left hr (by norm_num)) (EI.v_jet_zero_right hr (by norm_num)) T3.2.2.2.1
      (fun x hx => dpsi_bounds hW hx)
    refine le_trans ?_ h8
    exact wl2_mono_interval h1 h2 h3 EI.wW_nonneg'
      (ii_W_sq_of_continuousOn hab continuous_wW.continuousOn (hv.c2.pow 2))
  have hDV : 0 ≤ DV C (normsOf S w) := (wl2_nonneg _ _ _ _).trans (wl2_D2v_le hW hA hr)
  refine main.trans (mul_le_mul_of_nonneg_left ?_ hDV)
  have hW1 : ∀ x ∈ Icc xIR1 xOR0, 0 ≤ wW x := fun x _ => (wW_pos x).le
  have cl : ∀ {c : ℝ} {g : ℝ → ℝ} {V : ℝ}, 0 ≤ c → wl2 wW xIR1 xOR0 g ≤ V →
      wl2 wW xIR1 xOR0 (fun x => c * |g x|) ≤ c * V := fun hc h => by
    rw [EI.wl2_cabs hc]; exact mul_le_mul_of_nonneg_left h hc
  have m0 := cl p1 z3
  have m1 := cl (by positivity : (0:ℝ) ≤ max C.ZA_d010_a C.ZB_d010_a + max C.ZA_d010_b C.ZB_d010_b * sZ C P
    + max C.ZA_d100 C.ZB_d100) z2
  have m2 := cl (by positivity : (0:ℝ) ≤ max C.ZA_d100_a C.ZB_d100_a + max C.ZA_d100_b C.ZB_d100_b * sZ C P) z1
  have m3 := cl (by positivity : (0:ℝ) ≤ 2 * max C.ZA_d200 C.ZB_d200 * sZ C P) z2
  have m4 := cl (by positivity : (0:ℝ) ≤ (max C.ZA_d200_a C.ZB_d200_a + max C.ZA_d200_b C.ZB_d200_b * sZ C P)
    * sZ C P) z1
  have m5 := cl (by positivity : (0:ℝ) ≤ (max C.ZA_d110_a C.ZB_d110_a + max C.ZA_d110_b C.ZB_d110_b * sZ C P)
    * sZ C P) z2
  have m6 := cl (by positivity : (0:ℝ) ≤ 3 * max C.ZA_d300 C.ZB_d300 * sZ C P ^ 2) z2
  have m7 := cl (by positivity : (0:ℝ) ≤ (max C.ZA_d300_a C.ZB_d300_a + max C.ZA_d300_b C.ZB_d300_b * sZ C P)
    * sZ C P ^ 2) z1
  have m8 := cl pA z1
  have m10 := cl pB (zV 0 (by norm_num))
  have m12 := cl (by positivity : (0:ℝ) ≤ max C.ZA_d110 C.ZB_d110 * sZ C P) z3
  have m11 : wl2 wW xIR1 xOR0 (fun x => max C.ZA_d110 C.ZB_d110 * iteratedDeriv 2 (vOf w) x ^ 2)
      ≤ max C.ZA_d110 C.ZB_d110 * (sG C P * (3 * (normsOf S w).V3 + C.PSI1 * (normsOf S w).V2)) := by
    rw [wl2_const_mul, abs_of_nonneg p4]; exact mul_le_mul_of_nonneg_left hI8 p4
  simp only [GZ, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
  unfold SigmaZ
  rw [V3_eq, V2_eq', V1_eq', V0_eq'] at *
  linarith [m0, m1, m2, m3, m4, m5, m6, m7, m8, m10, m11, m12, hHardy]

end

end CWFlow.Hairclip.EI2
