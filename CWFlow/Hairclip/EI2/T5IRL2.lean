import CWFlow.Hairclip.EI2.T5Z1L2

/-!
# WP-21c: `T₅` on IR at level 2 (`ei:134`; `rhs_iv.py:175–179`, `R5`)

`⟨D₂v, ζN_low′⟩_{W,IR} ≤ r_{Wρ}R₅𝒟_V`. On IR the coefficients are bounded by the IR tables at the box point `(w, w′)`
(box (B-b)), `|w″| ≤ S_{2r}` (`SupHyp.S2r`), `D(d₀₀₀)` by `A₁|w″| + B₀|w| + B₁|w′|`; the monomial `d₁₁₀ζ(w‴² + w″w⁗)`
by `d₁₁₀(S_{2z}|w‴| + S_{1z}|w⁗|)` with `S_{1z} ≥ sup|ζw″|`, `S_{2z} ≥ sup|ζw‴|` (`sups_tier3`); all other monomials with
`ζ ≤ 1`. Then `√W|ζN_low′| ≤ √ρ r_{Wρ}G` and `‖G‖_{ρ,IR} ≤ R₅` by the shape norms `A, W₁, B, W₃, D₄`.
-/

open Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.EI2

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.Toolkit

section

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : EIC} {α : ℝ} {w : ℝ → ℝ} {P : EISup}

/-- The IR coefficient constants of `R₅`, with the functions they multiply. -/
def cIR (C : EIC) (P : EISup) (N : EINorms) : Fin 13 → ℝ :=
  ![C.IR_d010, C.IR_d010_a + C.IR_d010_b * P.S2r + C.IR_d100, C.IR_d100_a + C.IR_d100_b * P.S2r,
    2 * C.IR_d200 * P.S2r, (C.IR_d200_a + C.IR_d200_b * P.S2r) * P.S2r,
    (C.IR_d110_a + C.IR_d110_b * P.S2r) * P.S2r, 3 * C.IR_d300 * P.S2r ^ 2,
    (C.IR_d300_a + C.IR_d300_b * P.S2r) * P.S2r ^ 2, C.IR_A1, C.IR_B0, C.IR_B1,
    C.IR_d110 * S2z C N P, C.IR_d110 * S1z C N P]

def fIR (w : ℝ → ℝ) : Fin 13 → ℝ → ℝ :=
  ![iteratedDeriv 4 w, iteratedDeriv 3 w, iteratedDeriv 2 w, iteratedDeriv 3 w, iteratedDeriv 2 w,
    iteratedDeriv 3 w, iteratedDeriv 3 w, iteratedDeriv 2 w, iteratedDeriv 2 w, iteratedDeriv 0 w, iteratedDeriv 1 w,
    iteratedDeriv 3 w, iteratedDeriv 4 w]

theorem t5IRL2 (hW : NumEIW S C) (hT : NumEIT S D B C) (hA : EIArith C) (hσ0 : -2.25 ≤ S.sigmaTip)
    (hσ1 : S.sigmaTip ≤ -2.249) (hr : EIReg D B w) (hP : SupHyp w P) (hb : EIBox S α w) (hBe : BeBox C w) :
    ∫ x in xIR0..xIR1, wW x * D2v w x * (zeta x * deriv (NlowAt S D α w) x)
      ≤ DV C (normsOf S w) * (C.RWR * R5 C (normsOf S w) P) := by
  have h1 := EIMod.xIR0_le_xIR1
  have hab := EIMod.xIR0_le_xOR1'
  have sIR : Icc xIR0 xIR1 ⊆ Icc xIR0 xOR1 := Icc_subset_Icc le_rfl (by norm_num [xIR1, xOR1])
  have T3 := EI.sups_tier3 S D B C w P hW hr hP hBe
  have hkU := hA.2.1
  set G : ℝ → ℝ := fun x => C.IR_d010 * |iteratedDeriv 4 w x| + (C.IR_d010_a + C.IR_d010_b * P.S2r + C.IR_d100)
        * |iteratedDeriv 3 w x| + (C.IR_d100_a + C.IR_d100_b * P.S2r) * |iteratedDeriv 2 w x|
        + 2 * C.IR_d200 * P.S2r * |iteratedDeriv 3 w x| + (C.IR_d200_a + C.IR_d200_b * P.S2r) * P.S2r
        * |iteratedDeriv 2 w x| + (C.IR_d110_a + C.IR_d110_b * P.S2r) * P.S2r * |iteratedDeriv 3 w x|
        + 3 * C.IR_d300 * P.S2r ^ 2 * |iteratedDeriv 3 w x|
        + (C.IR_d300_a + C.IR_d300_b * P.S2r) * P.S2r ^ 2 * |iteratedDeriv 2 w x|
        + C.IR_A1 * |iteratedDeriv 2 w x| + (C.IR_B0 * |w x| + C.IR_B1 * |deriv w x|)
        + C.IR_d110 * (S2z C (normsOf S w) P * |iteratedDeriv 3 w x| + S1z C (normsOf S w) P * |iteratedDeriv 4 w x|)
    with hG
  -- the pointwise bound
  have hpt : ∀ x ∈ Icc xIR0 xIR1, x ∉ B → |zeta x * deriv (NlowAt S D α w) x| ≤ G x := by
    intro x hx hB
    have hxI := sIR hx
    have hx0 : x ≠ xIR0 := fun h => hB (h ▸ hr.zB.1)
    have hxo : x ∈ Ioo xIR0 xOR1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0),
      lt_of_le_of_lt hx.2 (by norm_num [xIR1, xOR1])⟩
    have hal : 1 - S.k x * (u0d D α x 0 + w x) ≠ 0 := by
      have := EIMod.al_ne hT hA hb hxI; simpa [uOf, u0d] using this
    have hal0 : 1 - S.k x * u0d D α x 0 ≠ 0 := by
      have := EIMod.al0_ne (w := w) hT hA hb hxI; simpa [u0d] using this
    rw [(hasDerivAt_NlowD hr hxo hB hal hal0).deriv]
    have bx := EIMod.boxIR_of hb hx
    have bE : |E0c (S.k x) (S.m x) (S.p x) (S.q x) (u0d D α x 0) (u0d D α x 1) (u0d D α x 2) (u0d D α x 3)
        (u0d D α x 4) (u0d D α x 5) (w x) (deriv w x)| ≤ C.IR_B0 * |w x| + C.IR_B1 * |deriv w x| := by
      refine abs_E0c_le (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
      · exact EI.one_sub_ne_of_atKU (hT.IR_kU x hx α s (deriv w x) (EI.boxIR_of_le bx hs le_rfl)) hkU
      · exact hT.IR_B0 x hx hB α _ _ (EI.boxIR_of_le bx hs le_rfl)
      · have := hT.IR_B1 x hx hB α 0 s (EI.boxIR_of_le bx (by simp) hs)
        simpa [atB1] using this
    have hs := hP.S2r x hx
    have core := abs_NlowD_core (w3 := iteratedDeriv 3 w x) (w4 := iteratedDeriv 4 w x)
      (hT.IR_d010 x hx α _ _ bx) (hT.IR_d010_a x hx α _ _ bx) (hT.IR_d010_b x hx α _ _ bx)
      (hT.IR_d100 x hx α _ _ bx) (hT.IR_d100_a x hx α _ _ bx) (hT.IR_d100_b x hx α _ _ bx)
      (hT.IR_d200 x hx α _ _ bx) (hT.IR_d200_a x hx α _ _ bx) (hT.IR_d200_b x hx α _ _ bx)
      (hT.IR_d110 x hx α _ _ bx) (hT.IR_d110_a x hx α _ _ bx) (hT.IR_d110_b x hx α _ _ bx)
      (hT.IR_d300 x hx α _ _ bx) (hT.IR_d300_a x hx α _ _ bx) (hT.IR_d300_b x hx α _ _ bx)
      (hT.IR_A1 x hx α _ _ bx) bE hs
    have z0 := zeta_nonneg x; have z1 := zeta_le_one x
    have hS1 := T3.2.2.2.2.1 x hx; have hS2 := T3.2.2.2.2.2 x hx
    have p4 : 0 ≤ C.IR_d110 := (abs_nonneg _).trans (hT.IR_d110 x hx α _ _ bx)
    obtain ⟨R0, hR0⟩ : ∃ R0 : ℝ, R0 = C.IR_d010 * |iteratedDeriv 4 w x| + (C.IR_d010_a + C.IR_d010_b * P.S2r + C.IR_d100)
        * |iteratedDeriv 3 w x| + (C.IR_d100_a + C.IR_d100_b * P.S2r) * |iteratedDeriv 2 w x|
        + 2 * C.IR_d200 * P.S2r * |iteratedDeriv 3 w x| + (C.IR_d200_a + C.IR_d200_b * P.S2r) * P.S2r
        * |iteratedDeriv 2 w x| + (C.IR_d110_a + C.IR_d110_b * P.S2r) * P.S2r * |iteratedDeriv 3 w x|
        + 3 * C.IR_d300 * P.S2r ^ 2 * |iteratedDeriv 3 w x|
        + (C.IR_d300_a + C.IR_d300_b * P.S2r) * P.S2r ^ 2 * |iteratedDeriv 2 w x|
        + C.IR_A1 * |iteratedDeriv 2 w x| + (C.IR_B0 * |w x| + C.IR_B1 * |deriv w x|) := ⟨_, rfl⟩
    have hR00 : 0 ≤ R0 := by
      have := abs_nonneg (NlowD S D α w x)
      have hd : 0 ≤ C.IR_d110 * (|iteratedDeriv 3 w x| * |iteratedDeriv 3 w x| + |iteratedDeriv 2 w x|
          * |iteratedDeriv 4 w x|) := by positivity
      -- `R0 ≥ 0` termwise
      have q1 := (abs_nonneg _).trans (hT.IR_d010 x hx α _ _ bx)
      have q2 := (abs_nonneg _).trans (EI2.abs_lin_le (hT.IR_d010_a x hx α _ _ bx) (hT.IR_d010_b x hx α _ _ bx) hs)
      have q3 := (abs_nonneg _).trans (hT.IR_d100 x hx α _ _ bx)
      have q4 := (abs_nonneg _).trans (EI2.abs_lin_le (hT.IR_d100_a x hx α _ _ bx) (hT.IR_d100_b x hx α _ _ bx) hs)
      have q5 := (abs_nonneg _).trans (hT.IR_d200 x hx α _ _ bx)
      have q6 := (abs_nonneg _).trans (EI2.abs_lin_le (hT.IR_d200_a x hx α _ _ bx) (hT.IR_d200_b x hx α _ _ bx) hs)
      have q7 := (abs_nonneg _).trans (EI2.abs_lin_le (hT.IR_d110_a x hx α _ _ bx) (hT.IR_d110_b x hx α _ _ bx) hs)
      have q8 := (abs_nonneg _).trans (hT.IR_d300 x hx α _ _ bx)
      have q9 := (abs_nonneg _).trans (EI2.abs_lin_le (hT.IR_d300_a x hx α _ _ bx) (hT.IR_d300_b x hx α _ _ bx) hs)
      have q10 := (abs_nonneg _).trans (hT.IR_A1 x hx α _ _ bx)
      have q11 := (abs_nonneg _).trans (hT.IR_B0 x hx hB α _ _ bx)
      have q12 := (abs_nonneg _).trans (hT.IR_B1 x hx hB α _ _ bx)
      have hs0 := (abs_nonneg _).trans hs
      rw [hR0]; positivity
    have key : |zeta x * NlowD S D α w x|
        ≤ R0 + C.IR_d110 * (S2z C (normsOf S w) P * |iteratedDeriv 3 w x|
            + S1z C (normsOf S w) P * |iteratedDeriv 4 w x|) := by
      rw [abs_mul, abs_of_nonneg z0]
      have c' : |NlowD S D α w x| ≤ R0 + C.IR_d110 * (|iteratedDeriv 3 w x| * |iteratedDeriv 3 w x|
          + |iteratedDeriv 2 w x| * |iteratedDeriv 4 w x|) := by unfold NlowD; rw [hR0]; exact core
      have e1 : zeta x * (|iteratedDeriv 3 w x| * |iteratedDeriv 3 w x|)
          = |zeta x * iteratedDeriv 3 w x| * |iteratedDeriv 3 w x| := by rw [abs_mul, abs_of_nonneg z0]; ring
      have e2 : zeta x * (|iteratedDeriv 2 w x| * |iteratedDeriv 4 w x|)
          = |zeta x * iteratedDeriv 2 w x| * |iteratedDeriv 4 w x| := by rw [abs_mul, abs_of_nonneg z0]; ring
      have f1 := mul_le_mul_of_nonneg_right hS2 (abs_nonneg (iteratedDeriv 3 w x))
      have f2 := mul_le_mul_of_nonneg_right hS1 (abs_nonneg (iteratedDeriv 4 w x))
      calc zeta x * |NlowD S D α w x|
          ≤ zeta x * (R0 + C.IR_d110 * (|iteratedDeriv 3 w x| * |iteratedDeriv 3 w x|
              + |iteratedDeriv 2 w x| * |iteratedDeriv 4 w x|)) := mul_le_mul_of_nonneg_left c' z0
        _ = zeta x * R0 + C.IR_d110 * (zeta x * (|iteratedDeriv 3 w x| * |iteratedDeriv 3 w x|)
              + zeta x * (|iteratedDeriv 2 w x| * |iteratedDeriv 4 w x|)) := by ring
        _ ≤ R0 + C.IR_d110 * (S2z C (normsOf S w) P * |iteratedDeriv 3 w x|
              + S1z C (normsOf S w) P * |iteratedDeriv 4 w x|) := by
            rw [e1, e2]
            have := mul_le_mul_of_nonneg_left (add_le_add f1 f2) p4
            have := mul_le_mul_of_nonneg_right z1 hR00
            linarith
    rw [hR0] at key; exact key
  -- signs
  have hx0 : xIR0 ∈ Icc xIR0 xIR1 := ⟨le_rfl, h1⟩
  have bx0 := EIMod.boxIR_of hb hx0
  obtain ⟨y, hyI, hyB⟩ : (Icc xIR0 xIR1 \ (B : Set ℝ)).Nonempty :=
    ((Set.Icc_infinite (by norm_num [xIR0, xIR1])).diff B.finite_toSet).nonempty
  have by0 := EIMod.boxIR_of hb hyI
  have hs0 : 0 ≤ P.S2r := (abs_nonneg _).trans (hP.S2r xIR0 hx0)
  have q1 := (abs_nonneg _).trans (hT.IR_d010 xIR0 hx0 α _ _ bx0)
  have q2 := (abs_nonneg _).trans (EI2.abs_lin_le (hT.IR_d010_a xIR0 hx0 α _ _ bx0) (hT.IR_d010_b xIR0 hx0 α _ _ bx0)
    (hP.S2r xIR0 hx0))
  have q3 := (abs_nonneg _).trans (hT.IR_d100 xIR0 hx0 α _ _ bx0)
  have q4 := (abs_nonneg _).trans (EI2.abs_lin_le (hT.IR_d100_a xIR0 hx0 α _ _ bx0) (hT.IR_d100_b xIR0 hx0 α _ _ bx0)
    (hP.S2r xIR0 hx0))
  have q5 := (abs_nonneg _).trans (hT.IR_d200 xIR0 hx0 α _ _ bx0)
  have q6 := (abs_nonneg _).trans (EI2.abs_lin_le (hT.IR_d200_a xIR0 hx0 α _ _ bx0) (hT.IR_d200_b xIR0 hx0 α _ _ bx0)
    (hP.S2r xIR0 hx0))
  have q7 := (abs_nonneg _).trans (EI2.abs_lin_le (hT.IR_d110_a xIR0 hx0 α _ _ bx0) (hT.IR_d110_b xIR0 hx0 α _ _ bx0)
    (hP.S2r xIR0 hx0))
  have q7' := (abs_nonneg _).trans (hT.IR_d110 xIR0 hx0 α _ _ bx0)
  have q8 := (abs_nonneg _).trans (hT.IR_d300 xIR0 hx0 α _ _ bx0)
  have q9 := (abs_nonneg _).trans (EI2.abs_lin_le (hT.IR_d300_a xIR0 hx0 α _ _ bx0) (hT.IR_d300_b xIR0 hx0 α _ _ bx0)
    (hP.S2r xIR0 hx0))
  have q10 := (abs_nonneg _).trans (hT.IR_A1 xIR0 hx0 α _ _ bx0)
  have q11 := (abs_nonneg _).trans (hT.IR_B0 y hyI hyB α _ _ by0)
  have q12 := (abs_nonneg _).trans (hT.IR_B1 y hyI hyB α _ _ by0)
  have qS1 := (abs_nonneg _).trans (T3.2.2.2.2.1 xIR0 hx0)
  have qS2 := (abs_nonneg _).trans (T3.2.2.2.2.2 xIR0 hx0)
  have qR : 0 ≤ C.RWR := (Real.sqrt_nonneg _).trans (hW.RWR xIR0 hx0)
  -- continuity and sign of `G`
  have sO : Icc xIR0 xIR1 ⊆ EI.O61 := EI.Icc_sub_O61 (by norm_num [xIR0]) (by norm_num [xIR1])
  have cw : ∀ j ≤ 4, ContinuousOn (iteratedDeriv j w) (Icc xIR0 xIR1) := fun j hj =>
    (EI.continuousOn_wj hr hj).mono sO
  have cw0 : ContinuousOn w (Icc xIR0 xIR1) := by simpa using cw 0 (by norm_num)
  have cw1 : ContinuousOn (deriv w) (Icc xIR0 xIR1) := by simpa using cw 1 (by norm_num)
  have cw2 := cw 2 (by norm_num); have cw3 := cw 3 (by norm_num); have cw4 := cw 4 le_rfl
  have hGc : ContinuousOn G (Icc xIR0 xIR1) := by simp only [hG]; fun_prop
  have hG0 : ∀ x ∈ Icc xIR0 xIR1, 0 ≤ G x := fun x _ => by simp only [hG]; positivity
  have hpt' : ∀ x ∈ Icc xIR0 xIR1, x ∉ B →
      √(wW x) * |zeta x * deriv (NlowAt S D α w) x| ≤ √(rho x) * (C.RWR * G x) := by
    intro x hx hB
    rw [EI.sqrt_wW_eq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    exact mul_le_mul (hW.RWR x hx) (hpt x hx hB) (abs_nonneg _) qR
  have main := pairD2_rhoE hW hA hr le_rfl h1 (by norm_num [xIR1, xOR1]) (G := fun x => C.RWR * G x) B
    (continuousOn_const.mul hGc)
    (fun x hx => mul_nonneg qR (hG0 x hx)) hpt'
  rw [wl2_const_mul, abs_of_nonneg qR] at main
  refine main.trans ?_
  have hDV : 0 ≤ DV C (normsOf S w) := (wl2_nonneg _ _ _ _).trans (wl2_D2v_le hW hA hr)
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ qR) hDV
  -- `‖G‖_{ρ,IR} ≤ R₅`
  have r0 : ∀ x ∈ Icc xIR0 xIR1, 0 ≤ rho x := fun x _ => (rho_pos x).le
  have eG : G = fun x => ∑ i, cIR C P (normsOf S w) i * |fIR w i x| := by
    funext x
    simp only [hG, cIR, fIR, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      add_zero, iteratedDeriv_zero, iteratedDeriv_one]
    ring
  have hcs : ∀ i ∈ Finset.univ, 0 ≤ cIR C P (normsOf S w) i := by
    intro i _
    fin_cases i
    all_goals simp only [cIR, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
    all_goals positivity
  have hfs : ∀ i ∈ Finset.univ, ContinuousOn (fIR w i) (Icc xIR0 xIR1) := by
    intro i _
    fin_cases i
    all_goals simp only [fIR, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
    all_goals first | exact cw 4 le_rfl | exact cw 3 (by norm_num) | exact cw 2 (by norm_num) | exact cw 0 (by norm_num) | exact cw 1 (by norm_num)
  have hm := EI.wl2_sum_le Finset.univ h1 r0 EI.continuous_rhoL0.continuousOn (cIR C P (normsOf S w)) (fIR w) hcs hfs
  rw [eG]
  refine hm.trans ?_
  have n0 : wl2 rho xIR0 xIR1 (iteratedDeriv 0 w) ≤ (normsOf S w).A := EI.wl2_rho_IR_le S hr hσ0 hσ1 (by norm_num)
  have n1 : wl2 rho xIR0 xIR1 (iteratedDeriv 1 w) ≤ (normsOf S w).W1 := EI.wl2_rho_IR_le S hr hσ0 hσ1 (by norm_num)
  have n2 : wl2 rho xIR0 xIR1 (iteratedDeriv 2 w) ≤ (normsOf S w).B := EI.wl2_rho_IR_le S hr hσ0 hσ1 (by norm_num)
  have n3 : wl2 rho xIR0 xIR1 (iteratedDeriv 3 w) ≤ (normsOf S w).W3 := EI.wl2_rho_IR_le S hr hσ0 hσ1 (by norm_num)
  have n4 : wl2 rho xIR0 xIR1 (iteratedDeriv 4 w) ≤ (normsOf S w).D4 := EI.wl2_rho_IR_le S hr hσ0 hσ1 le_rfl
  simp only [cIR, fIR, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
  unfold R5
  have k1 := mul_le_mul_of_nonneg_left n4 q1
  have k2 := mul_le_mul_of_nonneg_left n3 (by positivity : (0:ℝ) ≤ C.IR_d010_a + C.IR_d010_b * P.S2r + C.IR_d100)
  have k3 := mul_le_mul_of_nonneg_left n2 (by positivity : (0:ℝ) ≤ C.IR_d100_a + C.IR_d100_b * P.S2r)
  have k4 := mul_le_mul_of_nonneg_left n3 (by positivity : (0:ℝ) ≤ 2 * C.IR_d200 * P.S2r)
  have k5 := mul_le_mul_of_nonneg_left n2 (by positivity : (0:ℝ) ≤ (C.IR_d200_a + C.IR_d200_b * P.S2r) * P.S2r)
  have k6 := mul_le_mul_of_nonneg_left n3 (by positivity : (0:ℝ) ≤ (C.IR_d110_a + C.IR_d110_b * P.S2r) * P.S2r)
  have k7 := mul_le_mul_of_nonneg_left n3 (by positivity : (0:ℝ) ≤ 3 * C.IR_d300 * P.S2r ^ 2)
  have k8 := mul_le_mul_of_nonneg_left n2 (by positivity : (0:ℝ) ≤ (C.IR_d300_a + C.IR_d300_b * P.S2r) * P.S2r ^ 2)
  have k9 := mul_le_mul_of_nonneg_left n2 q10
  have k10 := mul_le_mul_of_nonneg_left n0 q11
  have k11 := mul_le_mul_of_nonneg_left n1 q12
  have k12 := mul_le_mul_of_nonneg_left n3 (by positivity : (0:ℝ) ≤ C.IR_d110 * S2z C (normsOf S w) P)
  have k13 := mul_le_mul_of_nonneg_left n4 (by positivity : (0:ℝ) ≤ C.IR_d110 * S1z C (normsOf S w) P)
  linarith

end

/-- info: 'CWFlow.Hairclip.EI2.t5IRL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t5IRL2
/-- info: 'CWFlow.Hairclip.EI2.t5Z1L2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms t5Z1L2

end CWFlow.Hairclip.EI2
