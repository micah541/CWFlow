import CWFlow.Hairclip.E02S.NlAsm2
import CWFlow.Hairclip.E02S.ProofsA

/-!
# WP20R, E0_nl unit N9: the strip and the final statements

* `NlHyp.strip_bound`: `∫_strip(F₁ + F₂) ≤ 𝓗₈ + 𝓗₁` (`NumE0T.c3s`, `.mstrip`, `.strip`; needs `0 ≤ IRW`).
* **`E0_nl_of_IRW`**: every instance of `E0_nl_statement` with the one extra hypothesis `0 ≤ C.IRW`.
* **`E0_nl_hair`**: `E0_nl_statement` at the verifier's constants `(eiC, e02C)` (there `0 ≤ IRW` is `norm_num`).

* **`E0_nl : E0_nl_statement`**: after the approved conjunct `0 ≤ C.IRW` of `E02Arith` (`Hyp.lean`, WP20R; the field
  `NumE0T.strip` states `∫ρ²/W ≤ IRW²` only), from `E0_nl_of_IRW`.
-/

open Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.E02S.NlJ

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.EIS CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {C : E02C} {α : ℝ} {w : ℝ → ℝ}

theorem NlHyp.strip_sub (h : NlHyp S D (B := B) C α (w := w)) {x : ℝ} (hx : x ∈ Icc S.xChi0 S.xChi1) :
    x ∈ Icc xIR1 34.25 ∧ x ∈ Icc xIR1 xOR0 := by
  have h1 := hx.1; have h2 := hx.2; have t := h.tipHi; have b := h.b_le
  unfold Shrinker.xChi0 at h1
  refine ⟨⟨by rw [xIR1_eq]; linarith, by linarith⟩, ⟨by rw [xIR1_eq]; linarith, by norm_num [xOR0]; linarith⟩⟩

theorem NlHyp.wD2_eq (h : NlHyp S D (B := B) C α (w := w)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 34.25) :
    wD2 w x = iteratedDeriv 2 w x := by
  unfold wD2
  have hO : x ∈ Ioo (-1 : ℝ) 61 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hc : ContDiffAt ℝ 2 w x := ((h.reg.w4.contDiffAt (isOpen_Ioo.mem_nhds hO)).of_le (by norm_num))
  exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num [XS])) hc
    ⟨by simp only [XS]; linarith [hx.1], by simp only [XS]; linarith [hx.2]⟩

/-- **The strip.** -/
theorem NlHyp.strip_bound (h : NlHyp S D (B := B) C α (w := w)) {P : EISup} (hP : SupHyp w P) (hB : EIBox S α w)
    (hs : E02Signs C) (hIRW : 0 ≤ C.IRW) :
    ∫ x in S.xChi0..S.xChi1, (nlF1 S D α w x + nlF2 S D α w x)
      ≤ h8E0 C (normsOf S w) P
        + |α| * (C.M_STRIP_00 * C.IR * P.S0s ^ 2 + (C.M_STRIP_01 * (normsOf S w).V0 + C.M_STRIP_02 * (normsOf S w).V1)
            * C.IRW * P.S0s + C.RW * (C.M_STRIP_11 * (normsOf S w).V0 ^ 2
              + C.M_STRIP_12 * ((normsOf S w).V0 * (normsOf S w).V1) + C.M_STRIP_22 * (normsOf S w).V1 ^ 2)) := by
  have hab := h.xChi0_le_b
  have ha0 := h.xChi0_pos.le
  have hS0 : 0 ≤ P.S0s := (abs_nonneg _).trans (hP.S0s xIR1 ⟨le_rfl, by norm_num [xIR1]⟩)
  have hS1 : 0 ≤ P.sI1r := (abs_nonneg _).trans (hP.sI1r xIR1 ⟨le_rfl, by norm_num [xIR1]⟩)
  -- pointwise
  have pt : ∀ x ∈ Icc S.xChi0 S.xChi1, nlF1 S D α w x + nlF2 S D α w x
      ≤ rho x * skf (sk C |α| P.S0s P.sI1r) (deriv w x) (iteratedDeriv 2 w x) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := h.strip_sub hx
    obtain ⟨b0, b1, b2⟩ := hB.Bf.strip x hx
    have hx3 : x ∈ Icc (0 : ℝ) 34.25 := ⟨by linarith [hx1.1, show (0:ℝ) ≤ xIR1 by norm_num [xIR1]], hx1.2⟩
    rw [wD1_eq_deriv hx3] at b1
    rw [h.wD2_eq hx3] at b2
    have e0 := hP.S0s x hx1
    have e1 : |deriv w x| ≤ P.sI1r := by
      have := hP.sI1r x hx1; rwa [(EI.v_Z1 h.reg hx2).1] at this
    have := strip_pt h.t hs hx h.box.1 b0 b1 b2 e0 e1
    simp only [nlF1, nlF2]
    nlinarith [mul_le_mul_of_nonneg_left this (rho_pos x).le]
  -- the strip norms
  have cv : ContinuousOn (vOf w) (Icc xIR0 xOR1) := (EI.continuousOn_v h.reg).mono EI.zone_sub_O61
  have cv1 : ContinuousOn (deriv (vOf w)) (Icc xIR0 xOR1) := (EI.continuousOn_v1 h.reg).mono EI.zone_sub_O61
  have hz0 : xIR0 ≤ S.xChi0 := by have := h.tipHi; unfold Shrinker.xChi0; norm_num [xIR0]; linarith
  have hz1 : S.xChi1 ≤ xOR1 := by have := h.b_le; norm_num [xOR1]; linarith
  have cW := K6.continuous_wW.continuousOn (s := Icc xIR0 xOR1)
  have n1 : wl2 wW S.xChi0 S.xChi1 (deriv w) ≤ (normsOf S w).V0 := by
    have e : wl2 wW S.xChi0 S.xChi1 (deriv w) = wl2 wW S.xChi0 S.xChi1 (vOf w) := by
      unfold wl2; congr 1; refine integral_congr fun x hx => ?_
      rw [uIcc_of_le hab] at hx
      rw [(EI.v_Z1 h.reg (h.strip_sub hx).2).1]
    rw [e]
    refine (wl2_mono_interval hz0 hab hz1 (fun x _ => (wW_pos x).le)
      (ii_W_sq_of_continuousOn (hz0.trans (hab.trans hz1)) cW cv)).trans_eq ?_
    simp [normsOf, VSq, wl2]
  have n2 : wl2 wW S.xChi0 S.xChi1 (iteratedDeriv 2 w) ≤ (normsOf S w).V1 := by
    have e : wl2 wW S.xChi0 S.xChi1 (iteratedDeriv 2 w) = wl2 wW S.xChi0 S.xChi1 (deriv (vOf w)) := by
      unfold wl2; congr 1; refine integral_congr fun x hx => ?_
      rw [uIcc_of_le hab] at hx
      rw [(EI.v_Z1 h.reg (h.strip_sub hx).2).2.1]
    rw [e]
    refine (wl2_mono_interval hz0 hab hz1 (fun x _ => (wW_pos x).le)
      (ii_W_sq_of_continuousOn (hz0.trans (hab.trans hz1)) cW cv1)).trans_eq ?_
    simp [normsOf, VSq, wl2, iteratedDeriv_one]
  -- the coefficients are nonnegative
  obtain ⟨m00, m01, m02, m11, m12, m22⟩ := mstrip_nonneg S D C h.t hab
  have g := hs
  simp only [E02Signs] at g
  obtain ⟨g012, g021, g030, g102, g111, g120, g201, g210, g300, -⟩ := g
  have hα := abs_nonneg α
  have hK : (sk C |α| P.S0s P.sI1r).Nonneg := by
    simp only [SK.Nonneg, sk]
    refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity⟩
  have c1 : ContinuousOn (deriv w) (Icc S.xChi0 S.xChi1) := by
    simpa using h.contOn_w (j := 1) (by norm_num) ha0 le_rfl
  have c2 : ContinuousOn (iteratedDeriv 2 w) (Icc S.xChi0 S.xChi1) := h.contOn_w (j := 2) (by norm_num) ha0 le_rfl
  obtain ⟨sIR, sIRW, sRW, -⟩ := h.t.strip
  have bnd := int_skf_le hab c1 c2 hK sIR sIRW hIRW (fun x hx => (sRW x hx).1) n1 n2
  have iR : IntervalIntegrable (fun x => rho x * skf (sk C |α| P.S0s P.sI1r) (deriv w x) (iteratedDeriv 2 w x))
      volume S.xChi0 S.xChi1 :=
    ContinuousOn.intervalIntegrable_of_Icc hab (by
      have cr : ContinuousOn rho (Icc S.xChi0 S.xChi1) := EI.continuous_rho.continuousOn
      unfold skf; fun_prop)
  refine (integral_mono_on hab (h.F_int ha0 hab le_rfl) iR pt).trans (bnd.trans (le_of_eq ?_))
  simp only [sk, h8E0]; ring

/-! ### The statements -/

/-- **`E0_nl` with the extra hypothesis `0 ≤ C.IRW`.** -/
theorem E0_nl_of_IRW :
    ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (CE : EIC) (C : E02C) (α a b β : ℝ) (w : ℝ → ℝ)
      (P : EISup) (R : E02Sup),
      E02Common S D B CE C α a b β w P R → NumE0T S D C → E0Box α w → H8Box α w → JetBox16 w → 0 ≤ C.IRW →
        ipRho S (pNl S D α w) (wTilde S w) ≤ rhsE0nl C CE |α| (normsOf S w) P R := by
  intro S D B CE C α a b β w P R hc hT hE h8 hJ hIRW
  obtain ⟨-, -, -, -, -, -, hag, -, -, -, hsg, -, -⟩ := hc.arith
  have h : NlHyp S D (B := B) C α (w := w) := ⟨hc.tipLo, hc.tipHi, hc.reg, hT, hag, hE⟩
  rw [h.nl_identity', ← integral_add h.f1_int h.f2_int,
    ← integral_add_adjacent_intervals (h.F_int le_rfl h.xChi0_pos.le h.xChi0_le_b)
      (h.F_int h.xChi0_pos.le h.xChi0_le_b le_rfl)]
  have cb := h.core_bound (CE := CE) hc.sup hc.rsup hJ h8 hsg
  have sb := h.strip_bound hc.sup hc.box hsg hIRW
  have db := h.dq_bound hc.sup hc.arith
  simp only [rhsE0nl, R0nlAdd]
  linarith

/-- **`E0_nl` at the verifier's constants** (`eiC`, `e02C`): the form consumed by `E02_hair_statement`. -/
theorem E0_nl_hair :
    ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (α a b β : ℝ) (w : ℝ → ℝ) (P : EISup) (R : E02Sup),
      E02Common S D B eiC e02C α a b β w P R → NumE0T S D e02C → E0Box α w → H8Box α w → JetBox16 w →
        ipRho S (pNl S D α w) (wTilde S w) ≤ rhsE0nl e02C eiC |α| (normsOf S w) P R :=
  fun S D B α a b β w P R hc hT hE h8 hJ =>
    E0_nl_of_IRW S D B eiC e02C α a b β w P R hc hT hE h8 hJ (by norm_num [e02C])

/-- **`E0_nl_statement`** (WP20R: with the approved conjunct `0 ≤ IRW` of `E02Arith`, `E02Arith.irw`). -/
theorem E0_nl : E0_nl_statement := fun S D B CE C α a b β w P R hc hT hE h8 hJ =>
  E0_nl_of_IRW S D B CE C α a b β w P R hc hT hE h8 hJ hc.arith.irw

/-- info: 'CWFlow.Hairclip.E02S.NlJ.E0_nl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms E0_nl

/-- info: 'CWFlow.Hairclip.E02S.NlJ.E0_nl_of_IRW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms E0_nl_of_IRW

/-- info: 'CWFlow.Hairclip.E02S.NlJ.E0_nl_hair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms E0_nl_hair

end CWFlow.Hairclip.E02S.NlJ
