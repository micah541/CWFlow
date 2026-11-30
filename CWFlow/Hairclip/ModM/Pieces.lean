import CWFlow.Hairclip.ModM.Exports
import CWFlow.Hairclip.E02S.ProofsSpec
import CWFlow.Hairclip.EI.ModCalc
import CWFlow.Hairclip.GSUnique

/-!
# Unit M stage 1: the piece bounds of the true state from `Num.Mod` (partial)

Proved here (fields of `Exports.StatePieces`):

* `gramMem_of`: the Gram boxes `GramMem` from `NumMod` G-a, G-b (`G′` the witness) and `ModArith`;
* `lin_of`: the G-b form on `(⟨Lw̃, f₁⟩, ⟨Lw̃, f₂⟩)` (`w̃ ∈ SpecClass`, `w̃ ⊥ f₁, f₂`), `‖w̃‖² = A²`;
* `eA_of`, `eB_of`: the `E` rows `a, b` from G-e and the constraints;
* `eH_of`: the `E` row `β`: `|2α⟨χĥ₂, f_j⟩| ≤ e3_j|α|` (Cauchy–Schwarz, `NumE0N.nh2r`, the Gram boxes);
* `stripU_of`, `stripR_of`: the strip pieces from G-f.

The remaining fields (the system `MPieces.sys*`, `lin3` (`|⟨Lw̃, f₃⟩| ≤ ε₁A`), the forcing form `MPieces.forc`, the
box `MBox`, the strip sups) are proved in `FromHyp.lean` (`sys_of`, `lin3_of`, `forc_of`, `mbox_of`, `stripSup_of`;
UNITM_S1b; the earlier reference to a `lin3_of` here was wrong, review R-4).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.K6

variable {S : Shrinker} {D : SlowData}

theorem rho_pos' (x : ℝ) : 0 < rho x := Real.exp_pos _

theorem xChi1_nonneg' (hhi : S.sigmaTip ≤ -2.249) : 0 ≤ S.xChi1 := by unfold Shrinker.xChi1; linarith

theorem normRhoSq_nonneg' (hhi : S.sigmaTip ≤ -2.249) (f : ℝ → ℝ) : 0 ≤ normRhoSq S f := by
  unfold normRhoSq
  exact intervalIntegral.integral_nonneg (xChi1_nonneg' hhi) fun x _ => mul_nonneg (rho_pos' x).le (sq_nonneg _)

theorem nrm_sq (hhi : S.sigmaTip ≤ -2.249) (f : ℝ → ℝ) : nrm S f ^ 2 = normRhoSq S f :=
  Real.sq_sqrt (normRhoSq_nonneg' hhi f)

/-- Cauchy–Schwarz for `ipRho` on `GA` functions. -/
theorem ipRho_cs (hhi : S.sigmaTip ≤ -2.249) {f g : ℝ → ℝ} (hf : GA S.xChi1 f) (hg : GA S.xChi1 g) :
    |ipRho S f g| ≤ nrm S f * nrm S g := by
  have hb := xChi1_nonneg' hhi
  have gr : GA S.xChi1 rho := ga_cont_global (S := S) continuous_rhoE
  have h1 : IntervalIntegrable (fun x => rho x * f x ^ 2) volume 0 S.xChi1 := by
    have := (gr.mul (hf.mul hf)).ii hb
    exact this.congr (fun x _ => by ring)
  have h2 : IntervalIntegrable (fun x => rho x * g x ^ 2) volume 0 S.xChi1 := by
    have := (gr.mul (hg.mul hg)).ii hb
    exact this.congr (fun x _ => by ring)
  have h3 : IntervalIntegrable (fun x => rho x * f x * g x) volume 0 S.xChi1 := ((gr.mul hf).mul hg).ii hb
  exact Toolkit.abs_integral_W_mul_le hb (fun x _ => (rho_pos' x).le) h1 h2 h3

theorem ga_f1 : GA S.xChi1 (f1 S) := ga_cont_global (cont_chi.mul (EIMod.continuous_p S))

/-! ### The Gram boxes -/

theorem gramMem_of {C : ModC} {CE : EIC} {C2 : E02C} (h : ModArith C CE C2) (n : NumMod S D C C2)
    (hhi : S.sigmaTip ≤ -2.249) {G' : ℝ × ℝ × ℝ} (h1 : Mem G'.1 C.gp00lo C.gp00hi) (h2 : Mem G'.2.1 C.gp01lo C.gp01hi)
    (h3 : Mem G'.2.2 C.gp11lo C.gp11hi) : GramMem C (gvOf S D G') where
  m00 := n.m00
  m01 := n.m01
  m11 := n.m11
  c0 := mem_of_abs_le n.c0 h.c0lo_d
  c1 := mem_of_abs_le n.c1 h.c1lo_d
  r0 := n.r0
  r1 := n.r1
  g33 := n.g33P
  gp00 := h1
  gp01 := h2
  gp11 := h3
  f33 := by
    have e : ipRho S D.f3 D.f3 = normRhoSq S D.f3 := (normRhoSq_eq_ipRho S D.f3).symm
    have hn : 0 ≤ nrm S D.f3 := Real.sqrt_nonneg _
    refine ⟨?_, ?_⟩
    · show C.zero ≤ ipRho S D.f3 D.f3
      rw [e]; exact h.zero_le.trans (normRhoSq_nonneg' hhi _)
    · show ipRho S D.f3 D.f3 ≤ C.nf3sq
      rw [e, ← nrm_sq hhi]
      have := mul_le_mul n.nf3 n.nf3 hn (hn.trans n.nf3)
      nlinarith [h.nf3sq_ub]
  gA := n.gA
  gB := n.gB

/-! ### `R^lin` -/

theorem normsA_sq (hhi : S.sigmaTip ≤ -2.249) (w : ℝ → ℝ) :
    (normsOf S w).A ^ 2 = normRhoSq S (wTilde S w) := by
  show Real.sqrt (shapeRhoSq S w 0) ^ 2 = _
  simp only [shapeRhoSq, iteratedDeriv_zero]
  exact Real.sq_sqrt (normRhoSq_nonneg' hhi _)

theorem lin_of {B : Finset ℝ} {w : ℝ → ℝ} (hlo : -2.25 ≤ S.sigmaTip)
    (hhi : S.sigmaTip ≤ -2.249) (hr : EIReg D B w) (ht : E02Tip w) (hc : Constraints S D w) {G' : ℝ × ℝ × ℝ}
    (hG : ∀ v, SpecClass S v → ipRho S v (f1 S) = 0 → ipRho S v (f2 S) = 0 → ∀ h1 h2 : ℝ,
      (h1 * ipRho S (LAt S v) (f1 S) + h2 * ipRho S (LAt S v) (f2 S)) ^ 2
        ≤ (G'.1 * h1 ^ 2 + 2 * G'.2.1 * (h1 * h2) + G'.2.2 * h2 ^ 2) * normRhoSq S v) :
    ∀ h1 h2 : ℝ, (h1 * ipRho S (pLin S w) (f1 S) + h2 * ipRho S (pLin S w) (f2 S)) ^ 2
      ≤ (G'.1 * h1 ^ 2 + 2 * G'.2.1 * (h1 * h2) + G'.2.2 * h2 ^ 2) * (normsOf S w).A ^ 2 := by
  intro h1 h2
  rw [normsA_sq hhi]
  exact hG _ (specClass_wTilde hlo hhi hr ht) hc.1 hc.2.1 h1 h2

/-! ### The `E` matrix -/

theorem eA_of {C : ModC} {C2 : E02C} {α : ℝ} {w : ℝ → ℝ} {S0 S1 S2 S3 : ℝ} (n : NumMod S D C C2) (hc : Constraints S D w)
    (he : EBox S α w) (h1 : ContDiffOn ℝ 1 w (Ioo (-1) 61)) (hs : StripSup S w S0 S1 S2 S3) (a b β : ℝ) :
    let m := msOf S D α a b β w S0 S1 S2 S3
    |m.e00| ≤ C.e1_0 * m.al + C.Pq1_0 * m.W1 + C.Pq0_0 * (m.al * m.A) + C.ISq_0 * m.S1 + C.ISqk_0 * (m.al * m.S0) ∧
    |m.e01| ≤ C.e1_1 * m.al + C.Pq1_1 * m.W1 + C.Pq0_1 * (m.al * m.A) + C.ISq_1 * m.S1 + C.ISqk_1 * (m.al * m.S0) ∧
    |m.e02| ≤ C.e1_2 * m.al + C.Pq1_2 * m.W1 + C.Pq0_2 * (m.al * m.A) + C.ISq_2 * m.S1 + C.ISqk_2 * (m.al * m.S0) := by
  intro m
  have hs' : ∀ x ∈ Icc S.xChi0 S.xChi1, |w x| ≤ S0 ∧ |deriv w x| ≤ S1 := fun x hx => ⟨(hs x hx).1, (hs x hx).2.1⟩
  have a0 := n.EA0 α w S0 S1 he h1 hs'
  have a1 := n.EA1 α w S0 S1 he h1 hs'
  have a2 := n.EA2 α w S0 S1 he h1 hs'
  rw [hc.1, add_zero] at a0
  rw [hc.2.1, add_zero] at a1
  rw [hc.2.2, add_zero] at a2
  refine ⟨?_, ?_, ?_⟩ <;> simp only [m, msOf, abs_neg] <;> [exact a0; exact a1; exact a2]

theorem eB_of {C : ModC} {C2 : E02C} {α : ℝ} {w : ℝ → ℝ} {S0 S1 S2 S3 : ℝ} (n : NumMod S D C C2)
    (he : EBox S α w) (h1 : ContDiffOn ℝ 1 w (Ioo (-1) 61)) (hs : StripSup S w S0 S1 S2 S3) (a b β : ℝ) :
    let m := msOf S D α a b β w S0 S1 S2 S3
    |m.e10| ≤ C.e2_0 * m.al + C.Pc1_0 * m.W1 + C.Pc0_0 * (m.al * m.A) + C.ISc_0 * m.S1 + C.ISck_0 * (m.al * m.S0) ∧
    |m.e11| ≤ C.e2_1 * m.al + C.Pc1_1 * m.W1 + C.Pc0_1 * (m.al * m.A) + C.ISc_1 * m.S1 + C.ISck_1 * (m.al * m.S0) ∧
    |m.e12| ≤ C.e2_2 * m.al + C.Pc1_2 * m.W1 + C.Pc0_2 * (m.al * m.A) + C.ISc_2 * m.S1 + C.ISck_2 * (m.al * m.S0) := by
  intro m
  have hs' : ∀ x ∈ Icc S.xChi0 S.xChi1, |w x| ≤ S0 ∧ |deriv w x| ≤ S1 := fun x hx => ⟨(hs x hx).1, (hs x hx).2.1⟩
  refine ⟨?_, ?_, ?_⟩ <;> simp only [m, msOf, abs_neg]
  · exact n.EB0 α w S0 S1 he h1 hs'
  · exact n.EB1 α w S0 S1 he h1 hs'
  · exact n.EB2 α w S0 S1 he h1 hs'

theorem continuous_psi2 : Continuous (psi2 S) := by
  have : psi2 S = fun x => inner ℝ (1 : ℂ) (Complex.I * S.T x) := rfl
  rw [this]
  exact continuous_const.inner (continuous_const.mul (Shrinker.continuous_T S))

theorem ga_f2 : GA S.xChi1 (f2 S) := ga_cont_global (cont_chi.mul continuous_psi2)

theorem ga_chiH2 : GA S.xChi1 (chiH2 S D) := ga_cont_global (cont_chi.mul D.h2_contDiff.continuous)

/-- `‖f_j‖_ρ` from the Gram boxes. -/
theorem nrm_f1_le {C : ModC} {CE : EIC} {C2 : E02C} (h : ModArith C CE C2) (n : NumMod S D C C2) :
    nrm S (f1 S) ≤ C.nfc0 := by
  apply sqrt_le_of_sq h.nfc0_n
  rw [normRhoSq_eq_ipRho]; exact n.m00.2.trans h.nfc0_sq

theorem nrm_f2_le {C : ModC} {CE : EIC} {C2 : E02C} (h : ModArith C CE C2) (n : NumMod S D C C2) :
    nrm S (f2 S) ≤ C.nfc1 := by
  apply sqrt_le_of_sq h.nfc1_n
  rw [normRhoSq_eq_ipRho]; exact n.m11.2.trans h.nfc1_sq

theorem eH_one {C2 : E02C} (hn : NumE0N S D C2)
    (hhi : S.sigmaTip ≤ -2.249) {α : ℝ} {g : ℝ → ℝ} (hg : GA S.xChi1 g) {Ng e3 : ℝ} (hN : nrm S g ≤ Ng)
    (he3 : 2 * C2.NH2R * Ng ≤ e3) :
    |2 * α * ipRho S (chiH2 S D) g| ≤ e3 * |α| := by
  have cs := ipRho_cs hhi (ga_chiH2 (S := S) (D := D)) hg
  have hh : nrm S (chiH2 S D) ≤ C2.NH2R := hn.nh2r
  have p1 : 0 ≤ nrm S (chiH2 S D) := Real.sqrt_nonneg _
  have p2 : 0 ≤ nrm S g := Real.sqrt_nonneg _
  have b : nrm S (chiH2 S D) * nrm S g ≤ C2.NH2R * Ng := mul_le_mul hh hN p2 (p1.trans hh)
  rw [abs_mul, abs_mul, abs_two]
  have : |ipRho S (chiH2 S D) g| ≤ C2.NH2R * Ng := cs.trans b
  have ha := abs_nonneg α
  nlinarith

theorem eH_of {C : ModC} {CE : EIC} {C2 : E02C} (h : ModArith C CE C2) (n : NumMod S D C C2) (hn : NumE0N S D C2)
    (hhi : S.sigmaTip ≤ -2.249) (hf3 : Continuous D.f3) {α : ℝ} {w : ℝ → ℝ} {S0 S1 S2 S3 : ℝ} (a b β : ℝ) :
    let m := msOf S D α a b β w S0 S1 S2 S3
    |m.e20| ≤ C.e3_0 * m.al ∧ |m.e21| ≤ C.e3_1 * m.al ∧ |m.e22| ≤ C.e3_2 * m.al := by
  intro m
  refine ⟨?_, ?_, ?_⟩ <;> simp only [m, msOf]
  · exact eH_one hn hhi ga_f1 (nrm_f1_le h n) h.e3_0_ub
  · exact eH_one hn hhi ga_f2 (nrm_f2_le h n) h.e3_1_ub
  · exact eH_one hn hhi (ga_cont_global hf3) n.nf3 h.e3_2_ub

/-! ### The strip commutator -/

theorem stripU_of {C : ModC} {C2 : E02C} {α a b β : ℝ} {w : ℝ → ℝ} {S0 S1 S2 S3 : ℝ} (n : NumMod S D C C2)
    (h4 : ContDiffOn ℝ 4 w (Ioo (-1) 61)) (hs : StripSup S w S0 S1 S2 S3) :
    MStripU C (msOf S D α a b β w S0 S1 S2 S3) where
  s0 := by simp only [msOf, abs_neg]; exact n.SU0 w S0 S1 S2 S3 h4 hs
  s1 := by simp only [msOf, abs_neg]; exact n.SU1 w S0 S1 S2 S3 h4 hs
  s2 := by simp only [msOf, abs_neg]; exact n.SU2 w S0 S1 S2 S3 h4 hs

theorem stripR_of {C : ModC} {C2 : E02C} {α a b β : ℝ} {w : ℝ → ℝ} {S0 S1 S2 S3 : ℝ} (n : NumMod S D C C2)
    (h4 : ContDiffOn ℝ 4 w (Ioo (-1) 61)) (hs : StripSup S w S0 S1 S2 S3) :
    MStripR C (msOf S D α a b β w S0 S1 S2 S3) where
  s0 := by simp only [msOf, abs_neg]; exact n.SR0 w S0 S1 S2 S3 h4 hs
  s1 := by simp only [msOf, abs_neg]; exact n.SR1 w S0 S1 S2 S3 h4 hs
  s2 := by simp only [msOf, abs_neg]; exact n.SR2 w S0 S1 S2 S3 h4 hs

end CWFlow.Hairclip.ModM
