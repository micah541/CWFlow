import CWFlow.Hairclip.E02S.ProofsA
import CWFlow.Hairclip.EI.L0Reg
import CWFlow.Hairclip.EI.SupsCut

/-!
# WP-20-S2: proofs available now (part B): `w̃` is in the spectral class; `E0_lin`; `E2_lin` from Gårding

* `specClass_wTilde`: under the tip enclosure, `EIReg` and `E02Tip`, `w̃ = χw ∈ SpecClass` (`C³`; `C⁴` off
  `{x_χ₀, x_χ₁}` with bounded fourth derivative; even and `C⁴` near `0`; `0` from `x_χ₁`).
* `E0_lin`: `E0_lin_statement` from `NumSpectral.theta` (review §2: "provable now").
* `E2_lin_of_garding2`: `E2_lin_statement` from the owed theorem `garding2_statement` (Gård.lean).
-/

open Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.E02S

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.EI CWFlow.Hairclip.K6

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {w : ℝ → ℝ}

theorem xChi1_le (hlo : -2.25 ≤ S.sigmaTip) : S.xChi1 ≤ 34.25 := by unfold Shrinker.xChi1; linarith
theorem xChi0_lt_xChi1 : S.xChi0 < S.xChi1 := by unfold Shrinker.xChi0 Shrinker.xChi1; linarith

theorem specClass_wTilde (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (hreg : EIReg D B w)
    (ht : E02Tip w) : SpecClass S (wTilde S w) := by
  have h1 := xChi1_le hlo
  have h0pos : 1 < S.xChi0 := by unfold Shrinker.xChi0; linarith
  have hsub : Ioo (-1 : ℝ) (S.xChi1 + 1) ⊆ Ioo (-1) 61 := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have hw4 : ContDiffOn ℝ 4 w (Ioo (-1) 61) := hreg.w4
  have heq : wTilde S w = fun x => S.chi x * w x := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [heq]
    exact (contDiff_chi S).contDiffOn.mul ((hw4.of_le (by norm_num)).mono hsub)
  · refine ⟨{S.xChi0, S.xChi1}, fun x hx hxB => ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxB
      rw [heq]
      exact (contDiffAt_chi S hxB.1 hxB.2 4).mul (hw4.contDiffAt (isOpen_Ioo.mem_nhds (hsub hx)))
    · -- two compact pieces
      set g2 : ℝ → ℝ := fun y => smooth7Poly ((32 - (y + S.sigmaTip)) / 3) * w y
      have hg2 : ContDiffOn ℝ 4 g2 (Ioo (-1) 61) :=
        (contDiff_smooth7Poly.comp (by fun_prop : ContDiff ℝ 4 fun y : ℝ => (32 - (y + S.sigmaTip)) / 3)).contDiffOn.mul hw4
      have hIcc : ∀ a b : ℝ, -1 < a → b < 61 → Icc a b ⊆ Ioo (-1) 61 := fun a b ha hb x hx =>
        ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
      obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := 0) (b := S.xChi0)).exists_bound_of_continuousOn
        ((continuousOn_iteratedDeriv_of isOpen_Ioo hw4 (le_refl 4)).mono (hIcc _ _ (by norm_num) (by
          unfold Shrinker.xChi0; linarith)))
      obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := S.xChi0) (b := S.xChi1)).exists_bound_of_continuousOn
        ((continuousOn_iteratedDeriv_of isOpen_Ioo hg2 (le_refl 4)).mono (hIcc _ _ (by linarith) (by linarith)))
      refine ⟨max M1 M2, fun x hx hxB => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxB
      rcases lt_or_gt_of_ne hxB.1 with hl | hl
      · rw [iteratedDeriv_wTilde_of_ltL0 S hl 4]
        have := hM1 x ⟨hx.1, hl.le⟩
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_left _ _)
      · have hr : x < S.xChi1 := lt_of_le_of_ne hx.2 hxB.2
        have he : iteratedDeriv 4 (wTilde S w) x = iteratedDeriv 4 g2 x := by
          refine Filter.EventuallyEq.iteratedDeriv_eq 4 ?_
          filter_upwards [isOpen_Ioo.mem_nhds ⟨hl, hr⟩] with y hy
          have hy0 : 0 ≤ (32 - (y + S.sigmaTip)) / 3 := by
            have := hy.2; unfold Shrinker.xChi1 at this; linarith
          have hy1 : (32 - (y + S.sigmaTip)) / 3 ≤ 1 := by
            have := hy.1; unfold Shrinker.xChi0 at this; linarith
          show S.chi y * w y = g2 y
          simp only [g2]
          rw [show S.chi y = smooth7 ((32 - (y + S.sigmaTip)) / 3) from rfl, smooth7_of_mem ⟨hy0, hy1⟩]
        rw [he]
        have := hM2 x ⟨hl.le, hx.2⟩
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_right _ _)
  · refine (hw4.mono fun x hx => ⟨hx.1, by linarith [hx.2]⟩).congr fun x hx => ?_
    exact wTilde_of_le S w (by linarith [hx.2])
  · intro x hx
    rw [wTilde_of_le S w (by linarith [hx.1]), wTilde_of_le S w (by linarith [hx.2]), ht x hx]
  · intro x hx
    exact wTilde_of_ge S w hx

theorem normsOf_sq (hhi : S.sigmaTip ≤ -2.249) (j : ℕ) :
    Real.sqrt (shapeRhoSq S w j) ^ 2 = normRhoSq S (iteratedDeriv j (wTilde S w)) :=
  Real.sq_sqrt (normRhoSq_nonneg S (by linarith) _)

/-- **E0 `lin`** (θ-certificate at `v = w̃`). -/
theorem E0_lin : E0_lin_statement := by
  intro S D B CE C α a b β w P R hC
  have hv := specClass_wTilde hC.tipLo hC.tipHi hC.reg hC.tip
  have h := hC.spec.theta (wTilde S w) hv hC.cons
  unfold rhsE0lin
  simp only [normsOf]
  rw [normsOf_sq hC.tipHi 0, normsOf_sq hC.tipHi 2, iteratedDeriv_zero]
  show ipRho S (LAt S (wTilde S w)) (wTilde S w) ≤ _
  linarith

/-- **E2 `lin` from level-2 Gårding** (the owed theorem `garding2_statement`). -/
theorem E2_lin_of_garding2 (hg : garding2_statement) : E2_lin_statement := by
  intro S D B CE C α a b β w P R hC hG
  have hv := specClass_wTilde hC.tipLo hC.tipHi hC.reg hC.tip
  have h := hg S C hG hC.tipLo hC.tipHi (wTilde S w) hv
  unfold rhsE2lin neg2
  simp only [normsOf]
  rw [normsOf_sq hC.tipHi 4, normsOf_sq hC.tipHi 2]
  simp only [nrm] at h
  show ipRho S (LAt S (wTilde S w)) (Drho (wTilde S w)) ≤ _
  simpa [shapeRhoSq, iteratedDeriv_zero] using h

/-- info: 'CWFlow.Hairclip.E02S.specClass_wTilde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms specClass_wTilde
/-- info: 'CWFlow.Hairclip.E02S.E0_lin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms E0_lin
/-- info: 'CWFlow.Hairclip.E02S.E2_lin_of_garding2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms E2_lin_of_garding2

end CWFlow.Hairclip.E02S
