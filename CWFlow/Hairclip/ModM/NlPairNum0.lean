import CWFlow.Hairclip.ModM.NlPairStmt

/-!
# Unit M6 (review RM2 R-3): `NumNl = NumNl₀ (certified bounds) + NumNlInt (qualitative integrability)`

Records: `writeup/lean_wp/UNITM_M6/`. `NumNl` (`NlPairStmt.lean`) mixes the certified bounds of `ibp_run.py` with
qualitative integrability conjuncts that arb does not compute (review RM2 R-3). Here:

* **`NumNl₀`**: the bounds only (exactly the certificate's nodes; the integrals are Lean integrals, so without
  integrability they would be `0`, which only makes `NumNl₀` weaker than `NumNl`);
* **`NumNlInt`**: the integrability facts (`Λ_i`, `Λ_i²/ρ`, `Λ₀Λ₁/ρ` on the core, `Λ_i` and `γ^i_kl` on the strip) —
  true [hand] (`Λ_i` continuous and bounded off a finite set, `γ^i_kl` continuous), to be discharged from `F3Reg`,
  `EIReg.s5/s5b` and the regularity of `S` (successor plan, `UNITM_M6/LOG.md`);
* **`numNl_of`**: `NumNl₀ → NumNlInt → NumNl` (`RemL1` keeps its majorant `K`, the certificate's step function,
  review R-3).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

variable (S : Shrinker) (D : SlowData)

/-- **`NumNl₀`: the certified bounds of `Num.Nl`** (no integrability conjunct). -/
structure NumNl0 (C : ModC) : Prop where
  lin0 : ∀ α : ℝ, |α| ≤ 5e-4 → ∫ x in (0 : ℝ)..S.xChi0, Lam S D (PsiI S D 0) α x ^ 2 / rho x ≤ (C.mI0 * α) ^ 2
  lin1 : ∀ α : ℝ, |α| ≤ 5e-4 → ∫ x in (0 : ℝ)..S.xChi0, Lam S D (PsiI S D 1) α x ^ 2 / rho x ≤ (C.mI1 * α) ^ 2
  lin2 : ∀ α : ℝ, |α| ≤ 5e-4 → ∫ x in (0 : ℝ)..S.xChi0, Lam S D (PsiI S D 2) α x ^ 2 / rho x ≤ (C.mI2 * α) ^ 2
  off : ∀ α : ℝ, |α| ≤ 5e-4 →
    |∫ x in (0 : ℝ)..S.xChi0, Lam S D (PsiI S D 0) α x * Lam S D (PsiI S D 1) α x / rho x| ≤ C.offab * α ^ 2
  sl0 : ∀ α : ℝ, |α| ≤ 5e-4 → ∫ x in S.xChi0..S.xChi1, |Lam S D (PsiI S D 0) α x| ≤ C.sl0 * |α|
  sl1 : ∀ α : ℝ, |α| ≤ 5e-4 → ∫ x in S.xChi0..S.xChi1, |Lam S D (PsiI S D 1) α x| ≤ C.sl1 * |α|
  sl2 : ∀ α : ℝ, |α| ≤ 5e-4 → ∫ x in S.xChi0..S.xChi1, |Lam S D (PsiI S D 2) α x| ≤ C.sl2 * |α|
  gq0 : ∀ α : ℝ, |α| ≤ 5e-4 → ∀ x ∈ Icc (0 : ℝ) S.xChi0, GamPt S D (PsiI S D 0) α x
    (C.gq0_00 * rho x) (C.gq0_01 * rho x) (C.gq0_11 * rho x) (C.gq0_02 * rho x) (C.gq0_12 * rho x) (C.gq0_22 * rho x)
  gq1 : ∀ α : ℝ, |α| ≤ 5e-4 → ∀ x ∈ Icc (0 : ℝ) S.xChi0, GamPt S D (PsiI S D 1) α x
    (C.gq1_00 * rho x) (C.gq1_01 * rho x) (C.gq1_11 * rho x) (C.gq1_02 * rho x) (C.gq1_12 * rho x) (C.gq1_22 * rho x)
  gq2 : ∀ α : ℝ, |α| ≤ 5e-4 → ∀ x ∈ Icc (0 : ℝ) S.xChi0, GamPt S D (PsiI S D 2) α x
    (C.gq2_00 * rho x) (C.gq2_01 * rho x) (C.gq2_11 * rho x) (C.gq2_02 * rho x) (C.gq2_12 * rho x) (C.gq2_22 * rho x)
  mc0 : ∀ α : ℝ, |α| ≤ 5e-4 → ∀ x ∈ Icc (0 : ℝ) S.xChi0,
    RemBox S D (PsiI S D 0) α x (C.Mc0_1 * rho x) (C.Mc0_2 * rho x) (C.Mc0_3 * rho x)
  mc1 : ∀ α : ℝ, |α| ≤ 5e-4 → ∀ x ∈ Icc (0 : ℝ) S.xChi0,
    RemBox S D (PsiI S D 1) α x (C.Mc1_1 * rho x) (C.Mc1_2 * rho x) (C.Mc1_3 * rho x)
  mc2 : ∀ α : ℝ, |α| ≤ 5e-4 → ∀ x ∈ Icc (0 : ℝ) S.xChi0,
    RemBox S D (PsiI S D 2) α x (C.Mc2_1 * rho x) (C.Mc2_2 * rho x) (C.Mc2_3 * rho x)
  /-- `∫_strip |γ^i_kl| ≤ sg^i_kl`, in the order `00, 01, 11, 02, 12, 22`. -/
  sg0 : ∀ α : ℝ, |α| ≤ 5e-4 →
    (∫ x in S.xChi0..S.xChi1, |gam00 S D (PsiI S D 0) α x|) ≤ C.sg0_00 ∧
    (∫ x in S.xChi0..S.xChi1, |gam01 S D (PsiI S D 0) α x|) ≤ C.sg0_01 ∧
    (∫ x in S.xChi0..S.xChi1, |gam11 S D (PsiI S D 0) α x|) ≤ C.sg0_11 ∧
    (∫ x in S.xChi0..S.xChi1, |gam02 S D (PsiI S D 0) α x|) ≤ C.sg0_02 ∧
    (∫ x in S.xChi0..S.xChi1, |gam12 S D (PsiI S D 0) α x|) ≤ C.sg0_12 ∧
    (∫ x in S.xChi0..S.xChi1, |gam22 S D (PsiI S D 0) α x|) ≤ C.sg0_22
  sg1 : ∀ α : ℝ, |α| ≤ 5e-4 →
    (∫ x in S.xChi0..S.xChi1, |gam00 S D (PsiI S D 1) α x|) ≤ C.sg1_00 ∧
    (∫ x in S.xChi0..S.xChi1, |gam01 S D (PsiI S D 1) α x|) ≤ C.sg1_01 ∧
    (∫ x in S.xChi0..S.xChi1, |gam11 S D (PsiI S D 1) α x|) ≤ C.sg1_11 ∧
    (∫ x in S.xChi0..S.xChi1, |gam02 S D (PsiI S D 1) α x|) ≤ C.sg1_02 ∧
    (∫ x in S.xChi0..S.xChi1, |gam12 S D (PsiI S D 1) α x|) ≤ C.sg1_12 ∧
    (∫ x in S.xChi0..S.xChi1, |gam22 S D (PsiI S D 1) α x|) ≤ C.sg1_22
  sg2 : ∀ α : ℝ, |α| ≤ 5e-4 →
    (∫ x in S.xChi0..S.xChi1, |gam00 S D (PsiI S D 2) α x|) ≤ C.sg2_00 ∧
    (∫ x in S.xChi0..S.xChi1, |gam01 S D (PsiI S D 2) α x|) ≤ C.sg2_01 ∧
    (∫ x in S.xChi0..S.xChi1, |gam11 S D (PsiI S D 2) α x|) ≤ C.sg2_11 ∧
    (∫ x in S.xChi0..S.xChi1, |gam02 S D (PsiI S D 2) α x|) ≤ C.sg2_02 ∧
    (∫ x in S.xChi0..S.xChi1, |gam12 S D (PsiI S D 2) α x|) ≤ C.sg2_12 ∧
    (∫ x in S.xChi0..S.xChi1, |gam22 S D (PsiI S D 2) α x|) ≤ C.sg2_22
  sm0 : ∀ α : ℝ, |α| ≤ 5e-4 → RemL1 S D (PsiI S D 0) α C.sM0_1 C.sM0_2 C.sM0_3
  sm1 : ∀ α : ℝ, |α| ≤ 5e-4 → RemL1 S D (PsiI S D 1) α C.sM1_1 C.sM1_2 C.sM1_3
  sm2 : ∀ α : ℝ, |α| ≤ 5e-4 → RemL1 S D (PsiI S D 2) α C.sM2_1 C.sM2_2 C.sM2_3

/-- The integrability facts of one dual test function `Ψ` (qualitative; now derived from regularity: `numNlInt_of`,
`NlPairFinal2.lean`, with `NlIntGam` from `nlIntGam_of`). -/
structure NlIntPsi (Ψ : ℝ → ℝ) (α : ℝ) : Prop where
  lam : IntervalIntegrable (Lam S D Ψ α) volume 0 S.xChi1
  lamSq : IntervalIntegrable (fun x => Lam S D Ψ α x ^ 2 / rho x) volume 0 S.xChi0
  g00 : IntervalIntegrable (gam00 S D Ψ α) volume S.xChi0 S.xChi1
  g01 : IntervalIntegrable (gam01 S D Ψ α) volume S.xChi0 S.xChi1
  g11 : IntervalIntegrable (gam11 S D Ψ α) volume S.xChi0 S.xChi1
  g02 : IntervalIntegrable (gam02 S D Ψ α) volume S.xChi0 S.xChi1
  g12 : IntervalIntegrable (gam12 S D Ψ α) volume S.xChi0 S.xChi1
  g22 : IntervalIntegrable (gam22 S D Ψ α) volume S.xChi0 S.xChi1

/-- **`NumNlInt`**: the qualitative integrability conjuncts of `NumNl` (review R-3). -/
structure NumNlInt : Prop where
  p0 : ∀ α : ℝ, |α| ≤ 5e-4 → NlIntPsi S D (PsiI S D 0) α
  p1 : ∀ α : ℝ, |α| ≤ 5e-4 → NlIntPsi S D (PsiI S D 1) α
  p2 : ∀ α : ℝ, |α| ≤ 5e-4 → NlIntPsi S D (PsiI S D 2) α
  off : ∀ α : ℝ, |α| ≤ 5e-4 →
    IntervalIntegrable (fun x => Lam S D (PsiI S D 0) α x * Lam S D (PsiI S D 1) α x / rho x) volume 0 S.xChi0

theorem NlIntPsi.lam_core {S : Shrinker} {D : SlowData} {Ψ : ℝ → ℝ} {α : ℝ} (h : NlIntPsi S D Ψ α)
    (h01 : 0 ≤ S.xChi0) (h1 : S.xChi0 ≤ S.xChi1) : IntervalIntegrable (Lam S D Ψ α) volume 0 S.xChi0 :=
  h.lam.mono_set (by rw [uIcc_of_le h01, uIcc_of_le (h01.trans h1)]; exact Icc_subset_Icc le_rfl h1)

theorem NlIntPsi.lam_strip {S : Shrinker} {D : SlowData} {Ψ : ℝ → ℝ} {α : ℝ} (h : NlIntPsi S D Ψ α)
    (h01 : 0 ≤ S.xChi0) (h1 : S.xChi0 ≤ S.xChi1) : IntervalIntegrable (Lam S D Ψ α) volume S.xChi0 S.xChi1 :=
  h.lam.mono_set (by rw [uIcc_of_le h1, uIcc_of_le (h01.trans h1)]; exact Icc_subset_Icc h01 le_rfl)

/-- **R-3: `NumNl₀ → NumNlInt → NumNl`** (tip box only for `0 ≤ x_χ₀ ≤ x_χ₁`). -/
theorem numNl_of {C : ModC} (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (h0 : NumNl0 S D C)
    (hi : NumNlInt S D) : NumNl S D C := by
  have a0 : 0 ≤ S.xChi0 := by unfold Shrinker.xChi0; linarith
  have a1 : S.xChi0 ≤ S.xChi1 := by unfold Shrinker.xChi0 Shrinker.xChi1; linarith
  refine ⟨fun α hα => ⟨(hi.p0 α hα).lam_core a0 a1, (hi.p0 α hα).lamSq, h0.lin0 α hα⟩,
    fun α hα => ⟨(hi.p1 α hα).lam_core a0 a1, (hi.p1 α hα).lamSq, h0.lin1 α hα⟩,
    fun α hα => ⟨(hi.p2 α hα).lam_core a0 a1, (hi.p2 α hα).lamSq, h0.lin2 α hα⟩,
    fun α hα => ⟨hi.off α hα, h0.off α hα⟩,
    fun α hα => ⟨(hi.p0 α hα).lam_strip a0 a1, h0.sl0 α hα⟩,
    fun α hα => ⟨(hi.p1 α hα).lam_strip a0 a1, h0.sl1 α hα⟩,
    fun α hα => ⟨(hi.p2 α hα).lam_strip a0 a1, h0.sl2 α hα⟩,
    h0.gq0, h0.gq1, h0.gq2, h0.mc0, h0.mc1, h0.mc2, ?_, ?_, ?_, h0.sm0, h0.sm1, h0.sm2⟩
  · intro α hα
    obtain ⟨b00, b01, b11, b02, b12, b22⟩ := h0.sg0 α hα
    have p := hi.p0 α hα
    exact ⟨⟨p.g00, b00⟩, ⟨p.g01, b01⟩, ⟨p.g11, b11⟩, ⟨p.g02, b02⟩, ⟨p.g12, b12⟩, ⟨p.g22, b22⟩⟩
  · intro α hα
    obtain ⟨b00, b01, b11, b02, b12, b22⟩ := h0.sg1 α hα
    have p := hi.p1 α hα
    exact ⟨⟨p.g00, b00⟩, ⟨p.g01, b01⟩, ⟨p.g11, b11⟩, ⟨p.g02, b02⟩, ⟨p.g12, b12⟩, ⟨p.g22, b22⟩⟩
  · intro α hα
    obtain ⟨b00, b01, b11, b02, b12, b22⟩ := h0.sg2 α hα
    have p := hi.p2 α hα
    exact ⟨⟨p.g00, b00⟩, ⟨p.g01, b01⟩, ⟨p.g11, b11⟩, ⟨p.g02, b02⟩, ⟨p.g12, b12⟩, ⟨p.g22, b22⟩⟩

/-- info: 'CWFlow.Hairclip.ModM.numNl_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms numNl_of

end CWFlow.Hairclip.ModM
