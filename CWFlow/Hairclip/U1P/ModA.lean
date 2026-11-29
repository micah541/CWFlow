import CWFlow.Hairclip.U1.ModStatement
import CWFlow.Hairclip.U1P.Graph
import CWFlow.Hairclip.U1P.PInt
import CWFlow.Hairclip.EI.SupsInterp

/-!
# WP-19: **Proposition (P2′)(a) proved** (`modulation_a_statement`)

`v44/U1_regularity_v44.tex:145` and proof (a) (U1:151–155). Records `writeup/lean_wp/WP19/`.

* `cMod_local`, `cMod_smooth`: near a point of `𝒪_GS` the constraint is
  `c_j(P) = ∫₀^X ρχf_j 𝒰(t, λ, ξ; x) dx − α∫₀^Xρχψ̂₃f_j − α²∫₀^Xρχĥ₂f_j` (`X = 32 − σ_tip`) with the local `C^∞` chart
  `𝒰` of `local_GSo`; `C^∞` by `contDiffOn_param_integral` ("`c_j` is `C^∞` in `(t, λ, ξ)` and polynomial in `α`").
* `OMod_open`: `𝒪 = {P ∈ 𝒪_GS : det m(P) ≠ 0}` is open (`𝒪_GS` open by `OGS_open`; `det m` continuous).
* `AMod_smooth`: `𝒜 = −(mᵀ)⁻¹ r` is `C^∞` on `𝒪` (Cramer's rule, `adjugate_fin_three`).
* `cMod_deriv_zero`: along `P′ = modField(P)`, `(c_j ∘ P)′ = r_j + a m_{1j} + b m_{2j} + β m_{3j} = 0`
  (`Σ_i x_i m_{ij} = −r_j` for `x = −(mᵀ)⁻¹ r`).
-/

open Set Filter Topology Matrix
open scoped ContDiff ComplexConjugate RealInnerProductSpace

noncomputable section

namespace CWFlow.Hairclip.U1P

open CWFlow.Curve CWFlow.Hairclip Step3 U1 GraphOp Lift

theorem continuous_tlx : Continuous tlx :=
  continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
    (continuous_fst.comp (continuous_snd.comp continuous_snd)))

theorem contDiff_tlx : ContDiff ℝ ∞ tlx :=
  contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))

theorem continuous_fMod (S : Shrinker) (D : Step3.SlowData) (hf3 : Continuous D.f3) (j : Fin 3) :
    Continuous (fMod S D j) := by
  have hT : Continuous S.T := S.contDiff_T.continuous
  have hnu : Continuous S.nu := continuous_const.mul hT
  have hchi : Continuous S.chi := (EI.contDiff_chi S).continuous
  fin_cases j
  · show Continuous (f1 S)
    exact hchi.mul (S.smooth.continuous.inner hnu)
  · show Continuous (f2 S)
    exact hchi.mul (continuous_const.inner hnu)
  · exact hf3

/-- `𝒪_GS` in `ℝ⁴`. -/
def OGSP (S : Shrinker) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) : Set P4 := {P | tlx P ∈ OGS S I γ θtip}

theorem OGSP_open (S : Shrinker) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} (hγ : IsCDF I γ)
    (hsym : SymAbout I γ θtip) : IsOpen (OGSP S I γ θtip) :=
  (OGS_open S hγ hsym).preimage continuous_tlx

/-- **The constraint near a (GS°) point** (U1:153). -/
theorem cMod_local (S : Shrinker) (D : Step3.SlowData) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) (hf3 : Continuous D.f3) (j : Fin 3)
    {P₀ : P4} (hP₀ : P₀ ∈ OGSP S I γ θtip) :
    ∃ U : Set P4, IsOpen U ∧ P₀ ∈ U ∧ ContDiffOn ℝ ∞ (cMod S D γ θtip j) U := by
  obtain ⟨𝒩, v, 𝒰, h𝒩o, hq₀, -, hvo, hIv, h𝒰s, hgs⟩ := local_GSo S hγ hsym hP₀
  set X := S.xChi1 with hX
  have hX0 : (0 : ℝ) ≤ X := by have := htip.2; unfold Shrinker.xChi1 at hX; rw [hX]; linarith
  have hXS : Icc (0 : ℝ) X ⊆ Icc (-XS) XS := fun x hx =>
    ⟨by unfold XS; linarith [hx.1], by have := htip.1; unfold Shrinker.xChi1 at hX; unfold XS; linarith [hx.2]⟩
  have hfc := continuous_fMod S D hf3 j
  have hchi : Continuous S.chi := (EI.contDiff_chi S).continuous
  set g : ℝ → ℝ := fun x => rho x * S.chi x * fMod S D j x with hg
  have hgc : Continuous g := (EI.continuous_rho.mul hchi).mul hfc
  have hΦ : ContDiffOn ℝ ∞ (fun q => ∫ x in (0 : ℝ)..X, g x * 𝒰 (q, x)) 𝒩 :=
    contDiffOn_param_integral hX0 hgc.continuousOn h𝒩o hvo (hXS.trans hIv) h𝒰s
  set c1 := ∫ x in (0 : ℝ)..X, rho x * S.chi x * D.psi3 x * fMod S D j x
  set c2 := ∫ x in (0 : ℝ)..X, rho x * S.chi x * D.h2 x * fMod S D j x
  have hψc : Continuous D.psi3 := D.psi3_contDiff.continuous
  have hhc : Continuous D.h2 := D.h2_contDiff.continuous
  have hint : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 X) → IntervalIntegrable f MeasureTheory.volume 0 X :=
    fun hf => hf.intervalIntegrable_of_Icc hX0
  have heq : ∀ P ∈ tlx ⁻¹' 𝒩, cMod S D γ θtip j P
      = (∫ x in (0 : ℝ)..X, g x * 𝒰 (tlx P, x)) - P.2.2.2 * c1 - P.2.2.2 ^ 2 * c2 := by
    intro P hP
    have hsl : ContinuousOn (fun x => 𝒰 (tlx P, x)) (Icc 0 X) :=
      h𝒰s.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hP, hIv (hXS hx)⟩
    have hcong : EqOn (fun x => rho x * (S.chi x * (gsU S γ θtip (toFP P) x - P.2.2.2 * D.psi3 x
        - P.2.2.2 ^ 2 * D.h2 x)) * fMod S D j x)
        (fun x => g x * 𝒰 (tlx P, x) - P.2.2.2 * (rho x * S.chi x * D.psi3 x * fMod S D j x)
          - P.2.2.2 ^ 2 * (rho x * S.chi x * D.h2 x * fMod S D j x)) (uIcc 0 X) := by
      intro x hx
      rw [uIcc_of_le hX0] at hx
      have h := hgs (tlx P) hP P.2.2.2 x (hXS hx)
      have h' : gsU S γ θtip (toFP P) x = 𝒰 (tlx P, x) := h
      simp only [hg, h']
      ring
    have h1 : IntervalIntegrable (fun x => g x * 𝒰 (tlx P, x)) MeasureTheory.volume 0 X :=
      hint (hgc.continuousOn.mul hsl)
    have h2 : IntervalIntegrable (fun x => P.2.2.2 * (rho x * S.chi x * D.psi3 x * fMod S D j x))
        MeasureTheory.volume 0 X :=
      (hint ((((EI.continuous_rho.mul hchi).mul hψc).mul hfc).continuousOn)).const_mul _
    have h3 : IntervalIntegrable (fun x => P.2.2.2 ^ 2 * (rho x * S.chi x * D.h2 x * fMod S D j x))
        MeasureTheory.volume 0 X :=
      (hint ((((EI.continuous_rho.mul hchi).mul hhc).mul hfc).continuousOn)).const_mul _
    show (∫ x in (0 : ℝ)..S.xChi1, rho x * (S.chi x * (gsU S γ θtip (toFP P) x - P.2.2.2 * D.psi3 x
        - P.2.2.2 ^ 2 * D.h2 x)) * fMod S D j x) = _
    rw [← hX, intervalIntegral.integral_congr hcong, intervalIntegral.integral_sub (h1.sub h2) h3,
      intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hα : ContDiff ℝ ∞ (fun P : P4 => P.2.2.2) := contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  refine ⟨tlx ⁻¹' 𝒩, h𝒩o.preimage continuous_tlx, hq₀, ?_⟩
  refine (((hΦ.comp contDiff_tlx.contDiffOn fun P hP => hP).sub (hα.contDiffOn.mul contDiffOn_const)).sub
    ((hα.contDiffOn.pow 2).mul contDiffOn_const)).congr fun P hP => heq P hP

/-- **`c_j` is `C^∞` on `𝒪_GS`** ((P2′)(a), second conjunct). -/
theorem cMod_smooth (S : Shrinker) (D : Step3.SlowData) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) (hf3 : Continuous D.f3) (j : Fin 3) :
    ContDiffOn ℝ ∞ (cMod S D γ θtip j) (OGSP S I γ θtip) := by
  intro P hP
  obtain ⟨U, hUo, hPU, hU⟩ := cMod_local S D hγ hsym htip hf3 j hP
  exact (hU.contDiffAt (hUo.mem_nhds hPU)).contDiffWithinAt

theorem dcMod_smooth (S : Shrinker) (D : Step3.SlowData) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) (hf3 : Continuous D.f3) (j : Fin 3)
    (e : P4) : ContDiffOn ℝ ∞ (dcMod S D γ θtip j e) (OGSP S I γ θtip) :=
  (((contDiffOn_infty_iff_fderiv_of_isOpen (OGSP_open S hγ hsym)).1
    (cMod_smooth S D hγ hsym htip hf3 j)).2).clm_apply contDiffOn_const

theorem mMod_smooth (S : Shrinker) (D : Step3.SlowData) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) (hf3 : Continuous D.f3) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun P => mMod S D γ θtip P i j) (OGSP S I γ θtip) := by
  have hl : ContDiff ℝ ∞ (fun P : P4 => P.2.1) := contDiff_fst.comp contDiff_snd
  have h := dcMod_smooth S D hγ hsym htip hf3 j
  fin_cases i
  · exact (hl.contDiffOn.mul (h eL)).congr fun P _ => by simp [mMod]
  · exact (hl.contDiffOn.mul (h eX)).neg.congr fun P _ => by simp [mMod]
  · exact (h eA).congr fun P _ => by simp [mMod]

theorem rMod_smooth (S : Shrinker) (D : Step3.SlowData) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) (hf3 : Continuous D.f3) (j : Fin 3) :
    ContDiffOn ℝ ∞ (fun P => rMod S D γ θtip P j) (OGSP S I γ θtip) := by
  have hl : ContDiff ℝ ∞ (fun P : P4 => P.2.1) := contDiff_fst.comp contDiff_snd
  have hα : ContDiff ℝ ∞ (fun P : P4 => P.2.2.2) := contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have h := dcMod_smooth S D hγ hsym htip hf3 j
  exact (((hl.pow 4).contDiffOn.mul (h eT)).sub ((hl.contDiffOn.div_const 4).mul (h eL))).add
    ((contDiffOn_const.mul hα.contDiffOn).mul (h eA))

/-! ### Cramer's rule -/

theorem contDiffOn_det3 {s : Set P4} {M : P4 → Matrix (Fin 3) (Fin 3) ℝ}
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun P => M P i j) s) : ContDiffOn ℝ ∞ (fun P => (M P).det) s := by
  have h00 := hM 0 0; have h01 := hM 0 1; have h02 := hM 0 2
  have h10 := hM 1 0; have h11 := hM 1 1; have h12 := hM 1 2
  have h20 := hM 2 0; have h21 := hM 2 1; have h22 := hM 2 2
  simp only [Matrix.det_fin_three]
  fun_prop

theorem contDiffOn_adj3 {s : Set P4} {M : P4 → Matrix (Fin 3) (Fin 3) ℝ}
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun P => M P i j) s) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun P => (M P).adjugate i j) s := by
  have h00 := hM 0 0; have h01 := hM 0 1; have h02 := hM 0 2
  have h10 := hM 1 0; have h11 := hM 1 1; have h12 := hM 1 2
  have h20 := hM 2 0; have h21 := hM 2 1; have h22 := hM 2 2
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_three] <;> fun_prop

/-- `(M⁻¹ *ᵥ r)_i` is `C^∞` where `det M ≠ 0`. -/
theorem contDiffOn_inv_mulVec {s : Set P4} {M : P4 → Matrix (Fin 3) (Fin 3) ℝ} {r : P4 → Fin 3 → ℝ}
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun P => M P i j) s) (hr : ∀ j, ContDiffOn ℝ ∞ (fun P => r P j) s)
    (hdet : ∀ P ∈ s, (M P).det ≠ 0) (i : Fin 3) : ContDiffOn ℝ ∞ (fun P => ((M P)⁻¹ *ᵥ r P) i) s := by
  have hd := (contDiffOn_det3 hM).inv hdet
  have h : ∀ P, ((M P)⁻¹ *ᵥ r P) i = ∑ j : Fin 3, ((M P).det⁻¹ * (M P).adjugate i j) * r P j := by
    intro P
    simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
  refine (ContDiffOn.sum (s := Finset.univ) fun j _ => (hd.mul (contDiffOn_adj3 hM i j)).mul (hr j)).congr fun P _ => ?_
  rw [h P]; rfl

theorem OMod_eq (S : Shrinker) (D : Step3.SlowData) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) :
    OMod S D I γ θtip = OGSP S I γ θtip ∩ (fun P => (mMod S D γ θtip P).det) ⁻¹' {0}ᶜ := rfl

/-- **`𝒪` is open** ((P2′)(a), first conjunct). -/
theorem OMod_open (S : Shrinker) (D : Step3.SlowData) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) (hf3 : Continuous D.f3) :
    IsOpen (OMod S D I γ θtip) := by
  rw [OMod_eq]
  exact (contDiffOn_det3 (mMod_smooth S D hγ hsym htip hf3)).continuousOn.isOpen_inter_preimage
    (OGSP_open S hγ hsym) isOpen_compl_singleton

/-- **`𝒜` is `C^∞` on `𝒪`** ((P2′)(a), third conjunct). -/
theorem AMod_smooth (S : Shrinker) (D : Step3.SlowData) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) (hf3 : Continuous D.f3) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun P => AMod S D γ θtip P i) (OMod S D I γ θtip) := by
  have hsub : OMod S D I γ θtip ⊆ OGSP S I γ θtip := fun P hP => hP.1
  have hM : ∀ i j, ContDiffOn ℝ ∞ (fun P => (mMod S D γ θtip P)ᵀ i j) (OMod S D I γ θtip) := fun i j =>
    (mMod_smooth S D hγ hsym htip hf3 j i).mono hsub
  have hr : ∀ j, ContDiffOn ℝ ∞ (fun P => rMod S D γ θtip P j) (OMod S D I γ θtip) := fun j =>
    (rMod_smooth S D hγ hsym htip hf3 j).mono hsub
  have hdet : ∀ P ∈ OMod S D I γ θtip, ((mMod S D γ θtip P)ᵀ).det ≠ 0 := fun P hP => by
    rw [Matrix.det_transpose]; exact hP.2
  exact (contDiffOn_inv_mulVec hM hr hdet i).neg.congr fun P _ => by simp [AMod]

/-! ### The constraints are conserved -/

/-- **`(c_j ∘ P)′ = 0` along the modulation ODE** ((P2′)(a), last conjunct; U1:154). -/
theorem cMod_deriv_zero (S : Shrinker) (D : Step3.SlowData) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) (hf3 : Continuous D.f3)
    (P : ℝ → P4) (s : Set ℝ) (τ : ℝ) (hP : P τ ∈ OMod S D I γ θtip)
    (hd : HasDerivWithinAt P (modField S D γ θtip (P τ)) s τ) (j : Fin 3) :
    HasDerivWithinAt (fun σ => cMod S D γ θtip j (P σ)) 0 s τ := by
  set Q := P τ with hQ
  have hc : HasFDerivAt (cMod S D γ θtip j) (fderiv ℝ (cMod S D γ θtip j) Q) Q :=
    (((cMod_smooth S D hγ hsym htip hf3 j).contDiffAt ((OGSP_open S hγ hsym).mem_nhds hP.1)).differentiableAt
      (by simp)).hasFDerivAt
  have h := hc.comp_hasDerivWithinAt τ hd
  set L := fderiv ℝ (cMod S D γ θtip j) Q with hL
  suffices h0 : L (modField S D γ θtip Q) = 0 by rw [h0] at h; exact h
  have hv : modField S D γ θtip Q = (Q.2.1 ^ 4) • eT + (-(1 / 4 - AMod S D γ θtip Q 0) * Q.2.1) • eL
      + (-(Q.2.1 * AMod S D γ θtip Q 1)) • eX + (D.lamt * Q.2.2.2 + AMod S D γ θtip Q 2) • eA := by
    simp only [modField, Lift.frameField, eT, eL, eX, eA]
    ext <;> simp
  have hLv : L (modField S D γ θtip Q) = Q.2.1 ^ 4 * L eT + (-(1 / 4 - AMod S D γ θtip Q 0) * Q.2.1) * L eL
      + (-(Q.2.1 * AMod S D γ θtip Q 1)) * L eX + (D.lamt * Q.2.2.2 + AMod S D γ θtip Q 2) * L eA := by
    rw [hv]; simp only [map_add, map_smul, smul_eq_mul]
  -- `mᵀ x = −r` for `x = 𝒜(Q)`
  have hunit : IsUnit ((mMod S D γ θtip Q)ᵀ).det := by
    rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.2 hP.2
  have hx : (mMod S D γ θtip Q)ᵀ *ᵥ AMod S D γ θtip Q = -rMod S D γ θtip Q := by
    simp only [AMod, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hxj := congrFun hx j
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply, Pi.neg_apply] at hxj
  simp only [mMod, rMod, dcMod, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hxj
  rw [hLv]
  rw [← hL] at hxj
  linear_combination hxj

/-- **Proposition (P2′)(a)** (WP-19-S `modulation_a_statement`, unchanged). -/
theorem modulation_a_holds : modulation_a_statement := by
  intro S D I γ θtip hγ hsym htip hf3
  exact ⟨OMod_open S D hγ hsym htip hf3, fun j => cMod_smooth S D hγ hsym htip hf3 j,
    fun i => AMod_smooth S D hγ hsym htip hf3 i,
    fun P s τ hP hd j => cMod_deriv_zero S D hγ hsym htip hf3 P s τ hP hd j⟩

/-- info: 'CWFlow.Hairclip.U1P.modulation_a_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modulation_a_holds

end CWFlow.Hairclip.U1P
