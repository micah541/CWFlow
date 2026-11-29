import CWFlow.Hairclip.U1P.U1B
import CWFlow.Hairclip.SAD1.HypT

/-!
# WP-19: **Theorem U-1 (a), (b) proved** (`U1_statement`), a stronger form, and the bridges to `EIReg`, `SAHypT`

Records `writeup/lean_wp/WP19/`.

* `U1ConclX`: `U1Concl` plus two fields (RC3 F-2, F-4): the chart set contains the whole strip
  `[τ₁, τ′] × ℝ` (`W_full`), and `|k uC| < 1` on the rectangle (`ku`). `U1X_statement` (hypotheses of `U1_statement`,
  conclusion `U1ConclX`) is **stronger** than `U1_statement`; this is a new statement in a new file (WP-19-S's
  statement files are unchanged).
* `U1X_holds : U1X_statement`, `U1_holds : U1_statement`.
* `eiReg_of_U1ConclX`: from `U1ConclX` (any `W`, `uC`), every slice `w(τ, ·)` satisfies `EIS.EIReg D (BU1 S)` as
  stated (RC3 F-2: the `(−1, 61)` interval is covered by `W_full`; no congruence lemma).
* `sa_u_smooth_of_U1Concl`, `sa_alpha_smooth_of_U1Concl`: the regularity fields `u_smooth`, `alpha_smooth` of
  `SAD1.SAHypT` (and `SAHyp`) for a `BSData` whose chart function and amplitude are those of U-1.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.U1P

open CWFlow.Curve CWFlow.Hairclip Step3 U1 GraphOp

/-- **The conclusion of U-1, stronger form** (RC3 F-2, F-4). -/
structure U1ConclX (S : Shrinker) (D : SlowData5) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (Aa Ab Aβ : P4 → ℝ)
    (t lam xi α : ℝ → ℝ) (τ₁ τ' : ℝ) (W : Set (ℝ × ℝ)) (uC : ℝ × ℝ → ℝ) : Prop
    extends U1Concl S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC where
  /-- the chart function is `C^∞` on the whole strip `[τ₁, τ′] × ℝ` (cut off past `±(60 + δ)`) -/
  W_full : Icc τ₁ τ' ×ˢ (univ : Set ℝ) ⊆ W
  /-- `|k uC| < 1` on the rectangle (RC3 F-4) -/
  ku : ∀ τ ∈ Icc τ₁ τ', ∀ x ∈ Icc (-XS) XS, |S.k x * uC (τ, x)| < 1

/-- **Theorem U-1 (a), (b), stronger form**: the hypotheses of `U1_statement`, the conclusion `U1ConclX`. -/
def U1X_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData5) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ),
    IsCDF I γ → SymAbout I γ θtip → SigmaTipBox S →
  ∀ (𝒪 : Set P4) (Aa Ab Aβ : P4 → ℝ), IsOpen 𝒪 →
    ContDiffOn ℝ ∞ Aa 𝒪 → ContDiffOn ℝ ∞ Ab 𝒪 → ContDiffOn ℝ ∞ Aβ 𝒪 →
  ∀ (t lam xi α : ℝ → ℝ) (τ₁ τ' : ℝ), τ₁ < τ' →
    (∀ τ ∈ Icc τ₁ τ', K5.framePt4 t lam xi α τ ∈ 𝒪 ∧ t τ ∈ I ∧ 0 < lam τ ∧
      HasDerivWithinAt t (lam τ ^ 4) (Icc τ₁ τ') τ ∧
      HasDerivWithinAt lam (-(1 / 4 - Aa (K5.framePt4 t lam xi α τ)) * lam τ) (Icc τ₁ τ') τ ∧
      HasDerivWithinAt xi (-(lam τ * Ab (K5.framePt4 t lam xi α τ))) (Icc τ₁ τ') τ ∧
      HasDerivWithinAt α (D.lamt * α τ + Aβ (K5.framePt4 t lam xi α τ)) (Icc τ₁ τ') τ) →
    (∀ τ ∈ Icc τ₁ τ', GSoAt S γ θtip ⟨t τ, lam τ, xi τ, α τ⟩) →
      ∃ (W : Set (ℝ × ℝ)) (uC : ℝ × ℝ → ℝ), U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC

set_option pp.parens true in
#print U1ConclX

set_option pp.parens true in
#print U1X_statement

/-- **Theorem U-1 (a), (b), stronger form, proved.** -/
theorem U1X_holds : U1X_statement := by
  intro S D I γ θtip hγ hsym htip 𝒪 Aa Ab Aβ h𝒪 hAa hAb hAβ t lam xi α τ₁ τ' hlt hpath hGS
  have H : U1Hyp S D I γ θtip 𝒪 Aa Ab Aβ t lam xi α τ₁ τ' :=
    ⟨hγ, hsym, htip, h𝒪, hAa, hAb, hAβ, hlt, hpath, hGS⟩
  obtain ⟨C⟩ := exists_pathChart S D.toSlowData I γ θtip hγ 𝒪 Aa Ab Aβ h𝒪 hAa hAb hAβ t lam xi α τ₁ τ' hlt
    hpath hGS
  have hA := C.f_A H
  have hB := C.f_B H
  have hV0 := C.f_V0 H
  have hV2 := C.f_V2 H
  refine ⟨C.Om, C.uC,
    { path_smooth := C.f_path_smooth H
      mod_smooth := C.f_mod_smooth H
      W_open := C.Om_open
      rect_sub := fun p hp => C.mem_Om hp.1
      u_smooth := C.uC_sm
      u_chart := C.f_u_chart H
      u_gsU := C.f_u_gsU H
      u_even := C.f_u_even H
      w_cont := C.f_w_cont H
      w_tau := C.f_w_tau H
      w_d5 := C.f_w_d5 H
      w_d5_cont := C.f_w_d5_cont H
      w_d5_bdd := C.f_w_d5_bdd H
      w_lip := C.f_w_lip H
      w_far := C.f_w_far H
      w_eq := C.f_w_eq H
      w_eq_x := C.f_w_eq_x H
      v_jet4 := C.f_v_jet4 H
      v_ends := C.f_v_ends H
      v4_bdd := C.f_v4_bdd H
      A_deriv := hA.1
      A_cont := hA.2
      B_deriv := hB.1
      B_cont := hB.2
      V0_deriv := hV0.1
      V0_cont := hV0.2
      V2_deriv := hV2.1
      V2_cont := hV2.2
      Lam_deriv := fun τ hτ => by
        have h := ((hA.1 τ hτ).add ((hB.1 τ hτ).const_mul epsE)).add
          (((hV0.1 τ hτ).add ((hV2.1 τ hτ).const_mul epsI)).const_mul muL)
        exact h
      ibp0 := C.f_ibp0 H
      W_full := fun p hp => C.mem_Om hp.1
      ku := C.f_ku H }⟩

/-- **Theorem U-1 (a), (b) proved** (WP-19-S `U1_statement`, unchanged). -/
theorem U1_holds : U1_statement := by
  intro S D I γ θtip hγ hsym htip 𝒪 Aa Ab Aβ h𝒪 hAa hAb hAβ t lam xi α τ₁ τ' hlt hpath hGS
  obtain ⟨W, uC, h⟩ := U1X_holds S D I γ θtip hγ hsym htip 𝒪 Aa Ab Aβ h𝒪 hAa hAb hAβ t lam xi α τ₁ τ' hlt hpath hGS
  exact ⟨W, uC, h.toU1Concl⟩

/-! ### Bridge: `U1ConclX → EIReg` (RC3 F-2) -/

/-- **Every slice of a `U1ConclX` chart is in `EIReg`** (the regularity class of the `E_I` lemma, `EIS/Hyp.lean`,
unchanged). -/
theorem eiReg_of_U1ConclX {S : Shrinker} {D : SlowData5} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} {Aa Ab Aβ : P4 → ℝ}
    {t lam xi α : ℝ → ℝ} {τ₁ τ' : ℝ} {W : Set (ℝ × ℝ)} {uC : ℝ × ℝ → ℝ}
    (h : U1ConclX S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC) {τ : ℝ} (hτ : τ ∈ Icc τ₁ τ') :
    EIS.EIReg D.toSlowData (BU1 S) (fun y => wFun D.toSlowData α uC (τ, y)) := by
  have hsl : ∀ x, ContDiffAt ℝ ∞ (fun y => uC (τ, y)) x := fun x =>
    contDiffAt_slice h.W_open h.u_smooth (h.W_full ⟨hτ, mem_univ x⟩)
  have h4 : ∀ x, ContDiffAt ℝ 4 (fun y => wFun D.toSlowData α uC (τ, y)) x := fun x => by
    show ContDiffAt ℝ 4 (fun y => uC (τ, y) - α τ * D.psi3 y - α τ ^ 2 * D.h2 y) x
    exact (((hsl x).of_le (Lift.natCast_le_infty 4)).sub (contDiffAt_const.mul (D.psi3_contDiff.contDiffAt))).sub
      (contDiffAt_const.mul (D.h2_contDiff.contDiffAt))
  obtain ⟨M, hM⟩ := h.w_d5_bdd
  obtain ⟨M2, hM2⟩ := D.psi3_jet_bound S 5
  obtain ⟨M3, hM3⟩ := D.h2_jet_bound S 5
  have h60 : ∀ x ∈ Icc (0 : ℝ) 60, x ∈ Icc (-XS) XS := fun x hx =>
    ⟨by unfold XS; linarith [hx.1], by unfold XS; linarith [hx.2]⟩
  have h60' : ∀ x ∈ Icc (0 : ℝ) 60, x ∈ Icc (-60 : ℝ) 60 := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have hev : ∀ᶠ y in 𝓝 (0 : ℝ), (fun y => wFun D.toSlowData α uC (τ, y)) (-y)
      = (fun y => wFun D.toSlowData α uC (τ, y)) y := by
    refine Filter.eventually_of_mem (Icc_mem_nhds (a := -XS) (b := XS) (by norm_num [XS]) (by norm_num [XS]))
      fun y hy => ?_
    show uC (τ, -y) - α τ * D.psi3 (-y) - α τ ^ 2 * D.h2 (-y) = uC (τ, y) - α τ * D.psi3 y - α τ ^ 2 * D.h2 y
    rw [h.u_even (τ, y) ⟨hτ, hy⟩, D.psi3_even, D.h2_even]
  refine ⟨fun x _ => (h4 x).contDiffWithinAt, fun x _ hB => ?_,
    ⟨M, fun x hx hB => hM (τ, x) ⟨hτ, h60 x hx⟩ hB⟩,
    fun x _ hB => ⟨(D.psi3_contDiffAt hB).of_le (Lift.natCast_le_infty 5),
      (D.h2_contDiffAt hB).of_le (Lift.natCast_le_infty 5)⟩,
    ⟨max M2 M3, fun x hx hB => ⟨(hM2 x (h60' x hx) hB).trans (le_max_left _ _),
      (hM3 x (h60' x hx) hB).trans (le_max_right _ _)⟩⟩, zB_BU1 S, ?_, ?_⟩
  · show ContDiffAt ℝ 5 (fun y => uC (τ, y) - α τ * D.psi3 y - α τ ^ 2 * D.h2 y) x
    exact (((hsl x).of_le (Lift.natCast_le_infty 5)).sub (contDiffAt_const.mul
      ((D.psi3_contDiffAt hB).of_le (Lift.natCast_le_infty 5)))).sub
      (contDiffAt_const.mul ((D.h2_contDiffAt hB).of_le (Lift.natCast_le_infty 5)))
  · rw [← iteratedDeriv_one]; exact iteratedDeriv_odd_zero hev (by decide)
  · exact iteratedDeriv_odd_zero hev (by decide)

/-! ### Bridge: `U1Concl → SAHypT` regularity fields -/

/-- `SAHypT.u_smooth` (= `SAHyp.u_smooth`) for a `BSData` whose chart function is the U-1 chart on the rectangle. -/
theorem sa_u_smooth_of_U1Concl {S : Shrinker} {D : SlowData5} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} {Aa Ab Aβ : P4 → ℝ}
    {t lam xi α : ℝ → ℝ} {τ₁ τ' : ℝ} {W : Set (ℝ × ℝ)} {uC : ℝ × ℝ → ℝ}
    (h : U1Concl S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC) (B : BSData) (h1 : B.τ₁ = τ₁)
    (hu : ∀ p ∈ rect τ₁ τ', B.u p = uC p) :
    ContDiffOn ℝ ∞ B.u (Icc B.τ₁ τ' ×ˢ Icc (-XS) XS) := by
  rw [h1]
  exact (h.u_smooth.mono h.rect_sub).congr fun p hp => hu p hp

/-- `SAHypT.alpha_smooth` (= `SAHyp.alpha_smooth`) for a `BSData` whose amplitude is the U-1 path's. -/
theorem sa_alpha_smooth_of_U1Concl {S : Shrinker} {D : SlowData5} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    {Aa Ab Aβ : P4 → ℝ} {t lam xi α : ℝ → ℝ} {τ₁ τ' : ℝ} {W : Set (ℝ × ℝ)} {uC : ℝ × ℝ → ℝ}
    (h : U1Concl S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC) (B : BSData) (h1 : B.τ₁ = τ₁)
    (hα : ∀ τ ∈ Icc τ₁ τ', B.alpha τ = α τ) :
    ContDiffOn ℝ ∞ B.alpha (Icc B.τ₁ τ') := by
  rw [h1]
  exact h.path_smooth.2.2.2.congr fun τ hτ => hα τ hτ

/-- `w(τ, ·)` of the `BSData` is `C⁴` on `[xIR0, xOR1]` and equals the U-1 `w`; so `SAHypT.w_contDiffOn` holds
without `SAHypT`. -/
theorem sa_w_eq_of_U1Concl {D : SlowData5} {α : ℝ → ℝ} {uC : ℝ × ℝ → ℝ} {τ₁ τ' : ℝ} (B : BSData)
    (hu : ∀ p ∈ rect τ₁ τ', B.u p = uC p) (hα : ∀ τ ∈ Icc τ₁ τ', B.alpha τ = α τ) {τ : ℝ}
    (hτ : τ ∈ Icc τ₁ τ') : ∀ x ∈ Icc (-XS) XS, B.w D.toSlowData τ x = wFun D.toSlowData α uC (τ, x) := by
  intro x hx
  simp only [BSData.w, BSData.uAt, wOf, wFun, hu (τ, x) ⟨hτ, hx⟩, hα τ hτ]

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.U1P.U1X_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms U1X_holds

/-- info: 'CWFlow.Hairclip.U1P.U1_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms U1_holds

/-- info: 'CWFlow.Hairclip.U1P.eiReg_of_U1ConclX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eiReg_of_U1ConclX

/-- info: 'CWFlow.Hairclip.U1P.sa_u_smooth_of_U1Concl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sa_u_smooth_of_U1Concl

/-- info: 'CWFlow.Hairclip.U1P.sa_alpha_smooth_of_U1Concl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sa_alpha_smooth_of_U1Concl

end CWFlow.Hairclip.U1P
