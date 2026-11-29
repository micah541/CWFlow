import CWFlow.Hairclip.U1P.U1DBridge
import CWFlow.Hairclip.U1P.ContSetMod
import CWFlow.Hairclip.M1Tip
import CWFlow.Hairclip.M1FrameLaw

/-!
# WP-19e: glue for U-1 (d) (review R_WP19d O-2, C-1)

Records `writeup/lean_wp/WP19e/`.

* C-1. `tipS_k0`, `tipS_D`: the two `S₁` hypotheses of `U1d_statement` (`3/2 ≤ k(0)`, `‖S₁(0)‖ ≤ 3`) follow from
  `Num.TipS` (`M1Tip.lean`: `k(0) ≥ 1.5398`, `D = ‖S₁(0)‖ ≤ 2.5009`). `U1d_of_tipS`: U-1 (d) with `Num.TipS` in
  place of the two numbers.
* O-2 (iii). `Iend_zero_eq`: `Iend 0 ↑T = Ioo 0 T`, so the (P2′)(c) lemmas (stated on `Iend`) apply to the flow
  interval `Ioo 0 T` of `IsFlow.lift_isCDF` / `symAbout_of_isFlow`.
* O-2 (ii). `700 ≤ Ymax(τ)`: `ymax_ge_of_lam_le` (`0 < λ(τ) ≤ λ₁`); `ymax_ge_of_modLaw` (from
  `M1.ModLaw.lam_antitoneOn`, `4ā < 1`); `lam_le_of_path` (the same on `[τ₁, τ′]` from the path ODE with `a ≤ ¼`).
* O-2 (i). `sa_smooth_of_modulation`: the (P2′)(b) path on `[τ₁, τ′]` + `MemReg` on `[τ₁, τ′]` + `a ≤ ¼` along the
  path ⇒ `SAHypT.smooth` (the committed field, literally) for a `BSData` whose path is `P` and `B.τ₁ = τ₁`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.U1P

open CWFlow.Curve CWFlow.Hairclip Step3 U1

/-! ### C-1: the `S₁` facts from `Num.TipS` -/

theorem tipS_k0 {S : Shrinker} (hN : Hairclip.Num.TipS S) : 3 / 2 ≤ S.k 0 :=
  le_trans (by norm_num) hN.k0_ge

theorem tipS_D {S : Shrinker} (hN : Hairclip.Num.TipS S) : ‖S.Γ 0‖ ≤ 3 :=
  le_trans (show S.D ≤ 2.5009 from hN.D_le) (by norm_num)

/-- **U-1 (d), regularity part, with `Num.TipS`** in place of the two `S₁` numbers. -/
theorem U1d_of_tipS (S : Shrinker) (hN : Hairclip.Num.TipS S) (D : SlowData) (I : Set ℝ) (γ : ℝ × ℝ → ℂ)
    (θtip : ℝ) (hγ : IsCDF I γ) (𝒪 : Set P4) (Aa Ab Aβ : P4 → ℝ) (h𝒪 : IsOpen 𝒪)
    (hAa : ContDiffOn ℝ ∞ Aa 𝒪) (hAb : ContDiffOn ℝ ∞ Ab 𝒪) (hAβ : ContDiffOn ℝ ∞ Aβ 𝒪)
    (t lam xi α : ℝ → ℝ) (τ₁ τ' Y₁ : ℝ) (hlt : τ₁ < τ') (hY : 184 < Y₁)
    (hpath : ∀ τ ∈ Icc τ₁ τ', K5.framePt4 t lam xi α τ ∈ 𝒪 ∧ t τ ∈ I ∧ 0 < lam τ ∧
      HasDerivWithinAt t (lam τ ^ 4) (Icc τ₁ τ') τ ∧
      HasDerivWithinAt lam (-(1 / 4 - Aa (K5.framePt4 t lam xi α τ)) * lam τ) (Icc τ₁ τ') τ ∧
      HasDerivWithinAt xi (-(lam τ * Ab (K5.framePt4 t lam xi α τ))) (Icc τ₁ τ') τ ∧
      HasDerivWithinAt α (D.lamt * α τ + Aβ (K5.framePt4 t lam xi α τ)) (Icc τ₁ τ') τ)
    (hG : ∀ τ ∈ Icc τ₁ τ', ∃ u θ h ϑ : ℝ → ℝ,
      GRayAt S (FramePt.curve ⟨t τ, lam τ, xi τ, α τ⟩ γ) θtip Y₁ u θ h ϑ) :
    ∃ (W : Set (ℝ × ℝ)) (Θr H : ℝ × ℝ → ℝ), U1dConcl S γ θtip t lam xi α τ₁ τ' Y₁ W Θr H :=
  U1d_holds S D I γ θtip hγ (tipS_k0 hN) (tipS_D hN) 𝒪 Aa Ab Aβ h𝒪 hAa hAb hAβ t lam xi α τ₁ τ' Y₁ hlt hY
    hpath hG

/-! ### O-2 (iii): `Iend 0 ↑T = Ioo 0 T` -/

theorem Iend_zero_eq (T : ℝ) : Iend 0 (T : EReal) = Ioo 0 T := by
  ext t
  simp only [Iend, Set.mem_ofPred_eq, mem_Ioo, EReal.coe_lt_coe_iff]

/-! ### O-2 (ii): `700 ≤ Ymax(τ)` -/

theorem ymax_ge_of_lam_le {B : BSData} {τ : ℝ} (h0 : 0 < B.lam τ) (h : B.lam τ ≤ B.lam1) :
    700 ≤ B.Ymax τ := by
  unfold BSData.Ymax
  rw [le_div_iff₀ h0]
  nlinarith

/-- `700 ≤ Ymax(τ)` on the modulation interval, from `M1.ModLaw.lam_antitoneOn` (`4ā < 1`). -/
theorem ymax_ge_of_modLaw {τ₁ : ℝ} {Dm : ENNReal} {t lam xi a b : ℝ → ℝ} {abar bbar : ℝ}
    (hM : M1.ModLaw τ₁ Dm t lam xi a b abar bbar) (ha4 : 4 * abar < 1) {B : BSData} (hτ₁ : B.τ₁ = τ₁)
    (hlam : ∀ τ ∈ M1.modDom τ₁ Dm, B.lam τ = lam τ) :
    ∀ τ ∈ M1.modDom τ₁ Dm, 700 ≤ B.Ymax τ := by
  intro τ hτ
  have h1 : τ₁ ∈ M1.modDom τ₁ Dm := M1.self_mem_modDom hM.Dm_pos
  have hle := hM.lam_antitoneOn ha4 h1 hτ hτ.1
  have e1 : B.lam1 = lam τ₁ := by
    show B.lam B.τ₁ = _
    rw [hτ₁]; exact hlam τ₁ h1
  refine ymax_ge_of_lam_le ?_ ?_
  · rw [hlam τ hτ]; exact hM.lam_pos τ hτ
  · rw [hlam τ hτ, e1]; exact hle

/-- `λ(τ) ≤ λ(τ₁)` on `[τ₁, τ′]` from `λ′ = −(¼ − a)λ` within `[τ₁, τ′]`, `a ≤ ¼`, `λ > 0` (the argument of
`M1.ModLaw.lam_antitoneOn`). -/
theorem lam_le_of_path {lam A : ℝ → ℝ} {τ₁ τ' : ℝ}
    (hd : ∀ τ ∈ Icc τ₁ τ', HasDerivWithinAt lam (-(1 / 4 - A τ) * lam τ) (Icc τ₁ τ') τ)
    (hpos : ∀ τ ∈ Icc τ₁ τ', 0 < lam τ) (hA : ∀ τ ∈ Icc τ₁ τ', A τ ≤ 1 / 4) :
    ∀ τ ∈ Icc τ₁ τ', lam τ ≤ lam τ₁ := by
  intro τ hτ
  have hanti : AntitoneOn lam (Icc τ₁ τ') :=
    M1.antitoneOn_of_hasDerivWithinAt ordConnected_Icc hd fun x hx => by
      have h1 := hA x hx
      have h2 := hpos x hx
      nlinarith
  exact hanti ⟨le_rfl, hτ.1.trans hτ.2⟩ hτ hτ.1

/-! ### O-2 (i): the composite (P2′)(b) path + `MemReg` ⇒ `SAHypT.smooth` -/

/-- **`SAHypT.smooth` along a modulation solution.** `P` solves the (P2′)(b) ODE in `𝒪 = OMod` on `[τ₁, τ′]`
(one-sided within `Ici τ₁`, as `modulation_b_holds` gives it), `a = 𝒜(P)₀ ≤ ¼` along it, and the `BSData` `B` has
path `P`, `B.τ₁ = τ₁` and the members GS, G (`MemReg`) on `[τ₁, τ′]`. Then the committed field `SAHypT.smooth`
holds, and `B.f τ y = ∂_y H(τ, y)` for the U-1 (d) chart `H`. -/
theorem sa_smooth_of_modulation (S : Shrinker) (hN : Hairclip.Num.TipS S) (D : SlowData6) (I : Set ℝ)
    (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (P : ℝ → P4) (τ₁ τ' : ℝ) (hlt : τ₁ < τ')
    (hsol : ∀ τ ∈ Icc τ₁ τ', P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (ha : ∀ τ ∈ Icc τ₁ τ', AMod S D.toSlowData γ θtip (P τ) 0 ≤ 1 / 4)
    {B : BSData} (hτ₁ : B.τ₁ = τ₁) (hP : ∀ τ ∈ Icc τ₁ τ', B.P τ = ⟨(P τ).1, (P τ).2.1, (P τ).2.2.1, (P τ).2.2.2⟩)
    (hmem : ∀ τ ∈ Icc τ₁ τ', MemReg S γ θtip B τ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2))
      (Icc B.τ₁ τ' ×ˢ Icc (Real.log 14) (Real.log 700)) := by
  have hf3 := D.f3_cont
  -- the path hypotheses of U-1, as in `U1_along_modulation`
  have hpath : ∀ τ ∈ Icc τ₁ τ', K5.framePt4 (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1)
      (fun τ => (P τ).2.2.2) τ ∈ OMod S D.toSlowData I γ θtip ∧ (P τ).1 ∈ I ∧ 0 < (P τ).2.1 ∧
      HasDerivWithinAt (fun τ => (P τ).1) ((P τ).2.1 ^ 4) (Icc τ₁ τ') τ ∧
      HasDerivWithinAt (fun τ => (P τ).2.1)
        (-(1 / 4 - AMod S D.toSlowData γ θtip (P τ) 0) * (P τ).2.1) (Icc τ₁ τ') τ ∧
      HasDerivWithinAt (fun τ => (P τ).2.2.1) (-((P τ).2.1 * AMod S D.toSlowData γ θtip (P τ) 1))
        (Icc τ₁ τ') τ ∧
      HasDerivWithinAt (fun τ => (P τ).2.2.2)
        (D.toSlowData.lamt * (P τ).2.2.2 + AMod S D.toSlowData γ θtip (P τ) 2) (Icc τ₁ τ') τ := by
    intro τ hτ
    obtain ⟨hO, hd⟩ := hsol τ hτ
    have hd' : HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Icc τ₁ τ') τ :=
      hd.mono fun z hz => hz.1
    have e1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd'
    have hd2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd'
    have e2 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd2
    have hd3 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd2
    have e3 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ hd3
    have e4 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ hd3
    exact ⟨hO, hO.1.1, hO.1.2.1, e1, e2, e3, e4⟩
  -- `700 ≤ Ymax(τ)`
  have hY : ∀ τ ∈ Icc τ₁ τ', 700 ≤ B.Ymax τ := by
    intro τ hτ
    have hl := lam_le_of_path (fun τ hτ => (hpath τ hτ).2.2.2.2.1) (fun τ hτ => (hpath τ hτ).2.2.1) ha τ hτ
    have hτ1 : τ₁ ∈ Icc τ₁ τ' := ⟨le_rfl, hlt.le⟩
    refine ymax_ge_of_lam_le ?_ ?_
    · show 0 < (B.P τ).lam
      rw [hP τ hτ]; exact (hpath τ hτ).2.2.1
    · show (B.P τ).lam ≤ (B.P B.τ₁).lam
      rw [hP τ hτ, hτ₁, hP τ₁ hτ1]; exact hl
  -- the (G)-witnesses on `[14, 700]`
  have hG : ∀ τ ∈ Icc τ₁ τ', ∃ u θ h ϑ : ℝ → ℝ,
      GRayAt S (FramePt.curve ⟨(P τ).1, (P τ).2.1, (P τ).2.2.1, (P τ).2.2.2⟩ γ) θtip 700 u θ h ϑ := by
    intro τ hτ
    have hg := gRayAt_of_mem (hmem τ hτ).1 (hmem τ hτ).2 (hY τ hτ)
    rw [hP τ hτ] at hg
    exact ⟨_, _, _, _, hg⟩
  obtain ⟨W, Θr, H, hU⟩ := U1d_of_tipS S hN D.toSlowData I γ θtip hγ (OMod S D.toSlowData I γ θtip) _ _ _
    (OMod_open S D.toSlowData hγ hsym htip hf3) (AMod_smooth S D.toSlowData hγ hsym htip hf3 0)
    (AMod_smooth S D.toSlowData hγ hsym htip hf3 1) (AMod_smooth S D.toSlowData hγ hsym htip hf3 2)
    (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1) (fun τ => (P τ).2.2.2) τ₁ τ' 700 hlt
    (by norm_num) hpath hG
  exact (sa_smooth_of_U1d hU hτ₁ hP hY fun τ hτ => hmem τ hτ).2

/-- info: 'CWFlow.Hairclip.U1P.U1d_of_tipS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms U1d_of_tipS

/-- info: 'CWFlow.Hairclip.U1P.Iend_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Iend_zero_eq

/-- info: 'CWFlow.Hairclip.U1P.ymax_ge_of_modLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ymax_ge_of_modLaw

/-- info: 'CWFlow.Hairclip.U1P.sa_smooth_of_modulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sa_smooth_of_modulation

end CWFlow.Hairclip.U1P
