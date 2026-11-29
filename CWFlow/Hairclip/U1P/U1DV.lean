import CWFlow.Hairclip.U1P.U1DVStatement
import CWFlow.Hairclip.U1P.U1DGlue

/-!
# WP-19e: U-1 (d), regularity part, on the moving far region: proof and the `Ymax` bridge (review R_WP19d O-1)

Records `writeup/lean_wp/WP19e/`.

* `U1dV_holds : U1dV_statement`. As `U1d_holds`, with WP-19e `rayFamilyV_of_tip` in place of `rayFamily_of_tip`;
  the arm bound is taken against `Y₁ = min_{[τ₁, τ′]} Yt > 184` (compactness).
* `ymax_continuousOn`: `Ymax = 700λ₁/λ` is continuous on `[τ₁, τ′]` (path ODE, `λ > 0`).
* `f_smoothV_of_U1dV` (bridge): for a `BSData` with path `P(τ)` and members GS, G on `[τ₁, τ′]`: `B.f τ y = ∂_yH(τ, y)`
  on the whole region `14 ≤ y ≤ Ymax(τ)`; `(τ, y) ↦ B.f τ y` is `C^∞` on that region, and so is
  `(τ, s) ↦ B.f τ (e^s)` on `{τ ∈ [τ₁, τ′], ln 14 ≤ s ≤ ln Ymax(τ)}` (U1:173 "in the region where (G) holds").
* `f_smoothV_of_modulation`: the same along a (P2′)(b) solution, all path hypotheses discharged
  (as `sa_smooth_of_modulation`).
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.U1P

open CWFlow.Curve CWFlow.Hairclip Step3 U1

/-- **U-1 (d), regularity part, moving top, proved.** -/
theorem U1dV_holds : U1dV_statement := by
  intro S D I γ θtip hγ hk0 hD 𝒪 Aa Ab Aβ h𝒪 hAa hAb hAβ t lam xi α τ₁ τ' Yt hlt hYc hY hpath hG
  have hXS : (0 : ℝ) < XS := by norm_num [XS]
  -- the lowest top
  obtain ⟨τm, hτm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hlt.le) hYc
  set Y₁ := Yt τm with hY₁
  have hY₁184 : 184 < Y₁ := hY τm hτm
  have hY₁le : ∀ τ ∈ Icc τ₁ τ', Y₁ ≤ Yt τ := fun τ hτ => hmin hτ
  have hY0 : yG0 < Y₁ := by unfold yG0; linarith
  have hGS : ∀ τ ∈ Icc τ₁ τ', GSoAt S γ θtip ⟨t τ, lam τ, xi τ, α τ⟩ := fun τ hτ => by
    obtain ⟨u, θ, h, ϑ, hg⟩ := hG τ hτ
    exact ⟨u, θ, hg.1.tip, hg.1.tip0, hg.2.1, hg.2.2⟩
  obtain ⟨C⟩ := exists_pathChart S D I γ θtip hγ 𝒪 Aa Ab Aβ h𝒪 hAa hAb hAβ t lam xi α τ₁ τ' hlt hpath hGS
  set Γ : ℝ × ℝ → ℂ := frameCurve γ C.t' C.lam' C.xi' with hΓdef
  set U : Set (ℝ × ℝ) := C.V ×ˢ univ with hUdef
  have hUo : IsOpen U := C.V_open.prod isOpen_univ
  have hΓeq : ∀ τ ∈ Icc τ₁ τ', (fun z => Γ (τ, z)) = FramePt.curve ⟨t τ, lam τ, xi τ, α τ⟩ γ := by
    intro τ hτ
    obtain ⟨e1, e2, e3, -⟩ := C.eq τ hτ
    funext z
    simp only [hΓdef, frameCurve, FramePt.curve, e1, e2, e3]
  choose! uf θf hf ϑf hgf using hG
  have hgf' : ∀ τ ∈ Icc τ₁ τ', GRayAt S (fun z => Γ (τ, z)) θtip (Yt τ) (uf τ) (θf τ) (hf τ) (ϑf τ) :=
    fun τ hτ => by rw [hΓeq τ hτ]; exact hgf τ hτ
  have hUτ : ∀ τ ∈ Icc τ₁ τ', ∀ z : ℝ, (τ, z) ∈ U := fun τ hτ z => ⟨C.Icc_V hτ, mem_univ _⟩
  -- the arm bound against the lowest top
  have harm : ∀ τ ∈ Icc τ₁ τ', ∀ x ∈ Icc (0 : ℝ) XS, S.rayY (Γ (τ, θf τ x)) < Y₁ := fun τ hτ => by
    have hg := hgf' τ hτ
    exact arm_rayY_lt S hXS hg.1.tip (hg.2.1 0 ⟨by norm_num [XS], by norm_num [XS]⟩) hk0
      (fun x hx => (hg.2.2 x hx).le) hD (by norm_num [XS]; linarith)
  obtain ⟨W, Θr, H, hWo, hKW, hΘ, hH, hgraph, hEq⟩ :=
    rayFamilyV_of_tip (S := S) (Γ := Γ) (U := U) (L := XS) (Y₀ := yG0) (Y₁ := Y₁) (θtip := θtip) (Yt := Yt)
      (u := fun p => uf p.1 p.2) (θ := fun p => θf p.1 p.2) (h := fun p => hf p.1 p.2)
      (ϑ := fun p => ϑf p.1 p.2) hUo C.Γ_sm hXS hY0 hlt.le hY₁le hYc
      (fun τ hτ => ⟨(hgf' τ hτ).1.tip, (hgf' τ hτ).1.tip0, (hgf' τ hτ).2.1, fun x _ => hUτ τ hτ _⟩)
      (fun τ hτ => ⟨(hgf' τ hτ).linked, fun y _ => hUτ τ hτ _⟩) harm
  refine ⟨W, Θr, H, ⟨hWo, hKW, hΘ, hH, fun p hp => ?_, fun τ hτ u' θ' h' ϑ' hg' y hy => ?_⟩⟩
  · rw [← hΓeq p.1 hp.1]; exact hgraph p hp
  · rw [← hΓeq τ hτ] at hg'
    have htu := tipChart_unique S _ XS u' θ' (uf τ) (θf τ) hg'.1.tip (hgf' τ hτ).1.tip
      (hg'.1.tip0.trans (hgf' τ hτ).1.tip0.symm) hg'.2.1
    have hsub : Icc (0 : ℝ) XS ⊆ Icc (-XS) XS := Icc_subset_Icc_left (by norm_num [XS])
    have hY0τ : yG0 < Yt τ := hY0.trans_le (hY₁le τ hτ)
    have hl' : LinkedRay S (fun z => Γ (τ, z)) XS yG0 (Yt τ) (θf τ) h' ϑ' := by
      refine ⟨hg'.1.ray, ?_, ?_⟩
      · obtain ⟨x₀, hx₀, e⟩ := hg'.1.link
        exact ⟨x₀, hx₀, e.trans (htu x₀ (hsub hx₀)).1⟩
      · have e0 := (htu 0 ⟨by norm_num [XS], by norm_num [XS]⟩).1
        have eL := (htu XS ⟨by norm_num [XS], le_rfl⟩).1
        rw [← e0, ← eL]; exact hg'.1.dir
    have := rayChart_unique S hXS hY0τ (hgf' τ hτ).1.tip ((hgf' τ hτ).arm hk0 hD (hY τ hτ)) hl'
      (hgf' τ hτ).linked y hy
    obtain ⟨e1, e2⟩ := hEq (τ, y) ⟨hτ, hy⟩
    exact ⟨this.2.trans e2.symm, this.1.trans e1.symm⟩

/-- U-1 (d) on the moving region with `Num.TipS` in place of the two `S₁` numbers. -/
theorem U1dV_of_tipS (S : Shrinker) (hN : Hairclip.Num.TipS S) (D : SlowData) (I : Set ℝ) (γ : ℝ × ℝ → ℂ)
    (θtip : ℝ) (hγ : IsCDF I γ) (𝒪 : Set P4) (Aa Ab Aβ : P4 → ℝ) (h𝒪 : IsOpen 𝒪)
    (hAa : ContDiffOn ℝ ∞ Aa 𝒪) (hAb : ContDiffOn ℝ ∞ Ab 𝒪) (hAβ : ContDiffOn ℝ ∞ Aβ 𝒪)
    (t lam xi α : ℝ → ℝ) (τ₁ τ' : ℝ) (Yt : ℝ → ℝ) (hlt : τ₁ < τ') (hYc : ContinuousOn Yt (Icc τ₁ τ'))
    (hY : ∀ τ ∈ Icc τ₁ τ', 184 < Yt τ)
    (hpath : ∀ τ ∈ Icc τ₁ τ', K5.framePt4 t lam xi α τ ∈ 𝒪 ∧ t τ ∈ I ∧ 0 < lam τ ∧
      HasDerivWithinAt t (lam τ ^ 4) (Icc τ₁ τ') τ ∧
      HasDerivWithinAt lam (-(1 / 4 - Aa (K5.framePt4 t lam xi α τ)) * lam τ) (Icc τ₁ τ') τ ∧
      HasDerivWithinAt xi (-(lam τ * Ab (K5.framePt4 t lam xi α τ))) (Icc τ₁ τ') τ ∧
      HasDerivWithinAt α (D.lamt * α τ + Aβ (K5.framePt4 t lam xi α τ)) (Icc τ₁ τ') τ)
    (hG : ∀ τ ∈ Icc τ₁ τ', ∃ u θ h ϑ : ℝ → ℝ,
      GRayAt S (FramePt.curve ⟨t τ, lam τ, xi τ, α τ⟩ γ) θtip (Yt τ) u θ h ϑ) :
    ∃ (W : Set (ℝ × ℝ)) (Θr H : ℝ × ℝ → ℝ), U1dVConcl S γ θtip t lam xi α τ₁ τ' Yt W Θr H :=
  U1dV_holds S D I γ θtip hγ (tipS_k0 hN) (tipS_D hN) 𝒪 Aa Ab Aβ h𝒪 hAa hAb hAβ t lam xi α τ₁ τ' Yt hlt hYc
    hY hpath hG

/-! ### The `Ymax` bridge -/

/-- `Ymax = 700λ₁/λ` is continuous on `[τ₁, τ′]` when the path `λ` is (`λ > 0`). -/
theorem ymax_continuousOn {B : BSData} {lam : ℝ → ℝ} {τ₁ τ' : ℝ}
    (hl : ContinuousOn lam (Icc τ₁ τ')) (hpos : ∀ τ ∈ Icc τ₁ τ', 0 < lam τ)
    (hB : ∀ τ ∈ Icc τ₁ τ', B.lam τ = lam τ) : ContinuousOn B.Ymax (Icc τ₁ τ') := by
  have h1 : ContinuousOn (fun τ => 700 * B.lam1 / lam τ) (Icc τ₁ τ') :=
    continuousOn_const.div hl fun τ hτ => (hpos τ hτ).ne'
  refine h1.congr fun τ hτ => ?_
  show 700 * B.lam1 / B.lam τ = _
  rw [hB τ hτ]

/-- **Bridge: U-1 (d) on the moving region ⇒ the slope `B.f` is `C^∞` where (G) holds.** -/
theorem f_smoothV_of_U1dV {S : Shrinker} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} {t lam xi α : ℝ → ℝ} {τ₁ τ' : ℝ}
    {W : Set (ℝ × ℝ)} {Θr H : ℝ × ℝ → ℝ} {B : BSData}
    (hU : U1dVConcl S γ θtip t lam xi α τ₁ τ' B.Ymax W Θr H)
    (hP : ∀ τ ∈ Icc τ₁ τ', B.P τ = ⟨t τ, lam τ, xi τ, α τ⟩)
    (hY : ∀ τ ∈ Icc τ₁ τ', yG0 < B.Ymax τ)
    (hmem : ∀ τ ∈ Icc τ₁ τ', MemGS S γ θtip B τ ∧ MemG S γ θtip B τ) :
    (∀ p ∈ regionV τ₁ τ' yG0 B.Ymax, B.f p.1 p.2 = pθ H p) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => B.f p.1 p.2) (regionV τ₁ τ' yG0 B.Ymax) ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2))
        {q : ℝ × ℝ | q.1 ∈ Icc τ₁ τ' ∧ q.2 ∈ Icc (Real.log 14) (Real.log (B.Ymax q.1))} := by
  have hfeq : ∀ p ∈ regionV τ₁ τ' yG0 B.Ymax, B.f p.1 p.2 = pθ H p := by
    rintro ⟨τ, y⟩ ⟨hτ, hy⟩
    have hg : GRayAt S ((B.P τ).curve γ) θtip (B.Ymax τ) (B.uAt τ) (fun x => B.θ (τ, x)) (fun y => B.h (τ, y))
        (fun y => B.ϑ (τ, y)) :=
      ⟨(hmem τ hτ).2.1, fun x hx => ((hmem τ hτ).1.2.2.1 x hx).trans_lt (by norm_num),
        fun x hx => ((hmem τ hτ).1.2.2.2 x hx).trans_lt (by norm_num)⟩
    rw [hP τ hτ] at hg
    have huniq := hU.unique τ hτ _ _ _ _ hg
    have hW : (τ, y) ∈ W := hU.region_sub ⟨hτ, hy⟩
    have hd : DifferentiableAt ℝ H (τ, y) :=
      (hU.H_smooth.contDiffAt (hU.W_open.mem_nhds hW)).differentiableAt (by simp)
    have h1 : HasDerivWithinAt (fun z => B.h (τ, z)) (pθ H (τ, y)) (Icc yG0 (B.Ymax τ)) y :=
      (hasDerivAt_pθ hd).hasDerivWithinAt.congr_of_mem (fun z hz => (huniq z hz).1) hy
    exact h1.derivWithin (uniqueDiffOn_Icc (hY τ hτ) y hy)
  have hsm : ContDiffOn ℝ ∞ (pθ H) (regionV τ₁ τ' yG0 B.Ymax) :=
    (contDiffOn_pθ hU.W_open hU.H_smooth).mono hU.region_sub
  refine ⟨hfeq, hsm.congr fun p hp => hfeq p hp, ?_⟩
  have hmaps : MapsTo (fun q : ℝ × ℝ => ((q.1, Real.exp q.2) : ℝ × ℝ))
      {q : ℝ × ℝ | q.1 ∈ Icc τ₁ τ' ∧ q.2 ∈ Icc (Real.log 14) (Real.log (B.Ymax q.1))}
      (regionV τ₁ τ' yG0 B.Ymax) := by
    rintro ⟨τ, s⟩ ⟨hτ, hs⟩
    refine ⟨hτ, ?_, ?_⟩
    · have := Real.exp_le_exp.2 hs.1; rwa [Real.exp_log (by norm_num)] at this
    · have := Real.exp_le_exp.2 hs.2
      rwa [Real.exp_log ((by norm_num [yG0] : (0 : ℝ) < yG0).trans (hY τ hτ))] at this
  have hsm2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => pθ H (q.1, Real.exp q.2))
      {q : ℝ × ℝ | q.1 ∈ Icc τ₁ τ' ∧ q.2 ∈ Icc (Real.log 14) (Real.log (B.Ymax q.1))} :=
    (contDiffOn_pθ hU.W_open hU.H_smooth).comp
      (contDiff_fst.prodMk (Real.contDiff_exp.comp contDiff_snd)).contDiffOn
      (fun q hq => hU.region_sub (hmaps hq))
  exact hsm2.congr fun q hq => hfeq _ (hmaps hq)

/-- **The slope is `C^∞` on the moving region along a modulation solution** (all path hypotheses discharged, as
`sa_smooth_of_modulation`). -/
theorem f_smoothV_of_modulation (S : Shrinker) (hN : Hairclip.Num.TipS S) (D : SlowData6) (I : Set ℝ)
    (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (P : ℝ → P4) (τ₁ τ' : ℝ) (hlt : τ₁ < τ')
    (hsol : ∀ τ ∈ Icc τ₁ τ', P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (ha : ∀ τ ∈ Icc τ₁ τ', AMod S D.toSlowData γ θtip (P τ) 0 ≤ 1 / 4)
    {B : BSData} (hτ₁ : B.τ₁ = τ₁) (hP : ∀ τ ∈ Icc τ₁ τ', B.P τ = ⟨(P τ).1, (P τ).2.1, (P τ).2.2.1, (P τ).2.2.2⟩)
    (hmem : ∀ τ ∈ Icc τ₁ τ', MemReg S γ θtip B τ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => B.f p.1 p.2) (regionV τ₁ τ' yG0 B.Ymax) ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2))
        {q : ℝ × ℝ | q.1 ∈ Icc τ₁ τ' ∧ q.2 ∈ Icc (Real.log 14) (Real.log (B.Ymax q.1))} := by
  have hf3 := D.f3_cont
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
  have hτ1 : τ₁ ∈ Icc τ₁ τ' := ⟨le_rfl, hlt.le⟩
  have hBlam : ∀ τ ∈ Icc τ₁ τ', B.lam τ = (P τ).2.1 := fun τ hτ => by
    show (B.P τ).lam = _; rw [hP τ hτ]
  have hY : ∀ τ ∈ Icc τ₁ τ', 700 ≤ B.Ymax τ := by
    intro τ hτ
    have hl := lam_le_of_path (fun τ hτ => (hpath τ hτ).2.2.2.2.1) (fun τ hτ => (hpath τ hτ).2.2.1) ha τ hτ
    refine ymax_ge_of_lam_le ?_ ?_
    · rw [hBlam τ hτ]; exact (hpath τ hτ).2.2.1
    · show B.lam τ ≤ B.lam B.τ₁
      rw [hBlam τ hτ, hτ₁, hBlam τ₁ hτ1]; exact hl
  have hYc : ContinuousOn B.Ymax (Icc τ₁ τ') :=
    ymax_continuousOn (fun τ hτ => ((hpath τ hτ).2.2.2.2.1).continuousWithinAt) (fun τ hτ => (hpath τ hτ).2.2.1)
      hBlam
  have hG : ∀ τ ∈ Icc τ₁ τ', ∃ u θ h ϑ : ℝ → ℝ,
      GRayAt S (FramePt.curve ⟨(P τ).1, (P τ).2.1, (P τ).2.2.1, (P τ).2.2.2⟩ γ) θtip (B.Ymax τ) u θ h ϑ := by
    intro τ hτ
    have hg : GRayAt S ((B.P τ).curve γ) θtip (B.Ymax τ) (B.uAt τ) (fun x => B.θ (τ, x)) (fun y => B.h (τ, y))
        (fun y => B.ϑ (τ, y)) :=
      ⟨(hmem τ hτ).2.1, fun x hx => ((hmem τ hτ).1.2.2.1 x hx).trans_lt (by norm_num),
        fun x hx => ((hmem τ hτ).1.2.2.2 x hx).trans_lt (by norm_num)⟩
    rw [hP τ hτ] at hg
    exact ⟨_, _, _, _, hg⟩
  obtain ⟨W, Θr, H, hU⟩ := U1dV_of_tipS S hN D.toSlowData I γ θtip hγ (OMod S D.toSlowData I γ θtip) _ _ _
    (OMod_open S D.toSlowData hγ hsym htip hf3) (AMod_smooth S D.toSlowData hγ hsym htip hf3 0)
    (AMod_smooth S D.toSlowData hγ hsym htip hf3 1) (AMod_smooth S D.toSlowData hγ hsym htip hf3 2)
    (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1) (fun τ => (P τ).2.2.2) τ₁ τ' B.Ymax hlt hYc
    (fun τ hτ => lt_of_lt_of_le (by norm_num) (hY τ hτ)) hpath hG
  have h := f_smoothV_of_U1dV hU hP (fun τ hτ => lt_of_lt_of_le (by norm_num [yG0]) (hY τ hτ)) hmem
  exact ⟨h.2.1, h.2.2⟩

/-- info: 'CWFlow.Hairclip.U1P.U1dV_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms U1dV_holds

/-- info: 'CWFlow.Hairclip.U1P.f_smoothV_of_U1dV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms f_smoothV_of_U1dV

/-- info: 'CWFlow.Hairclip.U1P.f_smoothV_of_modulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms f_smoothV_of_modulation

end CWFlow.Hairclip.U1P
