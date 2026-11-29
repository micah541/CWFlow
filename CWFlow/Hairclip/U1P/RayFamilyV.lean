import CWFlow.Hairclip.U1P.U1DBridge

/-!
# WP-19e: the ray chart family on a region with a moving top (review R_WP19d O-1)

Records `writeup/lean_wp/WP19e/`. Text: `v44/U1_regularity_v44.tex:173` (U-1 (d), last sentence: every energy
compactly supported "in the region where (G) holds (the window energies of Lemma U and the zone-III energies)"),
`continuation_v44.tex:38` (`Ω(τ) = {14 ≤ y, r ≤ 700λ₁}`, i.e. `y ≤ Ymax(τ) = 700λ₁/λ(τ)`).

WP-19d's `rayChart_family` covers a fixed rectangle `[ta, tb] × [Y₀, Y₁]`. Here the top `Yt(τ)` is any function
continuous on `[ta, tb]` with `Yt > Y₀`, and the region is `regionV ta tb Y₀ Yt = {(τ, y) : τ ∈ [ta, tb],
Y₀ ≤ y ≤ Yt(τ)}` (compact).

* `local_rayV`: the local step of `local_ray` with the top moving: the window root continued from `ϑ(τ₀, ·)` lives on
  an open tube around `{τ₀} × [Y₀, Yt(τ₀)]`, which contains `[Y₀, Yt(τ₀) + δ/2]`; continuity of `Yt` keeps
  `[Y₀, Yt(τ)]` inside for `τ` near `τ₀`.
* `rayChart_familyV`: one `C^∞` pair `(Θ, H)` on an open `W ⊇ regionV`, equal to `(ϑ, h)` on `regionV`.
* `rayFamilyV_of_tip`: the version with tip charts (both orientations), base continuity from WP-19d `rayBase_cont`
  applied on `[Y₀, Y₁]` for a fixed `Y₁ ≤ Yt(τ)` above the arm.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.U1P

open CWFlow.Curve CWFlow.Hairclip Step3 Lift

/-- The region `{(τ, y) : τ ∈ [ta, tb], Y₀ ≤ y ≤ Yt(τ)}`. -/
def regionV (ta tb Y₀ : ℝ) (Yt : ℝ → ℝ) : Set (ℝ × ℝ) := {p | p.1 ∈ Icc ta tb ∧ p.2 ∈ Icc Y₀ (Yt p.1)}

theorem isCompact_regionV {ta tb Y₀ : ℝ} {Yt : ℝ → ℝ} (hYc : ContinuousOn Yt (Icc ta tb)) :
    IsCompact (regionV ta tb Y₀ Yt) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hYc
  have hsub : regionV ta tb Y₀ Yt ⊆ Icc ta tb ×ˢ Icc Y₀ M := fun p hp =>
    ⟨hp.1, hp.2.1, hp.2.2.trans (hM ⟨p.1, hp.1, rfl⟩)⟩
  have hf : ContinuousOn (fun p : ℝ × ℝ => ((p.2 - Y₀, Yt p.1 - p.2) : ℝ × ℝ)) (Icc ta tb ×ˢ univ) :=
    (continuous_snd.sub continuous_const).continuousOn.prodMk
      ((hYc.comp continuousOn_fst fun p hp => hp.1).sub continuous_snd.continuousOn)
  have hcl := hf.preimage_isClosed_of_isClosed
    ((isClosed_Icc : IsClosed (Icc ta tb)).prod (isClosed_univ : IsClosed (univ : Set ℝ)))
    ((isClosed_Ici : IsClosed (Ici (0 : ℝ))).prod (isClosed_Ici : IsClosed (Ici (0 : ℝ))))
  have e : Icc ta tb ×ˢ univ ∩ (fun p : ℝ × ℝ => ((p.2 - Y₀, Yt p.1 - p.2) : ℝ × ℝ)) ⁻¹' (Ici 0 ×ˢ Ici 0) =
      regionV ta tb Y₀ Yt := by
    ext p
    simp only [regionV, mem_inter_iff, mem_prod, mem_univ, and_true, mem_preimage, mem_Ici, sub_nonneg]
    rfl
  rw [e] at hcl
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hcl hsub

variable {S : Shrinker} {Γ : ℝ × ℝ → ℂ} {U : Set (ℝ × ℝ)} {Y₀ ta tb : ℝ} {h ϑ : ℝ × ℝ → ℝ} {Yt : ℝ → ℝ}

/-- **Local step with a moving top.** -/
theorem local_rayV (hU : IsOpen U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (hYt : ∀ τ ∈ Icc ta tb, Y₀ < Yt τ) (hYc : ContinuousOn Yt (Icc ta tb))
    (hray : ∀ τ ∈ Icc ta tb,
      IsRayChart S (fun θ => Γ (τ, θ)) Y₀ (Yt τ) (fun y => h (τ, y)) (fun y => ϑ (τ, y)))
    (hUϑ : ∀ p ∈ regionV ta tb Y₀ Yt, (p.1, ϑ p) ∈ U)
    (hmono : ∀ τ ∈ Icc ta tb, MonotoneOn (fun y => ϑ (τ, y)) (Icc Y₀ (Yt τ)))
    (hbase : ContinuousOn (fun τ => ϑ (τ, Y₀)) (Icc ta tb)) {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Icc ta tb) :
    ∃ (W : Set (ℝ × ℝ)) (Θ : ℝ × ℝ → ℝ), IsOpen W ∧ {τ₀} ×ˢ Icc Y₀ (Yt τ₀) ⊆ W ∧ ContinuousOn Θ W ∧
      ∀ᶠ τ in 𝓝[Icc ta tb] τ₀, ∀ y ∈ Icc Y₀ (Yt τ), ϑ (τ, y) = Θ (τ, y) := by
  have hY : Y₀ < Yt τ₀ := hYt τ₀ hτ₀
  have hYY : Y₀ ≤ Yt τ₀ := hY.le
  set c₀ : ℝ × ℝ → ℝ := fun p => ϑ (τ₀, projIcc Y₀ (Yt τ₀) hYY p.2) with hc₀
  have hϑ₀c : ContinuousOn (fun y => ϑ (τ₀, y)) (Icc Y₀ (Yt τ₀)) := (hray τ₀ hτ₀).ϑ_contDiffOn.continuousOn
  have hc₀c : Continuous c₀ :=
    hϑ₀c.comp_continuous ((continuous_subtype_val.comp continuous_projIcc).comp continuous_snd)
      fun p => (projIcc Y₀ (Yt τ₀) hYY p.2).2
  have hc₀K : ∀ y ∈ Icc Y₀ (Yt τ₀), c₀ (τ₀, y) = ϑ (τ₀, y) := fun y hy => by
    simp [hc₀, projIcc_of_mem hYY hy]
  set K₀ : Set (ℝ × ℝ) := {τ₀} ×ˢ Icc Y₀ (Yt τ₀) with hK₀
  have hK₀c : IsCompact K₀ := isCompact_singleton.prod isCompact_Icc
  have hmem : ∀ p ∈ K₀, p.1 = τ₀ ∧ p.2 ∈ Icc Y₀ (Yt τ₀) := fun p hp => ⟨hp.1, hp.2⟩
  have hKO : ∀ p ∈ K₀, (p, c₀ p) ∈ liftDom U := fun p hp => by
    obtain ⟨e, hy⟩ := hmem p hp
    show (p.1, c₀ p) ∈ U
    obtain ⟨τ, y⟩ := p; simp only at e hy ⊢; subst e
    rw [hc₀K y hy]; exact hUϑ (τ, y) ⟨hτ₀, hy⟩
  have hroot : ∀ p ∈ K₀, rayEq S Γ (p, c₀ p) = 0 := fun p hp => by
    obtain ⟨e, hy⟩ := hmem p hp
    obtain ⟨τ, y⟩ := p; simp only at e hy; subst e
    simp only [rayEq]; rw [hc₀K y hy, rayY_eq_of_ray (hray τ hτ₀) y hy, sub_self]
  have hpos : ∀ p ∈ K₀, 0 < pz (rayEq S Γ) (p, c₀ p) := fun p hp => by
    rw [pz_rayEq hU hΓ (hKO p hp)]
    obtain ⟨e, hy⟩ := hmem p hp
    obtain ⟨τ, y⟩ := p; simp only at e hy ⊢; subst e
    rw [hc₀K y hy]
    exact rayY_pθ_pos hU hΓ hY (hray τ hτ₀) (hmono τ hτ₀) (fun z hz => hUϑ (τ, z) ⟨hτ₀, hz⟩) hy
  obtain ⟨W, Θ, ρ, hWo, hKW, hρ, hΘ, hWprop, hWuniq, hΘK⟩ :=
    window_root (isOpen_liftDom hU) (contDiffOn_rayEq hU hΓ) hK₀c hc₀c hKO hroot hpos
  have hWU : ∀ q ∈ W, (q.1, Θ q) ∈ U := fun q hq => (hWprop q hq).1
  have hpθc : ContinuousOn (pθ Γ) U := (contDiffOn_pθ hU hΓ).continuousOn
  have hAc : ContinuousOn (fun q : ℝ × ℝ => S.rayY (pθ Γ (q.1, Θ q))) W := by
    have : ContinuousOn (fun q : ℝ × ℝ => rayYL S (pθ Γ (q.1, Θ q))) W :=
      (rayYL S).continuous.comp_continuousOn (hpθc.comp (continuousOn_fst.prodMk hΘ.continuousOn) hWU)
    exact this.congr fun q _ => (rayYL_apply S _).symm
  set W' : Set (ℝ × ℝ) := W ∩ (fun q : ℝ × ℝ => S.rayY (pθ Γ (q.1, Θ q))) ⁻¹' Ioi 0 with hW'
  have hW'o : IsOpen W' := hAc.isOpen_inter_preimage hWo isOpen_Ioi
  have hKW' : K₀ ⊆ W' := fun p hp => by
    refine ⟨hKW hp, ?_⟩
    have := hpos p hp
    rw [pz_rayEq hU hΓ (hKO p hp)] at this
    show 0 < S.rayY (pθ Γ (p.1, Θ p))
    rw [hΘK p hp]; exact this
  obtain ⟨uo, v, huo, hvo, hτuo, hIv, huv⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hW'o hKW'
  have hτ₀' : τ₀ ∈ uo := hτuo rfl
  -- a uniform margin above the top
  obtain ⟨δ, hδ, hδv⟩ := (isCompact_Icc (a := Y₀) (b := Yt τ₀)).exists_thickening_subset_open hvo hIv
  have hIv2 : Icc Y₀ (Yt τ₀ + δ / 2) ⊆ v := fun y hy => by
    apply hδv
    rw [Metric.mem_thickening_iff]
    by_cases hle : y ≤ Yt τ₀
    · exact ⟨y, ⟨hy.1, hle⟩, by rw [dist_self]; exact hδ⟩
    · push Not at hle
      refine ⟨Yt τ₀, ⟨hYY, le_rfl⟩, ?_⟩
      rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [hy.2]
  have hYev : ∀ᶠ τ in 𝓝[Icc ta tb] τ₀, Yt τ < Yt τ₀ + δ / 2 :=
    (hYc τ₀ hτ₀).tendsto.eventually (Iio_mem_nhds (by linarith))
  refine ⟨W, Θ, hWo, hKW, hΘ.continuousOn, ?_⟩
  have hb : ∀ᶠ τ in 𝓝[Icc ta tb] τ₀, |ϑ (τ, Y₀) - ϑ (τ₀, Y₀)| < ρ := by
    have := (hbase τ₀ hτ₀).tendsto
    have h' := this.eventually (Metric.ball_mem_nhds (ϑ (τ₀, Y₀)) hρ)
    filter_upwards [h'] with τ hτ
    simpa [Real.dist_eq] using hτ
  have huo' : ∀ᶠ τ in 𝓝[Icc ta tb] τ₀, τ ∈ uo := nhdsWithin_le_nhds (huo.mem_nhds hτ₀')
  filter_upwards [hb, huo', hYev, self_mem_nhdsWithin] with τ hτb hτu hτY hτI
  have hIvτ : Icc Y₀ (Yt τ) ⊆ v := fun y hy => hIv2 ⟨hy.1, hy.2.trans hτY.le⟩
  have hYτ : Y₀ ≤ Yt τ := (hYt τ hτI).le
  have hW'τ : ∀ y ∈ v, (τ, y) ∈ W' := fun y hy => huv ⟨hτu, hy⟩
  have hY0 : Y₀ ∈ Icc Y₀ (Yt τ) := ⟨le_rfl, hYτ⟩
  have hsec : ∀ y ∈ Icc Y₀ (Yt τ), S.rayY (Γ (τ, Θ (τ, y))) = y := fun y hy => by
    have := (hWprop _ (hW'τ y (hIvτ hy)).1).2.1
    simp only [rayEq] at this; linarith
  have hdΘ : ∀ y ∈ v, HasDerivAt (fun z => Θ (τ, z)) (pθ Θ (τ, y)) y := fun y hy =>
    hasDerivAt_pθ ((hΘ.contDiffAt (hWo.mem_nhds (hW'τ y hy).1)).differentiableAt (by simp))
  have hΘc : ContinuousOn (fun z => Θ (τ, z)) (Icc Y₀ (Yt τ)) := fun y hy =>
    (hdΘ y (hIvτ hy)).continuousAt.continuousWithinAt
  have hΘm : MonotoneOn (fun z => Θ (τ, z)) (Icc Y₀ (Yt τ)) := by
    refine (strictMonoOn_of_deriv_pos (convex_Icc Y₀ (Yt τ)) hΘc fun y hy => ?_).monotoneOn
    have hy' : y ∈ Icc Y₀ (Yt τ) := interior_subset hy
    have hvy : v ∈ 𝓝 y := hvo.mem_nhds (hIvτ hy')
    have hA : 0 < S.rayY (pθ Γ (τ, Θ (τ, y))) := (hW'τ y (hIvτ hy')).2
    have hdG : DifferentiableAt ℝ Γ (τ, Θ (τ, y)) :=
      (hΓ.contDiffAt (hU.mem_nhds (hWU _ (hW'τ y (hIvτ hy')).1))).differentiableAt (by simp)
    have hc := (hasDerivAt_rayY_slice (S := S) hdG).comp y (hdΘ y (hIvτ hy'))
    have hid : HasDerivAt (fun z => S.rayY (Γ (τ, Θ (τ, z)))) 1 y := by
      refine (hasDerivAt_id y).congr_of_eventuallyEq ?_
      filter_upwards [hvy] with z hz
      have := (hWprop _ (hW'τ z hz).1).2.1
      simp only [rayEq] at this; simp only [id]; linarith
    have he := hc.unique hid
    rw [(hdΘ y (hIvτ hy')).deriv]
    by_contra hneg; push Not at hneg
    have : S.rayY (pθ Γ (τ, Θ (τ, y))) * pθ Θ (τ, y) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA.le hneg
    try simp only [Function.comp] at he
    linarith
  have hbase_eq : ϑ (τ, Y₀) = Θ (τ, Y₀) := by
    refine hWuniq _ (hW'τ Y₀ (hIvτ hY0)).1 _ ?_ ?_
    · show |ϑ (τ, Y₀) - c₀ (τ, Y₀)| ≤ ρ
      have : c₀ (τ, Y₀) = ϑ (τ₀, Y₀) := by simp [hc₀]
      rw [this]; exact hτb.le
    · simp only [rayEq]; rw [rayY_eq_of_ray (hray τ hτI) Y₀ hY0, sub_self]
  exact sections_eq (g := fun z => S.rayY (Γ (τ, z))) hYτ (hray τ hτI).ϑ_contDiffOn.continuousOn hΘc
    (hmono τ hτI) hΘm (fun y hy => rayY_eq_of_ray (hray τ hτI) y hy) hsec hbase_eq

/-- **The ray chart family on a region with a moving top.** -/
theorem rayChart_familyV (hU : IsOpen U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (hYt : ∀ τ ∈ Icc ta tb, Y₀ < Yt τ) (hYc : ContinuousOn Yt (Icc ta tb)) (hab : ta ≤ tb)
    (hray : ∀ τ ∈ Icc ta tb,
      IsRayChart S (fun θ => Γ (τ, θ)) Y₀ (Yt τ) (fun y => h (τ, y)) (fun y => ϑ (τ, y)))
    (hUϑ : ∀ p ∈ regionV ta tb Y₀ Yt, (p.1, ϑ p) ∈ U)
    (hmono : ∀ τ ∈ Icc ta tb, MonotoneOn (fun y => ϑ (τ, y)) (Icc Y₀ (Yt τ)))
    (hbase : ContinuousOn (fun τ => ϑ (τ, Y₀)) (Icc ta tb)) :
    ∃ (W : Set (ℝ × ℝ)) (Θ H : ℝ × ℝ → ℝ), IsOpen W ∧ regionV ta tb Y₀ Yt ⊆ W ∧
      ContDiffOn ℝ ∞ Θ W ∧ ContDiffOn ℝ ∞ H W ∧
      (∀ p ∈ W, (p.1, Θ p) ∈ U ∧ Γ (p.1, Θ p) = S.rayPt p.2 (H p)) ∧
      (∀ p ∈ regionV ta tb Y₀ Yt, Θ p = ϑ p ∧ H p = h p) := by
  set K : Set (ℝ × ℝ) := regionV ta tb Y₀ Yt with hK
  have hcont : ContinuousOn ϑ K := by
    rintro ⟨τ₀, y₀⟩ ⟨hτ₀, hy₀⟩
    obtain ⟨W, Θ, hWo, hKW, hΘc, hev⟩ := local_rayV hU hΓ hYt hYc hray hUϑ hmono hbase hτ₀
    have hfst : Tendsto Prod.fst (𝓝[K] (τ₀, y₀)) (𝓝[Icc ta tb] τ₀) :=
      continuous_fst.continuousWithinAt.tendsto_nhdsWithin fun p hp => hp.1
    have hev' : ϑ =ᶠ[𝓝[K] (τ₀, y₀)] Θ := by
      filter_upwards [hfst.eventually hev, self_mem_nhdsWithin] with p hp hpK
      exact hp p.2 hpK.2
    have hx : ϑ (τ₀, y₀) = Θ (τ₀, y₀) := hev'.self_of_nhdsWithin ⟨hτ₀, hy₀⟩
    have hΘa : ContinuousAt Θ (τ₀, y₀) :=
      hΘc.continuousAt (hWo.mem_nhds (hKW ⟨mem_singleton _, hy₀⟩))
    exact hΘa.continuousWithinAt.congr_of_eventuallyEq hev' hx
  -- a continuous extension of `ϑ|_K`
  set pr : ℝ → ℝ := fun τ => (projIcc ta tb hab τ : ℝ) with hprdef
  have hprc : Continuous pr := continuous_subtype_val.comp continuous_projIcc
  have hprm : ∀ τ, pr τ ∈ Icc ta tb := fun τ => (projIcc ta tb hab τ).2
  have hpr : ∀ τ ∈ Icc ta tb, pr τ = τ := fun τ hτ => by simp only [hprdef, projIcc_of_mem hab hτ]
  have hYp : Continuous fun τ => Yt (pr τ) := hYc.comp_continuous hprc hprm
  set m : ℝ × ℝ → ℝ × ℝ := fun p => (pr p.1, max Y₀ (min p.2 (Yt (pr p.1)))) with hmdef
  have hmc : Continuous m :=
    (hprc.comp continuous_fst).prodMk (continuous_const.max (continuous_snd.min (hYp.comp continuous_fst)))
  have hmK : ∀ p, m p ∈ K := fun p =>
    ⟨hprm p.1, le_max_left _ _, max_le (hYt _ (hprm p.1)).le (min_le_right _ _)⟩
  set c : ℝ × ℝ → ℝ := fun p => ϑ (m p) with hcdef
  have hcc : Continuous c := hcont.comp_continuous hmc hmK
  have hcK : ∀ p ∈ K, c p = ϑ p := by
    rintro ⟨τ, y⟩ ⟨hτ, hy⟩
    simp only [hcdef, hmdef, hpr τ hτ, min_eq_left hy.2, max_eq_right hy.1]
  have hKc : IsCompact K := isCompact_regionV hYc
  have hKO : ∀ p ∈ K, (p, c p) ∈ liftDom U := fun p hp => by
    show (p.1, c p) ∈ U; rw [hcK p hp]; exact hUϑ p hp
  have hroot : ∀ p ∈ K, rayEq S Γ (p, c p) = 0 := by
    rintro ⟨τ, y⟩ hp
    simp only [rayEq]; rw [hcK _ hp, rayY_eq_of_ray (hray τ hp.1) y hp.2, sub_self]
  have hpos : ∀ p ∈ K, 0 < pz (rayEq S Γ) (p, c p) := by
    rintro ⟨τ, y⟩ hp
    rw [pz_rayEq hU hΓ (hKO _ hp)]
    simp only
    rw [hcK _ hp]
    exact rayY_pθ_pos hU hΓ (hYt τ hp.1) (hray τ hp.1) (hmono τ hp.1) (fun z hz => hUϑ (τ, z) ⟨hp.1, hz⟩) hp.2
  obtain ⟨W, Θ, ρ, hWo, hKW, -, hΘ, hWprop, -, hΘK⟩ :=
    window_root (isOpen_liftDom hU) (contDiffOn_rayEq hU hΓ) hKc hcc hKO hroot hpos
  have hWU : ∀ q ∈ W, (q.1, Θ q) ∈ U := fun q hq => (hWprop q hq).1
  set H : ℝ × ℝ → ℝ := fun q => S.rayH (Γ (q.1, Θ q)) with hH
  have hHs : ContDiffOn ℝ ∞ H W := by
    have hl : ContDiff ℝ ∞ (fun z : ℂ => S.rayH z) := by
      have : (fun z : ℂ => S.rayH z) = fun z => Complex.imCLM ((starRingEnd ℂ S.rayDir) * z) := by
        funext z; simp [Shrinker.rayH]
      rw [this]
      exact Complex.imCLM.contDiff.comp (contDiff_const.mul contDiff_id)
    exact hl.comp_contDiffOn (hΓ.comp (contDiffOn_fst.prodMk hΘ) hWU)
  have hY' : ∀ q ∈ W, S.rayY (Γ (q.1, Θ q)) = q.2 := fun q hq => by
    have := (hWprop q hq).2.1
    simp only [rayEq] at this; linarith
  refine ⟨W, Θ, H, hWo, hKW, hΘ, hHs, fun q hq => ⟨hWU q hq, ?_⟩, fun p hp => ⟨(hΘK p hp).trans (hcK p hp), ?_⟩⟩
  · rw [← hY' q hq]; exact (rayPt_rayY_rayH S _).symm
  · obtain ⟨τ, y⟩ := p
    simp only [hH]
    rw [hΘK _ hp, hcK _ hp, (hray τ hp.1).graph y hp.2, S.rayH_rayPt S.norm_rayDir]

/-! ### Restriction of linked ray charts, extension of monotonicity -/

theorem rayChart_restrict {c : ℝ → ℂ} {Y₁ Y : ℝ} {h' ϑ' : ℝ → ℝ} (hr : IsRayChart S c Y₀ Y₁ h' ϑ')
    (hY : Y₀ < Y) (hYm : Y ≤ Y₁) : IsRayChart S c Y₀ Y h' ϑ' := by
  have hsub : Icc Y₀ Y ⊆ Icc Y₀ Y₁ := Icc_subset_Icc_right hYm
  refine ⟨hr.h_contDiffOn.mono hsub, hr.ϑ_contDiffOn.mono hsub, hr.ϑ_injOn.mono hsub, fun y hy => ?_,
    fun y hy => hr.graph y (hsub hy)⟩
  rw [derivWithin_Icc_restrict (hr.ϑ_contDiffOn.differentiableOn (by norm_num)) hY hYm hy]
  exact hr.ϑ_deriv_ne y (hsub hy)

theorem linkedRay_restrict {c : ℝ → ℂ} {L Y₁ Y : ℝ} {θ' h' ϑ' : ℝ → ℝ}
    (hl : LinkedRay S c L Y₀ Y₁ θ' h' ϑ') (hY : Y₀ < Y) (hYm : Y ≤ Y₁) : LinkedRay S c L Y₀ Y θ' h' ϑ' := by
  have hr := hl.ray
  have hY0 : Y₀ ∈ Icc Y₀ Y₁ := ⟨le_rfl, hY.le.trans hYm⟩
  have hY1 : Y ∈ Icc Y₀ Y₁ := ⟨hY.le, hYm⟩
  have hYm1 : Y₁ ∈ Icc Y₀ Y₁ := ⟨hY.le.trans hYm, le_rfl⟩
  refine ⟨rayChart_restrict hr hY hYm, hl.link, ?_⟩
  have hd := hl.dir
  rcases hr.ϑ_contDiffOn.continuousOn.strictMonoOn_of_injOn_Icc' (hY.le.trans hYm) hr.ϑ_injOn with hm | ha
  · have h1 : ϑ' Y₀ < ϑ' Y := hm hY0 hY1 hY
    have h2 : ϑ' Y₀ < ϑ' Y₁ := hm hY0 hYm1 (hY.trans_le hYm)
    have : 0 ≤ θ' L - θ' 0 := by
      by_contra hn; push Not at hn; nlinarith
    exact mul_nonneg this (by linarith)
  · have h1 : ϑ' Y < ϑ' Y₀ := ha hY0 hY1 hY
    have h2 : ϑ' Y₁ < ϑ' Y₀ := ha hY0 hYm1 (hY.trans_le hYm)
    have : θ' L - θ' 0 ≤ 0 := by
      by_contra hn; push Not at hn; nlinarith
    exact mul_nonneg_of_nonpos_of_nonpos this (by linarith)

theorem monotoneOn_extend {g : ℝ → ℝ} {Y₁ Y₂ : ℝ} (hY : Y₀ < Y₁) (hY₂ : Y₁ ≤ Y₂)
    (hc : ContinuousOn g (Icc Y₀ Y₂)) (hi : InjOn g (Icc Y₀ Y₂)) (hm : MonotoneOn g (Icc Y₀ Y₁)) :
    MonotoneOn g (Icc Y₀ Y₂) := by
  rcases hc.strictMonoOn_of_injOn_Icc' (hY.le.trans hY₂) hi with hs | hs
  · exact hs.monotoneOn
  · exfalso
    have h1 := hs ⟨le_rfl, hY.le.trans hY₂⟩ ⟨hY.le, hY₂⟩ hY
    have h2 := hm ⟨le_rfl, hY.le⟩ ⟨hY.le, le_rfl⟩ hY.le
    linarith

/-! ### The family theorem with tip charts (both orientations), moving top -/

theorem rayFamilyV_of_tip {L Y₁ θtip : ℝ} {u θ : ℝ × ℝ → ℝ} (hU : IsOpen U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (hL : 0 < L) (hY : Y₀ < Y₁) (hab : ta ≤ tb)
    (hYt : ∀ τ ∈ Icc ta tb, Y₁ ≤ Yt τ) (hYc : ContinuousOn Yt (Icc ta tb))
    (htip : ∀ τ ∈ Icc ta tb, IsTipChart S (fun z => Γ (τ, z)) L (fun x => u (τ, x)) (fun x => θ (τ, x)) ∧
      θ (τ, 0) = θtip ∧ (∀ x ∈ Icc (-L) L, |S.k x * u (τ, x)| < 1) ∧ (∀ x ∈ Icc (-L) L, (τ, θ (τ, x)) ∈ U))
    (hray : ∀ τ ∈ Icc ta tb, LinkedRay S (fun z => Γ (τ, z)) L Y₀ (Yt τ) (fun x => θ (τ, x))
      (fun y => h (τ, y)) (fun y => ϑ (τ, y)) ∧ ∀ y ∈ Icc Y₀ (Yt τ), (τ, ϑ (τ, y)) ∈ U)
    (harm : ∀ τ ∈ Icc ta tb, ∀ x ∈ Icc (0 : ℝ) L, S.rayY (Γ (τ, θ (τ, x))) < Y₁) :
    ∃ (W : Set (ℝ × ℝ)) (Θ H : ℝ × ℝ → ℝ), IsOpen W ∧ regionV ta tb Y₀ Yt ⊆ W ∧
      ContDiffOn ℝ ∞ Θ W ∧ ContDiffOn ℝ ∞ H W ∧
      (∀ p ∈ regionV ta tb Y₀ Yt, Γ (p.1, Θ p) = S.rayPt p.2 (H p)) ∧
      (∀ p ∈ regionV ta tb Y₀ Yt, Θ p = ϑ p ∧ H p = h p) := by
  have hLL : -L ≤ L := by linarith
  have hL0 : (0 : ℝ) ∈ Icc (-L) L := ⟨by linarith, hL.le⟩
  have hLm : L ∈ Icc (-L) L := ⟨hLL, le_rfl⟩
  have hYt0 : ∀ τ ∈ Icc ta tb, Y₀ < Yt τ := fun τ hτ => hY.trans_le (hYt τ hτ)
  -- the restricted linked charts on `[Y₀, Y₁]`
  have hray1 : ∀ τ ∈ Icc ta tb, LinkedRay S (fun z => Γ (τ, z)) L Y₀ Y₁ (fun x => θ (τ, x))
      (fun y => h (τ, y)) (fun y => ϑ (τ, y)) ∧ ∀ y ∈ Icc Y₀ Y₁, (τ, ϑ (τ, y)) ∈ U := fun τ hτ =>
    ⟨linkedRay_restrict (hray τ hτ).1 hY (hYt τ hτ),
      fun y hy => (hray τ hτ).2 y ⟨hy.1, hy.2.trans (hYt τ hτ)⟩⟩
  have hUK : ∀ p ∈ regionV ta tb Y₀ Yt, (p.1, ϑ p) ∈ U := fun p hp => (hray p.1 hp.1).2 p.2 hp.2
  -- `θ(τ, L) − θ(τ, 0)` has one sign
  set F : ℝ → ℝ := fun τ => θ (τ, L) - θ (τ, 0) with hF
  have hFc : ContinuousOn F (Icc ta tb) := by
    intro τ₀ hτ₀
    obtain ⟨hc0, h00, hk0, hU0⟩ := htip τ₀ hτ₀
    obtain ⟨uo, Θ₀, huo, hτuo, hΘc, hsame⟩ := local_family hU hΓ hL hc0 hk0 hU0
    have hev : F =ᶠ[𝓝[Icc ta tb] τ₀] fun τ => Θ₀ (τ, L) - Θ₀ (τ, 0) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (huo.mem_nhds hτuo)] with τ hτ hτu
      obtain ⟨hc, h0, hk, -⟩ := htip τ hτ
      simp only [hF]
      rw [hsame τ hτu _ _ hc (h0.trans h00.symm) hk L hLm, hsame τ hτu _ _ hc (h0.trans h00.symm) hk 0 hL0]
    have hc' : ContinuousAt (fun τ => Θ₀ (τ, L) - Θ₀ (τ, 0)) τ₀ := by
      have h1 : ContinuousAt (fun τ => Θ₀ (τ, L)) τ₀ :=
        ((hΘc (τ₀, L) ⟨hτuo, hLm⟩).comp (f := fun τ : ℝ => ((τ, L) : ℝ × ℝ))
          (continuous_id.prodMk continuous_const).continuousWithinAt
          (fun τ hτ => ⟨hτ, hLm⟩)).continuousAt (huo.mem_nhds hτuo)
      have h2 : ContinuousAt (fun τ => Θ₀ (τ, 0)) τ₀ :=
        ((hΘc (τ₀, 0) ⟨hτuo, hL0⟩).comp (f := fun τ : ℝ => ((τ, 0) : ℝ × ℝ))
          (continuous_id.prodMk continuous_const).continuousWithinAt
          (fun τ hτ => ⟨hτ, hL0⟩)).continuousAt (huo.mem_nhds hτuo)
      exact h1.sub h2
    have hx : F τ₀ = Θ₀ (τ₀, L) - Θ₀ (τ₀, 0) := hev.self_of_nhdsWithin hτ₀
    exact hc'.continuousWithinAt.congr_of_eventuallyEq hev hx
  have hFne : ∀ τ ∈ Icc ta tb, F τ ≠ 0 := fun τ hτ e => by
    have := (htip τ hτ).1.θ_injOn hLm hL0 (sub_eq_zero.1 e); linarith
  obtain ⟨σ, hσ, hσF⟩ := exists_sign isPreconnected_Icc hFc hFne
  rcases lt_or_gt_of_ne hσ with hneg | hpos
  · -- decreasing: reflect the parameter
    set Γ' : ℝ × ℝ → ℂ := fun q => Γ (q.1, -q.2) with hΓ'
    set U' : Set (ℝ × ℝ) := (fun q : ℝ × ℝ => (q.1, -q.2)) ⁻¹' U with hU'
    have hm : ContDiff ℝ ∞ (fun q : ℝ × ℝ => ((q.1, -q.2) : ℝ × ℝ)) := contDiff_fst.prodMk contDiff_snd.neg
    have hU'o : IsOpen U' := hU.preimage hm.continuous
    have hΓ's : ContDiffOn ℝ ∞ Γ' U' := hΓ.comp hm.contDiffOn fun q hq => hq
    have hdec : ∀ τ ∈ Icc ta tb, θ (τ, L) < θ (τ, 0) := fun τ hτ => by
      have := hσF τ hτ; simp only [hF] at this; nlinarith
    obtain ⟨hcont, hmono1⟩ := rayBase_cont (S := S) (Γ := Γ') (U := U') (θtip := -θtip) (u := u)
      (θ := fun p => -θ p) (h := h) (ϑ := fun p => -ϑ p) hU'o hΓ's hL hY
      (fun τ hτ => by
        obtain ⟨hc, h0, hk, hUθ⟩ := htip τ hτ
        exact ⟨tipChart_reflect hc, by simp [h0], hk, fun x hx => by simpa [hU'] using hUθ x hx⟩)
      (fun τ hτ => ⟨linkedRay_reflect (hray1 τ hτ).1, fun y hy => by simpa [hU'] using (hray1 τ hτ).2 y hy⟩)
      (fun τ hτ x hx => by simpa [hΓ'] using harm τ hτ x hx)
      (fun τ hτ => by have := hdec τ hτ; linarith)
    have hmono : ∀ τ ∈ Icc ta tb, MonotoneOn (fun y => -ϑ (τ, y)) (Icc Y₀ (Yt τ)) := fun τ hτ => by
      have hr := rayChart_reflect (hray τ hτ).1.ray
      exact monotoneOn_extend hY (hYt τ hτ) hr.ϑ_contDiffOn.continuousOn hr.ϑ_injOn (hmono1 τ hτ)
    obtain ⟨W, Θ, H, hWo, hKW, hΘ, hH, hWprop, hEq⟩ := rayChart_familyV (S := S) (Γ := Γ') (U := U')
      (h := h) (ϑ := fun p => -ϑ p) hU'o hΓ's hYt0 hYc hab
      (fun τ hτ => rayChart_reflect (hray τ hτ).1.ray)
      (fun p hp => by simpa [hU'] using hUK p hp) hmono hcont
    refine ⟨W, fun p => -Θ p, H, hWo, hKW, hΘ.neg, hH, fun p hp => ?_, fun p hp => ?_⟩
    · have := (hWprop p (hKW hp)).2; simpa [hΓ'] using this
    · obtain ⟨e1, e2⟩ := hEq p hp; exact ⟨by simp only [e1, neg_neg], e2⟩
  · have hinc : ∀ τ ∈ Icc ta tb, θ (τ, 0) < θ (τ, L) := fun τ hτ => by
      have := hσF τ hτ; simp only [hF] at this; nlinarith
    obtain ⟨hcont, hmono1⟩ := rayBase_cont hU hΓ hL hY htip hray1 harm hinc
    have hmono : ∀ τ ∈ Icc ta tb, MonotoneOn (fun y => ϑ (τ, y)) (Icc Y₀ (Yt τ)) := fun τ hτ => by
      have hr := (hray τ hτ).1.ray
      exact monotoneOn_extend hY (hYt τ hτ) hr.ϑ_contDiffOn.continuousOn hr.ϑ_injOn (hmono1 τ hτ)
    obtain ⟨W, Θ, H, hWo, hKW, hΘ, hH, hWprop, hEq⟩ :=
      rayChart_familyV hU hΓ hYt0 hYc hab (fun τ hτ => (hray τ hτ).1.ray) hUK hmono hcont
    exact ⟨W, Θ, H, hWo, hKW, hΘ, hH, fun p hp => (hWprop p (hKW hp)).2, hEq⟩

/-- info: 'CWFlow.Hairclip.U1P.local_rayV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms local_rayV

/-- info: 'CWFlow.Hairclip.U1P.rayChart_familyV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rayChart_familyV

/-- info: 'CWFlow.Hairclip.U1P.rayFamilyV_of_tip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rayFamilyV_of_tip

end CWFlow.Hairclip.U1P
