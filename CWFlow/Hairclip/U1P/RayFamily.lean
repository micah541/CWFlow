import CWFlow.Hairclip.Lift.TipLift
import CWFlow.Hairclip.U1P.RayUnique

/-!
# WP-19d: the ray charts of a smooth family of curves form one jointly smooth chart (ray analogue of WP-15b
`chart_family`)

Records `writeup/lean_wp/WP19d/`. Text: `v44/U1_regularity_v44.tex:131, 133` ("The ray chart is the same argument
with `Ψ` replaced by the affine normal coordinates of the ray"). The root equation is `rayY(Γ(τ, θ)) − y = 0`; its
`θ`-derivative `rayY(∂_θΓ)` is `1/ϑ′ > 0` along an increasing ray chart (`rayY_pθ_pos`).

* `rayChart_family`: for a smooth family `Γ` on an open `U` and, at every `τ ∈ [ta, tb]`, an increasing ray chart
  `(h(τ, ·), ϑ(τ, ·))` on `[Y₀, Y₁]` whose base `τ ↦ ϑ(τ, Y₀)` is continuous, there are an open
  `W ⊇ [ta, tb] × [Y₀, Y₁]` and `Θ, H` `C^∞` on `W` with `Γ(τ, Θ) = rayPt(y, H)` on `W` and `(Θ, H) = (ϑ, h)` on the
  closed rectangle. The base continuity is what the tip-arc link supplies (`RayBase.lean`).
-/

open Set Filter Topology Metric
open scoped ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.U1P

open CWFlow.Curve CWFlow.Hairclip Step3 Lift

variable {S : Shrinker} {Γ : ℝ × ℝ → ℂ} {U : Set (ℝ × ℝ)}

/-- `rayY` as a continuous linear map. -/
def rayYL (S : Shrinker) : ℂ →L[ℝ] ℝ := Complex.reCLM.comp ((conj S.rayDir) • ContinuousLinearMap.id ℝ ℂ)

theorem rayYL_apply (S : Shrinker) (z : ℂ) : rayYL S z = S.rayY z := by
  simp [rayYL, Shrinker.rayY]

theorem rayPt_rayY_rayH (S : Shrinker) (z : ℂ) : S.rayPt (S.rayY z) (S.rayH z) = z := by
  have hh : S.rayDir * conj S.rayDir = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, S.norm_rayDir]; simp
  simp only [Shrinker.rayPt, Shrinker.rayY, Shrinker.rayH]
  rw [Complex.re_add_im, ← mul_assoc, hh, one_mul]

/-- The ray root equation `G((τ, y), θ) = rayY(Γ(τ, θ)) − y`. -/
def rayEq (S : Shrinker) (Γ : ℝ × ℝ → ℂ) (q : (ℝ × ℝ) × ℝ) : ℝ := S.rayY (Γ (q.1.1, q.2)) - q.1.2

theorem contDiffOn_rayEq (hU : IsOpen U) (hΓ : ContDiffOn ℝ ∞ Γ U) :
    ContDiffOn ℝ ∞ (rayEq S Γ) (liftDom U) := by
  have hm : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => ((q.1.1, q.2) : ℝ × ℝ)) :=
    (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  have h1 : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => rayYL S (Γ (q.1.1, q.2))) (liftDom U) :=
    (rayYL S).contDiff.comp_contDiffOn (hΓ.comp hm.contDiffOn fun q hq => hq)
  have h2 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => q.1.2) := contDiff_snd.comp contDiff_fst
  have := h1.sub h2.contDiffOn
  refine this.congr fun q _ => ?_
  simp [rayEq, rayYL_apply]

theorem hasDerivAt_rayY_slice {τ θ : ℝ} (hd : DifferentiableAt ℝ Γ (τ, θ)) :
    HasDerivAt (fun z => S.rayY (Γ (τ, z))) (S.rayY (pθ Γ (τ, θ))) θ := by
  have h2 : HasDerivAt (fun z => rayYL S (Γ (τ, z))) (rayYL S (pθ Γ (τ, θ))) θ :=
    (rayYL S).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_pθ hd)
  simp only [rayYL_apply] at h2
  exact h2

theorem pz_rayEq (hU : IsOpen U) (hΓ : ContDiffOn ℝ ∞ Γ U) {q : (ℝ × ℝ) × ℝ} (hq : q ∈ liftDom U) :
    pz (rayEq S Γ) q = S.rayY (pθ Γ (q.1.1, q.2)) := by
  obtain ⟨⟨τ, y⟩, θ⟩ := q
  have hq' : (τ, θ) ∈ U := hq
  have hdG : DifferentiableAt ℝ Γ (τ, θ) := (hΓ.contDiffAt (hU.mem_nhds hq')).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (rayEq S Γ) ((τ, y), θ) :=
    ((contDiffOn_rayEq hU hΓ).contDiffAt ((isOpen_liftDom hU).mem_nhds hq)).differentiableAt (by simp)
  have h1 : HasDerivAt (fun z => rayEq S Γ ((τ, y), z)) (S.rayY (pθ Γ (τ, θ))) θ := by
    simpa [rayEq] using (hasDerivAt_rayY_slice (S := S) hdG).sub_const y
  exact (hasDerivAt_slice hd).unique h1

/-- Along an increasing ray chart, `rayY(∂_θΓ) > 0` (it is `1/ϑ′`). -/
theorem rayY_pθ_pos (hU : IsOpen U) (hΓ : ContDiffOn ℝ ∞ Γ U) {Y₀ Y₁ τ : ℝ} (hY : Y₀ < Y₁) {h ϑ : ℝ → ℝ}
    (hr : IsRayChart S (fun θ => Γ (τ, θ)) Y₀ Y₁ h ϑ) (hm : MonotoneOn ϑ (Icc Y₀ Y₁))
    (hUϑ : ∀ y ∈ Icc Y₀ Y₁, (τ, ϑ y) ∈ U) {y : ℝ} (hy : y ∈ Icc Y₀ Y₁) :
    0 < S.rayY (pθ Γ (τ, ϑ y)) := by
  have hdG : DifferentiableAt ℝ Γ (τ, ϑ y) := (hΓ.contDiffAt (hU.mem_nhds (hUϑ y hy))).differentiableAt (by simp)
  have hϑd : HasDerivWithinAt ϑ (derivWithin ϑ (Icc Y₀ Y₁) y) (Icc Y₀ Y₁) y :=
    ((hr.ϑ_contDiffOn.differentiableOn (by norm_num)) y hy).hasDerivWithinAt
  have hc := (hasDerivAt_rayY_slice (S := S) hdG).comp_hasDerivWithinAt y hϑd
  have hid : HasDerivWithinAt (fun z => S.rayY (Γ (τ, ϑ z))) 1 (Icc Y₀ Y₁) y :=
    (hasDerivWithinAt_id y _).congr_of_mem (fun z hz => rayY_eq_of_ray hr z hz) hy
  have he := (uniqueDiffOn_Icc hY y hy).eq_deriv _ hc hid
  have hnn : 0 ≤ derivWithin ϑ (Icc Y₀ Y₁) y := hm.derivWithin_nonneg
  by_contra hneg
  push Not at hneg
  have : S.rayY (pθ Γ (τ, ϑ y)) * derivWithin ϑ (Icc Y₀ Y₁) y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hnn
  try simp only [Function.comp] at he
  linarith

/-- Two monotone sections of `g` over `[Y₀, Y₁]` with the same base coincide. -/
theorem sections_eq {g p q : ℝ → ℝ} {Y₀ Y₁ : ℝ} (hY : Y₀ ≤ Y₁) (hpc : ContinuousOn p (Icc Y₀ Y₁))
    (hqc : ContinuousOn q (Icc Y₀ Y₁)) (hpm : MonotoneOn p (Icc Y₀ Y₁)) (hqm : MonotoneOn q (Icc Y₀ Y₁))
    (hgp : ∀ y ∈ Icc Y₀ Y₁, g (p y) = y) (hgq : ∀ y ∈ Icc Y₀ Y₁, g (q y) = y) (h0 : p Y₀ = q Y₀) :
    ∀ y ∈ Icc Y₀ Y₁, p y = q y := by
  have hY0 : Y₀ ∈ Icc Y₀ Y₁ := ⟨le_rfl, hY⟩
  have hY1 : Y₁ ∈ Icc Y₀ Y₁ := ⟨hY, le_rfl⟩
  have key : ∀ {p q : ℝ → ℝ}, ContinuousOn p (Icc Y₀ Y₁) → MonotoneOn q (Icc Y₀ Y₁) →
      (∀ y ∈ Icc Y₀ Y₁, g (p y) = y) → (∀ y ∈ Icc Y₀ Y₁, g (q y) = y) → p Y₀ = q Y₀ →
      ∀ y ∈ Icc Y₀ Y₁, q y ≤ p Y₁ → q y = p y := by
    intro p q hpc hqm hgp hgq hpq y hy hle
    have hlo : p Y₀ ≤ q y := hpq ▸ hqm hY0 hy hy.1
    obtain ⟨y', hy', hv⟩ := intermediate_value_Icc hY hpc ⟨hlo, hle⟩
    have : y' = y := by rw [← hgp y' hy', hv, hgq y hy]
    rw [← hv, this]
  intro y hy
  by_cases hle : q y ≤ p Y₁
  · exact (key hpc hqm hgp hgq h0 y hy hle).symm
  · push Not at hle
    have h1 : p Y₁ ≤ q Y₁ := hle.le.trans (hqm hy hY1 hy.2)
    have e := key hqc hpm hgq hgp h0.symm Y₁ hY1 h1
    have := hqm hy hY1 hy.2
    linarith

variable {Y₀ Y₁ ta tb : ℝ} {h ϑ : ℝ × ℝ → ℝ}

/-- **Local step.** Near `τ₀`, the given increasing ray charts with continuous base coincide with one continuous
`Θ̃` (the window root continued from `ϑ(τ₀, ·)`). -/
theorem local_ray (hU : IsOpen U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hY : Y₀ < Y₁)
    (hray : ∀ τ ∈ Icc ta tb, IsRayChart S (fun θ => Γ (τ, θ)) Y₀ Y₁ (fun y => h (τ, y)) (fun y => ϑ (τ, y)))
    (hUϑ : ∀ p ∈ Icc ta tb ×ˢ Icc Y₀ Y₁, (p.1, ϑ p) ∈ U)
    (hmono : ∀ τ ∈ Icc ta tb, MonotoneOn (fun y => ϑ (τ, y)) (Icc Y₀ Y₁))
    (hbase : ContinuousOn (fun τ => ϑ (τ, Y₀)) (Icc ta tb)) {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Icc ta tb) :
    ∃ (W : Set (ℝ × ℝ)) (Θ : ℝ × ℝ → ℝ), IsOpen W ∧ {τ₀} ×ˢ Icc Y₀ Y₁ ⊆ W ∧ ContinuousOn Θ W ∧
      ∀ᶠ τ in 𝓝[Icc ta tb] τ₀, ∀ y ∈ Icc Y₀ Y₁, ϑ (τ, y) = Θ (τ, y) := by
  have hYY : Y₀ ≤ Y₁ := hY.le
  set c₀ : ℝ × ℝ → ℝ := fun p => ϑ (τ₀, projIcc Y₀ Y₁ hYY p.2) with hc₀
  have hϑ₀c : ContinuousOn (fun y => ϑ (τ₀, y)) (Icc Y₀ Y₁) := (hray τ₀ hτ₀).ϑ_contDiffOn.continuousOn
  have hc₀c : Continuous c₀ :=
    hϑ₀c.comp_continuous ((continuous_subtype_val.comp continuous_projIcc).comp continuous_snd)
      fun p => (projIcc Y₀ Y₁ hYY p.2).2
  have hc₀K : ∀ y ∈ Icc Y₀ Y₁, c₀ (τ₀, y) = ϑ (τ₀, y) := fun y hy => by simp [hc₀, projIcc_of_mem hYY hy]
  set K₀ : Set (ℝ × ℝ) := {τ₀} ×ˢ Icc Y₀ Y₁ with hK₀
  have hK₀c : IsCompact K₀ := isCompact_singleton.prod isCompact_Icc
  have hmem : ∀ p ∈ K₀, p.1 = τ₀ ∧ p.2 ∈ Icc Y₀ Y₁ := fun p hp => ⟨hp.1, hp.2⟩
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
  -- positivity of `rayY(∂_θΓ)` at the root, an open condition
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
  refine ⟨W, Θ, hWo, hKW, hΘ.continuousOn, ?_⟩
  -- the base is within `ρ` near `τ₀`
  have hb : ∀ᶠ τ in 𝓝[Icc ta tb] τ₀, |ϑ (τ, Y₀) - ϑ (τ₀, Y₀)| < ρ := by
    have := (hbase τ₀ hτ₀).tendsto
    have h' := this.eventually (Metric.ball_mem_nhds (ϑ (τ₀, Y₀)) hρ)
    filter_upwards [h'] with τ hτ
    simpa [Real.dist_eq] using hτ
  have huo' : ∀ᶠ τ in 𝓝[Icc ta tb] τ₀, τ ∈ uo := nhdsWithin_le_nhds (huo.mem_nhds hτ₀')
  filter_upwards [hb, huo', self_mem_nhdsWithin] with τ hτb hτu hτI
  have hW'τ : ∀ y ∈ v, (τ, y) ∈ W' := fun y hy => huv ⟨hτu, hy⟩
  have hY0 : Y₀ ∈ Icc Y₀ Y₁ := ⟨le_rfl, hYY⟩
  -- the continued section `Θ(τ, ·)`
  have hsec : ∀ y ∈ Icc Y₀ Y₁, S.rayY (Γ (τ, Θ (τ, y))) = y := fun y hy => by
    have := (hWprop _ (hW'τ y (hIv hy)).1).2.1
    simp only [rayEq] at this; linarith
  have hdΘ : ∀ y ∈ v, HasDerivAt (fun z => Θ (τ, z)) (pθ Θ (τ, y)) y := fun y hy =>
    hasDerivAt_pθ ((hΘ.contDiffAt (hWo.mem_nhds (hW'τ y hy).1)).differentiableAt (by simp))
  have hΘc : ContinuousOn (fun z => Θ (τ, z)) (Icc Y₀ Y₁) := fun y hy =>
    (hdΘ y (hIv hy)).continuousAt.continuousWithinAt
  have hΘm : MonotoneOn (fun z => Θ (τ, z)) (Icc Y₀ Y₁) := by
    refine (strictMonoOn_of_deriv_pos (convex_Icc Y₀ Y₁) hΘc fun y hy => ?_).monotoneOn
    have hy' : y ∈ Icc Y₀ Y₁ := interior_subset hy
    have hvy : v ∈ 𝓝 y := hvo.mem_nhds (hIv hy')
    have hA : 0 < S.rayY (pθ Γ (τ, Θ (τ, y))) := (hW'τ y (hIv hy')).2
    have hdG : DifferentiableAt ℝ Γ (τ, Θ (τ, y)) :=
      (hΓ.contDiffAt (hU.mem_nhds (hWU _ (hW'τ y (hIv hy')).1))).differentiableAt (by simp)
    have hc := (hasDerivAt_rayY_slice (S := S) hdG).comp y (hdΘ y (hIv hy'))
    have hid : HasDerivAt (fun z => S.rayY (Γ (τ, Θ (τ, z)))) 1 y := by
      refine (hasDerivAt_id y).congr_of_eventuallyEq ?_
      filter_upwards [hvy] with z hz
      have := (hWprop _ (hW'τ z hz).1).2.1
      simp only [rayEq] at this; simp only [id]; linarith
    have he := hc.unique hid
    rw [(hdΘ y (hIv hy')).deriv]
    by_contra hneg; push Not at hneg
    have : S.rayY (pθ Γ (τ, Θ (τ, y))) * pθ Θ (τ, y) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA.le hneg
    try simp only [Function.comp] at he
    linarith
  -- same base, by window uniqueness
  have hbase_eq : ϑ (τ, Y₀) = Θ (τ, Y₀) := by
    refine hWuniq _ (hW'τ Y₀ (hIv hY0)).1 _ ?_ ?_
    · show |ϑ (τ, Y₀) - c₀ (τ, Y₀)| ≤ ρ
      have : c₀ (τ, Y₀) = ϑ (τ₀, Y₀) := by simp [hc₀]
      rw [this]; exact hτb.le
    · simp only [rayEq]; rw [rayY_eq_of_ray (hray τ hτI) Y₀ hY0, sub_self]
  exact sections_eq (g := fun z => S.rayY (Γ (τ, z))) hYY (hray τ hτI).ϑ_contDiffOn.continuousOn hΘc (hmono τ hτI) hΘm
    (fun y hy => rayY_eq_of_ray (hray τ hτI) y hy) hsec hbase_eq

/-- **The ray chart family** (ray analogue of WP-15b `chart_family`). -/
theorem rayChart_family (hU : IsOpen U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hY : Y₀ < Y₁) (hab : ta ≤ tb)
    (hray : ∀ τ ∈ Icc ta tb, IsRayChart S (fun θ => Γ (τ, θ)) Y₀ Y₁ (fun y => h (τ, y)) (fun y => ϑ (τ, y)))
    (hUϑ : ∀ p ∈ Icc ta tb ×ˢ Icc Y₀ Y₁, (p.1, ϑ p) ∈ U)
    (hmono : ∀ τ ∈ Icc ta tb, MonotoneOn (fun y => ϑ (τ, y)) (Icc Y₀ Y₁))
    (hbase : ContinuousOn (fun τ => ϑ (τ, Y₀)) (Icc ta tb)) :
    ∃ (W : Set (ℝ × ℝ)) (Θ H : ℝ × ℝ → ℝ), IsOpen W ∧ Icc ta tb ×ˢ Icc Y₀ Y₁ ⊆ W ∧
      ContDiffOn ℝ ∞ Θ W ∧ ContDiffOn ℝ ∞ H W ∧
      (∀ p ∈ W, (p.1, Θ p) ∈ U ∧ Γ (p.1, Θ p) = S.rayPt p.2 (H p)) ∧
      (∀ p ∈ Icc ta tb ×ˢ Icc Y₀ Y₁, Θ p = ϑ p ∧ H p = h p) := by
  have hYY : Y₀ ≤ Y₁ := hY.le
  set K : Set (ℝ × ℝ) := Icc ta tb ×ˢ Icc Y₀ Y₁ with hK
  -- joint continuity of `ϑ` on `K`
  have hcont : ContinuousOn ϑ K := by
    rintro ⟨τ₀, y₀⟩ ⟨hτ₀, hy₀⟩
    obtain ⟨W, Θ, hWo, hKW, hΘc, hev⟩ := local_ray hU hΓ hY hray hUϑ hmono hbase hτ₀
    have hfst : Tendsto Prod.fst (𝓝[K] (τ₀, y₀)) (𝓝[Icc ta tb] τ₀) :=
      continuous_fst.continuousWithinAt.tendsto_nhdsWithin fun p hp => hp.1
    have hev' : ϑ =ᶠ[𝓝[K] (τ₀, y₀)] Θ := by
      filter_upwards [hfst.eventually hev, self_mem_nhdsWithin] with p hp hpK
      exact hp p.2 hpK.2
    have hx : ϑ (τ₀, y₀) = Θ (τ₀, y₀) := hev'.self_of_nhdsWithin ⟨hτ₀, hy₀⟩
    have hΘa : ContinuousAt Θ (τ₀, y₀) :=
      hΘc.continuousAt (hWo.mem_nhds (hKW ⟨mem_singleton _, hy₀⟩))
    exact hΘa.continuousWithinAt.congr_of_eventuallyEq hev' hx
  set c : ℝ × ℝ → ℝ := fun p => ϑ ((projIcc ta tb hab p.1 : ℝ), (projIcc Y₀ Y₁ hYY p.2 : ℝ)) with hcdef
  have hcc : Continuous c :=
    hcont.comp_continuous
      (((continuous_subtype_val.comp continuous_projIcc).comp continuous_fst).prodMk
        ((continuous_subtype_val.comp continuous_projIcc).comp continuous_snd))
      fun p => ⟨(projIcc ta tb hab p.1).2, (projIcc Y₀ Y₁ hYY p.2).2⟩
  have hcK : ∀ p ∈ K, c p = ϑ p := by
    rintro ⟨τ, y⟩ ⟨hτ, hy⟩
    simp [hcdef, projIcc_of_mem hab hτ, projIcc_of_mem hYY hy]
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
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
    exact rayY_pθ_pos hU hΓ hY (hray τ hp.1) (hmono τ hp.1) (fun z hz => hUϑ (τ, z) ⟨hp.1, hz⟩) hp.2
  obtain ⟨W, Θ, ρ, hWo, hKW, -, hΘ, hWprop, -, hΘK⟩ :=
    window_root (isOpen_liftDom hU) (contDiffOn_rayEq hU hΓ) hKc hcc hKO hroot hpos
  have hWU : ∀ q ∈ W, (q.1, Θ q) ∈ U := fun q hq => (hWprop q hq).1
  set H : ℝ × ℝ → ℝ := fun q => S.rayH (Γ (q.1, Θ q)) with hH
  have hHs : ContDiffOn ℝ ∞ H W := by
    have hl : ContDiff ℝ ∞ (fun z : ℂ => S.rayH z) := by
      have : (fun z : ℂ => S.rayH z) = fun z => Complex.imCLM ((conj S.rayDir) * z) := by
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

/-- info: 'CWFlow.Hairclip.U1P.local_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms local_ray

/-- info: 'CWFlow.Hairclip.U1P.rayChart_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rayChart_family

end CWFlow.Hairclip.U1P
