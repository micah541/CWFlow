import CWFlow.Hairclip.U1P.RayFamily

/-!
# WP-19d: the base of the ray chart of the tip arc moves continuously (input of `rayChart_family`)

Records `writeup/lean_wp/WP19d/`. Setting: a smooth family `Γ` on an open `U`; at every `τ ∈ [ta, tb]` a (GS°)-type
tip chart `(u, θ)(τ, ·)` on `[−L, L]` (`θ(τ, 0) = θtip`, `|ku| < 1`) with `θ` increasing, and a linked ray chart
`(h, ϑ)(τ, ·)` on `[Y₀, Y₁]` of the tip arc, with the arm bound `rayY < Y₁` on the arm. Then `τ ↦ ϑ(τ, Y₀)` is
continuous and every `ϑ(τ, ·)` is increasing.

Proof. `θ` is jointly continuous (WP-15b `local_family`). The base is `θ(τ, x(τ))` for a link point `x(τ) ∈ [0, L]`,
and `r(τ, x) = rayY(Γ(τ, θ(τ, x))) > Y₀` for `x > x(τ)` (`right_gt`, from the arm bound). So `x(τ) → x(τ₀)`: from above
by compactness of `[x(τ₀) + ε, L]`; from below because `∂ₓ r(τ₀, x(τ₀)) = rayY(∂_θΓ)·∂ₓθ > 0` gives a point left of
`x(τ₀)` with `r < Y₀`, which persists for nearby `τ`.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.U1P

open CWFlow.Curve CWFlow.Hairclip Step3 Lift

/-- Right of the link point the arm lies above `Y₀` (`g = rayY ∘ c`, increasing arm and ray section). -/
theorem right_gt {g θ ϑ : ℝ → ℝ} {Y₀ Y₁ L x₀ : ℝ} (hY : Y₀ ≤ Y₁) (hϑc : ContinuousOn ϑ (Icc Y₀ Y₁))
    (hϑm : MonotoneOn ϑ (Icc Y₀ Y₁)) (hg : ∀ y ∈ Icc Y₀ Y₁, g (ϑ y) = y)
    (hθc : ContinuousOn θ (Icc 0 L)) (hθm : StrictMonoOn θ (Icc 0 L)) (hx₀ : x₀ ∈ Icc 0 L)
    (hb : ϑ Y₀ = θ x₀) (harm : ∀ x ∈ Icc 0 L, g (θ x) < Y₁) :
    ∀ x ∈ Icc 0 L, x₀ < x → Y₀ < g (θ x) := by
  intro x hx hlt
  have hY0 : Y₀ ∈ Icc Y₀ Y₁ := ⟨le_rfl, hY⟩
  have hY1 : Y₁ ∈ Icc Y₀ Y₁ := ⟨hY, le_rfl⟩
  have hθlt : θ x₀ < θ x := hθm hx₀ hx hlt
  by_cases h : θ x ≤ ϑ Y₁
  · obtain ⟨y, hy, hyv⟩ := intermediate_value_Icc hY hϑc ⟨hb ▸ hθlt.le, h⟩
    rw [← hyv, hg y hy]
    rcases eq_or_lt_of_le hy.1 with e | e
    · rw [← e, hb] at hyv; exact absurd hyv hθlt.ne
    · exact e
  · push Not at h
    have hsub : Icc x₀ x ⊆ Icc 0 L := Icc_subset_Icc hx₀.1 hx.2
    have hmem : ϑ Y₁ ∈ Icc (θ x₀) (θ x) := ⟨hb ▸ hϑm hY0 hY1 hY, h.le⟩
    obtain ⟨x', hx', hv⟩ := intermediate_value_Icc hlt.le (hθc.mono hsub) hmem
    have := harm x' (hsub hx')
    rw [hv, hg Y₁ hY1] at this
    exact absurd this (lt_irrefl _)

variable {S : Shrinker} {Γ : ℝ × ℝ → ℂ} {U : Set (ℝ × ℝ)} {L Y₀ Y₁ ta tb θtip : ℝ}
  {u θ h ϑ : ℝ × ℝ → ℝ}

/-- **Base continuity and monotonicity of the ray charts of the tip arc.** -/
theorem rayBase_cont (hU : IsOpen U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hL : 0 < L) (hY : Y₀ < Y₁)
    (htip : ∀ τ ∈ Icc ta tb, IsTipChart S (fun z => Γ (τ, z)) L (fun x => u (τ, x)) (fun x => θ (τ, x)) ∧
      θ (τ, 0) = θtip ∧ (∀ x ∈ Icc (-L) L, |S.k x * u (τ, x)| < 1) ∧ (∀ x ∈ Icc (-L) L, (τ, θ (τ, x)) ∈ U))
    (hray : ∀ τ ∈ Icc ta tb, LinkedRay S (fun z => Γ (τ, z)) L Y₀ Y₁ (fun x => θ (τ, x)) (fun y => h (τ, y))
      (fun y => ϑ (τ, y)) ∧ ∀ y ∈ Icc Y₀ Y₁, (τ, ϑ (τ, y)) ∈ U)
    (harm : ∀ τ ∈ Icc ta tb, ∀ x ∈ Icc (0 : ℝ) L, S.rayY (Γ (τ, θ (τ, x))) < Y₁)
    (hinc : ∀ τ ∈ Icc ta tb, θ (τ, 0) < θ (τ, L)) :
    ContinuousOn (fun τ => ϑ (τ, Y₀)) (Icc ta tb) ∧
      ∀ τ ∈ Icc ta tb, MonotoneOn (fun y => ϑ (τ, y)) (Icc Y₀ Y₁) := by
  have hLL : -L ≤ L := by linarith
  have hsub : Icc (0 : ℝ) L ⊆ Icc (-L) L := Icc_subset_Icc_left (by linarith)
  -- monotonicity of `θ(τ, ·)` on `[−L, L]` and of `ϑ(τ, ·)`
  have hθmono : ∀ τ ∈ Icc ta tb, StrictMonoOn (fun x => θ (τ, x)) (Icc (-L) L) := by
    intro τ hτ
    have hc := (htip τ hτ).1
    rcases hc.θ_contDiffOn.continuousOn.strictMonoOn_of_injOn_Icc' hLL hc.θ_injOn with hm | ha
    · exact hm
    · have := ha (show (0 : ℝ) ∈ Icc (-L) L from ⟨by linarith, hL.le⟩)
        (show L ∈ Icc (-L) L from ⟨hLL, le_rfl⟩) hL
      simp only at this
      linarith [hinc τ hτ]
  have hϑmono : ∀ τ ∈ Icc ta tb, MonotoneOn (fun y => ϑ (τ, y)) (Icc Y₀ Y₁) := by
    intro τ hτ
    have hr := (hray τ hτ).1
    have hd := hr.dir
    have hpos : 0 < θ (τ, L) - θ (τ, 0) := by linarith [hinc τ hτ]
    have m1 : ϑ (τ, Y₀) ≤ ϑ (τ, Y₁) := by
      have := (mul_nonneg_iff_of_pos_left hpos).1 hd; linarith
    exact (hr.ray.ϑ_contDiffOn.continuousOn.strictMonoOn_of_injOn_Icc hY.le m1 hr.ray.ϑ_injOn).monotoneOn
  refine ⟨?_, hϑmono⟩
  -- link points
  choose! xf hxf hxfb using fun τ (hτ : τ ∈ Icc ta tb) => (hray τ hτ).1.link
  intro τ₀ hτ₀
  obtain ⟨hc0, h00, hk0, hU0⟩ := htip τ₀ hτ₀
  obtain ⟨uo, Θ₀, huo, hτuo, hΘc, hsame⟩ := local_family hU hΓ hL hc0 hk0 hU0
  -- on `Icc ∩ uo`, `θ = Θ₀`
  have hθeq : ∀ τ ∈ Icc ta tb ∩ uo, ∀ x ∈ Icc (-L) L, θ (τ, x) = Θ₀ (τ, x) := fun τ hτ x hx => by
    obtain ⟨hc, h0, hk, -⟩ := htip τ hτ.1
    exact hsame τ hτ.2 _ _ hc (h0.trans h00.symm) hk x hx
  set R : Set (ℝ × ℝ) := (Icc ta tb ∩ uo) ×ˢ Icc (-L) L with hR
  set r : ℝ × ℝ → ℝ := fun p => S.rayY (Γ (p.1, Θ₀ p)) with hr
  have hΘR : ContinuousOn Θ₀ R := hΘc.mono fun p hp => ⟨hp.1.2, hp.2⟩
  have hRU : ∀ p ∈ R, (p.1, Θ₀ p) ∈ U := fun p hp => by
    rw [← hθeq p.1 hp.1 p.2 hp.2]; exact (htip p.1 hp.1.1).2.2.2 p.2 hp.2
  have hrc : ContinuousOn r R := by
    have : ContinuousOn (fun p : ℝ × ℝ => rayYL S (Γ (p.1, Θ₀ p))) R :=
      (rayYL S).continuous.comp_continuousOn (hΓ.continuousOn.comp (continuousOn_fst.prodMk hΘR) hRU)
    exact this.congr fun p _ => (rayYL_apply S _).symm
  -- facts at each `τ ∈ Icc ∩ uo`
  have hrbase : ∀ τ ∈ Icc ta tb ∩ uo, r (τ, xf τ) = Y₀ := fun τ hτ => by
    simp only [hr]
    rw [← hθeq τ hτ _ (hsub (hxf τ hτ.1)), ← hxfb τ hτ.1]
    exact rayY_eq_of_ray (hray τ hτ.1).1.ray Y₀ ⟨le_rfl, hY.le⟩
  have hright : ∀ τ ∈ Icc ta tb ∩ uo, ∀ x ∈ Icc (0 : ℝ) L, xf τ < x → Y₀ < r (τ, x) := by
    intro τ hτ x hx hlt
    have hR' := (hray τ hτ.1).1
    have := right_gt (g := fun z => S.rayY (Γ (τ, z))) hY.le hR'.ray.ϑ_contDiffOn.continuousOn (hϑmono τ hτ.1)
      (rayY_eq_of_ray hR'.ray) ((htip τ hτ.1).1.θ_contDiffOn.continuousOn.mono hsub)
      ((hθmono τ hτ.1).mono hsub) (hxf τ hτ.1) (hxfb τ hτ.1) (harm τ hτ.1) x hx hlt
    simp only [hr]; rw [← hθeq τ hτ x (hsub hx)]; exact this
  have hev_in : ∀ᶠ τ in 𝓝[Icc ta tb] τ₀, τ ∈ Icc ta tb ∩ uo := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (huo.mem_nhds hτuo)] with τ h1 h2
    exact ⟨h1, h2⟩
  set x₀ := xf τ₀ with hx₀def
  have hx₀ : x₀ ∈ Icc (0 : ℝ) L := hxf τ₀ hτ₀
  have hτ₀R : τ₀ ∈ Icc ta tb ∩ uo := ⟨hτ₀, hτuo⟩
  -- continuity of `r` within `R`, as an eventual statement in the full neighbourhood
  have hrev : ∀ p ∈ R, ∀ c : ℝ, (c < r p → ∀ᶠ z in 𝓝 p, z ∈ R → c < r z) ∧
      (r p < c → ∀ᶠ z in 𝓝 p, z ∈ R → r z < c) := by
    intro p hp c
    have ht := (hrc p hp).tendsto
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · have := ht.eventually (Ioi_mem_nhds h1)
      rw [eventually_nhdsWithin_iff] at this; exact this
    · have := ht.eventually (Iio_mem_nhds h1)
      rw [eventually_nhdsWithin_iff] at this; exact this
  -- `x(τ) → x₀`
  have hxlim : Tendsto xf (𝓝[Icc ta tb] τ₀) (𝓝 x₀) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    -- upper bound
    have hup : ∀ᶠ τ in 𝓝[Icc ta tb] τ₀, xf τ < x₀ + ε := by
      by_cases hcase : L < x₀ + ε
      · filter_upwards [self_mem_nhdsWithin] with τ hτ
        exact lt_of_le_of_lt (hxf τ hτ).2 hcase
      · push Not at hcase
        have hK : IsCompact (Icc (x₀ + ε) L) := isCompact_Icc
        have hP : ∀ x ∈ Icc (x₀ + ε) L, ∀ᶠ z : ℝ × ℝ in 𝓝 (τ₀, x), z ∈ R → Y₀ < r z := by
          intro x hx
          have hx' : x ∈ Icc (0 : ℝ) L := ⟨by linarith [hx₀.1, hx.1], hx.2⟩
          exact (hrev (τ₀, x) ⟨hτ₀R, hsub hx'⟩ Y₀).1 (hright τ₀ hτ₀R x hx' (by linarith [hx.1]))
        have := hK.eventually_forall_of_forall_eventually (P := fun τ x => (τ, x) ∈ R → Y₀ < r (τ, x)) hP
        filter_upwards [nhdsWithin_le_nhds this, hev_in] with τ hτ hτR
        by_contra hge; push Not at hge
        have hm : xf τ ∈ Icc (x₀ + ε) L := ⟨hge, (hxf τ hτR.1).2⟩
        have := hτ (xf τ) hm ⟨hτR, hsub (hxf τ hτR.1)⟩
        rw [hrbase τ hτR] at this; exact lt_irrefl _ this
    -- lower bound
    have hlo : ∀ᶠ τ in 𝓝[Icc ta tb] τ₀, x₀ - ε < xf τ := by
      by_cases hcase : x₀ < ε
      · filter_upwards [self_mem_nhdsWithin] with τ hτ
        linarith [(hxf τ hτ).1]
      · push Not at hcase
        -- a point left of `x₀` with `r < Y₀`
        set a : ℝ := max (x₀ - ε) 0 with ha
        have hx₀pos : 0 < x₀ := lt_of_lt_of_le hε hcase
        have hax : a < x₀ := max_lt (by linarith) hx₀pos
        obtain ⟨x', hx'a, hx'r⟩ : ∃ x' ∈ Ioo a x₀, r (τ₀, x') < Y₀ := by
          -- derivative of `F = rayY ∘ Γ(τ₀, ·) ∘ θ(τ₀, ·)` at `x₀`
          have hR0 := (hray τ₀ hτ₀).1
          set F : ℝ → ℝ := fun x => S.rayY (Γ (τ₀, θ (τ₀, x))) with hF
          have hθd : HasDerivWithinAt (fun x => θ (τ₀, x)) (derivWithin (fun x => θ (τ₀, x)) (Icc (-L) L) x₀)
              (Icc (-L) L) x₀ :=
            ((hc0.θ_contDiffOn.differentiableOn (by norm_num)) x₀ (hsub hx₀)).hasDerivWithinAt
          have hbU : (τ₀, θ (τ₀, x₀)) ∈ U := hU0 x₀ (hsub hx₀)
          have hdG : DifferentiableAt ℝ Γ (τ₀, θ (τ₀, x₀)) :=
            (hΓ.contDiffAt (hU.mem_nhds hbU)).differentiableAt (by simp)
          have hFd := (hasDerivAt_rayY_slice (S := S) hdG).comp_hasDerivWithinAt x₀ hθd
          have hA : 0 < S.rayY (pθ Γ (τ₀, θ (τ₀, x₀))) := by
            have := rayY_pθ_pos hU hΓ hY hR0.ray (hϑmono τ₀ hτ₀) (fun y hy => (hray τ₀ hτ₀).2 y hy)
              (y := Y₀) ⟨le_rfl, hY.le⟩
            rwa [hxfb τ₀ hτ₀] at this
          have hθ' : 0 < derivWithin (fun x => θ (τ₀, x)) (Icc (-L) L) x₀ :=
            lt_of_le_of_ne (hθmono τ₀ hτ₀).monotoneOn.derivWithin_nonneg
              (hc0.θ_deriv_ne x₀ (hsub hx₀)).symm
          have hd : 0 < S.rayY (pθ Γ (τ₀, θ (τ₀, x₀))) * derivWithin (fun x => θ (τ₀, x)) (Icc (-L) L) x₀ :=
            mul_pos hA hθ'
          have hsl := (hFd.mono (show Ioo a x₀ ⊆ Icc (-L) L from fun z hz =>
            ⟨by linarith [hz.1, le_max_right (x₀ - ε) 0], by linarith [hz.2, hx₀.2]⟩))
          rw [hasDerivWithinAt_iff_tendsto_slope, sdiff_singleton_eq_self (fun h => lt_irrefl _ h.2),
            nhdsWithin_Ioo_eq_nhdsLT hax] at hsl
          have hev := hsl.eventually (Ioi_mem_nhds hd)
          have hev2 : ∀ᶠ z in 𝓝[<] x₀, z ∈ Ioo a x₀ := by
            rw [← nhdsWithin_Ioo_eq_nhdsLT hax]; exact self_mem_nhdsWithin
          obtain ⟨z, hz1, hz2⟩ := (hev.and hev2).exists
          refine ⟨z, hz2, ?_⟩
          have hz : z ∈ Icc (-L) L := ⟨by linarith [hz2.1, le_max_right (x₀ - ε) 0], by linarith [hz2.2, hx₀.2]⟩
          have e1 : r (τ₀, z) = F z := by simp only [hr, hF]; rw [hθeq τ₀ hτ₀R z hz]
          have e2 : F x₀ = Y₀ := by
            have := hrbase τ₀ hτ₀R; simp only [hr] at this; simp only [hF]; rw [hθeq τ₀ hτ₀R x₀ (hsub hx₀)]
            exact this
          have hz1' : 0 < (F z - F x₀) / (z - x₀) := by
            simpa [slope_def_field] using hz1
          have hneg : z - x₀ < 0 := by linarith [hz2.2]
          have : F z - F x₀ < 0 := by
            by_contra hc; push Not at hc
            have : (F z - F x₀) / (z - x₀) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hc hneg.le
            linarith
          rw [e1]; linarith
        have hx'L : x' ∈ Icc (0 : ℝ) L := ⟨le_trans (le_max_right _ _) hx'a.1.le, by linarith [hx'a.2, hx₀.2]⟩
        have hev := (hrev (τ₀, x') ⟨hτ₀R, hsub hx'L⟩ Y₀).2 hx'r
        have hτev : ∀ᶠ τ in 𝓝 τ₀, (τ, x') ∈ R → r (τ, x') < Y₀ :=
          (continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually hev
        filter_upwards [nhdsWithin_le_nhds hτev, hev_in] with τ hτ hτR
        have h1 := hτ ⟨hτR, hsub hx'L⟩
        by_contra hge; push Not at hge
        have hlt : xf τ < x' := lt_of_le_of_lt hge (lt_of_le_of_lt (le_max_left _ _) hx'a.1)
        exact lt_asymm h1 (hright τ hτR x' hx'L hlt)
    filter_upwards [hup, hlo] with τ h1 h2
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  -- the base is `Θ₀(τ, x(τ))`
  have hpair : Tendsto (fun τ => ((τ, xf τ) : ℝ × ℝ)) (𝓝[Icc ta tb] τ₀) (𝓝[R] (τ₀, x₀)) := by
    have h1 : Tendsto (fun τ => ((τ, xf τ) : ℝ × ℝ)) (𝓝[Icc ta tb] τ₀) (𝓝 (τ₀, x₀)) :=
      ((continuousWithinAt_id (s := Icc ta tb) (x := τ₀)).tendsto).prodMk_nhds hxlim
    refine tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩
    filter_upwards [hev_in] with τ hτ
    exact ⟨hτ, hsub (hxf τ hτ.1)⟩
  have hlim := (hΘR (τ₀, x₀) ⟨hτ₀R, hsub hx₀⟩).tendsto.comp hpair
  have hcongr : (fun τ => ϑ (τ, Y₀)) =ᶠ[𝓝[Icc ta tb] τ₀] (Θ₀ ∘ fun τ => ((τ, xf τ) : ℝ × ℝ)) := by
    filter_upwards [hev_in] with τ hτ
    simp only [Function.comp]
    rw [hxfb τ hτ.1, hθeq τ hτ _ (hsub (hxf τ hτ.1))]
  have hval : ϑ (τ₀, Y₀) = Θ₀ (τ₀, x₀) := by rw [hxfb τ₀ hτ₀, hθeq τ₀ hτ₀R _ (hsub hx₀)]
  show Tendsto (fun τ => ϑ (τ, Y₀)) (𝓝[Icc ta tb] τ₀) (𝓝 (ϑ (τ₀, Y₀)))
  rw [hval]
  exact hlim.congr' hcongr.symm

/-- info: 'CWFlow.Hairclip.U1P.rayBase_cont' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rayBase_cont

end CWFlow.Hairclip.U1P
