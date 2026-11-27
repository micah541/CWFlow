import CWFlow.Hairclip.K5JoinV2Statement
import CWFlow.Hairclip.K5JoinOpen
import CWFlow.Hairclip.Lift.TipLift
import CWFlow.Hairclip.Lift.PathSmooth
import CWFlow.Hairclip.NormalChartLocal

/-!
# WP-15b: proof of the K5 join, version 2

Proof of `k5_join_v2_statement` and `k5_join_v2_GSo_statement` (`K5JoinV2Statement.lean`):

1. `Lift.frame_path_extend` (H1′, H4): the frame path extends to a `C^∞` solution `P̃` of the frame ODE on an open
   interval around `[τa, τb]`;
2. WP-15 `frameCurve_smooth`: the rescaled curve `Γ̃` of `P̃` is `C^∞` on an open set `U = V × ℝ`; it equals the given
   rescaled curve on `[τa, τb] × ℝ`;
3. `Lift.chart_family` (H1, H2, H3, H5): from the tip charts at each `τ ∈ [τa, τb]`, one chart `(Θ, 𝒰)`, `C^∞` on an
   open `W ⊇ [τa, τb] × [−60, 60]`, with `Γ̃(τ, Θ) = Ψ(x, 𝒰)`, `∂ₓΘ ≠ 0`, `1 − k𝒰 ≠ 0`, `𝒰 = u` on the rectangle;
4. `K5.chartAt_of_graph` + `K5.k5_join_open`: the energy identity for `𝒰` along `P̃`;
5. transfer to `u` and `P`: they agree with `𝒰`, `P̃` on `[τa, τb] × [−60, 60]`; the integrands of `V₀²` and of the
   pairing depend on `u(τ, ·)` only through its jet at `x ∈ [10.25, 60)` (open neighbourhoods inside `(−60, 60)`) and
   vanish at `x = 60` (`ζ(60) = 0`).
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace CWFlow.Hairclip

namespace K5

open CWFlow.Curve Step3 GraphOp

/-! ### Locality of `V₀²` and of the pairing in the chart function -/

theorem wPath_eventuallyEq {D : SlowData} {α α' : ℝ → ℝ} {u u' : ℝ × ℝ → ℝ} {τ : ℝ} {O : Set ℝ}
    (hO : IsOpen O) (hα : α τ = α' τ) (hu : ∀ y ∈ O, u (τ, y) = u' (τ, y)) {y : ℝ} (hy : y ∈ O) :
    wPath D α u τ =ᶠ[𝓝 y] wPath D α' u' τ := by
  filter_upwards [hO.mem_nhds hy] with z hz
  simp only [wPath, wOf, hα, hu z hz]

theorem wRHS_eq_of_local {S : Shrinker} {D : SlowData} {α a bg β α' a' bg' β' : ℝ → ℝ}
    {u u' : ℝ × ℝ → ℝ} {τ : ℝ} {O : Set ℝ} (hO : IsOpen O) (hα : α τ = α' τ) (ha : a τ = a' τ)
    (hb : bg τ = bg' τ) (hβ : β τ = β' τ) (hu : ∀ y ∈ O, u (τ, y) = u' (τ, y)) {y : ℝ} (hy : y ∈ O) :
    wRHS S D α a bg β u τ y = wRHS S D α' a' bg' β' u' τ y := by
  have hw := wPath_eventuallyEq (D := D) hO hα hu hy
  have hu1 : (fun z => u (τ, z)) =ᶠ[𝓝 y] (fun z => u' (τ, z)) := by
    filter_upwards [hO.mem_nhds hy] with z hz
    exact hu z hz
  have e0 := hw.eq_of_nhds
  have e1 := hw.deriv_eq
  have e2 := hw.iteratedDeriv_eq 2
  have e3 := hw.iteratedDeriv_eq 3
  have e4 := hw.iteratedDeriv_eq 4
  have f0 : u (τ, y) = u' (τ, y) := hu y hy
  have f1 := hu1.deriv_eq
  unfold wRHS LAt NAt MAt
  simp only [e0, e1, e2, e3, e4, f0, f1, hα, ha, hb, hβ]

/-- The integrand of `V₀²` at `x ∈ [10.25, 60]` depends on `u(τ, ·)` only on `[−60, 60]`. -/
theorem vOf_congr {D : SlowData} {α α' : ℝ → ℝ} {u u' : ℝ × ℝ → ℝ} {τ : ℝ} (hα : α τ = α' τ)
    (hu : ∀ y ∈ Icc (-XS) XS, u (τ, y) = u' (τ, y)) {x : ℝ} (hx : x ∈ Icc xIR0 xOR1) :
    vOf (wPath D α u τ) x = vOf (wPath D α' u' τ) x := by
  rcases eq_or_lt_of_le hx.2 with h | h
  · have h60 : (60 : ℝ) ≤ x := by rw [h]; norm_num [xOR1]
    simp only [vOf, zeta_of_ge h60, zero_mul]
  · have hxO : x ∈ Ioo (-XS) XS := ⟨by have := hx.1; norm_num [xIR0, XS] at this ⊢; linarith,
      by have := h; norm_num [xOR1, XS] at this ⊢; linarith⟩
    simp only [vOf, (wPath_eventuallyEq isOpen_Ioo hα (fun y hy => hu y (Ioo_subset_Icc_self hy)) hxO).deriv_eq]

theorem VSq0_congr {D : SlowData} {α α' : ℝ → ℝ} {u u' : ℝ × ℝ → ℝ} {τ : ℝ} (hα : α τ = α' τ)
    (hu : ∀ y ∈ Icc (-XS) XS, u (τ, y) = u' (τ, y)) :
    VSq (wPath D α u τ) 0 = VSq (wPath D α' u' τ) 0 := by
  unfold VSq
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le (by norm_num [xIR0, xOR1])] at hx
  simp only [iteratedDeriv_zero]
  rw [vOf_congr hα hu hx]

theorem pairRHS_congr {S : Shrinker} {D : SlowData} {α a bg β α' a' bg' β' : ℝ → ℝ}
    {u u' : ℝ × ℝ → ℝ} {τ : ℝ} (hα : α τ = α' τ) (ha : a τ = a' τ) (hb : bg τ = bg' τ) (hβ : β τ = β' τ)
    (hu : ∀ y ∈ Icc (-XS) XS, u (τ, y) = u' (τ, y)) :
    pairRHS S D α a bg β u τ = pairRHS S D α' a' bg' β' u' τ := by
  unfold pairRHS
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le (by norm_num [xIR0, xOR1])] at hx
  show wW x * vOf (wPath D α u τ) x * (zeta x * deriv (wRHS S D α a bg β u τ) x) =
    wW x * vOf (wPath D α' u' τ) x * (zeta x * deriv (wRHS S D α' a' bg' β' u' τ) x)
  rcases eq_or_lt_of_le hx.2 with h | h
  · have h60 : (60 : ℝ) ≤ x := by rw [h]; norm_num [xOR1]
    simp only [vOf, zeta_of_ge h60, zero_mul, mul_zero]
  · have hxO : x ∈ Ioo (-XS) XS := ⟨by have := hx.1; norm_num [xIR0, XS] at this ⊢; linarith,
      by have := h; norm_num [xOR1, XS] at this ⊢; linarith⟩
    have hu' : ∀ y ∈ Ioo (-XS) XS, u (τ, y) = u' (τ, y) := fun y hy => hu y (Ioo_subset_Icc_self hy)
    have hd : deriv (wRHS S D α a bg β u τ) x = deriv (wRHS S D α' a' bg' β' u' τ) x := by
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hxO] with y hy
      exact wRHS_eq_of_local isOpen_Ioo hα ha hb hβ hu' hy
    rw [vOf_congr hα hu hx, hd]

/-! ### The join -/

/-- **K5 join, version 2.** -/
theorem k5_join_v2 : k5_join_v2_statement := by
  intro S D I γ hγ 𝒪 Aa Ab Aβ h𝒪 hAa hAb hAβ t lam xi α τa τb θtip u hab hpath hGS
  -- 1. the path, extended and smooth
  obtain ⟨t', lam', xi', α', ε, hε, heq, ht's, hl's, hx's, hα's, hode⟩ :=
    Lift.frame_path_extend (lamt := D.lamt) h𝒪 hAa hAb hAβ hab fun τ hτ => by
      obtain ⟨h1, -, -, h2, h3, h4, h5⟩ := hpath τ hτ
      exact ⟨h1, h2, h3, h4, h5⟩
  set J : Set ℝ := Ioo (τa - ε) (τb + ε) with hJ
  have hIJ : ∀ τ ∈ Icc τa τb, τ ∈ J := fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  set P' : ℝ → ℝ × ℝ × ℝ × ℝ := fun σ => (t' σ, lam' σ, xi' σ, α' σ) with hP'
  have hPP' : ∀ σ ∈ Icc τa τb, framePt4 t lam xi α σ = P' σ := fun σ hσ => by
    obtain ⟨e1, e2, e3, e4⟩ := heq σ hσ
    simp [framePt4, hP', e1, e2, e3, e4]
  -- 2. the rescaled curve of the extended path is smooth
  set O : Set ℝ := J ∩ lam' ⁻¹' Ioi 0 with hO
  have hOo : IsOpen O := hl's.continuousOn.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
  obtain ⟨hVo, hΓs⟩ := NormalChart.frameCurve_smooth I γ hγ t' lam' xi' O hOo
    (ht's.mono inter_subset_left) (hl's.mono inter_subset_left) (hx's.mono inter_subset_left)
    fun τ hτ => ne_of_gt hτ.2
  set V : Set ℝ := {τ | τ ∈ O ∧ t' τ ∈ I} with hV
  set U : Set (ℝ × ℝ) := V ×ˢ univ with hU
  have hUo : IsOpen U := hVo.prod isOpen_univ
  have hIV : ∀ τ ∈ Icc τa τb, τ ∈ V := by
    intro τ hτ
    obtain ⟨e1, e2, -, -⟩ := heq τ hτ
    obtain ⟨-, hI, hl, -⟩ := hpath τ hτ
    refine ⟨⟨hIJ τ hτ, ?_⟩, ?_⟩
    · show 0 < lam' τ; rw [e2]; exact hl
    · rw [e1]; exact hI
  have hΓeq : ∀ τ ∈ Icc τa τb, (fun θ => frameCurve γ t' lam' xi' (τ, θ)) =
      fun θ => frameCurve γ t lam xi (τ, θ) := by
    intro τ hτ
    obtain ⟨e1, e2, e3, -⟩ := heq τ hτ
    funext θ
    simp only [frameCurve, e1, e2, e3]
  -- 3. one jointly smooth chart over `[τa, τb] × [−60, 60]`
  have hXS : (0 : ℝ) < XS := by norm_num [XS]
  obtain ⟨W, Θ, 𝒰, hWo, hKW, hΘs, h𝒰s, hWprop, h𝒰u⟩ :=
    Lift.chart_family (S := S) hUo hΓs hXS hab.le (θtip := θtip) (u := u) fun τ hτ => by
      obtain ⟨θ, hc, h0, hk⟩ := hGS τ hτ
      refine ⟨θ, ?_, h0, hk, fun x _ => ⟨hIV τ hτ, mem_univ _⟩⟩
      rw [hΓeq τ hτ]; exact hc
  -- 4. the join for `𝒰` along the extended path
  have hP'c : ContinuousOn P' J :=
    ht's.continuousOn.prodMk (hl's.continuousOn.prodMk (hx's.continuousOn.prodMk hα's.continuousOn))
  have hP'O : ∀ σ ∈ J, P' σ ∈ 𝒪 := fun σ hσ => (hode σ hσ).1
  have hKR : Icc τa τb ×ˢ Icc xIR0 xOR1 ⊆ W := fun q hq =>
    hKW ⟨hq.1, by have := hq.2.1; norm_num [xIR0, XS] at this ⊢; linarith,
      by have := hq.2.2; norm_num [xOR1, XS] at this ⊢; linarith⟩
  have hj := k5_join_open S D I γ hγ t' lam' xi' (fun σ => Aa (P' σ)) (fun σ => Ab (P' σ)) α'
    (fun σ => Aβ (P' σ)) 𝒰 Θ W τa τb
    (fun τ hτ => by
      obtain ⟨-, h1, h2, h3, h4⟩ := hode τ (hIJ τ hτ)
      exact ⟨(hIV τ hτ).2, (hIV τ hτ).1.2, h1, h2, h3, h4⟩)
    ((hAβ.continuousOn.comp hP'c hP'O).mono fun σ hσ => hIJ σ hσ) hWo h𝒰s hKR
    (fun τ _ x hx => ⟨(hWprop _ hx).2.2.2,
      chartAt_of_graph hUo hΓs hWo hΘs h𝒰s (fun p hp => (hWprop p hp).1) (fun p hp => (hWprop p hp).2.1)
        (fun p hp => (hWprop p hp).2.2.1) hx (hWprop _ hx).2.2.2⟩)
  -- 5. transfer to `u` and the given path
  have hu𝒰 : ∀ σ ∈ Icc τa τb, ∀ y ∈ Icc (-XS) XS, u (σ, y) = 𝒰 (σ, y) := fun σ hσ y hy =>
    (h𝒰u (σ, y) ⟨hσ, hy⟩).symm
  have hVeq : ∀ σ ∈ Icc τa τb, VSq (wPath D α u σ) 0 = VSq (wPath D α' 𝒰 σ) 0 := fun σ hσ =>
    VSq0_congr (heq σ hσ).2.2.2.symm (hu𝒰 σ hσ)
  have hPeq : ∀ σ ∈ Icc τa τb,
      pairRHS S D α (fun σ => Aa (framePt4 t lam xi α σ)) (fun σ => -Ab (framePt4 t lam xi α σ))
        (fun σ => Aβ (framePt4 t lam xi α σ)) u σ =
      pairRHS S D α' (fun σ => Aa (P' σ)) (fun σ => -(fun σ => Ab (P' σ)) σ) (fun σ => Aβ (P' σ)) 𝒰 σ :=
    fun σ hσ => pairRHS_congr (heq σ hσ).2.2.2.symm (by simp only [hPP' σ hσ]) (by simp only [hPP' σ hσ])
      (by simp only [hPP' σ hσ]) (hu𝒰 σ hσ)
  refine ⟨fun τ hτ => ?_, hj.2.congr fun σ hσ => hPeq σ hσ⟩
  rw [hPeq τ hτ]
  exact (hj.1 τ hτ).congr (fun σ hσ => hVeq σ hσ) (hVeq τ hτ)

/-- **K5 join, version 2, from (GS°).** -/
theorem k5_join_v2_GSo : k5_join_v2_GSo_statement := by
  intro S D I γ hγ 𝒪 Aa Ab Aβ h𝒪 hAa hAb hAβ t lam xi α τa τb θtip hab hpath hGSo
  choose! uf θf hθf using hGSo
  set u : ℝ × ℝ → ℝ := fun q => uf q.1 q.2 with hu
  have hcurve : ∀ τ : ℝ, FramePt.curve ⟨t τ, lam τ, xi τ, α τ⟩ γ = fun θ' => frameCurve γ t lam xi (τ, θ') :=
    fun τ => rfl
  refine ⟨u, ?_, k5_join_v2 S D I γ hγ 𝒪 Aa Ab Aβ h𝒪 hAa hAb hAβ t lam xi α τa τb θtip u hab hpath
    fun τ hτ => ?_⟩
  · intro τ hτ u' θ' hc' h0' x hx
    obtain ⟨hc, h0, hk, -⟩ := hθf τ hτ
    exact (tipChart_unique S _ XS (uf τ) (θf τ) u' θ' hc hc' (h0.trans h0'.symm) hk x hx).2.symm
  · obtain ⟨hc, h0, hk, -⟩ := hθf τ hτ
    exact ⟨θf τ, hc, h0, hk⟩

/-- **K5 join, version 2, graph sign.** -/
theorem k5_join_v2_graphSign : k5_join_v2_graphSign_statement := by
  intro S D I γ hγ 𝒪 Aa Abg Aβ h𝒪 hAa hAbg hAβ t lam xi α τa τb θtip u hab hpath hGS
  have h := k5_join_v2 S D I γ hγ 𝒪 Aa (fun P => -Abg P) Aβ h𝒪 hAa hAbg.neg hAβ t lam xi α τa τb θtip u hab
    (fun τ hτ => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hpath τ hτ
      exact ⟨h1, h2, h3, h4, h5, h6.congr_deriv (by simp only [mul_neg, neg_neg]), h7⟩) hGS
  simpa only [neg_neg] using h

/-- info: 'CWFlow.Hairclip.K5.k5_join_v2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms k5_join_v2

/-- info: 'CWFlow.Hairclip.K5.k5_join_v2_GSo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms k5_join_v2_GSo

/-- info: 'CWFlow.Hairclip.K5.k5_join_v2_graphSign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms k5_join_v2_graphSign

end K5

end CWFlow.Hairclip
