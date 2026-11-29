import CWFlow.Hairclip.U1P.Graph
import CWFlow.Hairclip.U1.GraphStatement

/-!
# WP-19: (GS) with a gap is open (`gsGap_open_statement`)

`v44/U1_regularity_v44.tex:131` ("the same holds for (GS) with a gap"), `v44/GS_lemma_v44.tex:108` (second sentence).
`local_chart_thr` is `local_GSo` with general strict thresholds `|k u| < A ≤ 1`, `|u′| < B` (same proof: WP-15b's
window root and the symmetry of the flow for the tip condition). Records `writeup/lean_wp/WP19/`.
-/

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.U1P

open CWFlow.Curve CWFlow.Hairclip Step3 U1 GraphOp Lift

/-- **A tip chart with strict bounds `|k u| < A ≤ 1`, `|u′| < B` persists near `q₀`** (symmetric flow). -/
theorem local_chart_thr (S : Shrinker) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} (hγ : IsCDF I γ)
    (hsym : SymAbout I γ θtip) {q₀ : ℝ × ℝ × ℝ} (hI : q₀.1 ∈ I) (hl : 0 < q₀.2.1) {A B : ℝ} (hA : A ≤ 1)
    {u₀ θ₀ : ℝ → ℝ} (hc : IsTipChart S (FramePt.curve ⟨q₀.1, q₀.2.1, q₀.2.2, 0⟩ γ) XS u₀ θ₀) (h0 : θ₀ 0 = θtip)
    (hkA : ∀ x ∈ Icc (-XS) XS, |S.k x * u₀ x| < A) (hd2 : ∀ x ∈ Icc (-XS) XS, |derivWithin u₀ (Icc (-XS) XS) x| < B) :
    ∀ᶠ q in 𝓝 q₀, ∃ u θ : ℝ → ℝ, IsTipChart S (FramePt.curve ⟨q.1, q.2.1, q.2.2, 0⟩ γ) XS u θ ∧ θ 0 = θtip ∧
      (∀ x ∈ Icc (-XS) XS, |S.k x * u x| < A) ∧ (∀ x ∈ Icc (-XS) XS, |derivWithin u (Icc (-XS) XS) x| < B) := by
  have hk : ∀ x ∈ Icc (-XS) XS, |S.k x * u₀ x| < 1 := fun x hx => lt_of_lt_of_le (hkA x hx) hA
  obtain ⟨hDo, hDs⟩ := frameFam_smooth hγ
  have hL : (0 : ℝ) < XS := by norm_num [XS]
  have hLL : -XS ≤ XS := by norm_num [XS]
  have hc' : IsTipChart S (fun θ => frameFam γ (q₀, θ)) XS u₀ θ₀ := hc
  obtain ⟨σ, ρ, W, Θ, hσ, hWo, hρ, hΘ, hWprop, hWuniq, hK⟩ :=
    window_E hDo hDs hL hLL hc' hk (fun x _ => (⟨hI, hl.ne'⟩ : (q₀, θ₀ x) ∈ frameDom I))
  have hWU : ∀ q ∈ W, (q.1, Θ q) ∈ frameDom I := fun q hq => (hWprop q hq).1
  set 𝒰 := footNE S (frameFam γ) Θ with h𝒰def
  have h𝒰 : ContDiffOn ℝ ∞ 𝒰 W := contDiffOn_footNE hDs hΘ hWU
  have hpzΘ : ContinuousOn (pz Θ) W := continuousOn_pz hWo hΘ
  have hpz𝒰 : ContinuousOn (pz 𝒰) W := continuousOn_pz hWo h𝒰
  -- the open set where the chart is a (GS°) chart
  set W1 := W ∩ (fun q => σ * pz Θ q) ⁻¹' Ioi 0 with hW1
  have hW1o : IsOpen W1 := (continuousOn_const.mul hpzΘ).isOpen_inter_preimage hWo isOpen_Ioi
  set W2 := W1 ∩ (fun q : (ℝ × ℝ × ℝ) × ℝ => |S.k q.2 * 𝒰 q|) ⁻¹' Iio A with hW2
  have hW2o : IsOpen W2 :=
    ((((NormalChart.contDiff_k S).continuous.comp continuous_snd).continuousOn.mul (h𝒰.continuousOn.mono inter_subset_left)).abs
      ).isOpen_inter_preimage hW1o isOpen_Iio
  set W3 := W2 ∩ (fun q => |pz 𝒰 q|) ⁻¹' Iio B with hW3
  have hW3o : IsOpen W3 :=
    ((hpz𝒰.mono (inter_subset_left.trans inter_subset_left)).abs).isOpen_inter_preimage hW2o isOpen_Iio
  have h𝒰₀ : ∀ x ∈ Icc (-XS) XS, 𝒰 (q₀, x) = u₀ x := fun x hx => by
    simp only [h𝒰def, footNE]; rw [(hK x hx).2.1, hc'.graph x hx, S.inner_Psi_sub_nu]
  have hsub : ({q₀} ×ˢ Icc (-XS) XS : Set ((ℝ × ℝ × ℝ) × ℝ)) ⊆ W3 := by
    rintro ⟨p, x⟩ ⟨hp, hx⟩
    have hp' : p = q₀ := hp
    subst hp'
    have hpW := (hK x hx).1
    refine ⟨⟨⟨hpW, (hK x hx).2.2⟩, ?_⟩, ?_⟩
    · show |S.k x * 𝒰 (p, x)| < A
      rw [h𝒰₀ x hx]; exact hkA x hx
    · show |pz 𝒰 (p, x)| < B
      rw [pz_eq_derivWithin hL hx ((h𝒰.contDiffAt (hWo.mem_nhds hpW)).differentiableAt (by simp)) h𝒰₀]
      exact hd2 x hx
  obtain ⟨𝒩₀, v, h𝒩₀o, hvo, hq₀𝒩, hIv, h𝒩v⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hW3o hsub
  set 𝒩 := 𝒩₀ ∩ {q : ℝ × ℝ × ℝ | q.1 ∈ I ∧ 0 < q.2.1} with h𝒩def
  have h𝒩o : IsOpen 𝒩 :=
    h𝒩₀o.inter ((hγ.isOpen.preimage continuous_fst).inter (isOpen_lt continuous_const
      (continuous_fst.comp continuous_snd)))
  have h3 : ∀ q ∈ 𝒩, ∀ y ∈ v, (q, y) ∈ W3 := fun q hq y hy => h𝒩v ⟨hq.1, hy⟩
  have h0I : (0 : ℝ) ∈ Icc (-XS) XS := ⟨by norm_num [XS], by norm_num [XS]⟩
  -- the chart at nearby points
  refine Filter.eventually_of_mem (h𝒩o.mem_nhds ⟨hq₀𝒩 rfl, hI, hl⟩) fun q hq => ?_
  have hsl : ∀ y ∈ v, (q, y) ∈ W ∧ 0 < σ * pz Θ (q, y) := fun y hy => (h3 q hq y hy).1.1
  have htc : IsTipChart S (fun θ => frameFam γ (q, θ)) XS (fun y => 𝒰 (q, y)) (fun y => Θ (q, y)) :=
    tipChart_of_slice hσ hL hWo hΘ hWU (fun q hq => (hWprop q hq).2) hDs hIv hsl
  have hθ0 : Θ (q, 0) = θtip := by
    have hw : |θtip - refC θ₀ hLL (q, 0)| ≤ ρ := by
      rw [refC_eq hLL q h0I, h0, sub_self, abs_zero]; exact hρ.le
    have hG : footEqE S (frameFam γ) σ ((q, 0), θtip) = 0 := by
      have him := frameFam_tip_im hsym hq.2.1
      simp only [footEqE, S.T_zero]
      simp [Complex.inner, him, S.Γ_zero_im]
    exact (hWuniq _ (hsl 0 (hIv h0I)).1 _ hw hG).symm
  refine ⟨fun y => 𝒰 (q, y), fun y => Θ (q, y), htc, hθ0, fun x hx => (h3 q hq x (hIv hx)).1.2, fun x hx => ?_⟩
  have hpW := (h3 q hq x (hIv hx)).1.1.1
  rw [← pz_eq_derivWithin hL hx ((h𝒰.contDiffAt (hWo.mem_nhds hpW)).differentiableAt (by simp))
    fun y _ => rfl]
  exact (h3 q hq x (hIv hx)).2

/-- **(GS) with a gap is open** (WP-19-S `gsGap_open_statement`, unchanged). -/
theorem gsGap_open_holds : gsGap_open_statement := by
  intro S I γ θtip hγ hsym c₁ c₂ hc₁ hc₂ q₀ hI hl hGS
  obtain ⟨u₀, θ₀, hc, h0, hk, hd⟩ := hGS
  have h := local_chart_thr S hγ hsym hI hl (A := 1 / 2) (B := 1) (by norm_num) hc h0
    (fun x hx => lt_of_le_of_lt (hk x hx) hc₁) (fun x hx => lt_of_le_of_lt (hd x hx) hc₂)
  filter_upwards [h] with q hq
  obtain ⟨u, θ, htc, hθ0, hku, hdu⟩ := hq
  exact ⟨u, θ, htc, hθ0, fun x hx => (hku x hx).le, fun x hx => (hdu x hx).le⟩

/-- info: 'CWFlow.Hairclip.U1P.gsGap_open_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gsGap_open_holds

end CWFlow.Hairclip.U1P
