import CWFlow.Hairclip.U1P.U1W
import CWFlow.Hairclip.Lift.JointChart

/-!
# WP-19: (GS°) is open, with a jointly `C^∞` local chart; evenness of the (GS°) graph function

`v44/U1_regularity_v44.tex:130–134` (Lemma `U:lem:graph`, (GS°) part), `v44/GS_lemma_v44.tex:107–111`
(`GS:lem:open`, first clause). Records `writeup/lean_wp/WP19/`.

* `local_GSo`: at `q₀ ∈ 𝒪_GS` there are an open `𝒩 ∋ q₀` **contained in `𝒪_GS`**, an open `v ⊇ [−60, 60]` and `𝒰`,
  `C^∞` on `𝒩 × v`, equal to the (GS°) graph function `gsU` on `𝒩 × [−60, 60]`. This is the first clause of
  `GS:lem:open` that WP-15b did not prove: the tip condition `θ(0) = θtip` at nearby frame points comes from the
  **symmetry** of the flow (WP-19-S finding N-1): `Γ_P(θtip)` is real, so `θtip` is a root of the foot-point equation at
  `x = 0` in the window of WP-15b's `window_E`, hence the window root.
* `OGS_open`: `𝒪_GS` is open (WP-19-S `graphLemma_statement`, first conjunct).
* `gsU_even`: `gsU` is even on `[−60, 60]` at every point of `𝒪_GS`.

Not proved here: the **global** `𝒰` on one open `V ⊇ 𝒪_GS × [−60, 60]` of `graphLemma_statement` (the local charts
agree on `[−60, 60]` but are not compared past `±60`); nothing downstream uses the global form (see the report).
-/

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.U1P

open CWFlow.Curve CWFlow.Hairclip Step3 U1 GraphOp Lift

/-- The real part of the symmetry: `Γ_P(θtip)` is real. -/
theorem frameFam_tip_im {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} (hsym : SymAbout I γ θtip)
    {q : ℝ × ℝ × ℝ} (hq : q.1 ∈ I) : (frameFam γ (q, θtip)).im = 0 := by
  have h := hsym q.1 hq 0
  simp only [sub_zero, add_zero] at h
  have him : (γ (q.1, θtip)).im = 0 := by
    have := congrArg Complex.im h
    simp only [Complex.conj_im] at this
    linarith
  simp [frameFam, Complex.div_ofReal_im, him]

/-- **(GS°) persists near a (GS°) point, with a jointly smooth chart** (symmetric flow). -/
theorem local_GSo (S : Shrinker) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} (hγ : IsCDF I γ)
    (hsym : SymAbout I γ θtip) {q₀ : ℝ × ℝ × ℝ} (hq₀ : q₀ ∈ OGS S I γ θtip) :
    ∃ (𝒩 : Set (ℝ × ℝ × ℝ)) (v : Set ℝ) (𝒰 : (ℝ × ℝ × ℝ) × ℝ → ℝ), IsOpen 𝒩 ∧ q₀ ∈ 𝒩 ∧
      𝒩 ⊆ OGS S I γ θtip ∧ IsOpen v ∧ Icc (-XS) XS ⊆ v ∧ ContDiffOn ℝ ∞ 𝒰 (𝒩 ×ˢ v) ∧
      ∀ q ∈ 𝒩, ∀ α : ℝ, ∀ x ∈ Icc (-XS) XS, gsU S γ θtip ⟨q.1, q.2.1, q.2.2, α⟩ x = 𝒰 (q, x) := by
  obtain ⟨hI, hl, u₀, θ₀, hc, h0, hk, hd2⟩ := hq₀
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
  set W2 := W1 ∩ (fun q : (ℝ × ℝ × ℝ) × ℝ => |S.k q.2 * 𝒰 q|) ⁻¹' Iio 1 with hW2
  have hW2o : IsOpen W2 :=
    ((((NormalChart.contDiff_k S).continuous.comp continuous_snd).continuousOn.mul (h𝒰.continuousOn.mono inter_subset_left)).abs
      ).isOpen_inter_preimage hW1o isOpen_Iio
  set W3 := W2 ∩ (fun q => |pz 𝒰 q|) ⁻¹' Iio 2 with hW3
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
    · show |S.k x * 𝒰 (p, x)| < 1
      rw [h𝒰₀ x hx]; exact hk x hx
    · show |pz 𝒰 (p, x)| < 2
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
  have hchart : ∀ q ∈ 𝒩, ∀ α : ℝ, GSoAt S γ θtip ⟨q.1, q.2.1, q.2.2, α⟩ ∧
      IsTipChart S (FramePt.curve ⟨q.1, q.2.1, q.2.2, α⟩ γ) XS (fun y => 𝒰 (q, y)) (fun y => Θ (q, y)) ∧
      Θ (q, 0) = θtip := by
    intro q hq α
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
    refine ⟨⟨fun y => 𝒰 (q, y), fun y => Θ (q, y), htc, hθ0, fun x hx => (h3 q hq x (hIv hx)).1.2, fun x hx => ?_⟩,
      htc, hθ0⟩
    have hpW := (h3 q hq x (hIv hx)).1.1.1
    rw [← pz_eq_derivWithin hL hx ((h𝒰.contDiffAt (hWo.mem_nhds hpW)).differentiableAt (by simp))
      fun y _ => rfl]
    exact (h3 q hq x (hIv hx)).2
  refine ⟨𝒩, v, 𝒰, h𝒩o, ⟨hq₀𝒩 rfl, hI, hl⟩, fun q hq => ⟨hq.2.1, hq.2.2, (hchart q hq 0).1⟩, hvo, hIv,
    h𝒰.mono fun p hp => (h3 p.1 hp.1 p.2 hp.2).1.1.1, fun q hq α x hx => ?_⟩
  obtain ⟨hGS, htc, hθ0⟩ := hchart q hq α
  exact (eq_gsU hGS htc hθ0 x hx).symm

/-- **`𝒪_GS` is open** (`graphLemma_statement`, first conjunct; `GS:lem:open`, first clause). -/
theorem OGS_open (S : Shrinker) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} (hγ : IsCDF I γ)
    (hsym : SymAbout I γ θtip) : IsOpen (OGS S I γ θtip) := by
  refine isOpen_iff_forall_mem_open.2 fun q hq => ?_
  obtain ⟨𝒩, -, -, h𝒩o, hq𝒩, h𝒩, -⟩ := local_GSo S hγ hsym hq
  exact ⟨𝒩, h𝒩, h𝒩o, hq𝒩⟩

/-- **`gsU` is even** at every point of `𝒪_GS` (`U:lem:graph`, evenness). -/
theorem gsU_even (S : Shrinker) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} (hsym : SymAbout I γ θtip)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ OGS S I γ θtip) (α : ℝ) {x : ℝ} (hx : x ∈ Icc (-XS) XS) :
    gsU S γ θtip ⟨q.1, q.2.1, q.2.2, α⟩ (-x) = gsU S γ θtip ⟨q.1, q.2.1, q.2.2, α⟩ x := by
  have hGS : GSoAt S γ θtip ⟨q.1, q.2.1, q.2.2, α⟩ := hq.2.2
  obtain ⟨θ, hθ, hθ0, -, -⟩ := gsU_spec hGS
  have hr := reflect_tipChart hsym (P := ⟨q.1, q.2.1, q.2.2, α⟩) hq.1 (by norm_num [XS] : (0 : ℝ) < XS) hθ
  have h0 : (fun x => 2 * θtip - θ (-x)) 0 = θtip := by simp only [neg_zero, hθ0]; ring
  exact eq_gsU hGS hr h0 x hx

/-- info: 'CWFlow.Hairclip.U1P.local_GSo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms local_GSo

/-- info: 'CWFlow.Hairclip.U1P.OGS_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms OGS_open

/-- info: 'CWFlow.Hairclip.U1P.gsU_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gsU_even

end CWFlow.Hairclip.U1P
