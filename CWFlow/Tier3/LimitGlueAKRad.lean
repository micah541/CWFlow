import CWFlow.Tier3.LimitMAuxAK
import CWFlow.Tier3.LimitTAK

/-!
# The limit at the final time on a ball of radius `ρ` (tier 3, P14l-c2)

The lemmas `ltA_ext`, `ltA_lag_at_T`, `limit_chart_at_T_AK`, `lmA_chart_T`, `lmA_local_T` of `LimitTAK.lean` and
`LimitMAuxAK.lean` hold on `B₂`; the chart limit `exists_limit_chartAK` is only available on a ball `B_ρ`
(`ρ ≥ 1`, the cover of `M` is by `σ_j '' B₁`).  Here the same statements with `2` replaced by `ρ` (proofs are the
same; `lgA_local_T` additionally returns that the extended family stays in the chart source `p` on `N'`).
-/

open Metric Set Filter Function
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

theorem lgA_ext {ρ : ℝ} (hρ : 0 < ρ) {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {t₁ T : ℝ} (hT : t₁ < T) {Y : ℝ × 𝔼 → W}
    (hY : ContDiffOn ℝ ∞ Y (Icc t₁ T ×ˢ closedBall (0 : 𝔼) ρ)) {y₀ : 𝔼} (hy₀ : y₀ ∈ ball (0 : 𝔼) ρ) :
    ∃ (Yt : ℝ × 𝔼 → W) (U : Set 𝔼), IsOpen U ∧ y₀ ∈ U ∧ ContDiffOn ℝ ∞ Yt (univ ×ˢ U) ∧
      ∀ t ∈ Icc t₁ T, ∀ z ∈ U, Yt (t, z) = Y (t, z) := by
  have hmem : y₀ ∈ interior (closedBall (0 : 𝔼) ρ) := by
    rw [interior_closedBall _ hρ.ne']; exact hy₀
  have hg : ContDiffOn ℝ ∞ (Function.uncurry (fun (t : ℝ) (z : 𝔼) => Y (t + t₁, z)))
      (Icc (0 : ℝ) (T - t₁) ×ˢ closedBall (0 : 𝔼) ρ) := by
    have hmap : ContDiff ℝ ∞ (fun p : ℝ × 𝔼 => ((p.1 + t₁ : ℝ), p.2)) :=
      (contDiff_fst.add contDiff_const).prodMk contDiff_snd
    refine hY.comp hmap.contDiffOn ?_
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    refine ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hz⟩
  obtain ⟨gext, V₀, hV₀, hgsm, hgeq⟩ := DifferentialGeometry.Analysis.borel_interval_extend_param
    (fun (t : ℝ) (z : 𝔼) => Y (t + t₁, z)) (T - t₁) (by linarith)
    (closedBall (0 : 𝔼) ρ) y₀ hmem hg
  refine ⟨fun q => gext (q.1 - t₁) q.2, interior V₀, isOpen_interior,
    mem_interior_iff_mem_nhds.mpr hV₀, ?_, ?_⟩
  · have hmap : ContDiff ℝ ∞ (fun p : ℝ × 𝔼 => ((p.1 - t₁ : ℝ), p.2)) :=
      (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
    refine hgsm.comp hmap.contDiffOn ?_
    rintro ⟨s, z⟩ ⟨-, hz⟩
    exact ⟨mem_univ _, interior_subset hz⟩
  · intro t ht z hz
    have := hgeq (t - t₁) ⟨by linarith [ht.1], by linarith [ht.2]⟩ z (interior_subset hz)
    simp only
    rw [this]
    simp

theorem lgA_lag_at_T {ρ : ℝ} (hρ : 0 < ρ) {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} (hd : IsAK d O) {K : Set 𝕎}
    (hKc : IsClosed K) (hKO : K ⊆ O) {t₁ T : ℝ} (hT : t₁ < T) {Y : ℝ × 𝔼 → 𝕎}
    (hY : ContDiffOn ℝ ∞ Y (Icc t₁ T ×ˢ closedBall (0 : 𝔼) ρ)) (L : 𝕎 →L[ℝ] 𝔼)
    (hq : ∀ t ∈ Ioo t₁ T, ∀ y ∈ ball (0 : 𝔼) ρ,
      ‖L ∘L fderiv ℝ (fun y' => Y (t, y')) y - ContinuousLinearMap.id ℝ _‖ ≤ 1 / 8)
    (hlag : ∀ t ∈ Ioo t₁ T, ∀ y ∈ ball (0 : 𝔼) ρ, ∀ a b,
      ∑ k, ∑ l, d.om (Y (t, y)) k l * dXi (fun y' => Y (t, y')) y a k *
        dXi (fun y' => Y (t, y')) y b l = 0)
    (hYK : ∀ t ∈ Ioo t₁ T, ∀ y ∈ ball (0 : 𝔼) ρ, Y (t, y) ∈ K) :
    ∀ y ∈ ball (0 : 𝔼) ρ,
      ‖L ∘L fderiv ℝ (fun y' => Y (T, y')) y - ContinuousLinearMap.id ℝ _‖ ≤ 1 / 8 ∧
      Y (T, y) ∈ K ∧
      (∀ a b, ∑ k, ∑ l, d.om (Y (T, y)) k l * dXi (fun y' => Y (T, y')) y a k *
        dXi (fun y' => Y (T, y')) y b l = 0) := by
  intro y₀ hy₀
  have hTt : T ∈ Icc t₁ T := right_mem_Icc.mpr hT.le
  obtain ⟨Yt, U, hUo, hyU, hYtsm, hagree⟩ := lgA_ext hρ hT hY hy₀
  have hOopen : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hUo
  have hslice : ∀ t ∈ Icc t₁ T, (fun y => Yt (t, y)) =ᶠ[nhds y₀] fun y => Y (t, y) := by
    intro t ht
    filter_upwards [hUo.mem_nhds hyU] with z hz using hagree t ht z hz
  have hDeq : ∀ t ∈ Icc t₁ T, tf_sd Yt (t, y₀) = fderiv ℝ (fun y' => Y (t, y')) y₀ :=
    fun t ht => (hslice t ht).fderiv_eq
  have hOnhds : ∀ t : ℝ, (univ : Set ℝ) ×ˢ U ∈ nhds (t, y₀) :=
    fun t => hOopen.mem_nhds ⟨mem_univ _, hyU⟩
  have hDsm : ContDiffOn ℝ ∞ (tf_sd Yt) ((univ : Set ℝ) ×ˢ U) := tf_sd_smooth hOopen hYtsm
  have hDcont : ContinuousAt (fun t : ℝ => tf_sd Yt (t, y₀)) T :=
    (hDsm.continuousOn.continuousAt (hOnhds T)).comp (f := fun t : ℝ => (t, y₀))
      (continuous_id.prodMk continuous_const).continuousAt
  have hLD : ContinuousAt (fun t : ℝ => L ∘L tf_sd Yt (t, y₀)) T :=
    ContinuousAt.clm_comp continuousAt_const hDcont
  have hne : (nhdsWithin T (Ioo t₁ T)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hT.ne]; exact hTt
  have hYcont : ContinuousAt (fun t : ℝ => Yt (t, y₀)) T :=
    (hYtsm.continuousOn.continuousAt (hOnhds T)).comp (f := fun t : ℝ => (t, y₀))
      (continuous_id.prodMk continuous_const).continuousAt
  have hYTK : Y (T, y₀) ∈ K := by
    have : Yt (T, y₀) ∈ K := by
      refine hKc.mem_of_tendsto (b := nhdsWithin T (Ioo t₁ T))
        (hYcont.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hagree t (Ioo_subset_Icc_self ht) y₀ hyU]
      exact hYK t ht y₀ hy₀
    rwa [hagree T hTt y₀ hyU] at this
  refine ⟨?_, hYTK, ?_⟩
  · rw [← hDeq T hTt]
    refine lt_le_at_end hT (f := fun t => ‖L ∘L tf_sd Yt (t, y₀) - ContinuousLinearMap.id ℝ _‖) ?_ ?_
    · exact (hLD.sub continuousAt_const).norm
    · intro t ht
      rw [hDeq t (Ioo_subset_Icc_self ht)]
      exact hq t ht y₀ hy₀
  · intro a b
    have hYTO : Yt (T, y₀) ∈ O := by rw [hagree T hTt y₀ hyU]; exact hKO hYTK
    have hOmc : ∀ k l, ContinuousAt (fun t : ℝ => d.om (Yt (t, y₀)) k l) T := fun k l =>
      ContinuousAt.comp (f := fun t : ℝ => Yt (t, y₀)) (g := fun y : 𝕎 => d.om y k l)
        ((hd.smooth_om k l).continuousOn.continuousAt (hd.isOpen.mem_nhds hYTO)) hYcont
    have hDk : ∀ a k, ContinuousAt (fun t : ℝ => tf_sd Yt (t, y₀) (ebn a) k) T := fun a k =>
      ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousAt).comp
        (hDcont.clm_apply continuousAt_const)
    set f : ℝ → ℝ := fun t => ∑ k, ∑ l, d.om (Yt (t, y₀)) k l * tf_sd Yt (t, y₀) (ebn a) k *
      tf_sd Yt (t, y₀) (ebn b) l with hf
    have hc : ContinuousAt f T :=
      tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ =>
        ((hOmc k l).mul (hDk a k)).mul (hDk b l)
    have hfY : ∀ t ∈ Icc t₁ T, f t = ∑ k, ∑ l, d.om (Y (t, y₀)) k l *
        dXi (fun y' => Y (t, y')) y₀ a k * dXi (fun y' => Y (t, y')) y₀ b l := by
      intro t ht
      simp only [hf, hagree t ht y₀ hyU, hDeq t ht]
      rfl
    have h0 : ∀ t ∈ Ioo t₁ T, f t = 0 := fun t ht => by
      rw [hfY t (Ioo_subset_Icc_self ht)]
      exact hlag t ht y₀ hy₀ a b
    rw [← hfY T hTt]
    refine le_antisymm (lt_le_at_end hT hc (c := 0) fun t ht => (h0 t ht).le) ?_
    have := lt_le_at_end hT hc.neg (c := 0) fun t ht => by simp [h0 t ht]
    simpa using this

theorem lgA_limit_chart_at_T {ρ : ℝ} (hρ : 0 < ρ) {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} (hd : IsAK d O) {K : Set 𝕎}
    (hKc : IsClosed K) (hKO : K ⊆ O) (κ : ℝ) {t₁ T : ℝ} (hT : t₁ < T) {Y : ℝ × 𝔼 → 𝕎}
    (hY : ContDiffOn ℝ ∞ Y (Icc t₁ T ×ˢ closedBall (0 : 𝔼) ρ)) (L : 𝕎 →L[ℝ] 𝔼)
    (hq : ∀ t ∈ Ioo t₁ T, ∀ y ∈ ball (0 : 𝔼) ρ,
      ‖L ∘L fderiv ℝ (fun y' => Y (t, y')) y - ContinuousLinearMap.id ℝ _‖ ≤ 1 / 8)
    (hX : ∀ t ∈ Ioo t₁ T, IsLagH d (fun y => Y (t, y)) (ball (0 : 𝔼) ρ))
    (hYK : ∀ t ∈ Ioo t₁ T, ∀ y ∈ ball (0 : 𝔼) ρ, Y (t, y) ∈ K)
    (hvel : ∀ t ∈ Ioo t₁ T, ∀ y ∈ ball (0 : 𝔼) ρ,
      HasDerivAt (fun s => Y (s, y)) (κ • velH d (fun y' => Y (t, y')) y) t) :
    IsLagH d (fun y => Y (T, y)) (ball (0 : 𝔼) ρ) ∧
    ∀ y ∈ ball (0 : 𝔼) ρ, Y (T, y) ∈ K ∧
      ‖L ∘L fderiv ℝ (fun y' => Y (T, y')) y - ContinuousLinearMap.id ℝ _‖ ≤ 1 / 8 ∧
      HasDerivWithinAt (fun s => Y (s, y)) (κ • velH d (fun y' => Y (T, y')) y) (Icc t₁ T) T := by
  have hTt : T ∈ Icc t₁ T := right_mem_Icc.mpr hT.le
  have h1 := lgA_lag_at_T hρ hd hKc hKO hT hY L hq
    (fun t ht y hy a b => (hX t ht).lag y hy a b) hYK
  have hLagT : IsLagH d (fun y => Y (T, y)) (ball (0 : 𝔼) ρ) := by
    refine ⟨isOpen_ball, ?_, fun y hy => ?_, fun y hy a b => (h1 y hy).2.2 a b⟩
    · refine hY.comp (contDiff_const.prodMk contDiff_id).contDiffOn ?_
      intro u hu
      exact ⟨hTt, ball_subset_closedBall hu⟩
    · exact lt_inj_of_bound L _ (lt_of_le_of_lt (h1 y hy).1 (by norm_num))
  refine ⟨hLagT, fun y₀ hy₀ => ⟨(h1 y₀ hy₀).2.1, (h1 y₀ hy₀).1, ?_⟩⟩
  obtain ⟨Yt, U, hUo, hyU, hYtsm, hagree⟩ := lgA_ext hρ hT hY hy₀
  have hOopen : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hUo
  have hslice : ∀ t ∈ Icc t₁ T, (fun y => Yt (t, y)) =ᶠ[nhds y₀] fun y => Y (t, y) := by
    intro t ht
    filter_upwards [hUo.mem_nhds hyU] with z hz using hagree t ht z hz
  have hDeq : ∀ t ∈ Icc t₁ T, tf_sd Yt (t, y₀) = fderiv ℝ (fun y' => Y (t, y')) y₀ :=
    fun t ht => (hslice t ht).fderiv_eq
  have hOnhds : ∀ t : ℝ, (univ : Set ℝ) ×ˢ U ∈ nhds (t, y₀) :=
    fun t => hOopen.mem_nhds ⟨mem_univ _, hyU⟩
  have hDsm : ContDiffOn ℝ ∞ (tf_sd Yt) ((univ : Set ℝ) ×ˢ U) := tf_sd_smooth hOopen hYtsm
  -- the open set where `Yt ∈ O` and `L D Yt` is close to the identity
  set A : Set (ℝ × 𝔼) := ((univ : Set ℝ) ×ˢ U) ∩ Yt ⁻¹' O with hAdef
  have hAopen : IsOpen A := hYtsm.continuousOn.isOpen_inter_preimage hOopen hd.isOpen
  have hc2 : ContinuousOn (fun q => ‖L ∘L tf_sd Yt q - ContinuousLinearMap.id ℝ _‖)
      ((univ : Set ℝ) ×ˢ U) :=
    ((continuousOn_const.clm_comp hDsm.continuousOn).sub continuousOn_const).norm
  set S : Set (ℝ × 𝔼) := A ∩ (fun q => ‖L ∘L tf_sd Yt q - ContinuousLinearMap.id ℝ _‖) ⁻¹' Iio 1
    with hSdef
  have hSopen : IsOpen S :=
    (hc2.mono inter_subset_left).isOpen_inter_preimage hAopen isOpen_Iio
  have hTS : (T, y₀) ∈ S := by
    refine ⟨⟨⟨mem_univ _, hyU⟩, ?_⟩, ?_⟩
    · show Yt (T, y₀) ∈ O
      rw [hagree T hTt y₀ hyU]
      exact hKO (h1 y₀ hy₀).2.1
    · show ‖L ∘L tf_sd Yt (T, y₀) - ContinuousLinearMap.id ℝ _‖ < 1
      rw [hDeq T hTt]
      linarith [(h1 y₀ hy₀).1]
  have hinjS : ∀ q ∈ S, Function.Injective (tf_sd Yt q) := fun q hq => lt_inj_of_bound L _ hq.2
  have hvsm := ltA_contDiffOn_velT hd hSopen (hYtsm.mono fun q hq => hq.1.1) (fun q hq => hq.1.2)
    hinjS
  have hvcont : ContinuousAt (fun t : ℝ => ltA_velT d Yt (t, y₀)) T :=
    (hvsm.continuousOn.continuousAt (hSopen.mem_nhds hTS)).comp (f := fun t : ℝ => (t, y₀))
      (continuous_id.prodMk continuous_const).continuousAt
  -- on Lagrangian slices `velH = ltA_velT`
  have hveq : ∀ t ∈ Icc t₁ T, IsLagH d (fun y => Y (t, y)) (ball (0 : 𝔼) ρ) →
      (∀ y ∈ ball (0 : 𝔼) ρ, Y (t, y) ∈ K) →
      velH d (fun y' => Y (t, y')) y₀ = ltA_velT d Yt (t, y₀) := by
    intro t ht hL hK'
    have hL' := ltA_isLagH_congr hL (isOpen_ball.inter hUo) inter_subset_left (fun z _ => rfl)
    refine ltA_velH_eq hd hL' (fun x hx => hKO (hK' x hx.1)) (fun z hz => ?_) ⟨hy₀, hyU⟩
    filter_upwards [hUo.mem_nhds hz.2] with y hy using (hagree t ht y hy).symm
  set h : ℝ → 𝕎 := fun s => Yt (s, y₀) with hh
  have hhsm : ContDiff ℝ ∞ h := by
    rw [contDiff_iff_contDiffAt]
    intro s
    have h1' : ContDiffAt ℝ ∞ Yt (s, y₀) := hYtsm.contDiffAt (hOnhds s)
    exact h1'.comp s ((contDiff_id.prodMk contDiff_const).contDiffAt)
  have hhY : ∀ s ∈ Icc t₁ T, h s = Y (s, y₀) := fun s hs => hagree s hs y₀ hyU
  have hhd : ∀ t ∈ Ioo t₁ T, HasDerivAt h (κ • ltA_velT d Yt (t, y₀)) t := by
    intro t ht
    rw [← hveq t (Ioo_subset_Icc_self ht) (hX t ht) (hYK t ht)]
    refine (hvel t ht y₀ hy₀).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using hhY s (Ioo_subset_Icc_self hs)
  have hne : (nhdsWithin T (Ioo t₁ T)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hT.ne]; exact hTt
  have hlim : deriv h T = κ • ltA_velT d Yt (T, y₀) := by
    refine tendsto_nhds_unique_of_eventuallyEq (l := nhdsWithin T (Ioo t₁ T))
      ((hhsm.continuous_deriv (by simp)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hvcont.const_smul κ).tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using (hhd t ht).deriv
  have hderivT : HasDerivAt h (κ • velH d (fun y' => Y (T, y')) y₀) T := by
    rw [hveq T hTt hLagT fun y hy => (h1 y hy).2.1, ← hlim]
    exact (hhsm.differentiable (by simp) T).hasDerivAt
  exact hderivT.hasDerivWithinAt.congr (fun s hs => (hhY s hs).symm) (hhY T hTt).symm

section Chart

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "𝕍" => EuclideanSpace ℝ ι
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  {A : AKMfd ι N} {Φ : ℝ → M → N} {I : Set ℝ}
  {σ : EuclideanSpace ℝ (Fin n) → M}

theorem lgA_chart_T {ρ : ℝ} (hρ : 0 < ρ) (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A)
    (hΦ : IsFlowAKM (n := n) A I Φ) (hσ : IsParam (ide n) (ball (0 : 𝔼) 6) σ)
    {r : ℝ} (hr : 0 < r) {p : N} {Υ : 𝕎 → 𝕍} (hOK : NetChartOKS A r p Υ) {t₁ T : ℝ} (hT : t₁ < T)
    (hI : Ioo t₁ T ⊆ I)
    (hgood : ∀ t ∈ Ioo t₁ T, ∀ y ∈ ball (0 : 𝔼) ρ,
      (t, y) ∈ GoodSet I (ball (0 : 𝔼) 6) Φ σ p Υ)
    {y₀ : 𝕎} {K : Set 𝕎} (hKc : IsClosed K) (hKO : K ⊆ ball (0 : 𝕎) 10)
    (hYK : ∀ t ∈ Ioo t₁ T, ∀ y ∈ ball (0 : 𝔼) ρ, Yfam Φ σ p Υ (t, y) ∈ K)
    (hq : ∀ t ∈ Ioo t₁ T, ∀ y ∈ ball (0 : 𝔼) ρ,
      ‖fderiv ℝ (fun y' => horC U0 y₀ (Yfam Φ σ p Υ (t, y'))) y - ContinuousLinearMap.id ℝ _‖ ≤ 1 / 8)
    {Y : ℝ × 𝔼 → 𝕎} (hY : ContDiffOn ℝ ∞ Y (Icc t₁ T ×ˢ closedBall (0 : 𝔼) ρ))
    (hYeq : EqOn Y (Yfam Φ σ p Υ) (Ioo t₁ T ×ˢ ball (0 : 𝔼) ρ)) :
    IsLagH (scPull (n := n) (A.d p) r Υ) (fun y => Y (T, y)) (ball (0 : 𝔼) ρ) ∧
    ∀ y ∈ ball (0 : 𝔼) ρ, Y (T, y) ∈ K ∧
      ‖horCL U0 ∘L fderiv ℝ (fun y' => Y (T, y')) y - ContinuousLinearMap.id ℝ _‖ ≤ 1 / 8 ∧
      HasDerivWithinAt (fun s => Y (s, y))
        (((r ^ 2)⁻¹) ^ 2 • velH (scPull (n := n) (A.d p) r Υ) (fun y' => Y (T, y')) y)
        (Icc t₁ T) T := by
  have hGo := isOpen_GoodSet hΦ hσ hOK (r := r) (p := p) (Υ := Υ)
  have hsl : ∀ t ∈ Ioo t₁ T, ∀ y ∈ ball (0 : 𝔼) ρ,
      (fun y' => Y (t, y')) =ᶠ[nhds y] fun y' => Yfam Φ σ p Υ (t, y') := by
    intro t ht y hy
    filter_upwards [isOpen_ball.mem_nhds hy] with y' hy'
    exact hYeq (show ((t, y') : ℝ × 𝔼) ∈ _ from ⟨ht, hy'⟩)
  have hdiff : ∀ t ∈ Ioo t₁ T, ∀ y ∈ ball (0 : 𝔼) ρ,
      DifferentiableAt ℝ (fun y' => Yfam Φ σ p Υ (t, y')) y := by
    intro t ht y hy
    have hat := (cgf_contDiffOn_Y hΦ hσ hOK).contDiffAt (hGo.mem_nhds (hgood t ht y hy))
    exact (hat.comp y (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt (by simp)
  have hq' : ∀ t ∈ Ioo t₁ T, ∀ y ∈ ball (0 : 𝔼) ρ,
      ‖horCL U0 ∘L fderiv ℝ (fun y' => Y (t, y')) y - ContinuousLinearMap.id ℝ _‖ ≤ 1 / 8 := by
    intro t ht y hy
    have h3 : HasFDerivAt (fun y' => horC U0 y₀ (Yfam Φ σ p Υ (t, y')))
        ((horCL U0).comp (fderiv ℝ (fun y' => Yfam Φ σ p Υ (t, y')) y)) y :=
      HasFDerivAt.comp (g := horC U0 y₀) (f := fun y' => Yfam Φ σ p Υ (t, y')) y
        (hasFDerivAt_horC (U := U0) (y₀ := y₀) (Yfam Φ σ p Υ (t, y)))
        (hdiff t ht y hy).hasFDerivAt
    have h2 : fderiv ℝ (fun y' => horC U0 y₀ (Yfam Φ σ p Υ (t, y'))) y =
        horCL U0 ∘L fderiv ℝ (fun y' => Yfam Φ σ p Υ (t, y')) y := h3.fderiv
    rw [(hsl t ht y hy).fderiv_eq, ← h2]
    exact hq t ht y hy
  have hX : ∀ t ∈ Ioo t₁ T, IsLagH (scPull (n := n) (A.d p) r Υ) (fun y => Y (t, y))
      (ball (0 : 𝔼) ρ) := by
    intro t ht
    refine lmA_isLagH_congr (cgf_isLagH_Y hA hΦ hσ hOK (hI ht)) isOpen_ball
      (fun y hy => hgood t ht y hy) (fun z hz => ?_)
    exact hYeq (show ((t, z) : ℝ × 𝔼) ∈ _ from ⟨ht, hz⟩)
  have hvel : ∀ t ∈ Ioo t₁ T, ∀ y ∈ ball (0 : 𝔼) ρ,
      HasDerivAt (fun s => Y (s, y))
        (((r ^ 2)⁻¹) ^ 2 • velH (scPull (n := n) (A.d p) r Υ) (fun y' => Y (t, y')) y) t := by
    intro t ht y hy
    have h1 := cgf_hasDerivAt_Y hdim hA hΦ hσ hr hOK (hI ht) (hgood t ht y hy)
    rw [velH_congr (hsl t ht y hy)]
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact hYeq (show ((s, y) : ℝ × 𝔼) ∈ _ from ⟨hs, hy⟩)
  have hYK' : ∀ t ∈ Ioo t₁ T, ∀ y ∈ ball (0 : 𝔼) ρ, Y (t, y) ∈ K := fun t ht y hy => by
    rw [hYeq (show ((t, y) : ℝ × 𝔼) ∈ _ from ⟨ht, hy⟩)]
    exact hYK t ht y hy
  exact lgA_limit_chart_at_T hρ (hOK.darboux.toIsAK) hKc hKO _ hT hY (horCL U0) hq' hX hYK' hvel

theorem lgA_local_T {ρ : ℝ} (hρ : 1 ≤ ρ) (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) {F : ℝ → M → N}
    (hσ : IsParam (ide n) (ball (0 : 𝔼) 6) σ) {r : ℝ} (hr : 0 < r) {p : N} {Υ : 𝕎 → 𝕍}
    (hOK : NetChartOKS A r p Υ) {K : Set 𝕎} (hKO : K ⊆ ball (0 : 𝕎) 10) {t₁ T : ℝ} (hT : t₁ < T)
    {Y : ℝ × 𝔼 → 𝕎} (hY : ContDiffOn ℝ ∞ Y (Icc t₁ T ×ˢ closedBall (0 : 𝔼) ρ))
    (hYK : ∀ s ∈ Icc t₁ T, ∀ y ∈ ball (0 : 𝔼) ρ, Y (s, y) ∈ K)
    (hYF : ∀ s ∈ Icc t₁ T, ∀ y ∈ ball (0 : 𝔼) ρ,
      F s (σ y) ∈ (chart (EuclideanSpace ℝ ι) p).source ∧
        chart (EuclideanSpace ℝ ι) p (F s (σ y)) = Υ (Y (s, y)))
    (hLag : IsLagH (scPull (n := n) (A.d p) r Υ) (fun y => Y (T, y)) (ball (0 : 𝔼) ρ))
    (hvl : ∀ y ∈ ball (0 : 𝔼) ρ, HasDerivWithinAt (fun s => Y (s, y))
      (((r ^ 2)⁻¹) ^ 2 • velH (scPull (n := n) (A.d p) r Υ) (fun y' => Y (T, y')) y)
      (Icc t₁ T) T)
    {α : M} {y x₀ : 𝔼} (hy : y ∈ chartDomE (ide n) α) (hx₀ : x₀ ∈ ball (0 : 𝔼) 1)
    (hσx : σ x₀ = chartInv (ide n) α y) :
    ∃ N' : Set 𝔼, IsOpen N' ∧ y ∈ N' ∧ N' ⊆ chartDomE (ide n) α ∧
      ContDiffWithinAt ℝ ∞ (flowRepAK (n := n) (ι := ι) F α p) (Icc t₁ T ×ˢ N') (T, y) ∧
      IsLagH (A.d p) (chartMap (n := n) (F T) α p) N' ∧
      HasDerivWithinAt (fun s => flowRepAK (n := n) (ι := ι) F α p (s, y))
        (velH (A.d p) (chartMap (n := n) (F T) α p) y) (Icc t₁ T) T ∧
      ∀ s ∈ Icc t₁ T, ∀ w ∈ N', F s ((chart (EuclideanSpace ℝ (Fin n)) α).symm w) ∈
        (chart (EuclideanSpace ℝ ι) p).source := by
  classical
  have hTt : T ∈ Icc t₁ T := right_mem_Icc.mpr hT.le
  obtain ⟨τ, N0, hN0, hyN0, hNdom0, hτ0, hmaps0, hdet0, hτy, hinv0⟩ :=
    lm_local_rep (ide n) hσ hy (ball_subset_ball (by norm_num) hx₀) hσx
  have hx₀ρ : x₀ ∈ ball (0 : 𝔼) ρ := ball_subset_ball hρ hx₀
  set N' : Set 𝔼 := N0 ∩ τ ⁻¹' ball (0 : 𝔼) ρ with hN'def
  have hN : IsOpen N' := hτ0.continuousOn.isOpen_inter_preimage hN0 isOpen_ball
  have hyN : y ∈ N' := ⟨hyN0, by rw [mem_preimage, hτy]; exact hx₀ρ⟩
  have hNdom : N' ⊆ chartDomE (ide n) α := inter_subset_left.trans hNdom0
  have hτ : ContDiffOn ℝ ∞ τ N' := hτ0.mono inter_subset_left
  have hmaps : ∀ w ∈ N', τ w ∈ ball (0 : 𝔼) ρ := fun w hw => hw.2
  have hdet : ∀ w ∈ N', (jacM τ w).det ≠ 0 := fun w hw => hdet0 w hw.1
  have hinv : ∀ w ∈ N', chartInv (ide n) α w = σ (τ w) := fun w hw => hinv0 w hw.1
  set c : ℝ := (r ^ 2)⁻¹ with hc
  have hcpos : 0 < c := inv_pos.2 (pow_pos hr 2)
  have hd₀ := hA.isAK p
  have hds : IsAK (scPull (n := n) (A.d p) r Υ) (ball (0 : 𝕎) 10) := hOK.darboux.toIsAK
  have hAKsc : IsAK (scaleAK c (A.d p)) (chart (EuclideanSpace ℝ ι) p).target :=
    isAK_scaleAK hcpos hd₀
  have hinvB : ∀ w ∈ ball (0 : 𝕎) 10, ∃ B : Matrix (Fin n ⊕ Fin n) ι ℝ,
      B * jacW Υ w = 1 ∧ jacW Υ w * B = 1 := fun w hw => hinv_scPull hdim hOK.darboux hw
  have hpb := (isAK_pullData hAKsc isOpen_ball hOK.smooth hOK.maps_target hinvB).2
  -- the identity at the points of `N'`
  have hrep : ∀ s ∈ Icc t₁ T, ∀ w ∈ N',
      F s ((chart (EuclideanSpace ℝ (Fin n)) α).symm w) ∈ (chart (EuclideanSpace ℝ ι) p).source ∧
        chart (EuclideanSpace ℝ ι) p (F s ((chart (EuclideanSpace ℝ (Fin n)) α).symm w)) =
          Υ (Y (s, τ w)) := by
    intro s hs w hw
    have e : (chart (EuclideanSpace ℝ (Fin n)) α).symm w = σ (τ w) := hinv w hw
    rw [e]
    exact hYF s hs (τ w) (hmaps w hw)
  have hτd : ∀ z ∈ N', (fderiv ℝ τ z).det ≠ 0 := fun z hz => by
    rw [im_det_eq_jacM]; exact hdet z hz
  have hΥat : ContDiffAt ℝ ∞ Υ (Y (T, x₀)) :=
    hOK.smooth.contDiffAt (isOpen_ball.mem_nhds (hKO (hYK T hTt x₀ hx₀ρ)))
  have hZ : IsLagH (scPull (n := n) (A.d p) r Υ) (fun w => Y (T, τ w)) N' :=
    gf_isLagH_comp (X := fun y => Y (T, y)) hLag hN hτ hmaps (fun z hz => ir_inj_tau (hdet z hz))
  have hZO : ∀ w ∈ N', (fun w => Y (T, τ w)) w ∈ ball (0 : 𝕎) 10 := fun w hw =>
    hKO (hYK T hTt (τ w) (hmaps w hw))
  have hΥZ : IsLagH (scaleAK c (A.d p)) (Υ ∘ fun w => Y (T, τ w)) N' :=
    gf_isLagH_target isOpen_ball hOK.smooth hpb (fun w hw => (hinvB w hw).imp fun B hB => hB.1)
      hZ hZO
  have hΥZ' : IsLagH (A.d p) (Υ ∘ fun w => Y (T, τ w)) N' :=
    lmA_isLagH_unscale hcpos.ne' hΥZ
  have hchart : ∀ w ∈ N', chartMap (n := n) (F T) α p w = (Υ ∘ fun w => Y (T, τ w)) w := by
    intro w hw
    exact (hrep T hTt w hw).2
  have hLagN : IsLagH (A.d p) (chartMap (n := n) (F T) α p) N' :=
    lmA_isLagH_congr hΥZ' hN (subset_refl _) hchart
  refine ⟨N', hN, hyN, hNdom, ?_, hLagN, ?_, fun s hs w hw => (hrep s hs w hw).1⟩
  · -- smoothness
    have hf : ContDiffWithinAt ℝ ∞ (fun q : ℝ × 𝔼 => (q.1, τ q.2)) (Icc t₁ T ×ˢ N') (T, y) := by
      refine contDiffWithinAt_fst.prodMk ?_
      exact ((hτ.contDiffAt (hN.mem_nhds hyN)).comp (T, y) contDiffAt_snd).contDiffWithinAt
    have hg : ContDiffWithinAt ℝ ∞ Y (Icc t₁ T ×ˢ closedBall (0 : 𝔼) ρ) (T, τ y) :=
      hY _ ⟨hTt, ball_subset_closedBall (hmaps y hyN)⟩
    have hcomp : ContDiffWithinAt ℝ ∞ (fun q : ℝ × 𝔼 => Y (q.1, τ q.2)) (Icc t₁ T ×ˢ N') (T, y) :=
      ContDiffWithinAt.comp (g := Y) (f := fun q : ℝ × 𝔼 => (q.1, τ q.2)) (T, y) hg hf (by
        rintro ⟨s, w⟩ ⟨hs, hw⟩
        exact ⟨hs, ball_subset_closedBall (hmaps w hw)⟩)
    have hΥ' : ContDiffAt ℝ ∞ Υ (Y (T, τ y)) := by rw [hτy]; exact hΥat
    have h2 := hΥ'.comp_contDiffWithinAt (g := Υ) (f := fun q : ℝ × 𝔼 => Y (q.1, τ q.2)) (T, y)
      hcomp
    refine h2.congr (fun q hq => ?_) ?_
    · exact (hrep q.1 hq.1 q.2 hq.2).2
    · exact (hrep T hTt y hyN).2
  · -- the velocity
    have hx0 : τ y = x₀ := hτy
    have h1 := hvl x₀ hx₀ρ
    have hΥd : HasFDerivAt Υ (fderiv ℝ Υ (Y (T, x₀))) (Y (T, x₀)) :=
      (hΥat.differentiableAt (by simp)).hasFDerivAt
    have hcomp := hΥd.comp_hasDerivWithinAt T h1
    -- the value
    have hv1 : velH (A.d p) (chartMap (n := n) (F T) α p) y =
        velH (A.d p) (Υ ∘ fun w => Y (T, τ w)) y :=
      velH_congr (Filter.eventuallyEq_of_mem (hN.mem_nhds hyN) hchart)
    have hv2 : velH (scaleAK c (A.d p)) (Υ ∘ fun w => Y (T, τ w)) y =
        fderiv ℝ Υ ((fun w => Y (T, τ w)) y) (velH (scPull (n := n) (A.d p) r Υ)
          (fun w => Y (T, τ w)) y) :=
      velH_target hds hAKsc hOK.smooth hOK.maps_target hpb hinvB hZ hZO hyN
    have hv3 : velH (scaleAK c (A.d p)) (Υ ∘ fun w => Y (T, τ w)) y =
        (c⁻¹ ^ 2) • velH (A.d p) (Υ ∘ fun w => Y (T, τ w)) y :=
      velH_scaleAK hcpos hd₀ hΥZ' (fun w hw => hOK.maps_target _ (hZO w hw)) hyN
    have hv4 : velH (scPull (n := n) (A.d p) r Υ) (fun w => Y (T, τ w)) y =
        velH (scPull (n := n) (A.d p) r Υ) (fun y' => Y (T, y')) x₀ := by
      have := velH_comp hds hLag (fun x hx => hKO (hYK T hTt x hx)) hN hτ hmaps hτd hyN
      rw [← hx0]
      exact this
    have hval : velH (A.d p) (chartMap (n := n) (F T) α p) y =
        fderiv ℝ Υ (Y (T, x₀)) (c ^ 2 • velH (scPull (n := n) (A.d p) r Υ) (fun y' => Y (T, y')) x₀) := by
      rw [hv1, map_smul]
      have h5 : (c⁻¹ ^ 2) • velH (A.d p) (Υ ∘ fun w => Y (T, τ w)) y =
          fderiv ℝ Υ (Y (T, x₀)) (velH (scPull (n := n) (A.d p) r Υ) (fun y' => Y (T, y')) x₀) := by
        rw [← hv3, hv2]
        show fderiv ℝ Υ (Y (T, τ y)) _ = _
        rw [hx0, hv4]
      have hcne : c⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hcpos.ne')
      have h6 : velH (A.d p) (Υ ∘ fun w => Y (T, τ w)) y =
          (c⁻¹ ^ 2)⁻¹ • fderiv ℝ Υ (Y (T, x₀))
            (velH (scPull (n := n) (A.d p) r Υ) (fun y' => Y (T, y')) x₀) := by
        rw [← h5, smul_smul, inv_mul_cancel₀ hcne, one_smul]
      rw [h6, inv_pow, inv_inv]
    rw [hval]
    refine hcomp.congr (fun s hs => ?_) ?_
    · show flowRepAK (n := n) (ι := ι) F α p (s, y) = Υ (Y (s, x₀))
      rw [← hx0]
      exact (hrep s hs y hyN).2
    · show flowRepAK (n := n) (ι := ι) F α p (T, y) = Υ (Y (T, x₀))
      rw [← hx0]
      exact (hrep T hTt y hyN).2

end Chart

/-- info: 'CWFlow.AK.lgA_chart_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lgA_chart_T

/-- info: 'CWFlow.AK.lgA_local_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lgA_local_T

end CWFlow.AK
