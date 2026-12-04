import CWFlow.Tier3.IntAKFlow

/-!
# Integration over `M` of densities depending on a cut-off and its derivative (P14i, auxiliary)

The `h`-dependent version of `intAK` (analogue of tier 1's `IsNatDens`/`intM` with the function `h` as an
argument of the density; `Extension/IntM.lean`). It is needed for the divergence terms in the first variation
of volume, which involve `dh`.

* `IsNatDensAKh dens`: `dens d X h x` is local in `(X, h)`, vanishes where `h` vanishes, is natural under change
  of domain chart (with `|det Dτ|`), invariant under change of target chart, continuous.
* `densAtAKh A dens F σ h x`: the density at `x` read in the chart of `N` at the image point `F (σ x)`.
* `intAKh atlas A dens F h = Σ_z ∫_{chart z} θ_z · densAtAKh A dens F (chart z)⁻¹ (h ∘ (chart z)⁻¹)`;
* `intAKh_eq_param`: for an `IsParam` parametrization `σ` with `tsupport h ⊆ σ '' B`,
  `intAKh = ∫_B densAtAKh σ (h ∘ σ)`.
-/

open Set Filter MeasureTheory
open scoped ContDiff Matrix Topology Manifold

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

open CWFlow.Extension

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A natural density depending on the data `d`, the chart expression `X`, and a function `h` (and its first
derivative). -/
structure IsNatDensAKh
    (dens : AKData ι → (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι) → (EuclideanSpace ℝ (Fin n) → ℝ) →
      EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  loc : ∀ (d : AKData ι) (X X' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (h h' : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)),
    X =ᶠ[𝓝 x] X' → h =ᶠ[𝓝 x] h' → dens d X h x = dens d X' h' x
  vanish : ∀ (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)), h =ᶠ[𝓝 x] 0 → dens d X h x = 0
  nat : ∀ (d : AKData ι) (O : Set (EuclideanSpace ℝ ι)) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω U : Set (EuclideanSpace ℝ (Fin n))) (τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)), IsAK d O → IsLagH d X Ω → (∀ x ∈ Ω, X x ∈ O) →
    ContDiffOn ℝ ∞ h Ω → IsOpen U →
    ContDiffOn ℝ ∞ τ U → (∀ y ∈ U, τ y ∈ Ω) → (∀ y ∈ U, (jacM τ y).det ≠ 0) → z ∈ U →
    dens d (X ∘ τ) (h ∘ τ) z = dens d X h (τ z) * |(jacM τ z).det|
  target : ∀ (d d' : AKData ι) (O O' : Set (EuclideanSpace ℝ ι)) (T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)), IsAK d O → IsAK d' O' →
    ContDiffOn ℝ ∞ T O → (∀ y ∈ O, T y ∈ O') →
    IsPullback d d' T O → (∀ y ∈ O, ∃ B : Matrix ι ι ℝ, B * jacW T y = 1 ∧ jacW T y * B = 1) →
    IsLagH d X Ω → (∀ y ∈ Ω, X y ∈ O) → x ∈ Ω → dens d' (T ∘ X) h x = dens d X h x
  cont : ∀ (d : AKData ι) (O : Set (EuclideanSpace ℝ ι)) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))), IsAK d O → IsLagH d X Ω → (∀ x ∈ Ω, X x ∈ O) →
    ContDiffOn ℝ ∞ h Ω → ContinuousOn (dens d X h) Ω

section param

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
variable {A : AKMfd ι N} {F : M → N} {B : Set (EuclideanSpace ℝ (Fin n))}
  {σ : EuclideanSpace ℝ (Fin n) → M}
variable {dens : AKData ι → (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι) → (EuclideanSpace ℝ (Fin n) → ℝ) →
      EuclideanSpace ℝ (Fin n) → ℝ}

/-- The density at `x`, read in the chart of `N` at the image point `F (σ x)`. -/
noncomputable def densAtAKh (A : AKMfd ι N)
    (dens : AKData ι → (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι) → (EuclideanSpace ℝ (Fin n) → ℝ) →
      EuclideanSpace ℝ (Fin n) → ℝ)
    (F : M → N) (σ : EuclideanSpace ℝ (Fin n) → M) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  dens (A.d (F (σ x))) (chart (EuclideanSpace ℝ ι) (F (σ x)) ∘ F ∘ σ) h x

/-- **Chart independence** for `h`-dependent densities. -/
theorem densAtAKh_eq_chart (hdens : IsNatDensAKh dens) (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F)
    (hσ : IsParam (ide n) B σ) (h : EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ B) {p : N} (hp : F (σ x) ∈ (chart (EuclideanSpace ℝ ι) p).source) :
    densAtAKh A dens F σ h x = dens (A.d p) (chart (EuclideanSpace ℝ ι) p ∘ F ∘ σ) h x := by
  set q : N := F (σ x) with hq
  set Ω : Set (EuclideanSpace ℝ (Fin n)) :=
    pieceSet (ι := ι) B σ F p ∩ (F ∘ σ) ⁻¹' (chart (EuclideanSpace ℝ ι) q).source with hΩ
  have hFσ : ContinuousOn (F ∘ σ) B := hF.continuous.comp_continuousOn hσ.cont
  have hΩo : IsOpen Ω :=
    (hFσ.mono Set.inter_subset_left).isOpen_inter_preimage (isOpen_pieceSet hF.continuous hσ p)
      (isOpen_extChartAt_source q)
  have hxΩ : x ∈ Ω := ⟨⟨hx, hp⟩, mem_extChartAt_source q⟩
  have hXp : IsLagH (A.d p) (chart (EuclideanSpace ℝ ι) p ∘ F ∘ σ) Ω :=
    ia_isLagH_mono (ia_isLagH_param hF hσ p) hΩo Set.inter_subset_left
  have hOo : IsOpen (overlap (EuclideanSpace ℝ ι) p q) := isOpen_overlap p q
  have hAKp : IsAK (A.d p) (overlap (EuclideanSpace ℝ ι) p q) :=
    cd_isAK_mono (hA.isAK p) hOo Set.inter_subset_left
  have hXO : ∀ y ∈ Ω, (chart (EuclideanSpace ℝ ι) p ∘ F ∘ σ) y ∈ overlap (EuclideanSpace ℝ ι) p q := by
    intro y hy
    refine ⟨(chart (EuclideanSpace ℝ ι) p).map_source hy.1.2, ?_⟩
    show (chart (EuclideanSpace ℝ ι) p).symm (chart (EuclideanSpace ℝ ι) p (F (σ y))) ∈
      (chart (EuclideanSpace ℝ ι) q).source
    rw [(chart (EuclideanSpace ℝ ι) p).left_inv (x := F (σ y)) hy.1.2]
    exact hy.2
  have hev : (chart (EuclideanSpace ℝ ι) q ∘ F ∘ σ) =ᶠ[𝓝 x]
      (transition (EuclideanSpace ℝ ι) p q ∘ (chart (EuclideanSpace ℝ ι) p ∘ F ∘ σ)) := by
    filter_upwards [hΩo.mem_nhds hxΩ] with y hy
    show chart (EuclideanSpace ℝ ι) q (F (σ y)) =
      chart (EuclideanSpace ℝ ι) q ((chart (EuclideanSpace ℝ ι) p).symm
        (chart (EuclideanSpace ℝ ι) p (F (σ y))))
    rw [(chart (EuclideanSpace ℝ ι) p).left_inv (x := F (σ y)) hy.1.2]
  unfold densAtAKh
  rw [hdens.loc _ _ _ _ _ x hev Filter.EventuallyEq.rfl]
  exact hdens.target (A.d p) (A.d q) _ _ _ _ _ Ω x hAKp (hA.isAK q) (contDiffOn_transition p q)
    (fun y hy => (chart (EuclideanSpace ℝ ι) q).map_source hy.2) (hA.compat p q)
    (fun y hy => ia_hinv hAKp (hA.compat p q) hy) hXp hXO hxΩ

theorem continuousOn_densAtAKh (hdens : IsNatDensAKh dens) (hA : IsAKMfd A)
    (hF : IsLagImmAK (n := n) A F) (hσ : IsParam (ide n) B σ) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : ContDiffOn ℝ ∞ h B) : ContinuousOn (densAtAKh A dens F σ h) B := by
  intro x hx
  set p : N := F (σ x) with hp
  have hxp : x ∈ pieceSet (ι := ι) B σ F p := ⟨hx, mem_extChartAt_source p⟩
  have hc : ContinuousOn (dens (A.d p) (chart (EuclideanSpace ℝ ι) p ∘ F ∘ σ) h)
      (pieceSet (ι := ι) B σ F p) :=
    hdens.cont _ _ _ _ _ (hA.isAK p) (ia_isLagH_param hF hσ p)
      (fun y hy => (chart (EuclideanSpace ℝ ι) p).map_source hy.2) (hh.mono Set.inter_subset_left)
  have heq : EqOn (densAtAKh A dens F σ h) (dens (A.d p) (chart (EuclideanSpace ℝ ι) p ∘ F ∘ σ) h)
      (pieceSet (ι := ι) B σ F p) := fun y hy => densAtAKh_eq_chart hdens hA hF hσ h hy.1 hy.2
  exact ((hc.congr heq).continuousAt
    ((isOpen_pieceSet hF.continuous hσ p).mem_nhds hxp)).continuousWithinAt

/-- **Change of domain chart** for `densAtAKh`. -/
theorem densAtAKh_param_comp (hdens : IsNatDensAKh dens) (hF : IsLagImmAK (n := n) A F)
    (hσ : IsParam (ide n) B σ) (z : M) {h : M → ℝ}
    (hh : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ h) {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ B ∩ σ ⁻¹' (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) z).source) (hA : IsAKMfd A) :
    densAtAKh A dens F σ (h ∘ σ) w =
      densAtAKh A dens F (chartInv (ide n) z) (h ∘ chartInv (ide n) z)
          ((chartFwd (ide n) z ∘ σ) w) * |(jacM (chartFwd (ide n) z ∘ σ) w).det| := by
  set q : N := F (σ w) with hq
  set τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := chartFwd (ide n) z ∘ σ with hτ
  set U : Set (EuclideanSpace ℝ (Fin n)) :=
    (B ∩ σ ⁻¹' (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) z).source) ∩
      (F ∘ σ) ⁻¹' (chart (EuclideanSpace ℝ ι) q).source with hU
  have hUo : IsOpen U :=
    ((hF.continuous.comp_continuousOn hσ.cont).mono Set.inter_subset_left).isOpen_inter_preimage
      (im_isOpen_W (ide n) hσ z) (isOpen_extChartAt_source q)
  have hwU : w ∈ U := ⟨hw, mem_extChartAt_source q⟩
  have e : chartInv (ide n) z (τ w) = σ w := im_chartInv_chartFwd (ide n) hw.2
  have hmaps : ∀ w' ∈ U, τ w' ∈ chartDomF (n := n) (ι := ι) F z q := by
    intro w' hw'
    refine ⟨im_chartFwd_mem (ide n) hw'.1.2, ?_⟩
    show F ((chart (EuclideanSpace ℝ (Fin n)) z).symm (chartFwd (ide n) z (σ w'))) ∈
      (chart (EuclideanSpace ℝ ι) q).source
    rw [chartFwd_ide, (chart (EuclideanSpace ℝ (Fin n)) z).left_inv hw'.1.2]
    exact hw'.2
  have hev : (chartMap (n := n) F z q ∘ τ) =ᶠ[𝓝 w] (chart (EuclideanSpace ℝ ι) q ∘ F ∘ σ) := by
    filter_upwards [hUo.mem_nhds hwU] with w' hw'
    show chart (EuclideanSpace ℝ ι) q (F ((chart (EuclideanSpace ℝ (Fin n)) z).symm
        (chartFwd (ide n) z (σ w')))) = chart (EuclideanSpace ℝ ι) q (F (σ w'))
    rw [chartFwd_ide, (chart (EuclideanSpace ℝ (Fin n)) z).left_inv hw'.1.2]
  have hev2 : ((h ∘ chartInv (ide n) z) ∘ τ) =ᶠ[𝓝 w] (h ∘ σ) := by
    filter_upwards [hUo.mem_nhds hwU] with w' hw'
    show h (chartInv (ide n) z (chartFwd (ide n) z (σ w'))) = h (σ w')
    rw [im_chartInv_chartFwd (ide n) hw'.1.2]
  have hhz : ContDiffOn ℝ ∞ (h ∘ chartInv (ide n) z) (chartDomF (n := n) (ι := ι) F z q) :=
    (im_contDiffOn_chart (ide n) hh z).mono Set.inter_subset_left
  have hnat := hdens.nat (A.d q) (chart (EuclideanSpace ℝ ι) q).target (chartMap (n := n) F z q)
    (h ∘ chartInv (ide n) z) (chartDomF (n := n) (ι := ι) F z q) U τ w (hA.isAK q) (hF.lag z q)
    (fun y hy => (chart (EuclideanSpace ℝ ι) q).map_source hy.2) hhz hUo
    ((hσ.trans_smooth z).mono Set.inter_subset_left) hmaps (fun y hy => hσ.trans_det z y hy.1) hwU
  have hR : densAtAKh A dens F (chartInv (ide n) z) (h ∘ chartInv (ide n) z) (τ w) =
      dens (A.d q) (chartMap (n := n) F z q) (h ∘ chartInv (ide n) z) (τ w) := by
    unfold densAtAKh
    rw [e]
    rfl
  rw [hR, ← hnat]
  unfold densAtAKh
  exact (hdens.loc _ _ _ _ _ _ hev hev2).symm

/-! ### The integral -/

/-- The integral over `M` of the density `dens` of the immersion `F : M → N` and the cut-off `h`, read in the
charts of the `IntAtlas`, and in the chart of `N` at the image point. -/
noncomputable def intAKh (atlas : IntAtlas (E := EuclideanSpace ℝ (Fin n)) M) (A : AKMfd ι N)
    (dens : AKData ι → (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι) → (EuclideanSpace ℝ (Fin n) → ℝ) →
      EuclideanSpace ℝ (Fin n) → ℝ)
    (F : M → N) (h : M → ℝ) : ℝ :=
  ∑ z ∈ atlas.pts, ∫ y in chartDomE (ide n) z, atlas.θ z (chartInv (ide n) z y) *
    densAtAKh A dens F (chartInv (ide n) z) (h ∘ chartInv (ide n) z) y

variable [T2Space M] [CompactSpace M]

theorem ia_integrableOn_param_h (hdens : IsNatDensAKh dens) (hA : IsAKMfd A)
    (hF : IsLagImmAK (n := n) A F)
    {h : M → ℝ} (hh : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ h)
    (hσ : IsParam (ide n) B σ) (hsupp : tsupport h ⊆ σ '' B) :
    IntegrableOn (densAtAKh A dens F σ (h ∘ σ)) B := by
  obtain ⟨κ, hκc, hκ⟩ := hσ.inv
  have hKc : IsCompact (κ '' tsupport h) :=
    (isClosed_tsupport h).isCompact.image_of_continuousOn (hκc.mono hsupp)
  have hKB : κ '' tsupport h ⊆ B := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hsupp hp
    rw [hκ y hy]; exact hy
  have hhσ : ContDiffOn ℝ ∞ (h ∘ σ) B :=
    im_contDiffOn_comp_param (ide n) (im_contDiffOn_chart (ide n) hh) hσ
  have hcont : ContinuousOn (densAtAKh A dens F σ (h ∘ σ)) B :=
    continuousOn_densAtAKh hdens hA hF hσ hhσ
  refine im_integrableOn_of_vanish hσ.isOpen hcont hKc hKB fun y hy hyK => ?_
  have hn : σ y ∉ tsupport h := fun hmem => hyK ⟨σ y, hmem, hκ y hy⟩
  have hev : (h ∘ σ) =ᶠ[𝓝 y] 0 := im_eventuallyEq_zero_param hσ.cont hσ.isOpen hy hn
  exact hdens.vanish _ _ _ _ hev

/-- The term of a single chart, computed in `σ`. -/
theorem ia_chart_term_h (hdens : IsNatDensAKh dens) (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F)
    {h : M → ℝ} (hh : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ h)
    (hσ : IsParam (ide n) B σ) (hsupp : tsupport h ⊆ σ '' B) (z : M) (θ : M → ℝ)
    (hθ : tsupport θ ⊆ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) z).source) :
    ∫ y in chartDomE (ide n) z, θ (chartInv (ide n) z y) *
        densAtAKh A dens F (chartInv (ide n) z) (h ∘ chartInv (ide n) z) y =
      ∫ w in B, θ (σ w) * densAtAKh A dens F σ (h ∘ σ) w := by
  set S := (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) z).source with hS
  set W := B ∩ σ ⁻¹' S with hWdef
  set τ := chartFwd (ide n) z ∘ σ with hτdef
  have hWo : IsOpen W := im_isOpen_W (ide n) hσ z
  have hτsm : ContDiffOn ℝ ∞ τ W := hσ.trans_smooth z
  have hmaps : ∀ w ∈ W, τ w ∈ chartDomE (ide n) z := fun w hw => im_chartFwd_mem (ide n) hw.2
  have hback : ∀ w ∈ W, chartInv (ide n) z (τ w) = σ w := fun w hw => im_chartInv_chartFwd (ide n) hw.2
  have hτinj : Set.InjOn τ W := by
    intro a ha b hb hab
    have h1 : chartInv (ide n) z (τ a) = chartInv (ide n) z (τ b) := by rw [hab]
    rw [hback a ha, hback b hb] at h1
    exact hσ.injOn ha.1 hb.1 h1
  have hdiff : ∀ w ∈ W, DifferentiableAt ℝ τ w := fun w hw => ir_dτ hWo hτsm hw
  have step1 : ∫ y in chartDomE (ide n) z, θ (chartInv (ide n) z y) *
        densAtAKh A dens F (chartInv (ide n) z) (h ∘ chartInv (ide n) z) y =
      ∫ y in τ '' W, θ (chartInv (ide n) z y) *
        densAtAKh A dens F (chartInv (ide n) z) (h ∘ chartInv (ide n) z) y := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (im_isOpen_chartDomE (ide n) z).measurableSet
      ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩; exact hmaps w hw
    · rintro y ⟨hy, hyn⟩
      have hnot : chartInv (ide n) z y ∉ σ '' B := by
        rintro ⟨w, hw, hwy⟩
        have hwW : w ∈ W := ⟨hw, by
          show σ w ∈ S
          rw [hwy]; exact im_chartInv_mem_source (ide n) hy⟩
        apply hyn
        refine ⟨w, hwW, ?_⟩
        show chartFwd (ide n) z (σ w) = y
        rw [hwy]; exact im_chartFwd_chartInv (ide n) hy
      have hn : chartInv (ide n) z y ∉ tsupport h := fun hm => hnot (hsupp hm)
      have hev : (h ∘ chartInv (ide n) z) =ᶠ[𝓝 y] 0 :=
        im_eventuallyEq_zero_param (im_continuousOn_chartInv (ide n) z) (im_isOpen_chartDomE (ide n) z) hy hn
      have : densAtAKh A dens F (chartInv (ide n) z) (h ∘ chartInv (ide n) z) y = 0 :=
        hdens.vanish _ _ _ _ hev
      rw [this, mul_zero]
  have step2 := integral_image_eq_integral_abs_det_fderiv_smul
    (volume : Measure (EuclideanSpace ℝ (Fin n)))
    hWo.measurableSet (f' := fderiv ℝ τ)
    (fun x hx => (hdiff x hx).hasFDerivAt.hasFDerivWithinAt) hτinj
    (fun y => θ (chartInv (ide n) z y) *
      densAtAKh A dens F (chartInv (ide n) z) (h ∘ chartInv (ide n) z) y)
  have step3 : ∫ w in W, |(fderiv ℝ τ w).det| •
      (θ (chartInv (ide n) z (τ w)) *
        densAtAKh A dens F (chartInv (ide n) z) (h ∘ chartInv (ide n) z) (τ w)) =
      ∫ w in W, θ (σ w) * densAtAKh A dens F σ (h ∘ σ) w := by
    refine setIntegral_congr_fun hWo.measurableSet fun w hw => ?_
    simp only [smul_eq_mul]
    rw [im_det_eq_jacM, hback w hw, densAtAKh_param_comp hdens hF hσ z hh hw hA]
    ring
  have step4 : ∫ w in B, θ (σ w) * densAtAKh A dens F σ (h ∘ σ) w =
      ∫ w in W, θ (σ w) * densAtAKh A dens F σ (h ∘ σ) w := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hσ.isOpen.measurableSet
      Set.inter_subset_left ?_
    rintro w ⟨hw, hwn⟩
    have : σ w ∉ tsupport θ := fun hm => hwn ⟨hw, hθ hm⟩
    rw [image_eq_zero_of_notMem_tsupport this, zero_mul]
  rw [step1, step2, step3, step4]

/-- **Transfer to a parametrization** (the `h`-dependent analogue of `intAK_eq_param`). -/
theorem intAKh_eq_param (atlas : IntAtlas (E := EuclideanSpace ℝ (Fin n)) M) (hdens : IsNatDensAKh dens)
    (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) {h : M → ℝ}
    (hh : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ h)
    (hσ : IsParam (ide n) B σ) (hsupp : tsupport h ⊆ σ '' B) :
    intAKh atlas A dens F h = ∫ y in B, densAtAKh A dens F σ (h ∘ σ) y := by
  unfold intAKh
  have h0 : ∀ z ∈ atlas.pts, ∫ y in chartDomE (ide n) z, atlas.θ z (chartInv (ide n) z y) *
        densAtAKh A dens F (chartInv (ide n) z) (h ∘ chartInv (ide n) z) y =
      ∫ w in B, atlas.θ z (σ w) * densAtAKh A dens F σ (h ∘ σ) w :=
    fun z hz => ia_chart_term_h hdens hA hF hh hσ hsupp z (atlas.θ z) (atlas.supp z hz)
  rw [Finset.sum_congr rfl h0]
  have hint := ia_integrableOn_param_h hdens hA hF hh hσ hsupp
  have hhσ : ContDiffOn ℝ ∞ (h ∘ σ) B :=
    im_contDiffOn_comp_param (ide n) (im_contDiffOn_chart (ide n) hh) hσ
  have hcont : ContinuousOn (densAtAKh A dens F σ (h ∘ σ)) B :=
    continuousOn_densAtAKh hdens hA hF hσ hhσ
  rw [← integral_finsetSum _ fun z hz => im_integrableOn_theta_mul (ide n) hz hσ hint hcont]
  refine setIntegral_congr_fun hσ.isOpen.measurableSet fun w _ => ?_
  rw [← Finset.sum_mul, atlas.sum_eq_one, one_mul]

end param

/-- info: 'CWFlow.AK.densAtAKh_eq_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms densAtAKh_eq_chart

/-- info: 'CWFlow.AK.intAKh_eq_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms intAKh_eq_param

end CWFlow.AK
