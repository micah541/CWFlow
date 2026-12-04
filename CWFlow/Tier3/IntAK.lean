import CWFlow.Tier3.IntAKDens

/-!
# Integration over `M` of natural densities of an immersion into an almost Kähler target (P14b, part 2)

The `N`-valued version of tier 1's `intM`, `volM`, `energyM`, `IsFlowM` (`Extension/IntM.lean`, `FlowM.lean`,
`FlowBridge.lean`). The model space of `M` is `ℝⁿ` itself and `IntM` is used with `ι = ide n` (identity).

* `intAK atlas A dens F h = Σ_z ∫_{chart z} θ_z · h · densAtAK A dens F (chartInv z)`;
* `intAK_eq_param`: for an `IsParam` parametrization `σ` with `tsupport h ⊆ σ '' B`, `intAK = ∫_B h∘σ · densAtAK σ`;
* `intAK_densOf_sum`: additivity in `h` (finite sums of smooth cut-offs);
* `intAK_nonneg`, `volAK`, `energyAK` (with `volAK_nonneg`, `energyAK_nonneg`);
* `IsFlowAKM A I Φ` and the bridge `IsFlowAK.isFlowAKM`: a flow on `[0, T]` is a flow on `(0, T)`.
-/

open Set Filter MeasureTheory
open scoped ContDiff Matrix Topology Manifold

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

open CWFlow.Extension

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
variable {A : AKMfd ι N} {F : M → N} {B : Set (EuclideanSpace ℝ (Fin n))}
  {σ : EuclideanSpace ℝ (Fin n) → M}
variable {dens : AKData ι → (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι) → EuclideanSpace ℝ (Fin n) → ℝ}

/-! ### Regularity of `densAtAK` -/

theorem continuousOn_densAtAK (hdens : IsNatDensAK dens) (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F)
    (hσ : IsParam (ide n) B σ) : ContinuousOn (densAtAK A dens F σ) B := by
  intro x hx
  set p : N := F (σ x) with hp
  have hxp : x ∈ pieceSet (ι := ι) B σ F p := ⟨hx, mem_extChartAt_source p⟩
  have hc : ContinuousOn (dens (A.d p) (chart (EuclideanSpace ℝ ι) p ∘ F ∘ σ)) (pieceSet (ι := ι) B σ F p) :=
    hdens.cont _ _ _ _ (hA.isAK p) (ia_isLagH_param hF hσ p) fun y hy =>
      (chart (EuclideanSpace ℝ ι) p).map_source hy.2
  have heq : EqOn (densAtAK A dens F σ) (dens (A.d p) (chart (EuclideanSpace ℝ ι) p ∘ F ∘ σ))
      (pieceSet (ι := ι) B σ F p) := fun y hy => densAtAK_eq_chart hdens hA hF hσ hy.1 hy.2
  exact ((hc.congr heq).continuousAt
    ((isOpen_pieceSet hF.continuous hσ p).mem_nhds hxp)).continuousWithinAt

/-- **Change of domain chart for `densAtAK`**: along `σ` and the chart `z` of `M`, with `τ = chart z ∘ σ`. -/
theorem densAtAK_param_comp (hdens : IsNatDensAK dens) (hF : IsLagImmAK (n := n) A F)
    (hσ : IsParam (ide n) B σ) (z : M) {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ B ∩ σ ⁻¹' (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) z).source) (hA : IsAKMfd A) :
    densAtAK A dens F σ w =
      densAtAK A dens F (chartInv (ide n) z) ((chartFwd (ide n) z ∘ σ) w) *
        |(jacM (chartFwd (ide n) z ∘ σ) w).det| := by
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
  have hnat := hdens.nat (A.d q) (chart (EuclideanSpace ℝ ι) q).target (chartMap (n := n) F z q)
    (chartDomF (n := n) (ι := ι) F z q) U τ w (hA.isAK q) (hF.lag z q)
    (fun y hy => (chart (EuclideanSpace ℝ ι) q).map_source hy.2) hUo
    ((hσ.trans_smooth z).mono Set.inter_subset_left) hmaps (fun y hy => hσ.trans_det z y hy.1) hwU
  have hR : densAtAK A dens F (chartInv (ide n) z) (τ w) = dens (A.d q) (chartMap (n := n) F z q) (τ w) := by
    unfold densAtAK
    rw [e]
    rfl
  rw [hR, ← hnat]
  unfold densAtAK
  exact (hdens.loc _ _ _ w hev).symm

/-! ### The integral -/

/-- The integral over `M` of the density `h · dens` of the immersion `F : M → N`, read in the charts of the
`IntAtlas`, and in the chart of `N` at the image point. -/
noncomputable def intAK (atlas : IntAtlas (E := EuclideanSpace ℝ (Fin n)) M) (A : AKMfd ι N)
    (dens : AKData ι → (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι) → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : M → N) (h : M → ℝ) : ℝ :=
  ∑ z ∈ atlas.pts, ∫ y in chartDomE (ide n) z, atlas.θ z (chartInv (ide n) z y) *
    (h (chartInv (ide n) z y) * densAtAK A dens F (chartInv (ide n) z) y)

/-- The volume `∫_M h dV_g` of the induced metric. -/
noncomputable def volAK (atlas : IntAtlas (E := EuclideanSpace ℝ (Fin n)) M) (A : AKMfd ι N) (F : M → N)
    (h : M → ℝ) : ℝ :=
  intAK atlas A (fun d X => volH d X) F h

/-- The energy `E_l(F) = ∫_M h |∇^l C|²_g dV_g`. -/
noncomputable def energyAK (atlas : IntAtlas (E := EuclideanSpace ℝ (Fin n)) M) (A : AKMfd ι N) (l : ℕ)
    (F : M → N) (h : M → ℝ) : ℝ :=
  intAK atlas A (fun d X => eDensH d X l) F h

variable [T2Space M] [CompactSpace M]

theorem ia_integrableOn_param (hdens : IsNatDensAK dens) (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F)
    {h : M → ℝ} (hh : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ h)
    (hσ : IsParam (ide n) B σ) (hsupp : tsupport h ⊆ σ '' B) :
    IntegrableOn (fun w => h (σ w) * densAtAK A dens F σ w) B := by
  obtain ⟨κ, hκc, hκ⟩ := hσ.inv
  have hKc : IsCompact (κ '' tsupport h) :=
    (isClosed_tsupport h).isCompact.image_of_continuousOn (hκc.mono hsupp)
  have hKB : κ '' tsupport h ⊆ B := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hsupp hp
    rw [hκ y hy]; exact hy
  have hcont : ContinuousOn (fun w => h (σ w) * densAtAK A dens F σ w) B :=
    (hh.continuous.comp_continuousOn hσ.cont).mul (continuousOn_densAtAK hdens hA hF hσ)
  refine im_integrableOn_of_vanish hσ.isOpen hcont hKc hKB fun y hy hyK => ?_
  have hn : σ y ∉ tsupport h := fun hmem => hyK ⟨σ y, hmem, hκ y hy⟩
  rw [image_eq_zero_of_notMem_tsupport hn, zero_mul]

/-- The term of a single chart, computed in `σ`. -/
theorem ia_chart_term (hdens : IsNatDensAK dens) (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F)
    {h : M → ℝ} (hσ : IsParam (ide n) B σ) (hsupp : tsupport h ⊆ σ '' B) (z : M) (θ : M → ℝ)
    (hθ : tsupport θ ⊆ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) z).source) :
    ∫ y in chartDomE (ide n) z, θ (chartInv (ide n) z y) *
        (h (chartInv (ide n) z y) * densAtAK A dens F (chartInv (ide n) z) y) =
      ∫ w in B, θ (σ w) * (h (σ w) * densAtAK A dens F σ w) := by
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
        (h (chartInv (ide n) z y) * densAtAK A dens F (chartInv (ide n) z) y) =
      ∫ y in τ '' W, θ (chartInv (ide n) z y) *
        (h (chartInv (ide n) z y) * densAtAK A dens F (chartInv (ide n) z) y) := by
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
      rw [image_eq_zero_of_notMem_tsupport hn]; simp
  have step2 := integral_image_eq_integral_abs_det_fderiv_smul
    (volume : Measure (EuclideanSpace ℝ (Fin n)))
    hWo.measurableSet (f' := fderiv ℝ τ)
    (fun x hx => (hdiff x hx).hasFDerivAt.hasFDerivWithinAt) hτinj
    (fun y => θ (chartInv (ide n) z y) *
      (h (chartInv (ide n) z y) * densAtAK A dens F (chartInv (ide n) z) y))
  have step3 : ∫ w in W, |(fderiv ℝ τ w).det| •
      (θ (chartInv (ide n) z (τ w)) *
        (h (chartInv (ide n) z (τ w)) * densAtAK A dens F (chartInv (ide n) z) (τ w))) =
      ∫ w in W, θ (σ w) * (h (σ w) * densAtAK A dens F σ w) := by
    refine setIntegral_congr_fun hWo.measurableSet fun w hw => ?_
    simp only [smul_eq_mul]
    rw [im_det_eq_jacM, hback w hw, densAtAK_param_comp hdens hF hσ z hw hA]
    ring
  have step4 : ∫ w in B, θ (σ w) * (h (σ w) * densAtAK A dens F σ w) =
      ∫ w in W, θ (σ w) * (h (σ w) * densAtAK A dens F σ w) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hσ.isOpen.measurableSet
      Set.inter_subset_left ?_
    rintro w ⟨hw, hwn⟩
    have : σ w ∉ tsupport θ := fun hm => hwn ⟨hw, hθ hm⟩
    rw [image_eq_zero_of_notMem_tsupport this, zero_mul]
  rw [step1, step2, step3, step4]

/-- **Transfer to a parametrization** (analogue of `intM_eq_param`): the integral is the chart integral of
`densAtAK` along any parametrization of an open subset whose image contains the support of `h`. -/
theorem intAK_eq_param (atlas : IntAtlas (E := EuclideanSpace ℝ (Fin n)) M) (hdens : IsNatDensAK dens)
    (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) {h : M → ℝ}
    (hh : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ h)
    (hσ : IsParam (ide n) B σ) (hsupp : tsupport h ⊆ σ '' B) :
    intAK atlas A dens F h = ∫ y in B, h (σ y) * densAtAK A dens F σ y := by
  unfold intAK
  have h0 : ∀ z ∈ atlas.pts, ∫ y in chartDomE (ide n) z, atlas.θ z (chartInv (ide n) z y) *
        (h (chartInv (ide n) z y) * densAtAK A dens F (chartInv (ide n) z) y) =
      ∫ w in B, atlas.θ z (σ w) * (h (σ w) * densAtAK A dens F σ w) :=
    fun z hz => ia_chart_term hdens hA hF hσ hsupp z (atlas.θ z) (atlas.supp z hz)
  rw [Finset.sum_congr rfl h0]
  have hint := ia_integrableOn_param hdens hA hF hh hσ hsupp
  have hcont : ContinuousOn (fun w => h (σ w) * densAtAK A dens F σ w) B :=
    (hh.continuous.comp_continuousOn hσ.cont).mul (continuousOn_densAtAK hdens hA hF hσ)
  rw [← integral_finsetSum _ fun z hz => im_integrableOn_theta_mul (ide n) hz hσ hint hcont]
  refine setIntegral_congr_fun hσ.isOpen.measurableSet fun w _ => ?_
  rw [← Finset.sum_mul, atlas.sum_eq_one, one_mul]

/-- `intAK` is additive in the cut-off: the integral of `Σ_a h_a · dens` is the sum of the integrals
(analogue of `intM_densOf_sum`). -/
theorem intAK_densOf_sum (atlas : IntAtlas (E := EuclideanSpace ℝ (Fin n)) M) (hdens : IsNatDensAK dens)
    (hA : IsAKMfd A) (hF : IsLagImmAK (n := n) A F) {α : Type*} (s : Finset α) (h : α → M → ℝ)
    (hh : ∀ a ∈ s, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ (h a)) :
    intAK atlas A dens F (fun p => ∑ a ∈ s, h a p) = ∑ a ∈ s, intAK atlas A dens F (h a) := by
  unfold intAK
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hdc : ContinuousOn (densAtAK A dens F (chartInv (ide n) z)) (chartDomE (ide n) z) :=
    continuousOn_densAtAK hdens hA hF (isParam_chart (ide n) z)
  have hKc : IsCompact ((chartFwd (ide n) z) '' tsupport (atlas.θ z)) :=
    ((isClosed_tsupport _).isCompact).image_of_continuousOn
      ((im_continuousOn_chartFwd (ide n) z).mono (atlas.supp z hz))
  have hKB : (chartFwd (ide n) z) '' tsupport (atlas.θ z) ⊆ chartDomE (ide n) z := by
    rintro _ ⟨p, hp, rfl⟩; exact im_chartFwd_mem (ide n) (atlas.supp z hz hp)
  have hint : ∀ a ∈ s, Integrable (fun y => atlas.θ z (chartInv (ide n) z y) *
      (h a (chartInv (ide n) z y) * densAtAK A dens F (chartInv (ide n) z) y))
      (volume.restrict (chartDomE (ide n) z)) := by
    intro a ha
    refine im_integrableOn_of_vanish (im_isOpen_chartDomE (ide n) z) ?_ hKc hKB ?_
    · exact (((atlas.smooth z hz).continuous.comp_continuousOn (im_continuousOn_chartInv (ide n) z)).mul
        (((hh a ha).continuous.comp_continuousOn (im_continuousOn_chartInv (ide n) z)).mul hdc))
    · intro y hy hyK
      have : atlas.θ z (chartInv (ide n) z y) = 0 := by
        by_contra hne
        exact hyK ⟨chartInv (ide n) z y, subset_tsupport _ (Function.mem_support.2 hne),
          im_chartFwd_chartInv (ide n) hy⟩
      rw [this, zero_mul]
  rw [← integral_finsetSum _ hint]
  refine setIntegral_congr_fun (im_isOpen_chartDomE (ide n) z).measurableSet fun y _ => ?_
  show _ * ((∑ a ∈ s, h a (chartInv (ide n) z y)) * _) = _
  rw [Finset.sum_mul, Finset.mul_sum]

/-! ### Nonnegativity -/

theorem intAK_nonneg (atlas : IntAtlas (E := EuclideanSpace ℝ (Fin n)) M) (hA : IsAKMfd A)
    (hF : IsLagImmAK (n := n) A F) {h : M → ℝ} (hh : ∀ p, 0 ≤ h p)
    (hd : ∀ (d : AKData ι) (O : Set (EuclideanSpace ℝ ι)) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)), IsAK d O → IsLagH d X Ω →
      (∀ y ∈ Ω, X y ∈ O) → x ∈ Ω → 0 ≤ dens d X x) :
    0 ≤ intAK atlas A dens F h := by
  refine Finset.sum_nonneg fun z _ => setIntegral_nonneg (im_isOpen_chartDomE (ide n) z).measurableSet
    fun y hy => ?_
  refine mul_nonneg (atlas.nonneg _ _) (mul_nonneg (hh _) ?_)
  set q : N := F (chartInv (ide n) z y) with hq
  have hyΩ : y ∈ chartDomF (n := n) (ι := ι) F z q := ⟨hy, mem_extChartAt_source q⟩
  exact hd (A.d q) (chart (EuclideanSpace ℝ ι) q).target (chartMap (n := n) F z q)
    (chartDomF (n := n) (ι := ι) F z q) y (hA.isAK q) (hF.lag z q)
    (fun w hw => (chart (EuclideanSpace ℝ ι) q).map_source hw.2) hyΩ

/-- info: 'CWFlow.AK.continuousOn_densAtAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms continuousOn_densAtAK

/-- info: 'CWFlow.AK.densAtAK_param_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms densAtAK_param_comp

/-- info: 'CWFlow.AK.intAK_eq_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms intAK_eq_param

/-- info: 'CWFlow.AK.intAK_densOf_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms intAK_densOf_sum

/-- info: 'CWFlow.AK.intAK_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms intAK_nonneg

end CWFlow.AK
