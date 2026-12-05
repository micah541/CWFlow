import CWFlow.Tier3.GraphRadiusAKLocal

/-!
# The chart region as an open subtype (P14g2, part 4)
-/

open Set Function Metric TopologicalSpace
open scoped ContDiff Matrix Topology Manifold RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

open CWFlow.Extension

section Region

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

section subtype

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]

theorem W_target (W : Opens M) (z : W) :
    (chart (EuclideanSpace ℝ (Fin n)) z).target = (chart (EuclideanSpace ℝ (Fin n)) (z : M)).target ∩
      (chart (EuclideanSpace ℝ (Fin n)) (z : M)).symm ⁻¹' (W : Set M) := by
  ext y
  simp [chart, extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]

theorem W_fwd (W : Opens M) (z : W) (q : W) :
    chart (EuclideanSpace ℝ (Fin n)) z q = chart (EuclideanSpace ℝ (Fin n)) (z : M) (q : M) := by
  simp [chart, extChartAt, Opens.chartAt_eq]

theorem W_symm_val (W : Opens M) (z : W) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ (chart (EuclideanSpace ℝ (Fin n)) z).target) :
    (((chart (EuclideanSpace ℝ (Fin n)) z).symm y : W) : M) =
      (chart (EuclideanSpace ℝ (Fin n)) (z : M)).symm y := by
  have hy' : y ∈ ((chartAt (EuclideanSpace ℝ (Fin n)) (z : M)).subtypeRestr (s := W) ⟨z⟩).target := by
    simpa [chart, extChartAt, Opens.chartAt_eq] using hy
  have := (chartAt (EuclideanSpace ℝ (Fin n)) (z : M)).subtypeRestr_symm_apply (U := W) ⟨z⟩ hy'
  simpa [chart, extChartAt, Opens.chartAt_eq] using this

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]

/-- The properties of a net chart used here. -/
structure ChartOK (pk : N) (Υ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ ι) : Prop where
  maps_target : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10,
    Υ w ∈ (chart (EuclideanSpace ℝ ι) pk).target
  injOn : InjOn Υ (ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10)
  smooth : ContDiffOn ℝ ∞ Υ (ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10)
  bijective : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10, Function.Bijective (fderiv ℝ Υ w)

theorem NetProps.chartOK {κ : Type*} {A : AKMfd ι N} {r c δ : ℝ} {p : κ → N}
    {Υ : κ → EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ ι}
    (h : NetProps (n := n) A r c δ p Υ) (k : κ) : ChartOK (n := n) (p k) (Υ k) :=
  ⟨h.maps_target k, h.injOn k, h.smooth k, h.bijective k⟩

/-- The points of `M` mapped by `F` into the chart region `chart⁻¹ Υ(ball 0 10)`. -/
def Wset (F : M → N) (pk : N) (Υ : 𝕎 → 𝕍) : Set M :=
  {q | F q ∈ (chart (EuclideanSpace ℝ ι) pk).source ∧
    chart (EuclideanSpace ℝ ι) pk (F q) ∈ Υ '' ball (0 : 𝕎) 10}

/-- The lift `Υ⁻¹ ∘ chart pk ∘ F` of `F` to the Darboux chart. -/
def Gmap (F : M → N) (pk : N) (Υ : 𝕎 → 𝕍) (q : M) : 𝕎 :=
  invFunOn Υ (ball (0 : 𝕎) 10) (chart (EuclideanSpace ℝ ι) pk (F q))

variable {F : M → N} {pk : N} {Υ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ ι}
  {A : AKMfd ι N}

theorem ChartOK.open_image (h : ChartOK (n := n) pk Υ) : IsOpen (Υ '' ball (0 : 𝕎) 10) :=
  (exists_smooth_inverse isOpen_ball h.smooth h.bijective h.injOn).1

theorem ChartOK.smooth_inv (h : ChartOK (n := n) pk Υ) :
    ContDiffOn ℝ ∞ (invFunOn Υ (ball (0 : 𝕎) 10)) (Υ '' ball (0 : 𝕎) 10) :=
  (exists_smooth_inverse isOpen_ball h.smooth h.bijective h.injOn).2

theorem isOpen_Wset (hF : Continuous F) (h : ChartOK (n := n) pk Υ) : IsOpen (Wset F pk Υ) :=
  ((continuousOn_extChartAt pk).isOpen_inter_preimage (isOpen_extChartAt_source pk) h.open_image).preimage hF

theorem region_mem (hOK : ChartOK (n := n) pk Υ) {W : Opens M} (hW : (W : Set M) = Wset F pk Υ) (z : W)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ (chart (EuclideanSpace ℝ (Fin n)) z).target) :
    y ∈ chartDomF (n := n) (ι := ι) F (z : M) pk ∧
      chartMap (n := n) F (z : M) pk y ∈ Υ '' ball (0 : 𝕎) 10 := by
  rw [W_target] at hy
  obtain ⟨hyM, hyW⟩ := hy
  have hyW' : (chart (EuclideanSpace ℝ (Fin n)) (z : M)).symm y ∈ Wset F pk Υ := by
    rw [← hW]; exact hyW
  exact ⟨⟨hyM, hyW'.1⟩, hyW'.2⟩

theorem region_isLagH (hF : IsLagImmAK (n := n) A F) (hOK : ChartOK (n := n) pk Υ) {W : Opens M}
    (hW : (W : Set M) = Wset F pk Υ) (z : W) (r : ℝ) :
    IsLagH (scaledPull (A.d pk) r Υ) (invFunOn Υ (ball (0 : 𝕎) 10) ∘ chartMap (n := n) F (z : M) pk)
      (chart (EuclideanSpace ℝ (Fin n)) z).target :=
  isLagH_comp_inv isOpen_ball hOK.smooth hOK.bijective hOK.injOn
    (ia_isLagH_mono (hF.lag (z : M) pk) (isOpen_extChartAt_target z)
      (fun y hy => (region_mem hOK hW z hy).1)) (fun y hy => (region_mem hOK hW z hy).2)

theorem region_eq (W : Opens M) (z : W) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ (chart (EuclideanSpace ℝ (Fin n)) z).target) :
    ((fun q : W => Gmap F pk Υ (q : M)) ∘ chartInv (ide n) z) y =
      (invFunOn Υ (ball (0 : 𝕎) 10) ∘ chartMap (n := n) F (z : M) pk) y := by
  show Gmap F pk Υ (((chart (EuclideanSpace ℝ (Fin n)) z).symm y : W) : M) = _
  rw [W_symm_val W z hy]
  rfl

theorem region_evEq (W : Opens M) (z : W) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ (chart (EuclideanSpace ℝ (Fin n)) z).target) :
    ((fun q : W => Gmap F pk Υ (q : M)) ∘ chartInv (ide n) z) =ᶠ[𝓝 y]
      (invFunOn Υ (ball (0 : 𝕎) 10) ∘ chartMap (n := n) F (z : M) pk) := by
  filter_upwards [(isOpen_extChartAt_target z).mem_nhds hy] with y' hy'
  exact region_eq W z hy'

theorem isLagImm_G (hF : IsLagImmAK (n := n) A F) (hOK : ChartOK (n := n) pk Υ) {r : ℝ}
    (hd : IsDarboux (scaledPull (A.d pk) r Υ) (ball (0 : 𝕎) 10)) {W : Opens M}
    (hW : (W : Set M) = Wset F pk Υ) :
    IsLagImm (ide n) J0 (fun q : W => Gmap F pk Υ (q : M)) where
  smooth z := by
    rw [chartDomE_ide]
    exact (region_isLagH hF hOK hW z r).smooth.congr fun y hy => region_eq W z hy
  inj z y hy := by
    rw [chartDomE_ide] at hy
    rw [(region_evEq W z hy).fderiv_eq]
    exact (region_isLagH hF hOK hW z r).inj y hy
  lag z y hy u w := by
    rw [chartDomE_ide] at hy
    rw [(region_evEq W z hy).fderiv_eq]
    exact flat_lag hd (region_isLagH hF hOK hW z r)
      (fun x hx => (invFunOn_pos (region_mem hOK hW z hx).2).1) hy u w

/-! ### The bound on `|A^flat|` -/

theorem aNormSqH_congr {d : AKData ι} {X X' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι}
    {x : EuclideanSpace ℝ (Fin n)} (h : X =ᶠ[𝓝 x] X') : aNormSqH d X x = aNormSqH d X' x := by
  unfold aNormSqH
  rw [show ginvZH d X x = ginvZH d X' x by simp only [ginvZH_eq, gH_congr h], cHZ_congr h]

theorem hinv_scaledPull (hdim : Fintype.card ι = n + n) {d' : AKData ι} {r : ℝ}
    (hd : IsDarboux (scaledPull (n := n) d' r Υ) (ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10))
    {y : EuclideanSpace ℝ (Fin n ⊕ Fin n)} (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10) :
    ∃ B : Matrix (Fin n ⊕ Fin n) ι ℝ, B * jacW Υ y = 1 ∧ jacW Υ y * B = 1 :=
  inv_of_symp hdim (Ω := (scaleAK ((r ^ 2)⁻¹) d').om (Υ y)) (hd.om_can y hy)

theorem region_hA (hdim : Fintype.card ι = n + n) (hAK : IsAKMfd A) (hF : IsLagImmAK (n := n) A F)
    (hOK : ChartOK (n := n) pk Υ) {r : ℝ} (hr : 0 < r)
    (hd : IsDarboux (scaledPull (A.d pk) r Υ) (ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10))
    {ε K : ℝ} (hε : 0 ≤ ε) (hK0 : 0 ≤ K)
    (hsm : (Fintype.card (Fin n ⊕ Fin n) : ℝ) * ε ≤ 1 / 4)
    (hh : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10, ∀ a b,
      |(scaledPull (A.d pk) r Υ).h w a b - (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) a b| ≤ ε)
    (hdh : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10, ∀ a b,
      ‖fderiv ℝ (fun w' => (scaledPull (A.d pk) r Υ).h w' a b) w‖ ≤ ε)
    (hK : ∀ α : M, ∀ y ∈ chartDomF (n := n) (ι := ι) F α pk,
      aNormSqH (A.d pk) (chartMap (n := n) F α pk) y ≤ K ^ 2)
    {W : Opens M} (hW : (W : Set M) = Wset F pk Υ) :
    ∀ z : W, ∀ y ∈ chartDomE (ide n) z,
      aNormSq J0 ((fun q : W => Gmap F pk Υ (q : M)) ∘ chartInv (ide n) z) y ≤
        (2 * (r * K) + (n : ℝ) ^ 2 * (3 * (Fintype.card (Fin n ⊕ Fin n) : ℝ) ^ 4 * ε)) ^ 2 := by
  intro z y hy
  rw [chartDomE_ide] at hy
  have hZl := region_isLagH hF hOK hW z r
  have hZO : ∀ x ∈ (chart (EuclideanSpace ℝ (Fin n)) z).target,
      (invFunOn Υ (ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10) ∘ chartMap (n := n) F (z : M) pk) x ∈
        ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10 :=
    fun x hx => (invFunOn_pos (region_mem hOK hW z hx).2).1
  rw [aNormSq_congr (region_evEq W z hy)]
  have h1 := aNormSq_flat_le hd hZl hZO hy hε hsm (fun i j => hh _ (hZO y hy) i j)
    (fun i j => hdh _ (hZO y hy) i j)
  have hdAK := hd.toIsAK
  have hcpos : 0 < (r ^ 2)⁻¹ := by positivity
  have hd' : IsAK (scaleAK ((r ^ 2)⁻¹) (A.d pk)) (chart (EuclideanSpace ℝ ι) pk).target :=
    isAK_scaleAK hcpos (hAK.isAK pk)
  have hpb := (isAK_pullData hd' isOpen_ball hOK.smooth hOK.maps_target
    (fun w hw => hinv_scaledPull hdim hd hw)).2
  have e2 := aNormSqH_target hdAK hd' hOK.smooth hOK.maps_target hpb
    (fun w hw => hinv_scaledPull hdim hd hw) (isOpen_extChartAt_target z) hZl.smooth hZO hy
  have e3 : aNormSqH (scaleAK ((r ^ 2)⁻¹) (A.d pk))
      (Υ ∘ (invFunOn Υ (ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10) ∘ chartMap (n := n) F (z : M) pk)) y =
      aNormSqH (scaleAK ((r ^ 2)⁻¹) (A.d pk)) (chartMap (n := n) F (z : M) pk) y := by
    refine aNormSqH_congr ?_
    filter_upwards [(isOpen_extChartAt_target z).mem_nhds hy] with y' hy'
    exact (invFunOn_pos (region_mem hOK hW z hy').2).2
  have hydom : y ∈ chartDomF (n := n) (ι := ι) F (z : M) pk := (region_mem hOK hW z hy).1
  have e4 := aNormSqH_scaleAK hcpos (hAK.isAK pk) (hF.lag (z : M) pk)
    (fun x hx => (chart (EuclideanSpace ℝ ι) pk).map_source hx.2) hydom
  have hb : aNormSqH (scaledPull (A.d pk) r Υ)
      (invFunOn Υ (ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10) ∘ chartMap (n := n) F (z : M) pk) y ≤
      (r * K) ^ 2 := by
    rw [← e2, e3, e4, inv_inv]
    calc r ^ 2 * aNormSqH (A.d pk) (chartMap (n := n) F (z : M) pk) y ≤ r ^ 2 * K ^ 2 :=
          mul_le_mul_of_nonneg_left (hK _ _ hydom) (sq_nonneg r)
      _ = (r * K) ^ 2 := by ring
  have hs : Real.sqrt (aNormSqH (scaledPull (A.d pk) r Υ)
      (invFunOn Υ (ball (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 10) ∘ chartMap (n := n) F (z : M) pk) y) ≤
      r * K := Real.sqrt_le_iff.2 ⟨by positivity, hb⟩
  refine h1.trans ?_
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

end subtype


end Region

end CWFlow.AK
