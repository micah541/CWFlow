import CWFlow.AK.NormalFlowAK

/-!
# The reparametrization of a flow is determined (tier 2, package UA5)

Almost Kähler version of the reparametrization part of `CWFlow/Flow/GraphUnique.lean`, for an arbitrary normal
family `G` (`IsNormalFamilyAK`) instead of one graph family.

Let `Φ` be a flow (`IsFlowAK`) and `ψ_t : M → M` a jointly smooth family with `ψ_0 = id` and
`Φ_t ∘ ψ_t = G_t` on `[0, T]`. Then:

* `velH_chartMap_comp_local`: `velH` of `F ∘ φ` is `velH` of `F` at the moved point, for a smooth `φ` (not
  assumed bijective) such that `F ∘ φ` is also a Lagrangian immersion (`velH_comp`, Lemma `lem:inv`);
* `hasDerivWithinAt_chart_psi_chiAK`: the transport equation `∂ₜψ + Dψ(X) = 0`, `X = tanFieldAK`, read along
  a curve with velocity `X`: `s ↦ ψ_s (χ_s x)` has zero chart derivative (differentiate `Φ_t ∘ ψ_t = G_t`;
  `Φ` and `G` move by `velH` and `velH + DX(c)`, which agree up to the injective `DΦ_t`);
* `psi_comp_chiAK`: hence `ψ_t ∘ χ_t = id` for every flow `χ` of `tanFieldAK` starting at the identity;
* `flow_eq_reparamAK`: `Φ_t = G_t ∘ χ_t`;
* `exists_chiAK`: such a `χ` exists (`seeley_time_extend`, `exists_reparam_flow`);
* `flow_unique_of_reparamAK`: **two flows that are reparametrizations of the same normal family coincide**.

No hypothesis beyond tier 1's is used: the tier-1 lemma `exists_equiv_fderiv_psi` (`Dψ_t` invertible) is
replaced by the injectivity of `D(chartMap (G t))` inside `velH_chartMap_comp_local` (the Jacobian has nonzero
determinant because `Φ_t ∘ ψ_t = G_t` and both are immersions of equal dimension).
-/

open Set Filter Bundle
open scoped ContDiff Matrix Topology Manifold

noncomputable section

set_option linter.unusedSectionVars false

namespace CWFlow.AK

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
variable {A : AKMfd ι N} {T : ℝ} {G Φ : ℝ → M → N} {ψ : ℝ → M → M}

/-! ### Generic lemmas on a jointly smooth family of self-maps (copies from `Flow/GraphUnique.lean`) -/

/-- A family `ψ : ℝ → M → M` read from the chart at `α` to the chart at `β`. -/
def psiRepAK (ψ : ℝ → M → M) (α β : M) (q : ℝ × EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  chart (EuclideanSpace ℝ (Fin n)) β (ψ q.1 ((chart (EuclideanSpace ℝ (Fin n)) α).symm q.2))

theorem contMDiffOn_chartPreAK (α : M) (T : ℝ) :
    ContMDiffOn 𝓘(ℝ, ℝ × 𝔼) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) ∞
      (fun p : ℝ × 𝔼 => ((p.1, (chart 𝔼 α).symm p.2) : ℝ × M)) (Icc 0 T ×ˢ (chart 𝔼 α).target) := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × 𝔼) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × 𝔼 => p.1)
      (Icc 0 T ×ˢ (chart 𝔼 α).target) := contDiff_fst.contMDiff.contMDiffOn
  have h2 : ContMDiffOn 𝓘(ℝ, ℝ × 𝔼) 𝓘(ℝ, 𝔼) ∞ (fun p : ℝ × 𝔼 => (chart 𝔼 α).symm p.2)
      (Icc 0 T ×ˢ (chart 𝔼 α).target) :=
    ContMDiffOn.comp (g := (chart 𝔼 α).symm) (f := fun p : ℝ × 𝔼 => p.2)
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, 𝔼)) α) contDiff_snd.contMDiff.contMDiffOn
      fun p hp => hp.2
  exact h1.prodMk h2

section Psi

variable (hψ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
  (fun q : ℝ × M => ψ q.1 q.2) (Icc 0 T ×ˢ univ))
include hψ

theorem contMDiffOn_psiPreAK (α : M) :
    ContMDiffOn 𝓘(ℝ, ℝ × 𝔼) 𝓘(ℝ, 𝔼) ∞ (fun p : ℝ × 𝔼 => ψ p.1 ((chart 𝔼 α).symm p.2))
      (Icc 0 T ×ˢ (chart 𝔼 α).target) :=
  ContMDiffOn.comp (g := fun q : ℝ × M => ψ q.1 q.2) hψ (contMDiffOn_chartPreAK α T)
    (fun p hp => ⟨hp.1, mem_univ _⟩)

theorem contDiffWithinAt_psiRepAK {α β : M} {t : ℝ} {z : 𝔼} (ht : t ∈ Icc (0 : ℝ) T)
    (hz : z ∈ (chart 𝔼 α).target) (hβ : ψ t ((chart 𝔼 α).symm z) ∈ (chart 𝔼 β).source) :
    ContDiffWithinAt ℝ ∞ (psiRepAK ψ α β) (Icc 0 T ×ˢ (chart 𝔼 α).target) (t, z) := by
  have hβ' : ψ t ((chart 𝔼 α).symm z) ∈ (chartAt 𝔼 β).source := by rwa [extChartAt_source] at hβ
  have h4 : ContMDiffAt 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) ∞ (chart 𝔼 β) (ψ t ((chart 𝔼 α).symm z)) :=
    contMDiffAt_extChartAt' hβ'
  have h5 := ContMDiffAt.comp_contMDiffWithinAt (g := chart 𝔼 β)
    (f := fun p : ℝ × 𝔼 => ψ p.1 ((chart 𝔼 α).symm p.2)) (t, z) h4
    (contMDiffOn_psiPreAK hψ α (t, z) ⟨ht, hz⟩)
  exact contMDiffWithinAt_iff_contDiffWithinAt.mp h5

theorem contMDiff_sliceAK {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) ∞ (ψ t) := by
  intro x
  have hc : ContMDiffAt 𝓘(ℝ, 𝔼) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) ∞ (fun y : M => ((t, y) : ℝ × M)) x :=
    contMDiffAt_const.prodMk contMDiffAt_id
  have h := ContMDiffWithinAt.comp (g := fun q : ℝ × M => ψ q.1 q.2)
    (f := fun y : M => ((t, y) : ℝ × M)) (s := univ) x (hψ (t, x) ⟨ht, mem_univ _⟩)
    hc.contMDiffWithinAt (fun y _ => ⟨ht, mem_univ _⟩)
  exact contMDiffWithinAt_univ.mp h

end Psi

theorem isOpen_diffeoDomAK {φ : M → M} (hφ : Continuous φ) (z α : M) : IsOpen (diffeoDom 𝔼 φ z α) := by
  have h1 : ContinuousOn (chart 𝔼 z).symm (chart 𝔼 z).target := continuousOn_extChartAt_symm z
  have h2 : IsOpen (φ ⁻¹' (chart 𝔼 α).source) := (isOpen_extChartAt_source α).preimage hφ
  exact h1.isOpen_inter_preimage (isOpen_extChartAt_target (I := 𝓘(ℝ, 𝔼)) z) h2

theorem contDiffOn_diffeoRepAK {φ : M → M} (hφ : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) ∞ φ) (z α : M) :
    ContDiffOn ℝ ∞ (diffeoRep 𝔼 φ z α) (diffeoDom 𝔼 φ z α) := by
  have h1 : ContMDiffOn 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) ∞ (chart 𝔼 z).symm (chart 𝔼 z).target :=
    contMDiffOn_extChartAt_symm z
  have h2 : ContMDiffOn 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) ∞ (chart 𝔼 α) (chartAt 𝔼 α).source :=
    contMDiffOn_extChartAt
  have hφ' : ContMDiffOn 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) ∞ (φ ∘ (chart 𝔼 z).symm) (diffeoDom 𝔼 φ z α) :=
    hφ.comp_contMDiffOn (h1.mono inter_subset_left)
  have h3 : ContMDiffOn 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) ∞ (chart 𝔼 α ∘ (φ ∘ (chart 𝔼 z).symm))
      (diffeoDom 𝔼 φ z α) := by
    refine h2.comp hφ' fun y hy => ?_
    have := hy.2
    simpa [extChartAt_source] using this
  exact contMDiffOn_iff_contDiffOn.mp h3

/-- A curve in `M` whose chart readings have zero derivative on `[0, T]` is constant. -/
theorem eq_of_chart_hasDerivWithinAt_zeroAK [T2Space M] {c : ℝ → M} {T : ℝ} (hc : ContinuousOn c (Icc 0 T))
    (hd : ∀ t ∈ Icc (0 : ℝ) T, ∀ β : M, c t ∈ (chart 𝔼 β).source →
      HasDerivWithinAt (fun s => chart 𝔼 β (c s)) 0 (Icc 0 T) t) :
    ∀ t ∈ Icc (0 : ℝ) T, c t = c 0 := by
  have hsub : Icc (0 : ℝ) T ⊆ {s | c s = c 0} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ rfl ?_
    · have h := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := c 0))
      rw [inter_comm] at h
      exact h
    · rintro x ⟨hx, hxI⟩
      have hxI' : x ∈ Icc (0 : ℝ) T := ⟨hxI.1, hxI.2.le⟩
      have hsrc : c x ∈ (chart 𝔼 (c x)).source := mem_extChartAt_source (I := 𝓘(ℝ, 𝔼)) _
      have hmem : c ⁻¹' (chart 𝔼 (c x)).source ∈ 𝓝[Icc 0 T] x :=
        (hc x hxI').preimage_mem_nhdsWithin
          ((isOpen_extChartAt_source (I := 𝓘(ℝ, 𝔼)) (c x)).mem_nhds hsrc)
      obtain ⟨ε, hε, hεsub⟩ : ∃ ε > 0, Ioo (x - ε) (x + ε) ∩ Icc 0 T ⊆ c ⁻¹' (chart 𝔼 (c x)).source := by
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hmem
        obtain ⟨U, hU, hUs⟩ := hmem
        obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
        refine ⟨ε, hε, fun s hs => hUs ⟨hεU ?_, hs.2⟩⟩
        rw [Real.ball_eq_Ioo]
        exact hs.1
      have hbr : min T (x + ε / 2) ≤ x + ε / 2 := min_le_right _ _
      have hxb : x < min T (x + ε / 2) := lt_min hxI.2 (by linarith)
      have hbT : min T (x + ε / 2) ≤ T := min_le_left _ _
      have hIcc : Icc x (min T (x + ε / 2)) ⊆ Icc 0 T := Icc_subset_Icc hxI.1 hbT
      have hsrcs : ∀ s ∈ Icc x (min T (x + ε / 2)), c s ∈ (chart 𝔼 (c x)).source := fun s hs =>
        hεsub ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hIcc hs⟩
      have hcont : ContinuousOn (fun s => chart 𝔼 (c x) (c s)) (Icc x (min T (x + ε / 2))) :=
        ContinuousOn.comp (g := chart 𝔼 (c x)) (f := c)
          (continuousOn_extChartAt (I := 𝓘(ℝ, 𝔼)) (c x)) (hc.mono hIcc) hsrcs
      have hconst := constant_of_has_deriv_right_zero hcont (fun s hs => by
        have hsI : s ∈ Icc (0 : ℝ) T := hIcc ⟨hs.1, hs.2.le⟩
        have h := hd s hsI (c x) (hsrcs s ⟨hs.1, hs.2.le⟩)
        have hsT : s < T := lt_of_lt_of_le hs.2 hbT
        exact h.mono_of_mem_nhdsWithin
          (mem_of_superset (Icc_mem_nhdsGE hsT) (Icc_subset_Icc hsI.1 le_rfl)))
      rw [mem_nhdsGT_iff_exists_Ioc_subset]
      refine ⟨min T (x + ε / 2), hxb, fun s hs => ?_⟩
      have hs' : s ∈ Icc x (min T (x + ε / 2)) := ⟨hs.1.le, hs.2⟩
      have h1 : chart 𝔼 (c x) (c s) = chart 𝔼 (c x) (c x) := hconst s hs'
      have h2 : c s = c x := (chart 𝔼 (c x)).injOn (hsrcs s hs') hsrc h1
      show c s = c 0
      rw [h2, hx]
  exact fun t ht => hsub ht

/-! ### Invariance of the velocity under a smooth (not necessarily bijective) reparametrization -/

/-- **`velH` of `F ∘ φ` is `velH` of `F` at the moved point**, for a smooth map `φ : M → M` such that `F` and
`F ∘ φ` are Lagrangian immersions: the Jacobian of `φ` is then invertible (`D(F ∘ φ) = DF ∘ Dφ` is injective
between spaces of the same dimension), and `velH_comp` applies. -/
theorem velH_chartMap_comp_local (hA : IsAKMfd A) {F : M → N} (hF : IsLagImmAK (n := n) A F) {φ : M → M}
    (hφ : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) ∞ φ) (hFφ : IsLagImmAK (n := n) A (F ∘ φ))
    {α β : M} {p : N} {x : M} (hx : x ∈ (chart 𝔼 α).source) (hβ : φ x ∈ (chart 𝔼 β).source)
    (hp : F (φ x) ∈ (chart 𝕍 p).source) :
    velH (A.d p) (chartMap (n := n) (ι := ι) (F ∘ φ) α p) (chart 𝔼 α x) =
      velH (A.d p) (chartMap (n := n) (ι := ι) F β p) (chart 𝔼 β (φ x)) := by
  have hU : IsOpen (diffeoDom 𝔼 φ α β ∩ chartDomF (n := n) (ι := ι) (F ∘ φ) α p) :=
    (isOpen_diffeoDomAK hφ.continuous α β).inter (isOpen_chartDomF (hF.continuous.comp hφ.continuous) α p)
  have hyU : chart 𝔼 α x ∈ diffeoDom 𝔼 φ α β ∩ chartDomF (n := n) (ι := ι) (F ∘ φ) α p :=
    ⟨mem_diffeoDom hx hβ, nf_mem_chartDomF hx hp⟩
  have hτ : ContDiffOn ℝ ∞ (diffeoRep 𝔼 φ α β)
      (diffeoDom 𝔼 φ α β ∩ chartDomF (n := n) (ι := ι) (F ∘ φ) α p) :=
    (contDiffOn_diffeoRepAK hφ α β).mono inter_subset_left
  have hmaps : ∀ z ∈ diffeoDom 𝔼 φ α β ∩ chartDomF (n := n) (ι := ι) (F ∘ φ) α p,
      diffeoRep 𝔼 φ α β z ∈ chartDomF (n := n) (ι := ι) F β p := fun z hz => nf_diffeoRep_mem hz.1 hz.2
  have heqz : ∀ z ∈ diffeoDom 𝔼 φ α β ∩ chartDomF (n := n) (ι := ι) (F ∘ φ) α p,
      chartMap (n := n) (ι := ι) (F ∘ φ) α p =ᶠ[𝓝 z]
        chartMap (n := n) (ι := ι) F β p ∘ diffeoRep 𝔼 φ α β := fun z hz =>
    Filter.eventuallyEq_of_mem (hU.mem_nhds hz) fun w hw => nf_chartMap_comp_eq hw.1
  have hdet : ∀ z ∈ diffeoDom 𝔼 φ α β ∩ chartDomF (n := n) (ι := ι) (F ∘ φ) α p,
      (fderiv ℝ (diffeoRep 𝔼 φ α β) z).det ≠ 0 := by
    intro z hz
    have hρ : DifferentiableAt ℝ (diffeoRep 𝔼 φ α β) z :=
      (hτ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have hXd : DifferentiableAt ℝ (chartMap (n := n) (ι := ι) F β p) (diffeoRep 𝔼 φ α β z) :=
      ((hF.lag β p).smooth.contDiffAt ((hF.lag β p).isOpen.mem_nhds (hmaps z hz))).differentiableAt
        (by simp)
    have hcomp := fderiv_comp z hXd hρ
    have hinj : Function.Injective (fderiv ℝ (diffeoRep 𝔼 φ α β) z) := by
      intro a b hab
      apply (hFφ.lag α p).inj z hz.2
      rw [(heqz z hz).fderiv_eq, hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hab]
    exact cd_det_ne_zero (LinearMap.linearEquivOfInjective
      (fderiv ℝ (diffeoRep 𝔼 φ α β) z : 𝔼 →ₗ[ℝ] 𝔼) hinj rfl).toContinuousLinearEquiv
      (ContinuousLinearMap.ext fun _ => rfl)
  rw [velH_congr (heqz _ hyU),
    velH_comp (hA.isAK p) (hF.lag β p) (fun _ hx => nf_mem_target hx) hU hτ hmaps hdet hyU,
    diffeoRep_chart hx]

/-! ### The transport equation along a curve -/

section transport

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]

omit [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N] in
/-- The chart reading of `s ↦ ψ_s (χ_s x)` is differentiable within `[0, T]` if `s ↦ χ_s x` is differentiable. -/
theorem exists_hasDerivWithinAt_psi_curveAK
    (hψ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, 𝔼) ∞ (fun q : ℝ × M => ψ q.1 q.2)
      (Icc 0 T ×ˢ univ))
    {χ : ℝ → M → M} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {x : M}
    (hχ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼) (fun s => χ s x) t)
    {β : M} (hβ : ψ t (χ t x) ∈ (chart 𝔼 β).source) :
    ∃ d : 𝔼, HasDerivWithinAt (fun s => chart 𝔼 β (ψ s (χ s x))) d (Icc 0 T) t := by
  have hs : χ t x ∈ (chartAt 𝔼 (χ t x)).source := mem_chart_source 𝔼 (χ t x)
  have hch := (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, 𝔼)) hs).hasMFDerivAt
  have hcomp := hch.comp t hχ.hasMFDerivAt
  have hfd : HasFDerivAt (fun s => chart 𝔼 (χ t x) (χ s x)) (_ : ℝ →L[ℝ] 𝔼) t :=
    hasMFDerivAt_iff_hasFDerivAt.mp hcomp
  have hd := hfd.hasDerivAt
  have hc := (hasDerivAt_id t).prodMk hd
  have hN : {s | χ s x ∈ (chart 𝔼 (χ t x)).source} ∈ 𝓝 t :=
    hχ.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓘(ℝ, 𝔼)) (χ t x)).mem_nhds (mem_extChartAt_source _))
  have hzt : chart 𝔼 (χ t x) (χ t x) ∈ (chart 𝔼 (χ t x)).target :=
    (chart 𝔼 (χ t x)).map_source (mem_extChartAt_source _)
  have hβz : ψ t ((chart 𝔼 (χ t x)).symm (chart 𝔼 (χ t x) (χ t x))) ∈ (chart 𝔼 β).source := by
    rw [(chart 𝔼 (χ t x)).left_inv (mem_extChartAt_source _)]
    exact hβ
  have hP := contDiffWithinAt_psiRepAK hψ (α := χ t x) (β := β) ht hzt hβz
  have hPd := (hP.differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hm : MapsTo (fun s => (s, chart 𝔼 (χ t x) (χ s x)))
      (Icc 0 T ∩ {s | χ s x ∈ (chart 𝔼 (χ t x)).source}) (Icc 0 T ×ˢ (chart 𝔼 (χ t x)).target) :=
    fun s hs => ⟨hs.1, (chart 𝔼 (χ t x)).map_source hs.2⟩
  have h1 := HasFDerivWithinAt.comp_hasDerivWithinAt
    (f := fun s => (s, chart 𝔼 (χ t x) (χ s x))) t hPd
    (hc.hasDerivWithinAt (s := Icc 0 T ∩ {s | χ s x ∈ (chart 𝔼 (χ t x)).source})) hm
  have h2 := h1.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hN))
  have hev : (fun s => chart 𝔼 β (ψ s (χ s x))) =ᶠ[𝓝[Icc 0 T] t]
      psiRepAK ψ (χ t x) β ∘ fun s => (s, chart 𝔼 (χ t x) (χ s x)) := by
    filter_upwards [nhdsWithin_le_nhds hN] with s hs
    simp only [psiRepAK, Function.comp_apply]
    rw [(chart 𝔼 (χ t x)).left_inv hs]
  exact ⟨_, h2.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin ht)⟩

/-- **The transport equation** `∂ₜψ + Dψ(X) = 0`, `X = tanFieldAK`, along a curve of the field: the chart
readings of `s ↦ ψ_s (χ_s x)` have zero derivative.

Differentiate `Φ_s (ψ_s (χ_s x)) = G_s (χ_s x)`: the right side moves by `velH(G_t)` (`hasDerivWithinAt_reparamAK`),
the left by `velH(Φ_t) + DX_Φ(∂ₜ(ψ_s (χ_s x)))`; `velH(G_t) = velH(Φ_t)` at the corresponding point
(`velH_chartMap_comp_local`), and `DX_Φ` is injective. -/
theorem hasDerivWithinAt_chart_psi_chiAK (hA : IsAKMfd A) (hT : 0 < T)
    (hG : IsNormalFamilyAK (n := n) A T G) (hΦ : IsFlowAK (n := n) A T Φ)
    (hψ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, 𝔼) ∞ (fun q : ℝ × M => ψ q.1 q.2)
      (Icc 0 T ×ˢ univ))
    (hGψ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M, Φ t (ψ t x) = G t x)
    {χ : ℝ → M → M} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {x : M}
    (hχ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼) (fun s => χ s x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (tanFieldAK (n := n) A T G t (χ t x))))
    {β : M} (hβ : ψ t (χ t x) ∈ (chart 𝔼 β).source) :
    HasDerivWithinAt (fun s => chart 𝔼 β (ψ s (χ s x))) 0 (Icc 0 T) t := by
  obtain ⟨d, hd⟩ := exists_hasDerivWithinAt_psi_curveAK hψ ht hχ.mdifferentiableAt hβ
  suffices hd0 : d = 0 by
    rw [hd0] at hd
    exact hd
  have hGt : G t = Φ t ∘ ψ t := funext fun y => (hGψ t ht y).symm
  obtain ⟨p, hpdef⟩ : ∃ p : N, p = G t (χ t x) := ⟨_, rfl⟩
  have hp : G t (χ t x) ∈ (chart 𝕍 p).source := by
    rw [hpdef]
    exact mem_extChartAt_source (I := 𝓘(ℝ, 𝕍)) _
  have hp' : Φ t (ψ t (χ t x)) ∈ (chart 𝕍 p).source := by
    rw [hGψ t ht]
    exact hp
  have hy0 : chart 𝔼 β (ψ t (χ t x)) ∈ chartDomF (n := n) (ι := ι) (Φ t) β p := nf_mem_chartDomF hβ hp'
  have hUD := uniqueDiffOn_Icc hT t ht
  -- neighbourhoods
  have hu : ContinuousWithinAt (fun s => ψ s (χ s x)) (Icc 0 T) t := by
    have h1 : ContinuousWithinAt (fun q : ℝ × M => ψ q.1 q.2) (Icc 0 T ×ˢ univ) (t, χ t x) :=
      (hψ (t, χ t x) ⟨ht, mem_univ _⟩).continuousWithinAt
    have h2 : ContinuousWithinAt (fun r => ((r, χ r x) : ℝ × M)) (Icc 0 T) t :=
      (continuousAt_id.prodMk hχ.continuousAt).continuousWithinAt
    exact ContinuousWithinAt.comp (g := fun q : ℝ × M => ψ q.1 q.2)
      (f := fun r => ((r, χ r x) : ℝ × M)) h1 h2 (fun r hr => ⟨hr, mem_univ _⟩)
  have N1 : {s | ψ s (χ s x) ∈ (chart 𝔼 β).source} ∈ 𝓝[Icc 0 T] t :=
    hu.preimage_mem_nhdsWithin ((isOpen_extChartAt_source (I := 𝓘(ℝ, 𝔼)) β).mem_nhds hβ)
  have N2 : {s | G s (χ s x) ∈ (chart 𝕍 p).source} ∈ 𝓝[Icc 0 T] t :=
    (nf_continuousWithinAt_curve hG.continuousOn ht hχ.continuousAt).preimage_mem_nhdsWithin
      ((isOpen_extChartAt_source (I := 𝓘(ℝ, 𝕍)) p).mem_nhds hp)
  -- the flow in the charts `β`, `p`
  obtain ⟨W, hW, hS⟩ := exists_open_flowDomAK (n := n) (ι := ι) hΦ.continuousOn β p
  have hq0 : (t, chart 𝔼 β (ψ t (χ t x))) ∈ flowDomAK (n := n) (ι := ι) T Φ β p := ⟨ht, hy0⟩
  have hF : HasFDerivWithinAt (flowRepAK (n := n) (ι := ι) Φ β p)
      (fderivWithin ℝ (flowRepAK (n := n) (ι := ι) Φ β p) (flowDomAK (n := n) (ι := ι) T Φ β p)
        (t, chart 𝔼 β (ψ t (χ t x)))) (flowDomAK (n := n) (ι := ι) T Φ β p)
      (t, chart 𝔼 β (ψ t (χ t x))) :=
    ((hΦ.smooth β p).differentiableOn (by simp) _ hq0).hasFDerivWithinAt
  have hc : HasDerivWithinAt (fun s => (s, chart 𝔼 β (ψ s (χ s x)))) ((1 : ℝ), d) (Icc 0 T) t :=
    (hasDerivWithinAt_id t (Icc 0 T)).prodMk hd
  have hm : MapsTo (fun s => (s, chart 𝔼 β (ψ s (χ s x))))
      (Icc 0 T ∩ ({s | ψ s (χ s x) ∈ (chart 𝔼 β).source} ∩ {s | G s (χ s x) ∈ (chart 𝕍 p).source}))
      (flowDomAK (n := n) (ι := ι) T Φ β p) := by
    intro s hs
    refine ⟨hs.1, nf_mem_chartDomF hs.2.1 ?_⟩
    have h : G s (χ s x) ∈ (chart 𝕍 p).source := hs.2.2
    rw [← hGψ s hs.1] at h
    exact h
  have h1 := HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s => (s, chart 𝔼 β (ψ s (χ s x)))) t hF
    (hc.mono inter_subset_left) hm
  have h2 := h1.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (inter_mem N1 N2))
  have hev : (fun s => chart 𝕍 p (G s (χ s x))) =ᶠ[𝓝[Icc 0 T] t]
      flowRepAK (n := n) (ι := ι) Φ β p ∘ fun s => (s, chart 𝔼 β (ψ s (χ s x))) := by
    filter_upwards [self_mem_nhdsWithin, N1] with s hs hs1
    have hs1' : ψ s (χ s x) ∈ (chart 𝔼 β).source := hs1
    simp only [flowRepAK, Function.comp_apply]
    rw [(chart 𝔼 β).left_inv hs1', hGψ s hs]
  have hL := h2.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin ht)
  -- the family `G ∘ χ` moves by `velH`
  have hR := hasDerivWithinAt_reparamAK hA hT hG (χ := fun s x => χ s x) ht hχ
    (β := χ t x) (mem_extChartAt_source (I := 𝓘(ℝ, 𝔼)) (χ t x)) hp
  have heqD := (hL.derivWithin hUD).symm.trans (hR.derivWithin hUD)
  -- split the derivative of the flow
  have hsl : HasFDerivAt (chartMap (n := n) (ι := ι) (Φ t) β p)
      ((fderivWithin ℝ (flowRepAK (n := n) (ι := ι) Φ β p) (flowDomAK (n := n) (ι := ι) T Φ β p)
        (t, chart 𝔼 β (ψ t (χ t x)))).comp (ContinuousLinearMap.inr ℝ ℝ 𝔼))
      (chart 𝔼 β (ψ t (χ t x))) :=
    hasFDerivAt_slice_IW hW hS (hΦ.smooth β p) hq0
  have hsplit : ((1 : ℝ), d) = ((1 : ℝ), (0 : 𝔼)) + ((0 : ℝ), d) := by simp
  have hdtΦ : fderivWithin ℝ (flowRepAK (n := n) (ι := ι) Φ β p) (flowDomAK (n := n) (ι := ι) T Φ β p)
      (t, chart 𝔼 β (ψ t (χ t x))) ((1 : ℝ), (0 : 𝔼)) =
      velH (A.d p) (chartMap (n := n) (ι := ι) (Φ t) β p) (chart 𝔼 β (ψ t (χ t x))) := by
    rw [← derivWithin_eq_IW hT hW hS (hΦ.smooth β p) hq0]
    exact (hΦ.vel t ht β p _ hy0).derivWithin hUD
  have h0e : fderivWithin ℝ (flowRepAK (n := n) (ι := ι) Φ β p) (flowDomAK (n := n) (ι := ι) T Φ β p)
      (t, chart 𝔼 β (ψ t (χ t x))) ((0 : ℝ), d) =
      fderiv ℝ (chartMap (n := n) (ι := ι) (Φ t) β p) (chart 𝔼 β (ψ t (χ t x))) d := by
    rw [hsl.fderiv]
    rfl
  rw [hsplit, map_add, hdtΦ, h0e] at heqD
  -- invariance of the velocity
  have hlag : IsLagImmAK (n := n) A (Φ t ∘ ψ t) := by
    rw [← hGt]
    exact hG.lag t ht
  have hloc := velH_chartMap_comp_local hA (hΦ.lag t ht) (contMDiff_sliceAK hψ ht) hlag
    (α := χ t x) (β := β) (p := p) (x := χ t x) (mem_extChartAt_source (I := 𝓘(ℝ, 𝔼)) (χ t x)) hβ hp'
  rw [← hGt] at hloc
  rw [hloc] at heqD
  have h0 : fderiv ℝ (chartMap (n := n) (ι := ι) (Φ t) β p) (chart 𝔼 β (ψ t (χ t x))) d = 0 :=
    add_left_cancel (a := velH (A.d p) (chartMap (n := n) (ι := ι) (Φ t) β p) (chart 𝔼 β (ψ t (χ t x))))
      (by rw [add_zero]; exact heqD)
  exact ((hΦ.lag t ht).lag β p).inj _ hy0 (h0.trans (map_zero _).symm)

/-- **`ψ_t` is the inverse of the reparametrization `χ_t`**: `ψ_t ∘ χ_t = id` for every flow `χ` of the field
`tanFieldAK` starting at the identity. -/
theorem psi_comp_chiAK [T2Space M] (hA : IsAKMfd A) (hT : 0 < T)
    (hG : IsNormalFamilyAK (n := n) A T G) (hΦ : IsFlowAK (n := n) A T Φ)
    (hψ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, 𝔼) ∞ (fun q : ℝ × M => ψ q.1 q.2)
      (Icc 0 T ×ˢ univ))
    (hψ0 : ∀ x, ψ 0 x = x)
    (hGψ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M, Φ t (ψ t x) = G t x)
    {χ : ℝ → M → M} (hχ0 : ∀ x, χ 0 x = x)
    (hχ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼) (fun s => χ s x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (tanFieldAK (n := n) A T G t (χ t x))))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : M) : ψ t (χ t x) = x := by
  have hc : ContinuousOn (fun s => ψ s (χ s x)) (Icc 0 T) := by
    intro s hs
    have h1 : ContinuousWithinAt (fun q : ℝ × M => ψ q.1 q.2) (Icc 0 T ×ˢ univ) (s, χ s x) :=
      (hψ (s, χ s x) ⟨hs, mem_univ _⟩).continuousWithinAt
    have h2 : ContinuousWithinAt (fun r => ((r, χ r x) : ℝ × M)) (Icc 0 T) s :=
      (continuousAt_id.prodMk (hχ s hs x).continuousAt).continuousWithinAt
    exact ContinuousWithinAt.comp (g := fun q : ℝ × M => ψ q.1 q.2)
      (f := fun r => ((r, χ r x) : ℝ × M)) h1 h2 (fun r hr => ⟨hr, mem_univ _⟩)
  have h := eq_of_chart_hasDerivWithinAt_zeroAK hc (fun s hs β hβ =>
    hasDerivWithinAt_chart_psi_chiAK hA hT hG hΦ hψ hGψ hs (hχ s hs x) hβ) t ht
  have h' : ψ t (χ t x) = ψ 0 (χ 0 x) := h
  rw [h', hχ0, hψ0]

/-- **A flow that is a reparametrization of a normal family `G` is `G ∘ χ`**, `χ` the flow of `tanFieldAK`. -/
theorem flow_eq_reparamAK [T2Space M] (hA : IsAKMfd A) (hT : 0 < T)
    (hG : IsNormalFamilyAK (n := n) A T G) (hΦ : IsFlowAK (n := n) A T Φ)
    (hψ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, 𝔼) ∞ (fun q : ℝ × M => ψ q.1 q.2)
      (Icc 0 T ×ˢ univ))
    (hψ0 : ∀ x, ψ 0 x = x)
    (hGψ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M, Φ t (ψ t x) = G t x)
    {χ : ℝ → M → M} (hχ0 : ∀ x, χ 0 x = x)
    (hχ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼) (fun s => χ s x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (tanFieldAK (n := n) A T G t (χ t x))))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : M) :
    Φ t x = G t (χ t x) := by
  rw [← hGψ t ht (χ t x), psi_comp_chiAK hA hT hG hΦ hψ hψ0 hGψ hχ0 hχ ht x]

/-- **Existence of the reparametrization flow**: the flow `χ` of `tanFieldAK`, with `χ 0 = id`. -/
theorem exists_chiAK [CompactSpace M] [T2Space M] (hA : IsAKMfd A) (hT : 0 < T)
    (hG : IsNormalFamilyAK (n := n) A T G) :
    ∃ χ : ℝ → M → M, (∀ x, χ 0 x = x) ∧
      ∀ t ∈ Icc (0 : ℝ) T, ∀ x, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼) (fun s => χ s x) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (tanFieldAK (n := n) A T G t (χ t x))) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- in dimension `0` every tangent vector vanishes
    refine ⟨fun _ x => x, fun x => rfl, fun t ht x => ?_⟩
    have h0 : ∀ c : 𝔼, c = 0 := fun c => by
      ext i
      exact absurd i.2 (by omega)
    have hv : tanFieldAK (n := n) A T G t x = 0 := h0 _
    have h := hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, 𝔼)) x t
    have hz : (1 : ℝ →L[ℝ] ℝ).smulRight (tanFieldAK (n := n) A T G t x) = 0 := by
      rw [hv]
      ext
      simp
    rw [hz]
    exact h
  · have : NeZero (Module.finrank ℝ 𝔼) := ⟨by rw [finrank_euclideanSpace_fin]; exact hn.ne'⟩
    obtain ⟨Y, hYsm, hYeq⟩ := DifferentialGeometry.Analysis.ODE.seeley_time_extend (I := 𝓘(ℝ, 𝔼))
      (tanFieldAK (n := n) A T G) T hT (contMDiffOn_tanFieldAK hA hT hG)
    obtain ⟨χ, h0, -, -, hode⟩ := exists_reparam_flow Y hYsm hT.le
    refine ⟨fun t x => χ t x, h0, fun t ht x => ?_⟩
    have h := hode t (Icc_subset_Ioo_reparam ht) x
    rwa [hYeq t ht] at h

/-- **Uniqueness of the flow up to reparametrization.** Two flows `Φ₁`, `Φ₂` that are reparametrizations
(`Φᵢ_t ∘ ψᵢ_t = G_t`, `ψᵢ` jointly smooth with `ψᵢ 0 = id`) of the same normal family `G` coincide on `[0, T]`. -/
theorem flow_unique_of_reparamAK [CompactSpace M] [T2Space M] (hA : IsAKMfd A) (hT : 0 < T)
    (hG : IsNormalFamilyAK (n := n) A T G) {Φ₁ Φ₂ : ℝ → M → N}
    (hΦ₁ : IsFlowAK (n := n) A T Φ₁) (hΦ₂ : IsFlowAK (n := n) A T Φ₂) {ψ₁ ψ₂ : ℝ → M → M}
    (hψ₁ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, 𝔼) ∞ (fun q : ℝ × M => ψ₁ q.1 q.2)
      (Icc 0 T ×ˢ univ))
    (hψ₂ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, 𝔼) ∞ (fun q : ℝ × M => ψ₂ q.1 q.2)
      (Icc 0 T ×ˢ univ))
    (h₁0 : ∀ x, ψ₁ 0 x = x) (h₂0 : ∀ x, ψ₂ 0 x = x)
    (hG₁ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M, Φ₁ t (ψ₁ t x) = G t x)
    (hG₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M, Φ₂ t (ψ₂ t x) = G t x) :
    ∀ t ∈ Icc (0 : ℝ) T, Φ₁ t = Φ₂ t := by
  obtain ⟨χ, h0, hχ⟩ := exists_chiAK hA hT hG
  intro t ht
  funext x
  rw [flow_eq_reparamAK hA hT hG hΦ₁ hψ₁ h₁0 hG₁ h0 hχ ht x,
    flow_eq_reparamAK hA hT hG hΦ₂ hψ₂ h₂0 hG₂ h0 hχ ht x]

end transport

/-- info: 'CWFlow.AK.flow_unique_of_reparamAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flow_unique_of_reparamAK

end CWFlow.AK
