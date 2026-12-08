import CWFlow.Ham.IsotopyFieldSmooth
import CWFlow.Ham.UniqueBridge
import CWFlow.AK.NormalFlowAK

/-!
# The reparametrized flow is an integral curve of the Hamiltonian field (P15c)

* `velH_add_hcRepAK_eq_hamV` (step (a)): along a flow `Φ` with `f t ∘ Φ t = potAtAK A Φ t`, in the charts `β`, `p`,
  `velH + DX(hcRepAK) = hamV (A.d p) (f t ∘ (chart p)⁻¹) (X y)`, `X = chartMap (Φ t) β p`.
* `hasDerivWithinAt_reparamHam`: along a curve `σ_s x` with velocity `hamTanAK`, `Φ_s (σ_s x)` read in the chart `p`
  moves with `velH + DX(hcRepAK)`.
* `hasMFDerivWithinAt_hamCurve`: hence `s ↦ Φ s (σ s x)` has velocity `hamFieldAK A f t` within `[0, T]`.
-/

open Set Filter Bundle
open scoped ContDiff Matrix Topology Manifold

noncomputable section

set_option linter.unusedSectionVars false

namespace CWFlow.Ham

open CWFlow CWFlow.AK

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N] {A : AKMfd ι N} {f : ℝ → N → ℝ} {Φ : ℝ → M → N} {T : ℝ}

/-- **Step (a)**: `velH + DX(c) = J∇f` along the flow, where `c` is the tangential coefficient of `J∇f`. -/
theorem velH_add_hcRepAK_eq_hamV (hA : IsAKMfd A) (hdim : Fintype.card ι = n + n)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ ι)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × N => f q.1 q.2))
    (hΦ : IsFlowAK (n := n) A T Φ)
    (hfΦ : ∀ t ∈ Icc 0 T, ∀ x, f t (Φ t x) = potAtAK (n := n) A Φ t x)
    {t : ℝ} (ht : t ∈ Icc 0 T) {β : M} {p : N} {y : 𝔼} (hy : y ∈ chartDomF (n := n) (ι := ι) (Φ t) β p) :
    velH (A.d p) (chartMap (n := n) (ι := ι) (Φ t) β p) y +
        fderiv ℝ (chartMap (n := n) (ι := ι) (Φ t) β p) y (hcRepAK (n := n) A f Φ β p (t, y)) =
      hamV (A.d p) (fun z => f t ((chart 𝕍 p).symm z)) (chartMap (n := n) (ι := ι) (Φ t) β p y) := by
  have hft : ContMDiff 𝓘(ℝ, 𝕍) 𝓘(ℝ, ℝ) ∞ (f t) :=
    hf.comp (contMDiff_const.prodMk contMDiff_id :
      ContMDiff 𝓘(ℝ, 𝕍) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝕍)) ∞ fun x : N => ((t, x) : ℝ × N))
  have hev : (fun y' => f t ((chart 𝕍 p).symm (chartMap (n := n) (ι := ι) (Φ t) β p y'))) =ᶠ[𝓝 y]
      potH (A.d p) (chartMap (n := n) (ι := ι) (Φ t) β p) := by
    filter_upwards [(hΦ.lag t ht).lag β p |>.isOpen.mem_nhds hy] with y' hy'
    rw [nf_symm_chartMap hy', hfΦ t ht, potAtAK_chart hA hΦ ht hy']
  exact (hamV_chart_eq_velH_add hA (hΦ.lag t ht) hft hy hdim hev.fderiv_eq).symm

/-- Along a curve `s ↦ σ s x` with velocity `hamTanAK`, `Φ_s (σ_s x)` read in the chart `p` moves with
`velH + DX(hcRepAK)` (the chain rule, as in `hasDerivWithinAt_reparamAK`). -/
theorem hasDerivWithinAt_reparamHam (hA : IsAKMfd A) (hT : 0 < T)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ ι)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × N => f q.1 q.2))
    (hΦ : IsFlowAK (n := n) A T Φ) {σ : ℝ → M → M} {t : ℝ} (ht : t ∈ Icc 0 T) {x : M}
    (hσ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼) (fun s => σ s x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (hamTanAK (n := n) A f Φ t (σ t x))))
    {β : M} (hβ : σ t x ∈ (chart 𝔼 β).source) {p : N} (hp : Φ t (σ t x) ∈ (chart 𝕍 p).source) :
    HasDerivWithinAt (fun s => chart 𝕍 p (Φ s (σ s x)))
      (velH (A.d p) (chartMap (n := n) (ι := ι) (Φ t) β p) (chart 𝔼 β (σ t x)) +
        fderiv ℝ (chartMap (n := n) (ι := ι) (Φ t) β p) (chart 𝔼 β (σ t x))
          (hcRepAK (n := n) A f Φ β p (t, chart 𝔼 β (σ t x)))) (Icc 0 T) t := by
  have hs : σ t x ∈ (chartAt 𝔼 β).source := by
    have h := hβ
    rwa [extChartAt_source] at h
  have hch := (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, 𝔼)) hs).hasMFDerivAt
  have hcomp := hch.comp t hσ
  have hfd : HasFDerivAt (fun s => chart 𝔼 β (σ s x)) (_ : ℝ →L[ℝ] 𝔼) t :=
    hasMFDerivAt_iff_hasFDerivAt.mp hcomp
  have hread := trivAt_hamTanAK hA hf (hΦ.lag t ht) hβ hp
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hs] at hread
  have hd : HasDerivAt (fun s => chart 𝔼 β (σ s x)) (hcRepAK (n := n) A f Φ β p (t, chart 𝔼 β (σ t x))) t := by
    refine hfd.hasDerivAt.congr_deriv ?_
    rw [← hread]
    exact congrArg _ (one_smul ℝ _)
  have hc : HasDerivAt (fun s => (s, chart 𝔼 β (σ s x)))
      ((1 : ℝ), hcRepAK (n := n) A f Φ β p (t, chart 𝔼 β (σ t x))) t := (hasDerivAt_id t).prodMk hd
  obtain ⟨W, hW, hS⟩ := exists_open_flowDomAK (n := n) (ι := ι) hΦ.continuousOn β p
  have hy0 : chart 𝔼 β (σ t x) ∈ chartDomF (n := n) (ι := ι) (Φ t) β p := nf_mem_chartDomF hβ hp
  have hq0 : (t, chart 𝔼 β (σ t x)) ∈ flowDomAK (n := n) (ι := ι) T Φ β p := ⟨ht, hy0⟩
  have hF : HasFDerivWithinAt (flowRepAK (n := n) (ι := ι) Φ β p)
      (fderivWithin ℝ (flowRepAK (n := n) (ι := ι) Φ β p) (flowDomAK (n := n) (ι := ι) T Φ β p)
        (t, chart 𝔼 β (σ t x))) (flowDomAK (n := n) (ι := ι) T Φ β p) (t, chart 𝔼 β (σ t x)) :=
    ((hΦ.smooth β p).differentiableOn (by simp) _ hq0).hasFDerivWithinAt
  have hN1 : {s | σ s x ∈ (chart 𝔼 β).source} ∈ 𝓝 t :=
    hσ.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source (I := 𝓘(ℝ, 𝔼)) β).mem_nhds hβ)
  have hN2 : {s | Φ s (σ s x) ∈ (chart 𝕍 p).source} ∈ 𝓝[Icc 0 T] t :=
    (nf_continuousWithinAt_curve hΦ.continuousOn ht hσ.continuousAt).preimage_mem_nhdsWithin
      ((isOpen_extChartAt_source (I := 𝓘(ℝ, 𝕍)) p).mem_nhds hp)
  have hm : MapsTo (fun s => (s, chart 𝔼 β (σ s x)))
      (Icc 0 T ∩ ({s | σ s x ∈ (chart 𝔼 β).source} ∩ {s | Φ s (σ s x) ∈ (chart 𝕍 p).source}))
      (flowDomAK (n := n) (ι := ι) T Φ β p) := fun s hs => ⟨hs.1, nf_mem_chartDomF hs.2.1 hs.2.2⟩
  have h1 := HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s => (s, chart 𝔼 β (σ s x))) t hF
    (hc.hasDerivWithinAt
      (s := Icc 0 T ∩ ({s | σ s x ∈ (chart 𝔼 β).source} ∩ {s | Φ s (σ s x) ∈ (chart 𝕍 p).source}))) hm
  have h2 := h1.mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (inter_mem (nhdsWithin_le_nhds hN1) hN2))
  have hev : (fun s => chart 𝕍 p (Φ s (σ s x))) =ᶠ[𝓝[Icc 0 T] t]
      flowRepAK (n := n) (ι := ι) Φ β p ∘ fun s => (s, chart 𝔼 β (σ s x)) := by
    filter_upwards [nhdsWithin_le_nhds hN1] with s hs
    have hs' : σ s x ∈ (chart 𝔼 β).source := hs
    simp only [flowRepAK, Function.comp_apply]
    rw [(chart 𝔼 β).left_inv hs']
  refine (h2.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin ht)).congr_deriv ?_
  have hsl : HasFDerivAt (chartMap (n := n) (ι := ι) (Φ t) β p)
      ((fderivWithin ℝ (flowRepAK (n := n) (ι := ι) Φ β p) (flowDomAK (n := n) (ι := ι) T Φ β p)
        (t, chart 𝔼 β (σ t x))).comp (ContinuousLinearMap.inr ℝ ℝ 𝔼)) (chart 𝔼 β (σ t x)) :=
    hasFDerivAt_slice_IW hW hS (hΦ.smooth β p) hq0
  have hsplit : ((1 : ℝ), hcRepAK (n := n) A f Φ β p (t, chart 𝔼 β (σ t x))) =
      ((1 : ℝ), (0 : 𝔼)) + ((0 : ℝ), hcRepAK (n := n) A f Φ β p (t, chart 𝔼 β (σ t x))) := by simp
  rw [hsplit, map_add, ← derivWithin_eq_IW hT hW hS (hΦ.smooth β p) hq0]
  have h0e : fderivWithin ℝ (flowRepAK (n := n) (ι := ι) Φ β p) (flowDomAK (n := n) (ι := ι) T Φ β p)
      (t, chart 𝔼 β (σ t x)) ((0 : ℝ), hcRepAK (n := n) A f Φ β p (t, chart 𝔼 β (σ t x))) =
      fderiv ℝ (chartMap (n := n) (ι := ι) (Φ t) β p) (chart 𝔼 β (σ t x))
        (hcRepAK (n := n) A f Φ β p (t, chart 𝔼 β (σ t x))) := by
    rw [hsl.fderiv]
    rfl
  rw [h0e, (hΦ.vel t ht β p _ hy0).derivWithin (uniqueDiffOn_Icc hT t ht)]

/-- **The reparametrized flow is an integral curve of the Hamiltonian field**: `s ↦ Φ s (σ s x)` has velocity
`hamFieldAK A f t` at `t ∈ [0, T]`, within `[0, T]`. -/
theorem hasMFDerivWithinAt_hamCurve (hA : IsAKMfd A) (hdim : Fintype.card ι = n + n) (hT : 0 < T)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ ι)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × N => f q.1 q.2))
    (hΦ : IsFlowAK (n := n) A T Φ)
    (hfΦ : ∀ t ∈ Icc 0 T, ∀ x, f t (Φ t x) = potAtAK (n := n) A Φ t x)
    {σ : ℝ → M → M} {t : ℝ} (ht : t ∈ Icc 0 T) {x : M}
    (hσ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼) (fun s => σ s x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (hamTanAK (n := n) A f Φ t (σ t x)))) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝕍) (fun s => Φ s (σ s x)) (Icc 0 T) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (hamFieldAK A f t (Φ t (σ t x)))) := by
  have hβ : σ t x ∈ (chart 𝔼 (σ t x)).source := mem_extChartAt_source (I := 𝓘(ℝ, 𝔼)) _
  have hp : Φ t (σ t x) ∈ (chart 𝕍 (Φ t (σ t x))).source := mem_extChartAt_source (I := 𝓘(ℝ, 𝕍)) _
  have h := hasDerivWithinAt_reparamHam hA hT hf hΦ ht hσ hβ hp
  have hy0 : chart 𝔼 (σ t x) (σ t x) ∈ chartDomF (n := n) (ι := ι) (Φ t) (σ t x) (Φ t (σ t x)) :=
    nf_mem_chartDomF hβ hp
  rw [velH_add_hcRepAK_eq_hamV hA hdim hf hΦ hfΦ ht hy0] at h
  have hcen : chartMap (n := n) (ι := ι) (Φ t) (σ t x) (Φ t (σ t x)) (chart 𝔼 (σ t x) (σ t x)) =
      chart 𝕍 (Φ t (σ t x)) (Φ t (σ t x)) := by
    simp only [chartMap, Function.comp_apply]
    rw [(chart 𝔼 (σ t x)).left_inv hβ]
  rw [hcen] at h
  exact hasMFDerivWithinAt_of_chart (fun s => Φ s (σ s x)) (Icc 0 T) t _
    (nf_continuousWithinAt_curve hΦ.continuousOn ht hσ.continuousAt) h

end CWFlow.Ham
