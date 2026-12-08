import CWFlow.Ham.IsotopyPot

/-!
# The tangential part of the Hamiltonian field along a family (P15c)

For a family `Φ` of Lagrangian immersions `M → N` and the Hamiltonian field `J∇f_t` of `N`:

* `hcRepAK A f Φ α p (t, y) = tanCoef (A.d p) X y (hamV (A.d p) (f t ∘ (chart p)⁻¹) (X y))`, `X = chartMap (Φ t) α p`:
  the tangential coefficient of the Hamiltonian field along `Φ_t`, read in the charts `α`, `p`.
* `hamTanAK A f Φ t x`: the tangent vector at `x ∈ M` given by `hcRepAK` in the charts at `x` and `Φ t x`.
* `hamV_transition_pt`: `hamV` is natural under the changes of chart of `N`, at any point of the overlap.
* `hcRepAK_chart`: independence of the chart of `N`; `hcRepAK_transition`: transforms as a tangent vector under
  the changes of chart of `M`; `trivAt_hamTanAK`: `hamTanAK` read in any chart `α` is `hcRepAK`.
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
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N] {A : AKMfd ι N} {f : ℝ → N → ℝ} {Φ : ℝ → M → N}

/-- The tangential coefficient of the Hamiltonian field along `Φ_t`, read in the charts `α` and `p`. -/
def hcRepAK (A : AKMfd ι N) (f : ℝ → N → ℝ) (Φ : ℝ → M → N) (α : M) (p : N) (q : ℝ × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  tanCoef (A.d p) (chartMap (n := n) (ι := ι) (Φ q.1) α p) q.2
    (hamV (A.d p) (fun z => f q.1 ((chart 𝕍 p).symm z)) (chartMap (n := n) (ι := ι) (Φ q.1) α p q.2))

/-- The tangential part of the Hamiltonian field along `Φ_t`, at `x ∈ M`. -/
def hamTanAK (A : AKMfd ι N) (f : ℝ → N → ℝ) (Φ : ℝ → M → N) (t : ℝ) (x : M) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x :=
  (show EuclideanSpace ℝ (Fin n) from hcRepAK (n := n) A f Φ x (Φ t x) (t, chart 𝔼 x x))

/-- **Naturality of `hamV` under the changes of chart of `N`**, at any point of the overlap. -/
theorem hamV_transition_pt (hA : IsAKMfd A)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ ι)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × N => f q.1 q.2))
    (t : ℝ) {p q : N} {z : 𝕍} (hz : z ∈ overlap 𝕍 p q) :
    fderiv ℝ (transition 𝕍 p q) z (hamV (A.d p) (fun w => f t ((chart 𝕍 p).symm w)) z) =
      hamV (A.d q) (fun w => f t ((chart 𝕍 q).symm w)) (transition 𝕍 p q z) := by
  have hTz : transition 𝕍 p q z ∈ (chart 𝕍 q).target := mapsTo_transition (E := 𝕍) p q hz
  have hτd : DifferentiableAt ℝ (transition 𝕍 p q) z :=
    ((contDiffOn_transition (E := 𝕍) p q).contDiffAt
      ((isOpen_overlap (E := 𝕍) p q).mem_nhds hz)).differentiableAt (by simp)
  obtain ⟨e, he⟩ := exists_equiv_fderiv_transition (E := 𝕍) hz
  have hpq := hA.compat p q z hz
  have hF'd : DifferentiableAt ℝ (fun w => f t ((chart 𝕍 q).symm w)) (transition 𝕍 p q z) :=
    ((contDiffOn_chartRead_t hf t q).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, 𝕍)) q).mem_nhds hTz)).differentiableAt (by simp)
  have hev : (fun w => f t ((chart 𝕍 p).symm w)) =ᶠ[𝓝 z]
      (fun w => f t ((chart 𝕍 q).symm w)) ∘ transition 𝕍 p q := by
    filter_upwards [(isOpen_overlap (E := 𝕍) p q).mem_nhds hz] with w hw
    have hw' : (chart 𝕍 p).symm w ∈ (chart 𝕍 q).source := hw.2
    simp only [Function.comp_apply, transition]
    rw [(chart 𝕍 q).left_inv hw']
  have hF : fderiv ℝ (fun w => f t ((chart 𝕍 p).symm w)) z =
      (fderiv ℝ (fun w => f t ((chart 𝕍 q).symm w)) (transition 𝕍 p q z)).comp
        (fderiv ℝ (transition 𝕍 p q) z) := by
    rw [hev.fderiv_eq]
    exact fderiv_comp _ hF'd hτd
  exact hamV_target_pt hpq.1 hpq.2.1
    (isUnit_iff_ne_zero.2 ((hA.isAK q).h_pos _ hTz).det_pos.ne') (cd_jacW_inv e he) hF

/-- **Independence of the chart of `N`.** -/
theorem hcRepAK_chart (hA : IsAKMfd A)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ ι)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × N => f q.1 q.2))
    {t : ℝ} (hF : IsLagImmAK (n := n) A (Φ t)) {α : M} {p q : N} {y : 𝔼}
    (hp : y ∈ chartDomF (n := n) (ι := ι) (Φ t) α p) (hq : y ∈ chartDomF (n := n) (ι := ι) (Φ t) α q) :
    hcRepAK (n := n) A f Φ α p (t, y) = hcRepAK (n := n) A f Φ α q (t, y) := by
  have hΩ : IsOpen (chartDomF (n := n) (ι := ι) (Φ t) α p ∩ chartDomF (n := n) (ι := ι) (Φ t) α q) :=
    (hF.lag α p).isOpen.inter (hF.lag α q).isOpen
  have hXO : ∀ z ∈ chartDomF (n := n) (ι := ι) (Φ t) α p ∩ chartDomF (n := n) (ι := ι) (Φ t) α q,
      chartMap (n := n) (ι := ι) (Φ t) α p z ∈ overlap 𝕍 p q := fun z hz =>
    ⟨nf_mem_target hz.1, by rw [mem_preimage, nf_symm_chartMap hz.1]; exact hz.2.2⟩
  have heq : chartMap (n := n) (ι := ι) (Φ t) α q =ᶠ[𝓝 y]
      transition 𝕍 p q ∘ chartMap (n := n) (ι := ι) (Φ t) α p := by
    filter_upwards [hΩ.mem_nhds ⟨hp, hq⟩] with z hz
    show chart 𝕍 q (Φ t ((chart 𝔼 α).symm z)) =
      chart 𝕍 q ((chart 𝕍 p).symm (chartMap (n := n) (ι := ι) (Φ t) α p z))
    rw [nf_symm_chartMap hz.1]
  have hxy : transition 𝕍 p q (chartMap (n := n) (ι := ι) (Φ t) α p y) =
      chartMap (n := n) (ι := ι) (Φ t) α q y := heq.eq_of_nhds.symm
  have hu := hamV_transition_pt hA hf t (hXO y ⟨hp, hq⟩)
  rw [hxy] at hu
  unfold hcRepAK
  dsimp only
  rw [tanCoef_congr heq, ← hu]
  exact (tanCoef_target (isOpen_overlap (E := 𝕍) p q) (contDiffOn_transition (E := 𝕍) p q) (hA.compat p q) hΩ
    ((hF.lag α p).smooth.mono inter_subset_left) hXO ⟨hp, hq⟩ _).symm

/-- **`hcRepAK` transforms as a tangent vector** under the changes of chart of `M`. -/
theorem hcRepAK_transition {t : ℝ} (hF : IsLagImmAK (n := n) A (Φ t)) {α β x : M} {p : N}
    (hα : x ∈ (chart 𝔼 α).source) (hβ : x ∈ (chart 𝔼 β).source) (hp : Φ t x ∈ (chart 𝕍 p).source) :
    fderiv ℝ (transition 𝔼 α β) (chart 𝔼 α x) (hcRepAK (n := n) A f Φ α p (t, chart 𝔼 α x)) =
      hcRepAK (n := n) A f Φ β p (t, chart 𝔼 β x) := by
  have hyα : chart 𝔼 α x ∈ overlap 𝔼 α β := by
    refine ⟨(chart 𝔼 α).map_source hα, ?_⟩
    rw [mem_preimage, (chart 𝔼 α).left_inv hα]
    exact hβ
  have hτ : transition 𝔼 α β (chart 𝔼 α x) = chart 𝔼 β x := by
    simp only [transition, Function.comp_apply]
    rw [(chart 𝔼 α).left_inv hα]
  have hyβ : chart 𝔼 β x ∈ chartDomF (n := n) (ι := ι) (Φ t) β p := nf_mem_chartDomF hβ hp
  have hu : chartMap (n := n) (ι := ι) (Φ t) α p (chart 𝔼 α x) =
      chartMap (n := n) (ι := ι) (Φ t) β p (chart 𝔼 β x) := by
    simp only [chartMap, Function.comp_apply]
    rw [(chart 𝔼 α).left_inv hα, (chart 𝔼 β).left_inv hβ]
  have heq : chartMap (n := n) (ι := ι) (Φ t) α p =ᶠ[𝓝 (chart 𝔼 α x)]
      chartMap (n := n) (ι := ι) (Φ t) β p ∘ transition 𝔼 α β := by
    filter_upwards [(isOpen_overlap (E := 𝔼) α β).mem_nhds hyα] with z hz
    have hz' : (chart 𝔼 α).symm z ∈ (chart 𝔼 β).source := hz.2
    simp only [chartMap, transition, Function.comp_apply]
    rw [(chart 𝔼 β).left_inv hz']
  have hXd : DifferentiableAt ℝ (chartMap (n := n) (ι := ι) (Φ t) β p) (transition 𝔼 α β (chart 𝔼 α x)) := by
    rw [hτ]
    exact ((hF.lag β p).smooth.contDiffAt ((hF.lag β p).isOpen.mem_nhds hyβ)).differentiableAt (by simp)
  have hτd : DifferentiableAt ℝ (transition 𝔼 α β) (chart 𝔼 α x) :=
    ((contDiffOn_transition (E := 𝔼) α β).contDiffAt
      ((isOpen_overlap (E := 𝔼) α β).mem_nhds hyα)).differentiableAt (by simp)
  obtain ⟨e, he⟩ := exists_equiv_fderiv_transition (E := 𝔼) hyα
  have hdet : IsUnit (jacW (transition 𝔼 α β) (chart 𝔼 α x)).det := by
    rw [iv_det_jac]
    exact isUnit_iff_ne_zero.2 (cd_det_ne_zero e he)
  unfold hcRepAK
  dsimp only
  rw [tanCoef_congr heq, tanCoef_comp hXd hτd hdet, hτ, hu]

/-- `hamTanAK` read in any chart `α` of `M` (and any chart `p` of `N` at `Φ t x`) is `hcRepAK`. -/
theorem trivAt_hamTanAK (hA : IsAKMfd A)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ ι)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × N => f q.1 q.2))
    {t : ℝ} (hF : IsLagImmAK (n := n) A (Φ t)) {α x : M} {p : N} (hα : x ∈ (chart 𝔼 α).source)
    (hp : Φ t x ∈ (chart 𝕍 p).source) :
    (trivializationAt 𝔼 (TangentSpace 𝓘(ℝ, 𝔼)) α).continuousLinearMapAt ℝ x (hamTanAK (n := n) A f Φ t x) =
      hcRepAK (n := n) A f Φ α p (t, chart 𝔼 α x) := by
  have hs : x ∈ (chartAt 𝔼 α).source := by rwa [extChartAt_source] at hα
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hs,
    tangentBundleCore_coordChange_achart, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  exact (hcRepAK_transition hF (mem_extChartAt_source (I := 𝓘(ℝ, 𝔼)) x) hα
    (mem_extChartAt_source (I := 𝓘(ℝ, 𝕍)) (Φ t x))).trans
    (hcRepAK_chart hA hf hF (nf_mem_chartDomF hα (mem_extChartAt_source (I := 𝓘(ℝ, 𝕍)) (Φ t x)))
      (nf_mem_chartDomF hα hp))

end CWFlow.Ham
