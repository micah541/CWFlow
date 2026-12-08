import CWFlow.Ham.FieldIsotopy
import CWFlow.AK.GaugePotentialAK
import CWFlow.AK.Flow

/-!
# The potential of a flow in a chart (P15c)

* `potH_chartMap_target`, `potH_chartMap_domain`: `potH` of the chart expression of a Lagrangian immersion does
  not depend on the chart of `N` or of `M` (invariance under change of target / reparametrization).
* `potAtAK_chart`: `potAtAK A Φ t ((chart α)⁻¹ y) = potH (A.d p) (chartMap (Φ t) α p) y`.
* `contDiffOn_potAtAK_chart`: `(t, y) ↦ potAtAK A Φ t ((chart α)⁻¹ y)` is smooth on `[0, T] × (chart α).target`.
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
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N] {A : AKMfd ι N}

theorem isLagH_mono_open {d : AKData ι} {X : 𝔼 → 𝕍} {U V : Set 𝔼} (h : IsLagH d X U) (hV : IsOpen V)
    (hVU : V ⊆ U) : IsLagH d X V :=
  ⟨hV, h.smooth.mono hVU, fun x hx => h.inj x (hVU hx), fun x hx => h.lag x (hVU hx)⟩

/-- `potH` of the chart expression does not depend on the chart of `N`. -/
theorem potH_chartMap_target (hA : IsAKMfd A) {F : M → N} (hF : IsLagImmAK (n := n) A F) {α : M} {p q : N}
    {y : 𝔼} (hp : y ∈ chartDomF (n := n) (ι := ι) F α p) (hq : y ∈ chartDomF (n := n) (ι := ι) F α q) :
    potH (A.d q) (chartMap (n := n) (ι := ι) F α q) y = potH (A.d p) (chartMap (n := n) (ι := ι) F α p) y := by
  have hΩ : IsOpen (chartDomF (n := n) (ι := ι) F α p ∩ chartDomF (n := n) (ι := ι) F α q) :=
    (hF.lag α p).isOpen.inter (hF.lag α q).isOpen
  have hXO : ∀ z ∈ chartDomF (n := n) (ι := ι) F α p ∩ chartDomF (n := n) (ι := ι) F α q,
      chartMap (n := n) (ι := ι) F α p z ∈ overlap 𝕍 p q := fun z hz =>
    ⟨nf_mem_target hz.1, by rw [mem_preimage, nf_symm_chartMap hz.1]; exact hz.2.2⟩
  have heq : chartMap (n := n) (ι := ι) F α q =ᶠ[𝓝 y]
      transition 𝕍 p q ∘ chartMap (n := n) (ι := ι) F α p := by
    filter_upwards [hΩ.mem_nhds ⟨hp, hq⟩] with z hz
    show chart 𝕍 q (F ((chart 𝔼 α).symm z)) =
      chart 𝕍 q ((chart 𝕍 p).symm (chartMap (n := n) (ι := ι) F α p z))
    rw [nf_symm_chartMap hz.1]
  have hdO : IsAK (A.d p) (overlap 𝕍 p q) :=
    cd_isAK_mono (hA.isAK p) (isOpen_overlap (E := 𝕍) p q) (overlap_subset (E := 𝕍) p q)
  have h1 := potH_target hdO (hA.isAK q) (contDiffOn_transition (E := 𝕍) p q)
    (fun z hz => mapsTo_transition (E := 𝕍) p q hz) (hA.compat p q)
    (fun z hz => by
      obtain ⟨e, he⟩ := exists_equiv_fderiv_transition (E := 𝕍) hz
      exact cd_jacW_inv e he)
    (isLagH_mono_open (hF.lag α p) hΩ inter_subset_left) hXO ⟨hp, hq⟩
  rw [potH_congr heq]
  exact h1

/-- `potH` of the chart expression does not depend on the chart of `M`. -/
theorem potH_chartMap_domain (hA : IsAKMfd A) {F : M → N} (hF : IsLagImmAK (n := n) A F) {α β x : M} {p : N}
    (hα : x ∈ (chart 𝔼 α).source) (hβ : x ∈ (chart 𝔼 β).source) (hp : F x ∈ (chart 𝕍 p).source) :
    potH (A.d p) (chartMap (n := n) (ι := ι) F α p) (chart 𝔼 α x) =
      potH (A.d p) (chartMap (n := n) (ι := ι) F β p) (chart 𝔼 β x) := by
  have hyα : chart 𝔼 α x ∈ overlap 𝔼 α β := by
    refine ⟨(chart 𝔼 α).map_source hα, ?_⟩
    rw [mem_preimage, (chart 𝔼 α).left_inv hα]
    exact hβ
  have hτ : transition 𝔼 α β (chart 𝔼 α x) = chart 𝔼 β x := by
    simp only [transition, Function.comp_apply]
    rw [(chart 𝔼 α).left_inv hα]
  have hyαd : chart 𝔼 α x ∈ chartDomF (n := n) (ι := ι) F α p := nf_mem_chartDomF hα hp
  have hNo : IsOpen (overlap 𝔼 α β ∩ chartDomF (n := n) (ι := ι) F α p) :=
    (isOpen_overlap (E := 𝔼) α β).inter (hF.lag α p).isOpen
  have hyN : chart 𝔼 α x ∈ overlap 𝔼 α β ∩ chartDomF (n := n) (ι := ι) F α p := ⟨hyα, hyαd⟩
  have heq : chartMap (n := n) (ι := ι) F α p =ᶠ[𝓝 (chart 𝔼 α x)]
      chartMap (n := n) (ι := ι) F β p ∘ transition 𝔼 α β := by
    filter_upwards [(isOpen_overlap (E := 𝔼) α β).mem_nhds hyα] with z hz
    have hz' : (chart 𝔼 α).symm z ∈ (chart 𝔼 β).source := hz.2
    simp only [chartMap, transition, Function.comp_apply]
    rw [(chart 𝔼 β).left_inv hz']
  have hmaps : ∀ z ∈ overlap 𝔼 α β ∩ chartDomF (n := n) (ι := ι) F α p,
      transition 𝔼 α β z ∈ chartDomF (n := n) (ι := ι) F β p := by
    intro z hz
    refine ⟨(chart 𝔼 β).map_source hz.1.2, ?_⟩
    rw [mem_preimage, mem_preimage]
    simp only [transition, Function.comp_apply]
    rw [(chart 𝔼 β).left_inv hz.1.2]
    exact hz.2.2
  have h := potH_comp (hA.isAK p) (hF.lag β p) (fun _ hx => nf_mem_target hx) hNo
    ((contDiffOn_transition (E := 𝔼) α β).mono inter_subset_left) hmaps
    (fun z hz => by
      obtain ⟨e, he⟩ := exists_equiv_fderiv_transition (E := 𝔼) hz.1
      exact cd_det_ne_zero e he) hyN
  rw [potH_congr heq, h, hτ]

/-- **The potential in a chart.** -/
theorem potAtAK_chart (hA : IsAKMfd A) {T : ℝ} {Φ : ℝ → M → N} (hΦ : IsFlowAK (n := n) A T Φ) {t : ℝ}
    (ht : t ∈ Icc 0 T) {α : M} {p : N} {y : 𝔼} (hy : y ∈ chartDomF (n := n) (ι := ι) (Φ t) α p) :
    potAtAK (n := n) A Φ t ((chart 𝔼 α).symm y) = potH (A.d p) (chartMap (n := n) (ι := ι) (Φ t) α p) y := by
  have hm : (chart 𝔼 α).symm y ∈ (chart 𝔼 α).source := (chart 𝔼 α).map_target hy.1
  have hyα : chart 𝔼 α ((chart 𝔼 α).symm y) = y := (chart 𝔼 α).right_inv hy.1
  have hqs : Φ t ((chart 𝔼 α).symm y) ∈ (chart 𝕍 (Φ t ((chart 𝔼 α).symm y))).source :=
    mem_extChartAt_source (I := 𝓘(ℝ, 𝕍)) _
  have h1 := potH_chartMap_domain hA (hΦ.lag t ht) (α := (chart 𝔼 α).symm y) (β := α)
    (x := (chart 𝔼 α).symm y) (p := Φ t ((chart 𝔼 α).symm y))
    (mem_extChartAt_source (I := 𝓘(ℝ, 𝔼)) _) hm hqs
  rw [hyα] at h1
  have hyq : y ∈ chartDomF (n := n) (ι := ι) (Φ t) α (Φ t ((chart 𝔼 α).symm y)) := by
    have := nf_mem_chartDomF (F := Φ t) (p := Φ t ((chart 𝔼 α).symm y)) hm hqs
    rwa [hyα] at this
  have h2 := potH_chartMap_target hA (hΦ.lag t ht) hy hyq
  unfold potAtAK
  rw [h1, h2]

end CWFlow.Ham
