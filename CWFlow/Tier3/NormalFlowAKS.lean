import CWFlow.AK.NormalFlowAK

/-!
# Normal families for a flow with velocity `κ • velH` (tier 3, P14m)

`IsNormalFamilyAKS A κ T G`: as `IsNormalFamilyAK` (`AK/NormalFamily.lean`) except that the time derivative, read in a
pair of charts, is `κ • velH + DX(c)`. The reparametrization field `tanFieldAK` does not involve `κ`; this file
re-proves, for such a family, the lemmas of `AK/NormalFlowAKField.lean`, `AK/NormalFlowAKSmooth.lean`,
`AK/NormalFlowAK.lean` that depend on the velocity (copies, with `κ`), needed to reverse a flow in time:

* `tanCoef_smul_velH_add`: the tangential coefficient of `κ • velH + DX c` is `c`;
* `dt_add_fderiv_eRepAKS`: `∂ₜG + DX(eRepAK) = κ • velH`;
* `eRepAK_chartS`, `eRepAK_transitionS`, `trivAt_tanFieldAKS`, `contDiffOn_eRepAKS`, `contMDiffOn_tanFieldAKS`:
  the field `tanFieldAK` is a smooth time-dependent vector field;
* `hasDerivWithinAt_reparamAKS`: along a curve with velocity `tanFieldAK`, `G` moves by `κ • velH`.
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
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]

/-- A smooth family of Lagrangian immersions on `[0, T]` whose time derivative, read in every pair of charts, is
`κ • velH` plus a tangent vector. For `κ = 1` this is `IsNormalFamilyAK`. -/
structure IsNormalFamilyAKS (A : AKMfd ι N) (κ : ℝ) (T : ℝ) (G : ℝ → M → N) : Prop where
  continuousOn : ContinuousOn (fun q : ℝ × M => G q.1 q.2) (Icc 0 T ×ˢ univ)
  smooth : ∀ α p, ContDiffOn ℝ ∞ (flowRepAK (n := n) (ι := ι) G α p) (flowDomAK (n := n) (ι := ι) T G α p)
  lag : ∀ t ∈ Icc 0 T, IsLagImmAK (n := n) A (G t)
  vel : ∀ t ∈ Icc 0 T, ∀ α p, ∀ y ∈ chartDomF (n := n) (ι := ι) (G t) α p,
    ∃ c : EuclideanSpace ℝ (Fin n),
      HasDerivWithinAt (fun s => flowRepAK (n := n) (ι := ι) G α p (s, y))
        (κ • velH (A.d p) (chartMap (n := n) (G t) α p) y + fderiv ℝ (chartMap (n := n) (G t) α p) y c)
        (Icc 0 T) t

section coefS

variable {d : AKData ι} {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ (Fin n)}

theorem tanCoef_smul (κ : ℝ) (u : EuclideanSpace ℝ ι) :
    tanCoef d X x (κ • u) = κ • tanCoef d X x u := by
  rw [tanCoef_eq, tanCoef_eq, WithLp.ofLp_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, WithLp.toLp_smul]

/-- The tangential coefficient of `κ • velH + DX c` is `c`. -/
theorem tanCoef_smul_velH_add {O : Set (EuclideanSpace ℝ ι)} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hd : IsAK d O) (hX : IsLagH d X U) (hXO : ∀ x ∈ U, X x ∈ O) (hx : x ∈ U) (κ : ℝ)
    (c : EuclideanSpace ℝ (Fin n)) :
    tanCoef d X x (κ • velH d X x + fderiv ℝ X x c) = c := by
  rw [tanCoef_add, tanCoef_smul, tanCoef_velH hd hX hXO hx, smul_zero,
    tanCoef_fderiv (iv_gH_unit hd hX hXO hx), zero_add]

end coefS

variable {A : AKMfd ι N} {κ T : ℝ} {G : ℝ → M → N}

section family

variable (hT : 0 < T) (hG : IsNormalFamilyAKS (n := n) A κ T G)
include hG

theorem hasDerivWithinAt_dtAKS {t : ℝ} (ht : t ∈ Icc 0 T) {α : M} {p : N} {y : 𝔼}
    (hy : y ∈ chartDomF (n := n) (ι := ι) (G t) α p) :
    HasDerivWithinAt (fun s => flowRepAK (n := n) (ι := ι) G α p (s, y))
      (dtAK (n := n) (ι := ι) T G α p (t, y)) (Icc 0 T) t := by
  obtain ⟨c, hc⟩ := hG.vel t ht α p y hy
  exact hc.differentiableWithinAt.hasDerivWithinAt

include hT in
/-- **The normal part of the velocity is the flow velocity**: `∂ₜG + DX(eRepAK) = κ • velH`. -/
theorem dt_add_fderiv_eRepAKS (hA : IsAKMfd A) {t : ℝ} (ht : t ∈ Icc 0 T) {α : M} {p : N} {y : 𝔼}
    (hy : y ∈ chartDomF (n := n) (ι := ι) (G t) α p) :
    dtAK (n := n) (ι := ι) T G α p (t, y) + fderiv ℝ (chartMap (n := n) (G t) α p) y (eRepAK (n := n) A T G α p (t, y)) =
      κ • velH (A.d p) (chartMap (n := n) (G t) α p) y := by
  obtain ⟨c, hc⟩ := hG.vel t ht α p y hy
  have hdt : dtAK (n := n) (ι := ι) T G α p (t, y) =
      κ • velH (A.d p) (chartMap (n := n) (G t) α p) y + fderiv ℝ (chartMap (n := n) (G t) α p) y c :=
    hc.derivWithin (uniqueDiffOn_Icc hT t ht)
  rw [eRepAK_apply, hdt, tanCoef_smul_velH_add (hA.isAK p) ((hG.lag t ht).lag α p) (fun _ hx => nf_mem_target hx) hy,
    map_neg, add_neg_cancel_right]

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]

include hT in
/-- **Independence of the chart of `N`**. -/
theorem eRepAK_chartS (hA : IsAKMfd A) {t : ℝ} (ht : t ∈ Icc 0 T) {α : M} {p q : N} {y : 𝔼}
    (hp : y ∈ chartDomF (n := n) (ι := ι) (G t) α p) (hq : y ∈ chartDomF (n := n) (ι := ι) (G t) α q) :
    eRepAK (n := n) A T G α p (t, y) = eRepAK (n := n) A T G α q (t, y) := by
  have hL := hG.lag t ht
  have hΩ : IsOpen (chartDomF (n := n) (ι := ι) (G t) α p ∩ chartDomF (n := n) (ι := ι) (G t) α q) :=
    (hL.lag α p).isOpen.inter (hL.lag α q).isOpen
  have hXO : ∀ z ∈ chartDomF (n := n) (ι := ι) (G t) α p ∩ chartDomF (n := n) (ι := ι) (G t) α q,
      chartMap (n := n) (G t) α p z ∈ overlap 𝕍 p q := fun z hz =>
    ⟨nf_mem_target hz.1, by rw [mem_preimage, nf_symm_chartMap hz.1]; exact hz.2.2⟩
  have heq : chartMap (n := n) (G t) α q =ᶠ[𝓝 y] transition 𝕍 p q ∘ chartMap (n := n) (G t) α p := by
    filter_upwards [hΩ.mem_nhds ⟨hp, hq⟩] with z hz
    show chart 𝕍 q (G t ((chart 𝔼 α).symm z)) =
      chart 𝕍 q ((chart 𝕍 p).symm (chartMap (n := n) (G t) α p z))
    rw [nf_symm_chartMap hz.1]
  have hxy := hXO y ⟨hp, hq⟩
  have hτd : DifferentiableAt ℝ (transition 𝕍 p q) (chartMap (n := n) (G t) α p y) :=
    ((contDiffOn_transition (E := 𝕍) p q).contDiffAt
      ((isOpen_overlap (E := 𝕍) p q).mem_nhds hxy)).differentiableAt (by simp)
  have hdt : dtAK (n := n) (ι := ι) T G α q (t, y) =
      fderiv ℝ (transition 𝕍 p q) (chartMap (n := n) (G t) α p y) (dtAK (n := n) (ι := ι) T G α p (t, y)) := by
    have h1 := hτd.hasFDerivAt.comp_hasDerivWithinAt t (hasDerivWithinAt_dtAKS hG ht hp)
    have hc := nf_continuousWithinAt_curve hG.continuousOn ht
      (continuousAt_const (y := (chart 𝔼 α).symm y))
    have hev : (fun s => flowRepAK (n := n) (ι := ι) G α q (s, y)) =ᶠ[𝓝[Icc 0 T] t]
        (transition 𝕍 p q ∘ fun s => flowRepAK (n := n) (ι := ι) G α p (s, y)) := by
      filter_upwards [hc.preimage_mem_nhdsWithin
        ((isOpen_extChartAt_source (I := 𝓘(ℝ, 𝕍)) p).mem_nhds hp.2)] with s hs
      have hs' : G s ((chart 𝔼 α).symm y) ∈ (chart 𝕍 p).source := hs
      simp only [Function.comp_apply, flowRepAK, transition]
      rw [(chart 𝕍 p).left_inv hs']
    exact (h1.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin ht)).derivWithin (uniqueDiffOn_Icc hT t ht)
  rw [eRepAK_apply, eRepAK_apply, hdt, tanCoef_congr heq,
    tanCoef_target (isOpen_overlap (E := 𝕍) p q) (contDiffOn_transition (E := 𝕍) p q) (hA.compat p q) hΩ
      ((hL.lag α p).smooth.mono inter_subset_left) hXO ⟨hp, hq⟩]

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]

/-- **`eRepAK` transforms as a tangent vector** under the changes of chart of `M`. -/
theorem eRepAK_transitionS {t : ℝ} (ht : t ∈ Icc 0 T) {α β x : M} {p : N} (hα : x ∈ (chart 𝔼 α).source)
    (hβ : x ∈ (chart 𝔼 β).source) (hp : G t x ∈ (chart 𝕍 p).source) :
    fderiv ℝ (transition 𝔼 α β) (chart 𝔼 α x) (eRepAK (n := n) A T G α p (t, chart 𝔼 α x)) =
      eRepAK (n := n) A T G β p (t, chart 𝔼 β x) := by
  have hL := hG.lag t ht
  have hyα : chart 𝔼 α x ∈ overlap 𝔼 α β := by
    refine ⟨(chart 𝔼 α).map_source hα, ?_⟩
    rw [mem_preimage, (chart 𝔼 α).left_inv hα]
    exact hβ
  have hτ : transition 𝔼 α β (chart 𝔼 α x) = chart 𝔼 β x := by
    simp only [transition, Function.comp_apply]
    rw [(chart 𝔼 α).left_inv hα]
  have hyβ : chart 𝔼 β x ∈ chartDomF (n := n) (ι := ι) (G t) β p := nf_mem_chartDomF hβ hp
  have hdt : dtAK (n := n) (ι := ι) T G α p (t, chart 𝔼 α x) = dtAK (n := n) (ι := ι) T G β p (t, chart 𝔼 β x) := by
    simp only [dtAK, flowRepAK]
    rw [(chart 𝔼 α).left_inv hα, (chart 𝔼 β).left_inv hβ]
  have heq : chartMap (n := n) (ι := ι) (G t) α p =ᶠ[𝓝 (chart 𝔼 α x)]
      chartMap (n := n) (ι := ι) (G t) β p ∘ transition 𝔼 α β := by
    filter_upwards [(isOpen_overlap (E := 𝔼) α β).mem_nhds hyα] with z hz
    have hz' : (chart 𝔼 α).symm z ∈ (chart 𝔼 β).source := hz.2
    simp only [chartMap, transition, Function.comp_apply]
    rw [(chart 𝔼 β).left_inv hz']
  have hXd : DifferentiableAt ℝ (chartMap (n := n) (ι := ι) (G t) β p) (transition 𝔼 α β (chart 𝔼 α x)) := by
    rw [hτ]
    exact ((hL.lag β p).smooth.contDiffAt ((hL.lag β p).isOpen.mem_nhds hyβ)).differentiableAt (by simp)
  have hτd : DifferentiableAt ℝ (transition 𝔼 α β) (chart 𝔼 α x) :=
    ((contDiffOn_transition (E := 𝔼) α β).contDiffAt
      ((isOpen_overlap (E := 𝔼) α β).mem_nhds hyα)).differentiableAt (by simp)
  obtain ⟨e, he⟩ := exists_equiv_fderiv_transition (E := 𝔼) hyα
  have hdet : IsUnit (jacW (transition 𝔼 α β) (chart 𝔼 α x)).det := by
    rw [iv_det_jac]
    exact isUnit_iff_ne_zero.2 (cd_det_ne_zero e he)
  rw [eRepAK_apply, eRepAK_apply, map_neg, tanCoef_congr heq, tanCoef_comp hXd hτd hdet, hτ, hdt]

include hT in
/-- `tanFieldAK` read in any chart `α` of `M` (and any chart `p` of `N` at `G t x`) is `eRepAK`. -/
theorem trivAt_tanFieldAKS (hA : IsAKMfd A) {t : ℝ} (ht : t ∈ Icc 0 T) {α x : M} {p : N}
    (hα : x ∈ (chart 𝔼 α).source) (hp : G t x ∈ (chart 𝕍 p).source) :
    (trivializationAt 𝔼 (TangentSpace 𝓘(ℝ, 𝔼)) α).continuousLinearMapAt ℝ x (tanFieldAK (n := n) A T G t x) =
      eRepAK (n := n) A T G α p (t, chart 𝔼 α x) := by
  have hs : x ∈ (chartAt 𝔼 α).source := by rwa [extChartAt_source] at hα
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hs,
    tangentBundleCore_coordChange_achart, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  exact (eRepAK_transitionS hG ht (mem_extChartAt_source (I := 𝓘(ℝ, 𝔼)) x) hα
    (mem_extChartAt_source (I := 𝓘(ℝ, 𝕍)) (G t x))).trans
    (eRepAK_chartS hT hG hA ht (nf_mem_chartDomF hα (mem_extChartAt_source (I := 𝓘(ℝ, 𝕍)) (G t x)))
      (nf_mem_chartDomF hα hp))

end family

/-- **The tangential coefficient of the velocity is jointly smooth** on the natural domain. -/
theorem contDiffOn_eRepAKS (hA : IsAKMfd A) (hT : 0 < T) (hG : IsNormalFamilyAKS (n := n) A κ T G) (α : M) (p : N) :
    ContDiffOn ℝ ∞ (eRepAK (n := n) A T G α p) (flowDomAK (n := n) (ι := ι) T G α p) := by
  obtain ⟨W, hW, hS⟩ := exists_open_flowDomAK (n := n) (ι := ι) hG.continuousOn α p
  have hsm := hG.smooth α p
  have hmaps : ∀ q ∈ flowDomAK (n := n) (ι := ι) T G α p,
      flowRepAK (n := n) (ι := ι) G α p q ∈ (chart 𝕍 p).target := fun q hq => nf_mem_target hq.2
  have hdom : ∀ t y, (t, y) ∈ flowDomAK (n := n) (ι := ι) T G α p →
      t ∈ Icc 0 T ∧ y ∈ chartDomF (n := n) (ι := ι) (G t) α p := fun t y h => h
  obtain ⟨S, hSdef⟩ : ∃ S, S = flowDomAK (n := n) (ι := ι) T G α p := ⟨_, rfl⟩
  rw [← hSdef] at hS hsm hmaps hdom ⊢
  have hU := uniqueDiffOn_IW hT hW hS
  obtain ⟨D, hDdef⟩ : ∃ D, D = fderivWithin ℝ (flowRepAK (n := n) (ι := ι) G α p) S := ⟨_, rfl⟩
  have hD : ContDiffOn ℝ ∞ D S := by
    rw [hDdef]
    exact hsm.fderivWithin hU (m := ∞) (by simp)
  have hdt : ∀ t y, (t, y) ∈ S → dtAK (n := n) (ι := ι) T G α p (t, y) = D (t, y) (1, 0) := by
    intro t y hq
    rw [hDdef]
    exact derivWithin_eq_IW hT hW hS hsm hq
  have hdx : ∀ t y, (t, y) ∈ S → ∀ a i,
      dXi (chartMap (n := n) (ι := ι) (G t) α p) y a i = D (t, y) (0, ebn a) i := by
    intro t y hq a i
    have h := hasFDerivAt_slice_IW hW hS hsm hq
    have h' : HasFDerivAt (chartMap (n := n) (ι := ι) (G t) α p)
        ((fderivWithin ℝ (flowRepAK (n := n) (ι := ι) G α p) S (t, y)).comp
          (ContinuousLinearMap.inr ℝ ℝ 𝔼)) y := h
    rw [hDdef]
    simp only [dXi, h'.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  have hdx' : ∀ t y, (t, y) ∈ S →
      (fun i a => dXi (chartMap (n := n) (ι := ι) (G t) α p) y a i) = fun i a => D (t, y) (0, ebn a) i :=
    fun t y hq => funext fun i => funext fun a => hdx t y hq a i
  have hF : ContDiffOn ℝ ∞ (fun q : ℝ × 𝔼 =>
      ((fun i j => (A.d p).h (flowRepAK (n := n) (ι := ι) G α p q) i j),
        (fun i a => D q (0, ebn a) i), fun i => D q (1, 0) i) :
        ℝ × 𝔼 → (ι → ι → ℝ) × (ι → Fin n → ℝ) × (ι → ℝ)) S := by
    refine ContDiffOn.prodMk ?_ (ContDiffOn.prodMk ?_ ?_)
    · refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
      exact ((hA.isAK p).smooth_h i j).comp hsm hmaps
    · refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun a => ?_
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn (hD.clm_apply contDiffOn_const)
    · refine contDiffOn_pi.2 fun i => ?_
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn (hD.clm_apply contDiffOn_const)
  have hform : ContDiffOn ℝ ∞ (fun q : ℝ × 𝔼 =>
      -(WithLp.toLp 2 (tanForm (fun i j => (A.d p).h (flowRepAK (n := n) (ι := ι) G α p q) i j)
        (fun i a => D q (0, ebn a) i) (fun i => D q (1, 0) i)) : 𝔼)) S := by
    rintro ⟨t, y⟩ hq
    have hunit : IsUnit (tanG (fun i j => (A.d p).h (flowRepAK (n := n) (ι := ι) G α p (t, y)) i j)
        (fun i a => D (t, y) (0, ebn a) i)).det := by
      have h := iv_gH_unit (hA.isAK p) ((hG.lag t (hdom t y hq).1).lag α p) (fun _ hx => nf_mem_target hx)
        (hdom t y hq).2
      rw [gH_eq_tanG, hdx' t y hq] at h
      exact h
    have hz := contDiffAt_tanForm (z₀ := ((fun i j => (A.d p).h (flowRepAK (n := n) (ι := ι) G α p (t, y)) i j),
      (fun i a => D (t, y) (0, ebn a) i), fun i => D (t, y) (1, 0) i)) hunit
    have h1 := hz.comp_contDiffWithinAt (t, y) (hF (t, y) hq)
    have h2 := (PiLp.contDiff_toLp (p := 2) (E := fun _ : Fin n => ℝ) (𝕜 := ℝ) (n := ∞)).contDiffAt.comp_contDiffWithinAt
      (t, y) h1
    exact h2.neg
  refine hform.congr ?_
  rintro ⟨t, y⟩ hq
  rw [eRepAK_apply, tanCoef_eq_tanForm, hdt t y hq, hdx' t y hq]
  rfl

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]

/-- **The reparametrization field is smooth** on `[0, T] × M`. -/
theorem contMDiffOn_tanFieldAKS (hA : IsAKMfd A) (hT : 0 < T) (hG : IsNormalFamilyAKS (n := n) A κ T G) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) (𝓘(ℝ, 𝔼).prod 𝓘(ℝ, 𝔼)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' 𝔼 q.2 (tanFieldAK (n := n) A T G q.1 q.2) : TangentBundle 𝓘(ℝ, 𝔼) M))
      (Icc 0 T ×ˢ univ) := by
  rintro ⟨t, x⟩ ⟨ht, -⟩
  rw [contMDiffWithinAt_totalSpace]
  refine ⟨contMDiffWithinAt_snd, ?_⟩
  obtain ⟨p, hp⟩ : ∃ p : N, p = G t x := ⟨_, rfl⟩
  have hGp : G t x ∈ (chart 𝕍 p).source := by
    rw [hp]
    exact mem_extChartAt_source (I := 𝓘(ℝ, 𝕍)) _
  obtain ⟨P, hPdef⟩ : ∃ P : Set (ℝ × M),
      P = {q | q.1 ∈ Icc 0 T ∧ q.2 ∈ (chart 𝔼 x).source ∧ G q.1 q.2 ∈ (chart 𝕍 p).source} := ⟨_, rfl⟩
  have hPx : (t, x) ∈ P := by
    rw [hPdef]
    exact ⟨ht, mem_extChartAt_source (I := 𝓘(ℝ, 𝔼)) x, hGp⟩
  have hP : ∀ q ∈ P, q.1 ∈ Icc 0 T ∧ q.2 ∈ (chart 𝔼 x).source ∧ G q.1 q.2 ∈ (chart 𝕍 p).source := by
    intro q hq
    rw [hPdef] at hq
    exact hq
  have hsrc : ∀ q ∈ P, q.2 ∈ (chartAt 𝔼 x).source := by
    intro q hq
    have h := (hP q hq).2.1
    rwa [extChartAt_source] at h
  have h1 : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, ℝ × 𝔼) ∞
      (fun q : ℝ × M => (q.1, chart 𝔼 x q.2)) P (t, x) :=
    contMDiffWithinAt_fst.prodMk_space
      ((contMDiffOn_extChartAt (I := 𝓘(ℝ, 𝔼)) (n := ∞) (x := x)).comp contMDiffOn_snd hsrc (t, x) hPx)
  have hmem : (t, chart 𝔼 x x) ∈ flowDomAK (n := n) (ι := ι) T G x p :=
    ⟨ht, nf_mem_chartDomF (mem_extChartAt_source (I := 𝓘(ℝ, 𝔼)) x) hGp⟩
  have h2 : ContMDiffWithinAt 𝓘(ℝ, ℝ × 𝔼) 𝓘(ℝ, 𝔼) ∞ (eRepAK (n := n) A T G x p)
      (flowDomAK (n := n) (ι := ι) T G x p) (t, chart 𝔼 x x) :=
    (contDiffOn_eRepAKS hA hT hG x p _ hmem).contMDiffWithinAt
  have hm : MapsTo (fun q : ℝ × M => (q.1, chart 𝔼 x q.2)) P (flowDomAK (n := n) (ι := ι) T G x p) :=
    fun q hq => ⟨(hP q hq).1, nf_mem_chartDomF (hP q hq).2.1 (hP q hq).2.2⟩
  have h3 : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, 𝔼) ∞
      (fun q : ℝ × M => eRepAK (n := n) A T G x p (q.1, chart 𝔼 x q.2)) P (t, x) :=
    ContMDiffWithinAt.comp (g := eRepAK (n := n) A T G x p)
      (f := fun q : ℝ × M => (q.1, chart 𝔼 x q.2)) (t, x) h2 h1 hm
  have hev : (fun q : ℝ × M => (trivializationAt 𝔼 (TangentSpace 𝓘(ℝ, 𝔼)) x
        (TotalSpace.mk' 𝔼 q.2 (tanFieldAK (n := n) A T G q.1 q.2) : TangentBundle 𝓘(ℝ, 𝔼) M)).2)
      =ᶠ[𝓝[P] (t, x)] fun q : ℝ × M => eRepAK (n := n) A T G x p (q.1, chart 𝔼 x q.2) := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hb : q.2 ∈ (trivializationAt 𝔼 (TangentSpace 𝓘(ℝ, 𝔼)) x).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact hsrc q hq
    rw [← trivAt_tanFieldAKS hT hG hA (hP q hq).1 (hP q hq).2.1 (hP q hq).2.2]
    show _ = (trivializationAt 𝔼 (TangentSpace 𝓘(ℝ, 𝔼)) x).linearMapAt ℝ q.2 _
    rw [Trivialization.coe_linearMapAt_of_mem _ hb]
  have hA1 : {q : ℝ × M | q.2 ∈ (chart 𝔼 x).source} ∈ 𝓝 (t, x) :=
    ((isOpen_extChartAt_source (I := 𝓘(ℝ, 𝔼)) x).preimage continuous_snd).mem_nhds
      (mem_extChartAt_source (I := 𝓘(ℝ, 𝔼)) x)
  have hA2 : (fun q : ℝ × M => G q.1 q.2) ⁻¹' (chart 𝕍 p).source ∈ 𝓝[Icc 0 T ×ˢ univ] (t, x) :=
    (hG.continuousOn (t, x) ⟨ht, mem_univ _⟩).preimage_mem_nhdsWithin
      ((isOpen_extChartAt_source (I := 𝓘(ℝ, 𝕍)) p).mem_nhds hGp)
  have hPn : P ∈ 𝓝[Icc 0 T ×ˢ univ] (t, x) := by
    refine Filter.mem_of_superset
      (inter_mem (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hA1)) hA2) ?_
    rintro q ⟨⟨⟨hq1, -⟩, hq2⟩, hq3⟩
    rw [hPdef]
    exact ⟨hq1, hq2, hq3⟩
  exact (h3.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hPx)).mono_of_mem_nhdsWithin hPn

section reparam


/-- **Along the reparametrization, the family moves by the flow velocity.** -/
theorem hasDerivWithinAt_reparamAKS (hA : IsAKMfd A) (hT : 0 < T) (hG : IsNormalFamilyAKS (n := n) A κ T G)
    {χ : ℝ → M → M} {t : ℝ} (ht : t ∈ Icc 0 T) {x : M}
    (hχ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼) (fun s => χ s x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (tanFieldAK (n := n) A T G t (χ t x))))
    {β : M} (hβ : χ t x ∈ (chart 𝔼 β).source) {p : N} (hp : G t (χ t x) ∈ (chart 𝕍 p).source) :
    HasDerivWithinAt (fun s => chart 𝕍 p (G s (χ s x)))
      (κ • velH (A.d p) (chartMap (n := n) (ι := ι) (G t) β p) (chart 𝔼 β (χ t x))) (Icc 0 T) t := by
  have hs : χ t x ∈ (chartAt 𝔼 β).source := by
    have h := hβ
    rwa [extChartAt_source] at h
  have hch := (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, 𝔼)) hs).hasMFDerivAt
  have hcomp := hch.comp t hχ
  have hfd : HasFDerivAt (fun s => chart 𝔼 β (χ s x)) (_ : ℝ →L[ℝ] 𝔼) t :=
    hasMFDerivAt_iff_hasFDerivAt.mp hcomp
  have hread := trivAt_tanFieldAKS hT hG hA ht hβ hp
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hs] at hread
  have hd : HasDerivAt (fun s => chart 𝔼 β (χ s x)) (eRepAK (n := n) A T G β p (t, chart 𝔼 β (χ t x))) t := by
    refine hfd.hasDerivAt.congr_deriv ?_
    rw [← hread]
    exact congrArg _ (one_smul ℝ _)
  have hc : HasDerivAt (fun s => (s, chart 𝔼 β (χ s x)))
      ((1 : ℝ), eRepAK (n := n) A T G β p (t, chart 𝔼 β (χ t x))) t := (hasDerivAt_id t).prodMk hd
  obtain ⟨W, hW, hS⟩ := exists_open_flowDomAK (n := n) (ι := ι) hG.continuousOn β p
  have hy0 : chart 𝔼 β (χ t x) ∈ chartDomF (n := n) (ι := ι) (G t) β p := nf_mem_chartDomF hβ hp
  have hq0 : (t, chart 𝔼 β (χ t x)) ∈ flowDomAK (n := n) (ι := ι) T G β p := ⟨ht, hy0⟩
  have hF : HasFDerivWithinAt (flowRepAK (n := n) (ι := ι) G β p)
      (fderivWithin ℝ (flowRepAK (n := n) (ι := ι) G β p) (flowDomAK (n := n) (ι := ι) T G β p)
        (t, chart 𝔼 β (χ t x))) (flowDomAK (n := n) (ι := ι) T G β p) (t, chart 𝔼 β (χ t x)) :=
    ((hG.smooth β p).differentiableOn (by simp) _ hq0).hasFDerivWithinAt
  have hN1 : {s | χ s x ∈ (chart 𝔼 β).source} ∈ 𝓝 t :=
    hχ.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source (I := 𝓘(ℝ, 𝔼)) β).mem_nhds hβ)
  have hN2 : {s | G s (χ s x) ∈ (chart 𝕍 p).source} ∈ 𝓝[Icc 0 T] t :=
    (nf_continuousWithinAt_curve hG.continuousOn ht hχ.continuousAt).preimage_mem_nhdsWithin
      ((isOpen_extChartAt_source (I := 𝓘(ℝ, 𝕍)) p).mem_nhds hp)
  have hm : MapsTo (fun s => (s, chart 𝔼 β (χ s x)))
      (Icc 0 T ∩ ({s | χ s x ∈ (chart 𝔼 β).source} ∩ {s | G s (χ s x) ∈ (chart 𝕍 p).source}))
      (flowDomAK (n := n) (ι := ι) T G β p) := fun s hs => ⟨hs.1, nf_mem_chartDomF hs.2.1 hs.2.2⟩
  have h1 := HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s => (s, chart 𝔼 β (χ s x))) t hF
    (hc.hasDerivWithinAt
      (s := Icc 0 T ∩ ({s | χ s x ∈ (chart 𝔼 β).source} ∩ {s | G s (χ s x) ∈ (chart 𝕍 p).source}))) hm
  have h2 := h1.mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (inter_mem (nhdsWithin_le_nhds hN1) hN2))
  have hev : (fun s => chart 𝕍 p (G s (χ s x))) =ᶠ[𝓝[Icc 0 T] t]
      flowRepAK (n := n) (ι := ι) G β p ∘ fun s => (s, chart 𝔼 β (χ s x)) := by
    filter_upwards [nhdsWithin_le_nhds hN1] with s hs
    have hs' : χ s x ∈ (chart 𝔼 β).source := hs
    simp only [flowRepAK, Function.comp_apply]
    rw [(chart 𝔼 β).left_inv hs']
  refine (h2.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin ht)).congr_deriv ?_
  have hsl : HasFDerivAt (chartMap (n := n) (ι := ι) (G t) β p)
      ((fderivWithin ℝ (flowRepAK (n := n) (ι := ι) G β p) (flowDomAK (n := n) (ι := ι) T G β p)
        (t, chart 𝔼 β (χ t x))).comp (ContinuousLinearMap.inr ℝ ℝ 𝔼)) (chart 𝔼 β (χ t x)) :=
    hasFDerivAt_slice_IW hW hS (hG.smooth β p) hq0
  have hsplit : ((1 : ℝ), eRepAK (n := n) A T G β p (t, chart 𝔼 β (χ t x))) =
      ((1 : ℝ), (0 : 𝔼)) + ((0 : ℝ), eRepAK (n := n) A T G β p (t, chart 𝔼 β (χ t x))) := by simp
  rw [hsplit, map_add, ← derivWithin_eq_IW hT hW hS (hG.smooth β p) hq0]
  have h0e : fderivWithin ℝ (flowRepAK (n := n) (ι := ι) G β p) (flowDomAK (n := n) (ι := ι) T G β p)
      (t, chart 𝔼 β (χ t x)) ((0 : ℝ), eRepAK (n := n) A T G β p (t, chart 𝔼 β (χ t x))) =
      fderiv ℝ (chartMap (n := n) (ι := ι) (G t) β p) (chart 𝔼 β (χ t x))
        (eRepAK (n := n) A T G β p (t, chart 𝔼 β (χ t x))) := by
    rw [hsl.fderiv]
    rfl
  rw [h0e]
  exact dt_add_fderiv_eRepAKS hT hG hA ht hy0

end reparam

end CWFlow.AK
