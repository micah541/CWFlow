import CWFlow.Ham.FieldAlg

/-!
# The Hamiltonian field on an almost Kähler manifold: chart invariance and smoothness (P15b)

* `hamFieldAK A f t q`: `J∇_h (f t)` at `q`, computed in the chart at `q`.
* `fderiv_transition_hamV`, `trivAt_hamFieldAK`: it is chart independent: read in the chart at `p` it is
  `hamV (A.d p) (f t ∘ (chart p)⁻¹) (chart p q)` (from `hamV_target_pt` and `IsAKMfd.compat`).
* `contMDiff_hamFieldAK`: for jointly smooth `f`, `(t, q) ↦ hamFieldAK A f t q` is a smooth section of `TN`.
-/

open Set Filter Bundle
open scoped ContDiff Matrix Topology Manifold

noncomputable section

set_option linter.unusedSectionVars false

namespace CWFlow.Ham

open CWFlow.AK

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "𝕍" => EuclideanSpace ℝ ι

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]

/-- The Hamiltonian vector field `J∇_h (f t)` on `N`, computed in the chart at `q`. -/
noncomputable def hamFieldAK (A : AKMfd ι N) (f : ℝ → N → ℝ) (t : ℝ) (q : N) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ ι) q :=
  hamV (A.d q) (fun z => f t ((chart (EuclideanSpace ℝ ι) q).symm z)) (chart (EuclideanSpace ℝ ι) q q)

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N] {A : AKMfd ι N} {f : ℝ → N → ℝ}

/-- `(t, z) ↦ f t ((chart p)⁻¹ z)` is smooth on `ℝ × (chart p).target`. -/
theorem contDiffOn_chartRead
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ ι)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × N => f q.1 q.2))
    (p : N) :
    ContDiffOn ℝ ∞ (fun w : ℝ × 𝕍 => f w.1 ((chart 𝕍 p).symm w.2)) (univ ×ˢ (chart 𝕍 p).target) := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × 𝕍) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝕍)) ∞
      (fun w : ℝ × 𝕍 => (w.1, (chart 𝕍 p).symm w.2)) (univ ×ˢ (chart 𝕍 p).target) := by
    exact (contDiff_fst.contDiffOn.contMDiffOn).prodMk
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, 𝕍)) p).comp (contDiff_snd.contDiffOn.contMDiffOn)
        (fun w (hw : w ∈ (univ ×ˢ (chart 𝕍 p).target : Set (ℝ × 𝕍))) => hw.2))
  have h2 := hf.comp_contMDiffOn h1
  exact contMDiffOn_iff_contDiffOn.1 h2

theorem contDiffOn_chartRead_t
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ ι)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × N => f q.1 q.2))
    (t : ℝ) (p : N) :
    ContDiffOn ℝ ∞ (fun z : 𝕍 => f t ((chart 𝕍 p).symm z)) (chart 𝕍 p).target :=
  (contDiffOn_chartRead hf p).comp (contDiffOn_const.prodMk contDiffOn_id) (fun z hz => ⟨mem_univ _, hz⟩)

/-- Smoothness of the chart expression of the field in `(t, z)`. -/
theorem contDiffAt_hamW (hA : IsAKMfd A)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ ι)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × N => f q.1 q.2))
    (p : N) {t : ℝ} {z : 𝕍} (hz : z ∈ (chart 𝕍 p).target) :
    ContDiffAt ℝ ∞ (fun w : ℝ × 𝕍 => hamV (A.d p) (fun z' => f w.1 ((chart 𝕍 p).symm z')) w.2) (t, z) := by
  have hd := hA.isAK p
  have hS : IsOpen (univ ×ˢ (chart 𝕍 p).target : Set (ℝ × 𝕍)) :=
    isOpen_univ.prod (isOpen_extChartAt_target (I := 𝓘(ℝ, 𝕍)) p)
  have hG := contDiffOn_chartRead hf p
  have hGd : ContDiffOn ℝ ∞ (fun w => fderiv ℝ (fun w : ℝ × 𝕍 => f w.1 ((chart 𝕍 p).symm w.2)) w)
      (univ ×ˢ (chart 𝕍 p).target) := hG.fderiv_of_isOpen hS (m := ∞) (by simp)
  have hmem : (t, z) ∈ (univ ×ˢ (chart 𝕍 p).target : Set (ℝ × 𝕍)) := ⟨mem_univ _, hz⟩
  have hJ : ∀ k l, ContDiffAt ℝ ∞ (fun w : ℝ × 𝕍 => (A.d p).J w.2 k l) (t, z) := fun k l =>
    ((hd.smooth_J k l).contDiffAt (hd.isOpen.mem_nhds hz)).comp (t, z) contDiffAt_snd
  have hH : ∀ k l, ContDiffAt ℝ ∞ (fun w : ℝ × 𝕍 => ((A.d p).h w.2)⁻¹ k l) (t, z) := fun k l =>
    (pj_cd_hinv hd hz k l).comp (t, z) contDiffAt_snd
  have hg : ∀ m, ContDiffAt ℝ ∞ (fun w : ℝ × 𝕍 =>
      fderiv ℝ (fun w : ℝ × 𝕍 => f w.1 ((chart 𝕍 p).symm w.2)) w ((0 : ℝ), ebW m)) (t, z) := fun m =>
    (hGd.contDiffAt (hS.mem_nhds hmem)).clm_apply contDiffAt_const
  have hslice : ∀ w ∈ (univ ×ˢ (chart 𝕍 p).target : Set (ℝ × 𝕍)), ∀ m,
      fderiv ℝ (fun z' => f w.1 ((chart 𝕍 p).symm z')) w.2 (ebW m) =
        fderiv ℝ (fun w : ℝ × 𝕍 => f w.1 ((chart 𝕍 p).symm w.2)) w ((0 : ℝ), ebW m) := by
    intro w hw m
    have hdw : DifferentiableAt ℝ (fun w : ℝ × 𝕍 => f w.1 ((chart 𝕍 p).symm w.2)) w :=
      (hG.contDiffAt (hS.mem_nhds hw)).differentiableAt (by simp)
    have hg : HasFDerivAt (fun z' : 𝕍 => (w.1, z')) ((0 : 𝕍 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ 𝕍)) w.2 :=
      (hasFDerivAt_const w.1 w.2).prodMk (hasFDerivAt_id w.2)
    have hdw' : HasFDerivAt (fun w : ℝ × 𝕍 => f w.1 ((chart 𝕍 p).symm w.2)) (fderiv ℝ (fun w : ℝ × 𝕍 => f w.1 ((chart 𝕍 p).symm w.2)) w) (w.1, w.2) := hdw.hasFDerivAt
    have h := hdw'.comp w.2 hg
    have h' := h.fderiv
    refine (congrArg (fun L => L (ebW m)) h').trans ?_
    simp
  have hev : (fun w : ℝ × 𝕍 => hamV (A.d p) (fun z' => f w.1 ((chart 𝕍 p).symm z')) w.2) =ᶠ[𝓝 (t, z)]
      fun w => WithLp.toLp 2 (fun k => ∑ l, (A.d p).J w.2 k l *
        ∑ m, ((A.d p).h w.2)⁻¹ l m *
          fderiv ℝ (fun w : ℝ × 𝕍 => f w.1 ((chart 𝕍 p).symm w.2)) w ((0 : ℝ), ebW m)) := by
    filter_upwards [hS.mem_nhds hmem] with w hw
    simp only [hamV, hslice w hw]
    congr 1
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  refine (PiLp.contDiff_toLp (p := 2) (E := fun _ : ι => ℝ) (𝕜 := ℝ) (n := ∞)).contDiffAt.comp _
    (contDiffAt_pi.2 fun k => ?_)
  exact ContDiffAt.sum fun l _ => (hJ k l).mul (ContDiffAt.sum fun m _ => (hH l m).mul (hg m))

/-- **Chart invariance**: the field at `q`, transported to the chart at `p`, is the field computed in the
chart at `p`. -/
theorem fderiv_transition_hamV (hA : IsAKMfd A)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ ι)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × N => f q.1 q.2))
    (t : ℝ) {p q : N} (hq : q ∈ (chart 𝕍 p).source) :
    fderiv ℝ (transition 𝕍 q p) (chart 𝕍 q q) (hamFieldAK A f t q : 𝕍) =
      hamV (A.d p) (fun z => f t ((chart 𝕍 p).symm z)) (chart 𝕍 p q) := by
  have hqq : q ∈ (chart 𝕍 q).source := mem_extChartAt_source (I := 𝓘(ℝ, 𝕍)) q
  have hy : chart 𝕍 q q ∈ overlap 𝕍 q p :=
    ⟨(chart 𝕍 q).map_source hqq, by rw [mem_preimage, (chart 𝕍 q).left_inv hqq]; exact hq⟩
  have hTy : transition 𝕍 q p (chart 𝕍 q q) = chart 𝕍 p q := by
    simp only [transition, Function.comp_apply]
    rw [(chart 𝕍 q).left_inv hqq]
  have hτd : DifferentiableAt ℝ (transition 𝕍 q p) (chart 𝕍 q q) :=
    ((contDiffOn_transition (E := 𝕍) q p).contDiffAt
      ((isOpen_overlap (E := 𝕍) q p).mem_nhds hy)).differentiableAt (by simp)
  obtain ⟨e, he⟩ := exists_equiv_fderiv_transition (E := 𝕍) hy
  have hpq := hA.compat q p _ hy
  have hpT : chart 𝕍 p q ∈ (chart 𝕍 p).target := (chart 𝕍 p).map_source hq
  have hF'd : DifferentiableAt ℝ (fun z => f t ((chart 𝕍 p).symm z)) (transition 𝕍 q p (chart 𝕍 q q)) := by
    rw [hTy]
    exact ((contDiffOn_chartRead_t hf t p).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, 𝕍)) p).mem_nhds hpT)).differentiableAt (by simp)
  have hev : (fun z => f t ((chart 𝕍 q).symm z)) =ᶠ[𝓝 (chart 𝕍 q q)]
      (fun z => f t ((chart 𝕍 p).symm z)) ∘ transition 𝕍 q p := by
    filter_upwards [(isOpen_overlap (E := 𝕍) q p).mem_nhds hy] with z hz
    have hz' : (chart 𝕍 q).symm z ∈ (chart 𝕍 p).source := hz.2
    simp only [Function.comp_apply, transition]
    rw [(chart 𝕍 p).left_inv hz']
  have hF : fderiv ℝ (fun z => f t ((chart 𝕍 q).symm z)) (chart 𝕍 q q) =
      (fderiv ℝ (fun z => f t ((chart 𝕍 p).symm z)) (transition 𝕍 q p (chart 𝕍 q q))).comp
        (fderiv ℝ (transition 𝕍 q p) (chart 𝕍 q q)) := by
    rw [hev.fderiv_eq]
    exact fderiv_comp _ hF'd hτd
  have := hamV_target_pt (d := A.d q) (d' := A.d p) (T := transition 𝕍 q p)
    (F := fun z => f t ((chart 𝕍 q).symm z)) (F' := fun z => f t ((chart 𝕍 p).symm z)) hpq.1 hpq.2.1
    (by rw [hTy]; exact isUnit_iff_ne_zero.2 ((hA.isAK p).h_pos _ hpT).det_pos.ne')
    (cd_jacW_inv e he) hF
  rw [hTy] at this
  exact this

/-- The field read in the trivialization of `TN` at `p` is `hamV` in the chart at `p`. -/
theorem trivAt_hamFieldAK (hA : IsAKMfd A)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ ι)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × N => f q.1 q.2))
    (t : ℝ) {p q : N} (hq : q ∈ (chart 𝕍 p).source) :
    (trivializationAt 𝕍 (TangentSpace 𝓘(ℝ, 𝕍)) p).continuousLinearMapAt ℝ q (hamFieldAK A f t q) =
      hamV (A.d p) (fun z => f t ((chart 𝕍 p).symm z)) (chart 𝕍 p q) := by
  have hs : q ∈ (chartAt 𝕍 p).source := by rwa [extChartAt_source] at hq
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hs,
    tangentBundleCore_coordChange_achart, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  exact fderiv_transition_hamV hA hf t hq

/-- **The Hamiltonian field is smooth**: `(t, q) ↦ J∇_h (f t) (q)` is a smooth section of `TN` over `ℝ × N`. -/
theorem contMDiff_hamFieldAK (hA : IsAKMfd A)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ ι)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × N => f q.1 q.2)) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝕍)) (𝓘(ℝ, 𝕍).prod 𝓘(ℝ, 𝕍)) ∞
      (fun q : ℝ × N => (TotalSpace.mk' 𝕍 q.2 (hamFieldAK A f q.1 q.2) : TangentBundle 𝓘(ℝ, 𝕍) N)) := by
  rintro ⟨t, x⟩
  rw [contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_snd, ?_⟩
  have hxs : x ∈ (chart 𝕍 x).source := mem_extChartAt_source (I := 𝓘(ℝ, 𝕍)) x
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝕍)) 𝓘(ℝ, ℝ × 𝕍) ∞
      (fun q : ℝ × N => (q.1, chart 𝕍 x q.2)) (t, x) :=
    contMDiffAt_fst.prodMk_space
      ((contMDiffAt_extChartAt (I := 𝓘(ℝ, 𝕍)) (n := ∞) (x := x)).comp (t, x) contMDiffAt_snd)
  have h2 : ContDiffAt ℝ ∞ (fun w : ℝ × 𝕍 => hamV (A.d x) (fun z' => f w.1 ((chart 𝕍 x).symm z')) w.2)
      (t, chart 𝕍 x x) := contDiffAt_hamW hA hf x ((chart 𝕍 x).map_source hxs)
  have h3 := h2.contMDiffAt.comp (t, x) h1
  have hA1 : {q : ℝ × N | q.2 ∈ (chart 𝕍 x).source} ∈ 𝓝 (t, x) :=
    ((isOpen_extChartAt_source (I := 𝓘(ℝ, 𝕍)) x).preimage continuous_snd).mem_nhds hxs
  have hev : (fun q : ℝ × N => (trivializationAt 𝕍 (TangentSpace 𝓘(ℝ, 𝕍)) x
        (TotalSpace.mk' 𝕍 q.2 (hamFieldAK A f q.1 q.2) : TangentBundle 𝓘(ℝ, 𝕍) N)).2)
      =ᶠ[𝓝 (t, x)] fun q : ℝ × N =>
        hamV (A.d x) (fun z' => f q.1 ((chart 𝕍 x).symm z')) (chart 𝕍 x q.2) := by
    filter_upwards [hA1] with q hq
    have hq' : q.2 ∈ (chart 𝕍 x).source := hq
    have hb : q.2 ∈ (trivializationAt 𝕍 (TangentSpace 𝓘(ℝ, 𝕍)) x).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      rwa [extChartAt_source] at hq'
    rw [← trivAt_hamFieldAK hA hf q.1 hq']
    show _ = (trivializationAt 𝕍 (TangentSpace 𝓘(ℝ, 𝕍)) x).linearMapAt ℝ q.2 _
    rw [Trivialization.coe_linearMapAt_of_mem _ hb]
  exact h3.congr_of_eventuallyEq hev

/-- info: 'CWFlow.Ham.contMDiff_hamFieldAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contMDiff_hamFieldAK

end CWFlow.Ham
