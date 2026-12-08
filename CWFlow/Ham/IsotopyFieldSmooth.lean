import CWFlow.Ham.IsotopyField

/-!
# Smoothness of the tangential part of the Hamiltonian field (P15c)

* `contDiffOn_hcRepAK`: `hcRepAK A f Φ α p` is smooth on the natural domain `flowDomAK T Φ α p`
  (explicit formula `tanForm`, as for `contDiffOn_eRepAK`).
* `contMDiffOn_hamTanAK`: the field `hamTanAK A f Φ` is a smooth time-dependent vector field on `[0, T] × M`.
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

/-- **The tangential coefficient of the Hamiltonian field is jointly smooth** on the natural domain. -/
theorem contDiffOn_hcRepAK (hA : IsAKMfd A) (hT : 0 < T)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ ι)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × N => f q.1 q.2))
    (hΦ : IsFlowAK (n := n) A T Φ) (α : M) (p : N) :
    ContDiffOn ℝ ∞ (hcRepAK (n := n) A f Φ α p) (flowDomAK (n := n) (ι := ι) T Φ α p) := by
  obtain ⟨W, hW, hS⟩ := exists_open_flowDomAK (n := n) (ι := ι) hΦ.continuousOn α p
  have hsm := hΦ.smooth α p
  have hmaps : ∀ q ∈ flowDomAK (n := n) (ι := ι) T Φ α p,
      flowRepAK (n := n) (ι := ι) Φ α p q ∈ (chart 𝕍 p).target := fun q hq => nf_mem_target hq.2
  have hdom : ∀ t y, (t, y) ∈ flowDomAK (n := n) (ι := ι) T Φ α p →
      t ∈ Icc 0 T ∧ y ∈ chartDomF (n := n) (ι := ι) (Φ t) α p := fun t y h => h
  obtain ⟨S, hSdef⟩ : ∃ S, S = flowDomAK (n := n) (ι := ι) T Φ α p := ⟨_, rfl⟩
  rw [← hSdef] at hS hsm hmaps hdom ⊢
  have hU := uniqueDiffOn_IW hT hW hS
  obtain ⟨D, hDdef⟩ : ∃ D, D = fderivWithin ℝ (flowRepAK (n := n) (ι := ι) Φ α p) S := ⟨_, rfl⟩
  have hD : ContDiffOn ℝ ∞ D S := by
    rw [hDdef]
    exact hsm.fderivWithin hU (m := ∞) (by simp)
  have hdx : ∀ t y, (t, y) ∈ S → ∀ a i,
      dXi (chartMap (n := n) (ι := ι) (Φ t) α p) y a i = D (t, y) (0, ebn a) i := by
    intro t y hq a i
    have h := hasFDerivAt_slice_IW hW hS hsm hq
    have h' : HasFDerivAt (chartMap (n := n) (ι := ι) (Φ t) α p)
        ((fderivWithin ℝ (flowRepAK (n := n) (ι := ι) Φ α p) S (t, y)).comp
          (ContinuousLinearMap.inr ℝ ℝ 𝔼)) y := h
    rw [hDdef]
    simp only [dXi, h'.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  have hdx' : ∀ t y, (t, y) ∈ S →
      (fun i a => dXi (chartMap (n := n) (ι := ι) (Φ t) α p) y a i) = fun i a => D (t, y) (0, ebn a) i :=
    fun t y hq => funext fun i => funext fun a => hdx t y hq a i
  -- the Hamiltonian field along the family, as a function of `(t, y)`
  have hu : ∀ q ∈ S, ContDiffWithinAt ℝ ∞ (fun q : ℝ × 𝔼 =>
      hamV (A.d p) (fun z => f q.1 ((chart 𝕍 p).symm z)) (flowRepAK (n := n) (ι := ι) Φ α p q)) S q := by
    intro q hq
    have h1 := contDiffAt_hamW hA hf p (t := q.1) (hmaps q hq)
    exact ContDiffAt.comp_contDiffWithinAt (g := fun w : ℝ × 𝕍 =>
        hamV (A.d p) (fun z' => f w.1 ((chart 𝕍 p).symm z')) w.2)
      (f := fun q : ℝ × 𝔼 => (q.1, flowRepAK (n := n) (ι := ι) Φ α p q)) q h1
      (contDiffWithinAt_fst.prodMk (hsm q hq))
  have hF : ContDiffOn ℝ ∞ (fun q : ℝ × 𝔼 =>
      ((fun i j => (A.d p).h (flowRepAK (n := n) (ι := ι) Φ α p q) i j),
        (fun i a => D q (0, ebn a) i),
        fun i => hamV (A.d p) (fun z => f q.1 ((chart 𝕍 p).symm z)) (flowRepAK (n := n) (ι := ι) Φ α p q) i) :
        ℝ × 𝔼 → (ι → ι → ℝ) × (ι → Fin n → ℝ) × (ι → ℝ)) S := by
    refine ContDiffOn.prodMk ?_ (ContDiffOn.prodMk ?_ ?_)
    · refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
      exact ((hA.isAK p).smooth_h i j).comp hsm hmaps
    · refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun a => ?_
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn (hD.clm_apply contDiffOn_const)
    · refine contDiffOn_pi.2 fun i => ?_
      intro q hq
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp_contDiffWithinAt q (hu q hq)
  have hform : ContDiffOn ℝ ∞ (fun q : ℝ × 𝔼 =>
      (WithLp.toLp 2 (tanForm (fun i j => (A.d p).h (flowRepAK (n := n) (ι := ι) Φ α p q) i j)
        (fun i a => D q (0, ebn a) i)
        (fun i => hamV (A.d p) (fun z => f q.1 ((chart 𝕍 p).symm z))
          (flowRepAK (n := n) (ι := ι) Φ α p q) i)) : 𝔼)) S := by
    rintro ⟨t, y⟩ hq
    have hunit : IsUnit (tanG (fun i j => (A.d p).h (flowRepAK (n := n) (ι := ι) Φ α p (t, y)) i j)
        (fun i a => D (t, y) (0, ebn a) i)).det := by
      have h := iv_gH_unit (hA.isAK p) ((hΦ.lag t (hdom t y hq).1).lag α p) (fun _ hx => nf_mem_target hx)
        (hdom t y hq).2
      rw [gH_eq_tanG, hdx' t y hq] at h
      exact h
    have hz := contDiffAt_tanForm (z₀ := ((fun i j => (A.d p).h (flowRepAK (n := n) (ι := ι) Φ α p (t, y)) i j),
      (fun i a => D (t, y) (0, ebn a) i),
      fun i => hamV (A.d p) (fun z => f t ((chart 𝕍 p).symm z))
        (flowRepAK (n := n) (ι := ι) Φ α p (t, y)) i)) hunit
    have h1 := hz.comp_contDiffWithinAt (t, y) (hF (t, y) hq)
    exact (PiLp.contDiff_toLp (p := 2) (E := fun _ : Fin n => ℝ) (𝕜 := ℝ) (n := ∞)).contDiffAt.comp_contDiffWithinAt
      (t, y) h1
  refine hform.congr ?_
  rintro ⟨t, y⟩ hq
  unfold hcRepAK
  dsimp only
  rw [tanCoef_eq_tanForm, hdx' t y hq]
  rfl

/-- **The tangential part of the Hamiltonian field is smooth** on `[0, T] × M`. -/
theorem contMDiffOn_hamTanAK (hA : IsAKMfd A) (hT : 0 < T)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ ι)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × N => f q.1 q.2))
    (hΦ : IsFlowAK (n := n) A T Φ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) (𝓘(ℝ, 𝔼).prod 𝓘(ℝ, 𝔼)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' 𝔼 q.2 (hamTanAK (n := n) A f Φ q.1 q.2) : TangentBundle 𝓘(ℝ, 𝔼) M))
      (Icc 0 T ×ˢ univ) := by
  rintro ⟨t, x⟩ ⟨ht, -⟩
  rw [contMDiffWithinAt_totalSpace]
  refine ⟨contMDiffWithinAt_snd, ?_⟩
  obtain ⟨p, hp⟩ : ∃ p : N, p = Φ t x := ⟨_, rfl⟩
  have hGp : Φ t x ∈ (chart 𝕍 p).source := by
    rw [hp]
    exact mem_extChartAt_source (I := 𝓘(ℝ, 𝕍)) _
  obtain ⟨P, hPdef⟩ : ∃ P : Set (ℝ × M),
      P = {q | q.1 ∈ Icc 0 T ∧ q.2 ∈ (chart 𝔼 x).source ∧ Φ q.1 q.2 ∈ (chart 𝕍 p).source} := ⟨_, rfl⟩
  have hPx : (t, x) ∈ P := by
    rw [hPdef]
    exact ⟨ht, mem_extChartAt_source (I := 𝓘(ℝ, 𝔼)) x, hGp⟩
  have hP : ∀ q ∈ P, q.1 ∈ Icc 0 T ∧ q.2 ∈ (chart 𝔼 x).source ∧ Φ q.1 q.2 ∈ (chart 𝕍 p).source := by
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
  have hmem : (t, chart 𝔼 x x) ∈ flowDomAK (n := n) (ι := ι) T Φ x p :=
    ⟨ht, nf_mem_chartDomF (mem_extChartAt_source (I := 𝓘(ℝ, 𝔼)) x) hGp⟩
  have h2 : ContMDiffWithinAt 𝓘(ℝ, ℝ × 𝔼) 𝓘(ℝ, 𝔼) ∞ (hcRepAK (n := n) A f Φ x p)
      (flowDomAK (n := n) (ι := ι) T Φ x p) (t, chart 𝔼 x x) :=
    (contDiffOn_hcRepAK hA hT hf hΦ x p _ hmem).contMDiffWithinAt
  have hm : MapsTo (fun q : ℝ × M => (q.1, chart 𝔼 x q.2)) P (flowDomAK (n := n) (ι := ι) T Φ x p) :=
    fun q hq => ⟨(hP q hq).1, nf_mem_chartDomF (hP q hq).2.1 (hP q hq).2.2⟩
  have h3 : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, 𝔼)) 𝓘(ℝ, 𝔼) ∞
      (fun q : ℝ × M => hcRepAK (n := n) A f Φ x p (q.1, chart 𝔼 x q.2)) P (t, x) :=
    ContMDiffWithinAt.comp (g := hcRepAK (n := n) A f Φ x p)
      (f := fun q : ℝ × M => (q.1, chart 𝔼 x q.2)) (t, x) h2 h1 hm
  have hev : (fun q : ℝ × M => (trivializationAt 𝔼 (TangentSpace 𝓘(ℝ, 𝔼)) x
        (TotalSpace.mk' 𝔼 q.2 (hamTanAK (n := n) A f Φ q.1 q.2) : TangentBundle 𝓘(ℝ, 𝔼) M)).2)
      =ᶠ[𝓝[P] (t, x)] fun q : ℝ × M => hcRepAK (n := n) A f Φ x p (q.1, chart 𝔼 x q.2) := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hb : q.2 ∈ (trivializationAt 𝔼 (TangentSpace 𝓘(ℝ, 𝔼)) x).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact hsrc q hq
    rw [← trivAt_hamTanAK hA hf (hΦ.lag q.1 (hP q hq).1) (hP q hq).2.1 (hP q hq).2.2]
    show _ = (trivializationAt 𝔼 (TangentSpace 𝓘(ℝ, 𝔼)) x).linearMapAt ℝ q.2 _
    rw [Trivialization.coe_linearMapAt_of_mem _ hb]
  have hA1 : {q : ℝ × M | q.2 ∈ (chart 𝔼 x).source} ∈ 𝓝 (t, x) :=
    ((isOpen_extChartAt_source (I := 𝓘(ℝ, 𝔼)) x).preimage continuous_snd).mem_nhds
      (mem_extChartAt_source (I := 𝓘(ℝ, 𝔼)) x)
  have hA2 : (fun q : ℝ × M => Φ q.1 q.2) ⁻¹' (chart 𝕍 p).source ∈ 𝓝[Icc 0 T ×ˢ univ] (t, x) :=
    (hΦ.continuousOn (t, x) ⟨ht, mem_univ _⟩).preimage_mem_nhdsWithin
      ((isOpen_extChartAt_source (I := 𝓘(ℝ, 𝕍)) p).mem_nhds hGp)
  have hPn : P ∈ 𝓝[Icc 0 T ×ˢ univ] (t, x) := by
    refine Filter.mem_of_superset
      (inter_mem (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hA1)) hA2) ?_
    rintro q ⟨⟨⟨hq1, -⟩, hq2⟩, hq3⟩
    rw [hPdef]
    exact ⟨hq1, hq2, hq3⟩
  exact (h3.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hPx)).mono_of_mem_nhdsWithin hPn

/-- info: 'CWFlow.Ham.contMDiffOn_hamTanAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contMDiffOn_hamTanAK

end CWFlow.Ham
