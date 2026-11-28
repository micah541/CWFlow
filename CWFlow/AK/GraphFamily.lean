import CWFlow.AK.GraphFamilyLocal
import CWFlow.AK.NormalFamily
import CWFlow.Flow.Velocity

/-!
# The graph family of a scalar solution (tier 2, blueprint §`s:sec3` "Existence", E2; Prop. `prop:scalar` (d))

Let `D`, `Ψ` be the output of the Weinstein step (`IsCotDarboux D`, `IsWeinsteinFamily A F D Ψ`) and `u` a solution
of the scalar equation `∂ₜu = P` for the almost Kähler chart operators `akOp D` on `[0, T]`, with `u 0 = 0`
(`exists_akOp_solution`). The graph family is

  `graphFamAK D Ψ g u t = graphMapAK D Ψ (fnOf g (u t))`,

the graph of `d u_t` in the Weinstein charts: `Ψ α (chart α x, d(u_t ∘ (chart α)⁻¹)(chart α x))` in any chart `α`
covering `x` (`AK/GraphFamilyLocal.lean`). Every point is covered at every time by a patch chart of the
partition of unity of the Mantegazza–Martinazzi data (the jets of a solution stay in the domain there), so no
shrinking of the time interval is needed.

* `gf_continuousOn`, `gf_contDiffOn`: joint continuity and smoothness in charts (joint smoothness of the solution
  in charts, `contDiffOn_wOf`, and of its spatial derivative, `contDiffOn_slice_fderiv`);
* `gf_hasDerivWithinAt`: in a patch chart `β`, `∂ₜ` of the family is `D(chart p ∘ Ψ β)(0, d pot)`, since
  `∂ₜ u = PD = pot` of the chart graph (`hasDerivWithinAt_fnOf`, `Pf_akOp`) and `∂ₜ d u = d ∂ₜ u`
  (`hasDerivWithinAt_slice_fderiv`);
* **`isNormalFamilyAK_graph`**: the graph family is a normal family (`IsNormalFamilyAK`) on `[0, T]` starting at
  `F`; the `vel` field is `gf_vel_static`.

The dimension hypothesis `hdim : Fintype.card ι = n + n` (see `AK/WeinsteinAK.lean`) gives the invertibility of
the Jacobians of `chart p ∘ Ψ β`.
-/

open Set Filter Bundle
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle ShortTime ShortTime.HFlow CWFlow.JetRec
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral DifferentialGeometry.Analysis.Elliptic
open scoped ContDiff Matrix Topology Manifold

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
  [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]

/-- **The graph family of a scalar solution**: at time `t`, the graph of `d u_t` in the Weinstein charts. -/
noncomputable def graphFamAK (D : CotDarboux n M) (Ψ : M → 𝕎 → N)
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M) (u : ℝ → SmoothCcTensor g 0 0) (t : ℝ) :
    M → N :=
  graphMapAK D Ψ (Bridge.fnOf g (u t))

variable (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M)

/-- The graph point of `d u_t` at `y`, in the chart `β`, as a function of `(t, y)`. -/
noncomputable def gfW (u : ℝ → SmoothCcTensor g 0 0) (β : M) (q : ℝ × 𝔼) : 𝕎 :=
  graphH (chartRep 𝔼 (Bridge.fnOf g (u q.1)) β) q.2

variable {A : AKMfd ι N} {F : M → N} {D : CotDarboux n M}
  {Ψ : M → EuclideanSpace ℝ (Fin n ⊕ Fin n) → N} {T : ℝ}
  {u : ℝ → SmoothCcTensor g 0 0}

theorem contDiffOn_gfW (hT : 0 < T) (hu : JointlySmoothOn g 0 0 (Icc 0 T) u) (β : M) :
    ContDiffOn ℝ ∞ (gfW g u β) (Icc 0 T ×ˢ (chart 𝔼 β).target) := by
  have hw := Bridge.contDiffOn_wOf g hu β
  have h3 := contDiffOn_slice_fderiv hT (isOpen_chart_target (E := 𝔼) β) hw
  exact (go_cd_graphPt.comp_contDiffOn (contDiffOn_snd.prodMk h3)).congr fun q _ => rfl

/-- On a patch, goodness of the jet for `akOp D` is membership of the chart graph point in `D.O`. -/
theorem good_akOp_iff (v : SmoothCcTensor g 0 0) {α x : M} (hx : x ∈ Bridge.patchU 𝔼 α) :
    OpBridge.good g (akOp D) α x (covJet g 0 0 (2 * 2) v x) ↔
      graphH (chartRep 𝔼 (Bridge.fnOf g v) α) (chart 𝔼 α x) ∈ D.O α := by
  unfold OpBridge.good
  rw [Bridge.cJet_covJet g v hx]
  exact Iff.rfl

/-- The graph point `gfW` read on `ℝ × M` through the chart `β`. -/
noncomputable def gfM (u : ℝ → SmoothCcTensor g 0 0) (β : M) (q : ℝ × M) : 𝕎 :=
  gfW g u β (q.1, chart 𝔼 β q.2)

theorem gfM_continuousWithinAt (hT : 0 < T) (hsm : JointlySmoothOn g 0 0 (Icc 0 T) u) {β : M} {t : ℝ} {x : M}
    (ht : t ∈ Icc (0 : ℝ) T) (hβs : x ∈ (chart 𝔼 β).source) :
    ContinuousWithinAt (gfM g u β) (Icc 0 T ×ˢ univ) (t, x) := by
  have hS : Icc (0 : ℝ) T ×ˢ (chart 𝔼 β).source ∈ 𝓝[Icc 0 T ×ˢ univ] (t, x) :=
    mem_nhdsWithin.2 ⟨univ ×ˢ (chart 𝔼 β).source,
      isOpen_univ.prod (isOpen_extChartAt_source (I := 𝓘(ℝ, 𝔼)) β), ⟨trivial, hβs⟩,
      fun q hq => ⟨hq.2.1, hq.1.2⟩⟩
  have hL : ContinuousOn (fun q : ℝ × M => (q.1, chart 𝔼 β q.2)) (Icc 0 T ×ˢ (chart 𝔼 β).source) :=
    continuous_fst.continuousOn.prodMk
      ((continuousOn_extChartAt (I := 𝓘(ℝ, 𝔼)) β).comp continuous_snd.continuousOn fun q hq => hq.2)
  have hΓ : ContinuousOn (gfM g u β) (Icc 0 T ×ˢ (chart 𝔼 β).source) :=
    (contDiffOn_gfW g hT hsm β).continuousOn.comp hL fun q hq => ⟨hq.1, (chart 𝔼 β).map_source hq.2⟩
  exact (hΓ (t, x) ⟨ht, hβs⟩).mono_of_mem_nhdsWithin hS

theorem gf_eventuallyEq_gfM (hΨ : IsWeinsteinFamily A F D Ψ) {β : M} {t : ℝ} {x : M}
    (hO : IsOpen (D.O β)) (hβs : x ∈ (chart 𝔼 β).source) (hc : gfM g u β (t, x) ∈ D.O β)
    (hΓ : ContinuousWithinAt (gfM g u β) (Icc 0 T ×ˢ univ) (t, x)) :
    (fun q : ℝ × M => graphFamAK D Ψ g u q.1 q.2) =ᶠ[𝓝[Icc 0 T ×ˢ univ] (t, x)] (Ψ β ∘ gfM g u β) := by
  have h1 : ∀ᶠ q in 𝓝[Icc 0 T ×ˢ univ] (t, x), q.2 ∈ (chart 𝔼 β).source :=
    (continuous_snd.continuousWithinAt.eventually_mem
      ((isOpen_extChartAt_source (I := 𝓘(ℝ, 𝔼)) β).mem_nhds hβs))
  have h2 : ∀ᶠ q in 𝓝[Icc 0 T ×ˢ univ] (t, x), gfM g u β q ∈ D.O β :=
    hΓ.eventually_mem (hO.mem_nhds hc)
  filter_upwards [h1, h2] with q hq1 hq2
  exact graphMapAK_eq hΨ (Bridge.contDiffOn_chartRep_fnOf g (u q.1)) ⟨hq1, hq2⟩

variable (hD : IsCotDarboux D)
  (hu : (OpBridge.opData g (isChartOp_akOp hD)).toEquationData.IsSolution g 0 T u)
include hu

/-- **Every point lies in a patch chart covering it at all times.** -/
theorem gf_exists_patch (x : M) :
    ∃ β : M, x ∈ Bridge.patchU 𝔼 β ∧ ∀ t ∈ Icc (0 : ℝ) T, CoversAK D (Bridge.fnOf g (u t)) β x := by
  obtain ⟨i, hi⟩ := (Bridge.patchρ 𝔼 M).exists_pos_of_mem (mem_univ x)
  have hx : x ∈ tsupport (Bridge.patchρ 𝔼 M i) := subset_tsupport _ (Function.mem_support.2 hi.ne')
  have hα := Bridge.tsupport_patchρ_subset i hx
  exact ⟨i.1, hα, fun t ht => ⟨hα.1, (good_akOp_iff g (D := D) (u t) hα).1 (hu.jets_mem t ht x i hx)⟩⟩

/-- **The time derivative of the solution in a patch chart is the potential of the chart graph**, near a good
point. -/
theorem gf_dtW_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {β x : M} (hx : x ∈ Bridge.patchU 𝔼 β)
    (hc : CoversAK D (Bridge.fnOf g (u t)) β x) :
    (fun z => dtW (Bridge.wOf g u β) T (t, z)) =ᶠ[𝓝 (chart 𝔼 β x)]
      potH (D.d β) (graphH (chartRep 𝔼 (Bridge.fnOf g (u t)) β)) := by
  have hf := Bridge.contDiffOn_chartRep_fnOf g (u t)
  have hopen : IsOpen (((chart 𝔼 β).target ∩ graphH (chartRep 𝔼 (Bridge.fnOf g (u t)) β) ⁻¹' D.O β) ∩
      (chart 𝔼 β).symm ⁻¹' Bridge.patchU 𝔼 β) :=
    ((continuousOn_extChartAt_symm (I := 𝓘(ℝ, 𝔼)) β).mono fun z hz => hz.1).isOpen_inter_preimage
      (cd_isOpen_U hD hf β) (Bridge.isOpen_patchU β)
  have hmem : chart 𝔼 β x ∈ ((chart 𝔼 β).target ∩ graphH (chartRep 𝔼 (Bridge.fnOf g (u t)) β) ⁻¹' D.O β) ∩
      (chart 𝔼 β).symm ⁻¹' Bridge.patchU 𝔼 β := by
    refine ⟨⟨(chart 𝔼 β).map_source hx.1, hc.2⟩, ?_⟩
    rw [mem_preimage, (chart 𝔼 β).left_inv hx.1]
    exact hx
  filter_upwards [hopen.mem_nhds hmem] with z hz
  have hzr : chart 𝔼 β ((chart 𝔼 β).symm z) = z := (chart 𝔼 β).right_inv hz.1.1
  have hg : OpBridge.good g (akOp D) β ((chart 𝔼 β).symm z)
      (covJet g 0 0 (2 * 2) (u t) ((chart 𝔼 β).symm z)) :=
    (good_akOp_iff g (u t) hz.2).2 (by rw [hzr]; exact hz.1.2)
  have hd := OpBridge.hasDerivWithinAt_fnOf g (isChartOp_akOp hD) hu ht hz.2 hg
  have hG : (akOp D).GoodAt β (Bridge.fnOf g (u t)) ((chart 𝔼 β).symm z) :=
    And.intro hz.2.1 (by rw [hzr]; exact hz.1.2)
  rw [Pf_akOp hD hf hG, hzr] at hd
  exact hd.derivWithin (uniqueDiffOn_Icc hu.pos t ht)

/-- **The velocity of the graph family at `x`**, in a patch chart `β` covering `x` at all times, read in the
chart `p` of `N`: the image of the vertical vector `(0, d pot)` under `D(chart p ∘ Ψ β)`. -/
theorem gf_hasDerivWithinAt (hΨ : IsWeinsteinFamily A F D Ψ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {β x : M}
    (hx : x ∈ Bridge.patchU 𝔼 β) (hc : ∀ s ∈ Icc (0 : ℝ) T, CoversAK D (Bridge.fnOf g (u s)) β x) {p : N}
    (hp : graphFamAK D Ψ g u t x ∈ (chart 𝕍 p).source) :
    HasDerivWithinAt (fun s => chart 𝕍 p (graphFamAK D Ψ g u s x))
      (fderiv ℝ (chart 𝕍 p ∘ Ψ β) (graphH (chartRep 𝔼 (Bridge.fnOf g (u t)) β) (chart 𝔼 β x))
        (vertL (fderiv ℝ (potH (D.d β) (graphH (chartRep 𝔼 (Bridge.fnOf g (u t)) β))) (chart 𝔼 β x))))
      (Icc 0 T) t := by
  have hz : chart 𝔼 β x ∈ (chart 𝔼 β).target := (chart 𝔼 β).map_source hx.1
  have hw := Bridge.contDiffOn_wOf g hu.smooth β
  have hs := hasDerivWithinAt_slice_fderiv hu.pos (isOpen_chart_target (E := 𝔼) β) hw ht hz
  rw [(gf_dtW_eq g hD hu ht hx (hc t ht)).fderiv_eq] at hs
  have hΓ : HasDerivWithinAt (fun s => graphH (chartRep 𝔼 (Bridge.fnOf g (u s)) β) (chart 𝔼 β x))
      (vertL (fderiv ℝ (potH (D.d β) (graphH (chartRep 𝔼 (Bridge.fnOf g (u t)) β))) (chart 𝔼 β x)))
      (Icc 0 T) t := by
    have h1 := (vertL.hasFDerivAt.comp_hasDerivWithinAt t hs).const_add (horL (chart 𝔼 β x))
    refine h1.congr (fun s _ => ?_) ?_
    · exact graphPt_eq (chart 𝔼 β x) (fderiv ℝ (chartRep 𝔼 (Bridge.fnOf g (u s)) β) (chart 𝔼 β x))
    · exact graphPt_eq (chart 𝔼 β x) (fderiv ℝ (chartRep 𝔼 (Bridge.fnOf g (u t)) β) (chart 𝔼 β x))
  have hmem : graphH (chartRep 𝔼 (Bridge.fnOf g (u t)) β) (chart 𝔼 β x) ∈ obW (ι := ι) D Ψ β p := by
    refine ⟨(hc t ht).2, ?_⟩
    have hp' : graphMapAK D Ψ (Bridge.fnOf g (u t)) x ∈ (chart 𝕍 p).source := hp
    rw [graphMapAK_eq hΨ (Bridge.contDiffOn_chartRep_fnOf g (u t)) (hc t ht)] at hp'
    exact hp'
  have hT' : HasFDerivAt (chart 𝕍 p ∘ Ψ β)
      (fderiv ℝ (chart 𝕍 p ∘ Ψ β) (graphH (chartRep 𝔼 (Bridge.fnOf g (u t)) β) (chart 𝔼 β x)))
      (graphH (chartRep 𝔼 (Bridge.fnOf g (u t)) β) (chart 𝔼 β x)) :=
    (((hΨ.smooth β p).contDiffAt ((isOpen_obW hD hΨ β p).mem_nhds hmem)).differentiableAt
      (by simp)).hasFDerivAt
  refine (hT'.comp_hasDerivWithinAt t hΓ).congr (fun s hs => ?_) ?_
  · exact congrArg (chart 𝕍 p) (graphMapAK_eq hΨ (Bridge.contDiffOn_chartRep_fnOf g (u s)) (hc s hs))
  · exact congrArg (chart 𝕍 p) (graphMapAK_eq hΨ (Bridge.contDiffOn_chartRep_fnOf g (u t)) (hc t ht))

/-- **Joint continuity of the graph family.** -/
theorem gf_continuousOn (hΨ : IsWeinsteinFamily A F D Ψ) :
    ContinuousOn (fun q : ℝ × M => graphFamAK D Ψ g u q.1 q.2) (Icc 0 T ×ˢ univ) := by
  rintro ⟨t, x⟩ ⟨ht, -⟩
  obtain ⟨β, hxβ, hc⟩ := gf_exists_patch g hD hu x
  have hc0 : gfM g u β (t, x) ∈ D.O β := (hc t ht).2
  have hΓt := gfM_continuousWithinAt g hu.pos hu.smooth ht hxβ.1
  have hΨc : ContinuousAt (Ψ β) (gfM g u β (t, x)) :=
    (hΨ.continuousOn β).continuousAt ((hD.darboux β).isOpen.mem_nhds hc0)
  have hev := gf_eventuallyEq_gfM g hΨ (hD.darboux β).isOpen hxβ.1 hc0 hΓt
  exact (hΨc.comp_continuousWithinAt hΓt).congr_of_eventuallyEq hev
    (hev.eq_of_nhdsWithin ⟨ht, mem_univ x⟩)

/-- **Joint smoothness of the graph family in charts.** -/
theorem gf_contDiffOn (hΨ : IsWeinsteinFamily A F D Ψ) (α : M) (p : N) :
    ContDiffOn ℝ ∞ (flowRepAK (n := n) (ι := ι) (graphFamAK D Ψ g u) α p)
      (flowDomAK (n := n) (ι := ι) T (graphFamAK D Ψ g u) α p) := by
  rintro ⟨t, y⟩ ⟨ht, hy⟩
  obtain ⟨β, -, hc⟩ := gf_exists_patch g hD hu ((chart 𝔼 α).symm y)
  have hβ := hc t ht
  have hov : y ∈ overlap 𝔼 α β := ⟨hy.1, hβ.1⟩
  have hLc : ContDiffOn ℝ ∞ (fun q : ℝ × 𝔼 => (q.1, transition 𝔼 α β q.2)) (Icc 0 T ×ˢ overlap 𝔼 α β) :=
    contDiffOn_fst.prodMk ((contDiffOn_transition (E := 𝔼) α β).comp contDiffOn_snd fun q hq => hq.2)
  have hΓ : ContDiffOn ℝ ∞ (fun q : ℝ × 𝔼 => gfW g u β (q.1, transition 𝔼 α β q.2))
      (Icc 0 T ×ˢ overlap 𝔼 α β) :=
    (contDiffOn_gfW g hu.pos hu.smooth β).comp hLc
      fun q hq => ⟨hq.1, mapsTo_transition (E := 𝔼) α β hq.2⟩
  have hmem : gfW g u β (t, transition 𝔼 α β y) ∈ obW (ι := ι) D Ψ β p := by
    refine ⟨hβ.2, ?_⟩
    have h2 : graphMapAK D Ψ (Bridge.fnOf g (u t)) ((chart 𝔼 α).symm y) ∈ (chart 𝕍 p).source := hy.2
    rw [graphMapAK_eq hΨ (Bridge.contDiffOn_chartRep_fnOf g (u t)) hβ] at h2
    exact h2
  have hT' := (hΨ.smooth β p).contDiffAt ((isOpen_obW hD hΨ β p).mem_nhds hmem)
  have hH := hT'.comp_contDiffWithinAt (t, y) (hΓ (t, y) ⟨ht, hov⟩)
  have hS : Icc (0 : ℝ) T ×ˢ overlap 𝔼 α β ∈
      𝓝[flowDomAK (n := n) (ι := ι) T (graphFamAK D Ψ g u) α p] (t, y) :=
    mem_nhdsWithin.2 ⟨univ ×ˢ overlap 𝔼 α β, isOpen_univ.prod (isOpen_overlap (E := 𝔼) α β),
      ⟨trivial, hov⟩, fun q hq => ⟨hq.2.1, hq.1.2⟩⟩
  have hev : flowRepAK (n := n) (ι := ι) (graphFamAK D Ψ g u) α p
      =ᶠ[𝓝[flowDomAK (n := n) (ι := ι) T (graphFamAK D Ψ g u) α p] (t, y)]
      ((chart 𝕍 p ∘ Ψ β) ∘ fun q : ℝ × 𝔼 => gfW g u β (q.1, transition 𝔼 α β q.2)) := by
    filter_upwards [hS, nhdsWithin_le_of_mem hS
      ((hΓ.continuousOn (t, y) ⟨ht, hov⟩) ((hD.darboux β).isOpen.mem_nhds hβ.2))] with q hq1 hq2
    exact congrArg (chart 𝕍 p) (graphMapAK_eq hΨ (Bridge.contDiffOn_chartRep_fnOf g (u q.1))
      ⟨hq1.2.2, hq2⟩)
  exact (hH.mono_of_mem_nhdsWithin hS).congr_of_eventuallyEq hev (hev.eq_of_nhdsWithin ⟨ht, hy⟩)

/-- **The graph family is a normal family on `[0, T]`** (blueprint Prop. `prop:scalar` (d), Claim `claim33`
hypothesis). -/
theorem isNormalFamilyAK_graphFam (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A)
    (hΨ : IsWeinsteinFamily A F D Ψ) : IsNormalFamilyAK (n := n) A T (graphFamAK D Ψ g u) where
  continuousOn := gf_continuousOn g hD hu hΨ
  smooth α p := gf_contDiffOn g hD hu hΨ α p
  lag t ht := by
    have hcont : Continuous (graphFamAK D Ψ g u t) :=
      (gf_continuousOn g hD hu hΨ).comp_continuous (continuous_const.prodMk continuous_id)
        fun x => ⟨ht, mem_univ x⟩
    exact isLagImmAK_graphMapAK hdim hD hΨ (Bridge.contDiffOn_chartRep_fnOf g (u t)) hcont
      fun x => (gf_exists_patch g hD hu x).imp fun β h => h.2 t ht
  vel t ht α p y hy := by
    obtain ⟨β, hxβ, hc⟩ := gf_exists_patch g hD hu ((chart 𝔼 α).symm y)
    obtain ⟨c, hcv⟩ := gf_vel_static hdim hA hD hΨ (Bridge.contDiffOn_chartRep_fnOf g (u t)) hy (hc t ht)
    exact ⟨c, (gf_hasDerivWithinAt g hD hu hΨ ht hxβ hc hy.2).congr_deriv hcv⟩

/-- The graph family starts at `F`. -/
theorem graphFamAK_zero (hΨ : IsWeinsteinFamily A F D Ψ) : graphFamAK D Ψ g u 0 = F := by
  rw [graphFamAK, hu.initial, Bridge.fnOf_zero]
  exact graphMapAK_zero hΨ

/-- **The graph family of a scalar solution is a normal family starting at `F`** (blueprint §`s:sec3`,
"Existence", E2). -/
theorem isNormalFamilyAK_graph (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A)
    (hΨ : IsWeinsteinFamily A F D Ψ) :
    ∃ T' > 0, IsNormalFamilyAK (n := n) A T' (graphFamAK D Ψ g u) ∧ graphFamAK D Ψ g u 0 = F :=
  ⟨T, hu.pos, isNormalFamilyAK_graphFam g hD hu hdim hA hΨ, graphFamAK_zero g hD hu hΨ⟩

/-- info: 'CWFlow.AK.isNormalFamilyAK_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isNormalFamilyAK_graph

end CWFlow.AK
