import CWFlow.Weinstein.Global
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.SmoothDependence.GlobalClosedManifold
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# A global first guess without geodesics: a spray on a compact manifold (blueprint Prop. `prop:weinstein` (i))

Let `N` be a compact Hausdorff manifold modelled on a finite-dimensional space `W` (for the target of the flow,
`W = EuclideanSpace ℝ ι`). We build a smooth "spray-like" map `e : N → (K → ℝ) → N`, defined for `c` in a ball,
with `e y 0 = y` and whose derivative in `c` at `c = 0` is onto `T_y N`, with explicit coefficients.

Construction (everything in charts, `chart W p = extChartAt 𝓘(ℝ, W) p`):
* finitely many smooth bump functions `ψ k`, centred at `pt k`, with `tsupport (ψ k)` in the chart source at `pt k`
  and `∑ k, (ψ k y)² > 0` everywhere (compactness);
* the vector fields `X (k, j) y = ψ k y • ∂ⱼ` (the `j`-th basis vector of the chart at `pt k`), smooth sections of
  `TN`; each has a flow `Fl (k, j)`, jointly smooth for short times (DG,
  `global_flow_jointContMDiffOn_on_closed_manifold`);
* `e y c = Fl_{K_r}(c_{K_r}) ∘ ⋯ ∘ Fl_{K_1}(c_{K_1}) (y)` along a fixed enumeration of `K`.

The output is the structure `Spray` with property `Spray.IsSpray`:
* `Xp p i y : W` is the field `X i` at `y`, read in the chart at `p`; it transforms by the derivative of the change of
  chart (`Xp_transition`) and is smooth in the chart (`contDiffOn_Xp`);
* `hasFDerivAt`: in every chart `p`, `D_c (chart p ∘ e y) (0) = ∑ i, cᵢ • Xp p i y`;
* `coefIn p y : W →L[ℝ] (K → ℝ)` gives coefficients of a vector `v` given in the chart `p` at `y`:
  `∑ i, coefIn p y v i • Xp p i y = v` (`coef_sum`), jointly smooth in `(y, v)` in the chart (`contDiffOn_coefIn`).
-/

open Set Filter Function Bundle
open DifferentialGeometry.Analysis.ODE
open scoped ContDiff Topology Manifold

noncomputable section

set_option linter.unusedSectionVars false

namespace CWFlow.AK

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace W N]

/-! ### The output -/

variable (W N) in
/-- The data of a spray on `N`: an index type `K`, a radius `δ`, the map `e : N → (K → ℝ) → N`, the fields
`Xp p i y` (the `i`-th field at `y`, read in the chart at `p`) and the coefficients `coefIn p y v` of a vector `v`
given in the chart at `p` at the point `y`. -/
structure Spray where
  /-- the index type of the parameters -/
  K : Type
  [instFintype : Fintype K]
  /-- the radius of the parameter ball -/
  δ : ℝ
  /-- the spray map, meaningful for `c ∈ Metric.ball 0 δ` -/
  e : N → (K → ℝ) → N
  /-- `Xp p i y`: the `i`-th vector field at `y`, read in the chart at `p` (meaningful for `y` in its source) -/
  Xp : N → K → N → W
  /-- `coefIn p y v`: coefficients of the vector `v`, given in the chart at `p` at the point `y` -/
  coefIn : N → N → W →L[ℝ] (K → ℝ)

attribute [instance] Spray.instFintype

/-- **A spray** (blueprint Prop. `prop:weinstein` (i), "without geodesics"):
* `e y 0 = y`, and `e` is smooth on `N × ball 0 δ`;
* read in any chart `p`, the derivative of `c ↦ e y c` at `c = 0` is `c ↦ ∑ i, c i • Xp p i y`;
* the fields `Xp p i` transform by the derivative of the change of chart, and are smooth in the chart;
* `coefIn p y` is linear, smooth in `(y, v)` in the chart `p`, and `∑ i, coefIn p y v i • Xp p i y = v`. -/
structure Spray.IsSpray (S : Spray W N) : Prop where
  pos : 0 < S.δ
  zero : ∀ y, S.e y 0 = y
  smooth : ContMDiffOn (𝓘(ℝ, W).prod 𝓘(ℝ, S.K → ℝ)) 𝓘(ℝ, W) ∞ (fun q : N × (S.K → ℝ) => S.e q.1 q.2)
    (univ ×ˢ Metric.ball 0 S.δ)
  contDiffOn_chart : ∀ p p' : N, ContDiffOn ℝ ∞
    (fun z : W × (S.K → ℝ) => chart W p (S.e ((chart W p').symm z.1) z.2))
    {z | z.1 ∈ (chart W p').target ∧ z.2 ∈ Metric.ball 0 S.δ ∧
      S.e ((chart W p').symm z.1) z.2 ∈ (chart W p).source}
  hasFDerivAt : ∀ p y : N, y ∈ (chart W p).source →
    HasFDerivAt (fun c => chart W p (S.e y c))
      (∑ i, (ContinuousLinearMap.proj i : (S.K → ℝ) →L[ℝ] ℝ).smulRight (S.Xp p i y)) 0
  Xp_transition : ∀ (p q : N) (i : S.K) (y : N), y ∈ (chart W p).source → y ∈ (chart W q).source →
    S.Xp q i y = fderiv ℝ (transition W p q) (chart W p y) (S.Xp p i y)
  contDiffOn_Xp : ∀ (p : N) (i : S.K),
    ContDiffOn ℝ ∞ (fun x => S.Xp p i ((chart W p).symm x)) (chart W p).target
  coef_sum : ∀ (p y : N) (v : W), y ∈ (chart W p).source → ∑ i, S.coefIn p y v i • S.Xp p i y = v
  contDiffOn_coefIn : ∀ p : N, ContDiffOn ℝ ∞ (fun z : W × W => S.coefIn p ((chart W p).symm z.1) z.2)
    ((chart W p).target ×ˢ univ)

/-! ### Charts and coordinate changes -/

section Charts

variable [IsManifold 𝓘(ℝ, W) ∞ N]

theorem tangentCoordChange_eq_fderiv (a b y : N) :
    tangentCoordChange 𝓘(ℝ, W) a b y = fderiv ℝ (transition W a b) (chart W a y) := by
  rw [tangentCoordChange_def, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  rfl

theorem contMDiffAt_tangentCoordChange {a b x₀ : N} (ha : x₀ ∈ (chart W a).source)
    (hb : x₀ ∈ (chart W b).source) :
    ContMDiffAt 𝓘(ℝ, W) 𝓘(ℝ, W →L[ℝ] W) ∞ (tangentCoordChange 𝓘(ℝ, W) a b) x₀ := by
  have : IsManifold 𝓘(ℝ, W) (∞ + 1) N := inferInstanceAs (IsManifold 𝓘(ℝ, W) ∞ N)
  have hc : (tangentBundleCore 𝓘(ℝ, W) N).IsContMDiff 𝓘(ℝ, W) ∞ :=
    tangentBundleCore.isContMDiff (n := ∞)
  have h := (tangentBundleCore 𝓘(ℝ, W) N).contMDiffOn_coordChange 𝓘(ℝ, W) (n := ∞) (achart W a)
    (achart W b)
  simp only [tangentBundleCore_baseSet, coe_achart] at h
  rw [extChartAt_source] at ha hb
  exact h.contMDiffAt (((chartAt W a).open_source.inter (chartAt W b).open_source).mem_nhds ⟨ha, hb⟩)

theorem trivializationAt_snd_eq {x₀ y : N} (hy : y ∈ (chartAt W x₀).source) (v : TangentSpace 𝓘(ℝ, W) y) :
    (trivializationAt W (TangentSpace 𝓘(ℝ, W)) x₀ ⟨y, v⟩).2 = tangentCoordChange 𝓘(ℝ, W) y x₀ y v := by
  have hb : y ∈ (trivializationAt W (TangentSpace 𝓘(ℝ, W)) x₀).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]; exact hy
  have h1 : (trivializationAt W (TangentSpace 𝓘(ℝ, W)) x₀ ⟨y, v⟩).2 =
      (trivializationAt W (TangentSpace 𝓘(ℝ, W)) x₀).continuousLinearMapAt ℝ y v := by
    show _ = (trivializationAt W (TangentSpace 𝓘(ℝ, W)) x₀).linearMapAt ℝ y v
    rw [Trivialization.coe_linearMapAt_of_mem _ hb]
  rw [h1, TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (I := 𝓘(ℝ, W)) hy]
  rfl

/-- The vector field equal to the constant `w` in the chart at `a`, as a tangent vector at `y` (meaningful on the
chart source). -/
def coordField (a : N) (w : W) (y : N) : TangentSpace 𝓘(ℝ, W) y :=
  tangentCoordChange 𝓘(ℝ, W) a y y w

/-- The coordinate field `y ↦ w` (constant in the chart at `a`) is a smooth section over the chart source. -/
theorem contMDiffOn_coordField (a : N) (w : W) :
    ContMDiffOn 𝓘(ℝ, W) (𝓘(ℝ, W).prod 𝓘(ℝ, W)) ∞
      (fun y => (TotalSpace.mk' W y (coordField a w y) : TangentBundle 𝓘(ℝ, W) N))
      (chartAt W a).source := by
  intro x₀ hx₀
  rw [contMDiffWithinAt_section]
  have hx₀' : x₀ ∈ (chart W a).source := by rwa [extChartAt_source]
  have hT : ContMDiffAt 𝓘(ℝ, W) 𝓘(ℝ, W) ∞ (fun y => tangentCoordChange 𝓘(ℝ, W) a x₀ y w) x₀ :=
    (contMDiffAt_tangentCoordChange hx₀' (mem_extChartAt_source x₀)).clm_apply contMDiffAt_const
  have key : ∀ y, y ∈ (chartAt W a).source → y ∈ (chartAt W x₀).source →
      (trivializationAt W (TangentSpace 𝓘(ℝ, W)) x₀ ⟨y, coordField a w y⟩).2 =
        tangentCoordChange 𝓘(ℝ, W) a x₀ y w := by
    intro y hya hy0
    rw [trivializationAt_snd_eq hy0]
    refine tangentCoordChange_comp ⟨⟨?_, mem_extChartAt_source y⟩, ?_⟩
    · rwa [extChartAt_source]
    · rwa [extChartAt_source]
  refine hT.contMDiffWithinAt.congr_of_eventuallyEq ?_ (key x₀ hx₀ (mem_chart_source W x₀))
  filter_upwards [nhdsWithin_le_nhds ((chartAt W x₀).open_source.mem_nhds (mem_chart_source W x₀)),
    self_mem_nhdsWithin] with y hy0 hya
  exact key y hya hy0

/-- `ψ • g` is smooth at `x₀` if `ψ` is, and `g` is smooth at `x₀` whenever `x₀ ∈ tsupport ψ`. -/
theorem contMDiffAt_smul_of_tsupport {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ψ : N → ℝ} {g : N → G} {x₀ : N} (hψ : ContMDiffAt 𝓘(ℝ, W) 𝓘(ℝ, ℝ) ∞ ψ x₀)
    (hg : x₀ ∈ tsupport ψ → ContMDiffAt 𝓘(ℝ, W) 𝓘(ℝ, G) ∞ g x₀) :
    ContMDiffAt 𝓘(ℝ, W) 𝓘(ℝ, G) ∞ (fun y => ψ y • g y) x₀ := by
  by_cases hx : x₀ ∈ tsupport ψ
  · exact hψ.smul (hg hx)
  · exact contMDiffAt_of_notMem (fun h => hx (tsupport_smul_subset_left _ _ h)) _

theorem contDiffOn_chart_symm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : N → G} {p : N}
    (hg : ContMDiffOn 𝓘(ℝ, W) 𝓘(ℝ, G) ∞ g (chart W p).source) :
    ContDiffOn ℝ ∞ (fun x => g ((chart W p).symm x)) (chart W p).target := by
  rw [← contMDiffOn_iff_contDiffOn]
  exact hg.comp (contMDiffOn_extChartAt_symm p) (fun x hx => (chart W p).map_target hx)

/-- The derivative of a curve through `y`, read in the chart at `p`. -/
theorem hasDerivAt_chart_curve {p : N} (Φ : ℝ → N) (v : W)
    (hd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, W) Φ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v))
    (hy : Φ 0 ∈ (chart W p).source) :
    HasDerivAt (fun t => chart W p (Φ t)) (tangentCoordChange 𝓘(ℝ, W) (Φ 0) p (Φ 0) v) 0 := by
  have hy' : Φ 0 ∈ (chartAt W p).source := by rwa [extChartAt_source] at hy
  have h := (hasMFDerivAt_extChartAt (I := 𝓘(ℝ, W)) hy').comp 0 hd
  rw [mfderiv_chartAt_eq_tangentCoordChange hy', hasMFDerivAt_iff_hasFDerivAt] at h
  rw [hasDerivAt_iff_hasFDerivAt]
  exact h.congr_fderiv (by
    ext
    show tangentCoordChange 𝓘(ℝ, W) (Φ 0) p (Φ 0) ((1 : ℝ →L[ℝ] ℝ).smulRight v 1) =
      ContinuousLinearMap.toSpanSingleton ℝ (tangentCoordChange 𝓘(ℝ, W) (Φ 0) p (Φ 0) v) 1
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, one_smul,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul])

end Charts

/-! ### Bump functions -/

section Bumps

variable [IsManifold 𝓘(ℝ, W) ∞ N]

theorem exists_bumps [CompactSpace N] [T2Space N] :
    ∃ (m : ℕ) (pt : Fin m → N) (ψ : (k : Fin m) → SmoothBumpFunction 𝓘(ℝ, W) (pt k)),
      ∀ y, ∃ k, 0 < ψ k y := by
  classical
  let f : (c : N) → SmoothBumpFunction 𝓘(ℝ, W) c := fun c => Classical.arbitrary _
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun c => support (f c))
    (fun c => (f c).isOpen_support)
    (fun y _ => mem_iUnion.2 ⟨y, by rw [mem_support, SmoothBumpFunction.eq_one]; exact one_ne_zero⟩)
  refine ⟨t.card, fun k => (t.equivFin.symm k : N), fun k => f _, fun y => ?_⟩
  obtain ⟨c, hct, hyc⟩ := mem_iUnion₂.1 (ht (mem_univ y))
  refine ⟨t.equivFin ⟨c, hct⟩, ?_⟩
  show 0 < f (t.equivFin.symm (t.equivFin ⟨c, hct⟩) : N) y
  rw [Equiv.symm_apply_apply]
  exact lt_of_le_of_ne (f c).nonneg (Ne.symm hyc)

end Bumps

theorem exists_pos_le {K : Type*} [Finite K] (T : K → ℝ) (hT : ∀ k, 0 < T k) :
    ∃ δ > 0, ∀ k, δ ≤ T k := by
  rcases isEmpty_or_nonempty K with hK | hK
  · exact ⟨1, one_pos, fun k => (IsEmpty.false k).elim⟩
  · cases nonempty_fintype K
    obtain ⟨k₀, -, hk₀⟩ := Finset.exists_min_image Finset.univ T Finset.univ_nonempty
    exact ⟨T k₀, hT k₀, fun k => hk₀ k (Finset.mem_univ k)⟩

/-! ### Composition of flows -/

section Compose

/-- `eList Fl [k₁, …, k_r] y c = Fl k₁ (⋯ (Fl k_r y (c k_r)) ⋯) (c k₁)`. -/
def eList {K : Type*} (Fl : K → N → ℝ → N) : List K → N → (K → ℝ) → N
  | [], y, _ => y
  | k :: l, y, c => Fl k (eList Fl l y c) (c k)

variable {K : Type*} (Fl : K → N → ℝ → N) (h0 : ∀ k x, Fl k x 0 = x)
include h0

theorem eList_of_forall_eq_zero :
    ∀ (l : List K) (y : N) (c : K → ℝ), (∀ k ∈ l, c k = 0) → eList Fl l y c = y
  | [], _, _, _ => rfl
  | k :: l, y, c, hc => by
    simp only [eList]
    rw [hc k (by simp), h0, eList_of_forall_eq_zero l y c (fun j hj => hc j (by simp [hj]))]

theorem eList_eq_of_forall_ne :
    ∀ (l : List K), l.Nodup → ∀ (i : K), i ∈ l → ∀ (y : N) (c : K → ℝ), (∀ j, j ≠ i → c j = 0) →
      eList Fl l y c = Fl i y (c i)
  | [], _, i, hi, _, _, _ => absurd hi (by simp)
  | k :: l, hnd, i, hi, y, c, hc => by
    rw [List.nodup_cons] at hnd
    simp only [eList]
    by_cases hki : k = i
    · subst hki
      rw [eList_of_forall_eq_zero Fl h0 l y c (fun j hj => hc j (fun h => hnd.1 (h ▸ hj)))]
    · have hil : i ∈ l := by
        rcases List.mem_cons.1 hi with h | h
        · exact absurd h.symm hki
        · exact h
      rw [eList_eq_of_forall_ne l hnd.2 i hil y c hc, hc k hki, h0]

omit h0

variable [IsManifold 𝓘(ℝ, W) ∞ N]

theorem contMDiffOn_eList [Fintype K] {δ : ℝ} {T : K → ℝ} (hδ : ∀ k, δ ≤ T k)
    (hsm : ∀ k, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, W)) 𝓘(ℝ, W) ∞ (fun q : ℝ × N => Fl k q.2 q.1)
      (Ioo (-T k) (T k) ×ˢ univ)) :
    ∀ l : List K, ContMDiffOn (𝓘(ℝ, W).prod 𝓘(ℝ, K → ℝ)) 𝓘(ℝ, W) ∞
      (fun q : N × (K → ℝ) => eList Fl l q.1 q.2) (univ ×ˢ Metric.ball 0 δ)
  | [] => contMDiffOn_fst
  | k :: l => by
    have ih := contMDiffOn_eList hδ hsm l
    have hck : ContMDiff (𝓘(ℝ, W).prod 𝓘(ℝ, K → ℝ)) 𝓘(ℝ, ℝ) ∞ (fun q : N × (K → ℝ) => q.2 k) :=
      (contDiff_apply ℝ ℝ k).contMDiff.comp contMDiff_snd
    have hpair : ContMDiffOn (𝓘(ℝ, W).prod 𝓘(ℝ, K → ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, W)) ∞
        (fun q : N × (K → ℝ) => (q.2 k, eList Fl l q.1 q.2)) (univ ×ˢ Metric.ball 0 δ) :=
      hck.contMDiffOn.prodMk ih
    refine (hsm k).comp hpair ?_
    rintro q ⟨-, hq⟩
    have h1 : |q.2 k| < δ := by
      have := norm_le_pi_norm q.2 k
      rw [mem_ball_zero_iff] at hq
      rw [← Real.norm_eq_abs]; linarith
    have := hδ k
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · linarith [neg_abs_le (q.2 k)]
    · linarith [le_abs_self (q.2 k)]

theorem hasFDerivAt_eList [Fintype K] [DecidableEq K] (h0 : ∀ k x, Fl k x 0 = x) {δ : ℝ} (hδ : 0 < δ)
    (l : List K) (hnd : l.Nodup) (hl : ∀ k, k ∈ l)
    (hsm : ContMDiffOn (𝓘(ℝ, W).prod 𝓘(ℝ, K → ℝ)) 𝓘(ℝ, W) ∞
      (fun q : N × (K → ℝ) => eList Fl l q.1 q.2) (univ ×ˢ Metric.ball 0 δ))
    {p y : N} (hy : y ∈ (chart W p).source) (V : K → W)
    (hV : ∀ k, HasDerivAt (fun t => chart W p (Fl k y t)) (V k) 0) :
    HasFDerivAt (fun c => chart W p (eList Fl l y c))
      (∑ k, (ContinuousLinearMap.proj k : (K → ℝ) →L[ℝ] ℝ).smulRight (V k)) 0 := by
  set G := fun c : K → ℝ => chart W p (eList Fl l y c) with hGdef
  have he0 : eList Fl l y 0 = y := eList_of_forall_eq_zero Fl h0 l y 0 (fun _ _ => rfl)
  have hGs : ContMDiffAt 𝓘(ℝ, K → ℝ) 𝓘(ℝ, W) ∞ (fun c => eList Fl l y c) 0 := by
    have h1 : ContMDiffOn 𝓘(ℝ, K → ℝ) 𝓘(ℝ, W) ∞ (fun c => eList Fl l y c) (Metric.ball 0 δ) :=
      hsm.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun c hc => ⟨mem_univ _, hc⟩)
    exact h1.contMDiffAt (Metric.ball_mem_nhds 0 hδ)
  have hsrc : eList Fl l y 0 ∈ (chartAt W p).source := by
    rw [he0, ← extChartAt_source (I := 𝓘(ℝ, W))]; exact hy
  have hGd : DifferentiableAt ℝ G 0 := by
    have h2 : ContMDiffAt 𝓘(ℝ, K → ℝ) 𝓘(ℝ, W) ∞ G 0 := (contMDiffAt_extChartAt' hsrc).comp 0 hGs
    exact (contMDiffAt_iff_contDiffAt.1 h2).differentiableAt (by simp)
  have hline : ∀ k, HasDerivAt (fun t : ℝ => t • (Pi.single k 1 : K → ℝ)) (Pi.single k 1) 0 := fun k => by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k (1 : ℝ) : K → ℝ)
  have hval : ∀ k, fderiv ℝ G 0 (Pi.single k 1) = V k := fun k => by
    have h1 : HasDerivAt (G ∘ fun t : ℝ => t • (Pi.single k 1 : K → ℝ)) (fderiv ℝ G 0 (Pi.single k 1)) 0 :=
      hGd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline k) (by simp)
    have h2 : (G ∘ fun t : ℝ => t • (Pi.single k 1 : K → ℝ)) = fun t => chart W p (Fl k y t) := by
      funext t
      simp only [Function.comp_apply, hGdef]
      rw [eList_eq_of_forall_ne Fl h0 l hnd k (hl k) y _ (fun j hj => by simp [hj])]
      simp
    rw [h2] at h1
    exact h1.unique (hV k)
  have hfd : fderiv ℝ G 0 = ∑ k, (ContinuousLinearMap.proj k : (K → ℝ) →L[ℝ] ℝ).smulRight (V k) := by
    apply ContinuousLinearMap.coe_injective
    refine (Pi.basisFun ℝ K).ext fun i => ?_
    simp [hval, Pi.single_apply]
  rw [← hfd]
  exact hGd.hasFDerivAt

end Compose

/-! ### The fields and the coefficients -/

section Fields

variable [IsManifold 𝓘(ℝ, W) ∞ N] [T2Space N]
variable {m : ℕ} (pt : Fin m → N) (ψ : (k : Fin m) → SmoothBumpFunction 𝓘(ℝ, W) (pt k))

/-- The index type: a bump function and a basis vector. -/
abbrev Idx (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (m : ℕ) :=
  Fin m × Fin (Module.finrank ℝ W)

/-- The field `X (k, j) y = ψ k y • ∂ⱼ`, with `∂ⱼ` the `j`-th basis vector of the chart at `pt k`, read in the chart
at `y`. -/
def Xw (kj : Idx W m) (y : N) : W :=
  ψ kj.1 y • tangentCoordChange 𝓘(ℝ, W) (pt kj.1) y y (Module.finBasis ℝ W kj.2)

/-- The field `X kj` as a tangent vector at `y`. -/
def Xv (kj : Idx W m) (y : N) : TangentSpace 𝓘(ℝ, W) y := Xw (W := W) pt ψ kj y

/-- The field `X kj` at `y`, read in the chart at `p`. -/
def XpOf (p : N) (kj : Idx W m) (y : N) : W :=
  tangentCoordChange 𝓘(ℝ, W) y p y (Xw pt ψ kj y)

/-- `∑ k, (ψ k y)²`. -/
def sumSq (y : N) : ℝ := ∑ k, ψ k y ^ 2

/-- The coefficients of a vector given in the chart at `p` at the point `y`. -/
def coefOf (p y : N) : W →L[ℝ] (Idx W m → ℝ) :=
  ContinuousLinearMap.pi fun kj => ψ kj.1 y • ((sumSq pt ψ y)⁻¹ •
    (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ W).coord kj.2) ∘L
      tangentCoordChange 𝓘(ℝ, W) p (pt kj.1) y))

theorem contMDiff_Xw (kj : Idx W m) :
    ContMDiff 𝓘(ℝ, W) (𝓘(ℝ, W).prod 𝓘(ℝ, W)) ∞
      (fun y => (TotalSpace.mk' W y (Xv pt ψ kj y) : TangentBundle 𝓘(ℝ, W) N)) :=
  ContMDiffOn.smul_section_of_tsupport (s := coordField (pt kj.1) (Module.finBasis ℝ W kj.2))
    (ψ kj.1).contMDiff.contMDiffOn (chartAt W (pt kj.1)).open_source
    (ψ kj.1).tsupport_subset_chartAt_source (contMDiffOn_coordField _ _)

theorem mem_source_of_ne {k : Fin m} {y : N} (h : ψ k y ≠ 0) : y ∈ (chart W (pt k)).source := by
  rw [extChartAt_source]; exact (ψ k).support_subset_source (mem_support.2 h)

theorem XpOf_eq {p y : N} (hy : y ∈ (chart W p).source) (kj : Idx W m) :
    XpOf pt ψ p kj y = ψ kj.1 y • tangentCoordChange 𝓘(ℝ, W) (pt kj.1) p y (Module.finBasis ℝ W kj.2) := by
  unfold XpOf Xw
  rw [map_smul]
  by_cases h : ψ kj.1 y = 0
  · simp [h]
  · rw [tangentCoordChange_comp ⟨⟨mem_source_of_ne pt ψ h, mem_extChartAt_source y⟩, hy⟩]

theorem XpOf_transition {p q y : N} (hp : y ∈ (chart W p).source) (hq : y ∈ (chart W q).source)
    (kj : Idx W m) :
    XpOf pt ψ q kj y = fderiv ℝ (transition W p q) (chart W p y) (XpOf pt ψ p kj y) := by
  rw [← tangentCoordChange_eq_fderiv]
  unfold XpOf
  rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source y, hp⟩, hq⟩]

theorem contDiffOn_XpOf (p : N) (kj : Idx W m) :
    ContDiffOn ℝ ∞ (fun x => XpOf pt ψ p kj ((chart W p).symm x)) (chart W p).target := by
  have h : ContMDiffOn 𝓘(ℝ, W) 𝓘(ℝ, W) ∞
      (fun y => ψ kj.1 y • tangentCoordChange 𝓘(ℝ, W) (pt kj.1) p y (Module.finBasis ℝ W kj.2))
      (chart W p).source := by
    intro y hy
    refine (contMDiffAt_smul_of_tsupport (ψ kj.1).contMDiffAt (fun hts => ?_)).contMDiffWithinAt
    have hk : y ∈ (chart W (pt kj.1)).source := by
      rw [extChartAt_source]; exact (ψ kj.1).tsupport_subset_chartAt_source hts
    exact (contMDiffAt_tangentCoordChange hk hy).clm_apply contMDiffAt_const
  exact (contDiffOn_chart_symm h).congr fun x hx => XpOf_eq pt ψ ((chart W p).map_target hx) kj

theorem sumSq_pos (hψ : ∀ y, ∃ k, 0 < ψ k y) (y : N) : 0 < sumSq pt ψ y := by
  obtain ⟨k, hk⟩ := hψ y
  calc 0 < ψ k y ^ 2 := by positivity
    _ ≤ ∑ k, ψ k y ^ 2 :=
      Finset.single_le_sum (f := fun k => ψ k y ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ k)

theorem coefOf_sum (hψ : ∀ y, ∃ k, 0 < ψ k y) {p y : N} (hy : y ∈ (chart W p).source) (v : W) :
    ∑ i, coefOf pt ψ p y v i • XpOf pt ψ p i y = v := by
  have hS := (sumSq_pos pt ψ hψ y).ne'
  have hk : ∀ k : Fin m, ∑ j, coefOf pt ψ p y v (k, j) • XpOf pt ψ p (k, j) y =
      (ψ k y ^ 2 * (sumSq pt ψ y)⁻¹) • v := by
    intro k
    have hterm : ∀ j, coefOf pt ψ p y v (k, j) • XpOf pt ψ p (k, j) y =
        (ψ k y ^ 2 * (sumSq pt ψ y)⁻¹) •
          ((Module.finBasis ℝ W).repr (tangentCoordChange 𝓘(ℝ, W) p (pt k) y v) j •
            tangentCoordChange 𝓘(ℝ, W) (pt k) p y (Module.finBasis ℝ W j)) := by
      intro j
      rw [XpOf_eq pt ψ hy]
      simp only [coefOf, ContinuousLinearMap.pi_apply, smul_apply,
        ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply,
        smul_eq_mul, smul_smul]
      congr 1
      ring
    have hsum : ∀ w : W, ∑ j, (Module.finBasis ℝ W).repr w j •
        tangentCoordChange 𝓘(ℝ, W) (pt k) p y (Module.finBasis ℝ W j) =
        tangentCoordChange 𝓘(ℝ, W) (pt k) p y w := by
      intro w
      conv_rhs => rw [← (Module.finBasis ℝ W).sum_repr w]
      rw [map_sum]
      simp_rw [map_smul]
    rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.smul_sum, hsum]
    by_cases h : ψ k y = 0
    · simp [h]
    · rw [tangentCoordChange_comp ⟨⟨hy, mem_source_of_ne pt ψ h⟩, hy⟩, tangentCoordChange_self hy]
  rw [Fintype.sum_prod_type]
  simp only [hk]
  rw [← Finset.sum_smul, ← Finset.sum_mul]
  rw [show (∑ k, ψ k y ^ 2) = sumSq pt ψ y from rfl, mul_inv_cancel₀ hS, one_smul]

theorem contDiffOn_coefOf (hψ : ∀ y, ∃ k, 0 < ψ k y) (p : N) :
    ContDiffOn ℝ ∞ (fun z : W × W => coefOf pt ψ p ((chart W p).symm z.1) z.2)
      ((chart W p).target ×ˢ univ) := by
  have hSs : ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, ℝ) ∞ (fun y => sumSq pt ψ y) :=
    ContMDiff.sum fun k _ => (ψ k).contMDiff.pow 2
  rw [contDiffOn_pi]
  intro kj
  have hB : ContMDiffOn 𝓘(ℝ, W) 𝓘(ℝ, W →L[ℝ] ℝ) ∞
      (fun y => ψ kj.1 y • ((sumSq pt ψ y)⁻¹ •
        (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ W).coord kj.2) ∘L
          tangentCoordChange 𝓘(ℝ, W) p (pt kj.1) y)))
      (chart W p).source := by
    intro y hy
    refine (contMDiffAt_smul_of_tsupport (ψ kj.1).contMDiffAt (fun hts => ?_)).contMDiffWithinAt
    have hk : y ∈ (chart W (pt kj.1)).source := by
      rw [extChartAt_source]; exact (ψ kj.1).tsupport_subset_chartAt_source hts
    exact ((hSs y).inv₀ (sumSq_pos pt ψ hψ y).ne').smul
      (contMDiffAt_const.clm_comp (contMDiffAt_tangentCoordChange hy hk))
  have h1 := contDiffOn_chart_symm hB
  exact (h1.comp contDiff_fst.contDiffOn (fun z hz => hz.1)).clm_apply contDiff_snd.contDiffOn

end Fields

/-! ### The spray -/

variable (W N) in
/-- **Existence of a spray** on a compact manifold (blueprint Prop. `prop:weinstein` (i), "without geodesics"). -/
theorem exists_spray [IsManifold 𝓘(ℝ, W) ∞ N] [CompactSpace N] [T2Space N] :
    ∃ S : Spray W N, S.IsSpray := by
  classical
  obtain ⟨m, pt, ψ, hψ⟩ := exists_bumps (W := W) (N := N)
  have hflow : ∀ kj : Idx W m, ∃ (T : ℝ) (_ : 0 < T) (Φ : N → ℝ → N), (∀ p, Φ p 0 = p) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, W)) 𝓘(ℝ, W) ∞ (fun q : ℝ × N => Φ q.2 q.1)
        (Ioo (0 - T) (0 + T) ×ˢ (univ : Set N)) ∧
      (∀ p, ∀ t ∈ Ioo (0 - T) (0 + T), HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, W) (fun s => Φ p s) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (Xw (W := W) pt ψ kj (Φ p t)))) :=
    fun kj => global_flow_jointContMDiffOn_on_closed_manifold
      (fun _ y => Xv pt ψ kj y) ((contMDiff_Xw pt ψ kj).comp contMDiff_snd) 0
  choose T hT Fl hFl0 hFlsm hFld using hflow
  obtain ⟨δ, hδ, hδT⟩ := exists_pos_le T hT
  have hsm' : ∀ k, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, W)) 𝓘(ℝ, W) ∞ (fun q : ℝ × N => Fl k q.2 q.1)
      (Ioo (-T k) (T k) ×ˢ univ) := fun k => by
    simpa only [zero_sub, zero_add] using hFlsm k
  set L := (Finset.univ : Finset (Idx W m)).toList with hL
  have hsmooth := contMDiffOn_eList Fl hδT hsm' L
  refine ⟨{ K := Idx W m, δ := δ, e := eList Fl L, Xp := XpOf pt ψ, coefIn := coefOf pt ψ },
    ⟨hδ, ?_, hsmooth, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun y => eList_of_forall_eq_zero Fl hFl0 L y 0 (fun _ _ => rfl)
  · intro p p'
    rw [← contMDiffOn_iff_contDiffOn]
    have hin : ContMDiffOn 𝓘(ℝ, W × (Idx W m → ℝ)) (𝓘(ℝ, W).prod 𝓘(ℝ, Idx W m → ℝ)) ∞
        (fun z : W × (Idx W m → ℝ) => ((chart W p').symm z.1, z.2)) ((chart W p').target ×ˢ univ) :=
      ((contMDiffOn_extChartAt_symm p').comp contDiff_fst.contMDiff.contMDiffOn
        (fun z hz => hz.1)).prodMk contDiff_snd.contMDiff.contMDiffOn
    refine (contMDiffOn_extChartAt (x := p)).comp
      (hsmooth.comp (hin.mono fun z hz => ⟨hz.1, mem_univ _⟩) fun z hz => ⟨mem_univ _, hz.2.1⟩) ?_
    intro z hz
    have h := hz.2.2
    rw [extChartAt_source] at h
    exact h
  · intro p y hy
    refine hasFDerivAt_eList Fl hFl0 hδ L (Finset.nodup_toList _)
      (fun k => Finset.mem_toList.2 (Finset.mem_univ k)) hsmooth hy (fun k => XpOf pt ψ p k y) (fun k => ?_)
    have hd := hFld k y 0 ⟨by linarith [hT k], by linarith [hT k]⟩
    have h := hasDerivAt_chart_curve (p := p) (fun s => Fl k y s) _ hd (by simp only [hFl0]; exact hy)
    simp only [hFl0] at h
    exact h
  · exact fun p q i y hp hq => XpOf_transition pt ψ hp hq i
  · exact fun p i => contDiffOn_XpOf pt ψ p i
  · exact fun p y v hy => coefOf_sum pt ψ hψ hy v
  · exact fun p => contDiffOn_coefOf pt ψ hψ p

/-- info: 'CWFlow.AK.exists_spray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_spray

end CWFlow.AK
