import CWFlow.Tier3.LimitGlueAKRad
import CWFlow.Tier3.LimitGlueAKFlow

/-!
# Gluing the limit at `T` (tier 3, P14l-c2): the almost Kähler `lm_glue` / `exists_limit_flow`

Let `Φ` be a flow of Lagrangian immersions of the compact manifold `M` into the almost Kähler manifold `N` on
`(a, T)`.  Suppose `M` is covered by finitely many parametrizations `σ_j '' B₁`, and in the net chart
`(p_j, Υ_j, r_j)` the family `Y_j(t, y) = Υ_j⁻¹ (chart p_j (Φ t (σ_j y)))` (`Yfam`) has a smooth extension `Ybar_j` to
`[t₁ⱼ, T] × B̄_{ρ_j}` (`ρ_j ≥ 1`) -- the shape delivered by the chart limit `exists_limit_chartAK`, together with the
persistence conclusions of `exists_persistAK` (`LimChartAK`).  Then `Φ` extends to a flow `Φbar` on `[t₁, T]`
(`lgA_glue`): `Φbar T m = lim_{t → T⁻} Φ t m`.

* `LimChartAK`: the hypotheses on one chart;
* `lgA_chart_all`: for one chart, the facts needed by `lgA_local_T` (`Y_T` Lagrangian, `Φbar` in the chart source,
  `chart p (Φbar s (σ y)) = Υ (Y (s, y))`, velocity);
* `lgA_exists_ext`: the pointwise limit in a Hausdorff space;
* `lgA_glue`.
-/

open Metric Set Filter Function
open CWFlow.Extension
open scoped ContDiff Manifold Topology

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

theorem lgA_exists_bound {J : ℕ} (f : Fin J → ℝ) {c T : ℝ} (hc : c < T) (hf : ∀ j, f j < T) :
    ∃ m : ℝ, c ≤ m ∧ m < T ∧ ∀ j, f j ≤ m := by
  classical
  let S : Finset ℝ := insert c (Finset.univ.image f)
  have hne : S.Nonempty := ⟨c, Finset.mem_insert_self _ _⟩
  refine ⟨S.max' hne, Finset.le_max' S c (Finset.mem_insert_self _ _), ?_,
    fun j => Finset.le_max' S _ (by simp [S])⟩
  have h := Finset.max'_mem S hne
  simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h
  rcases h with h | ⟨j, hj⟩
  · rw [h]; exact hc
  · rw [← hj]; exact hf j

/-- The extension of a family by the pointwise limit at `T` (in a Hausdorff space). -/
theorem lgA_exists_ext {α β : Type*} [TopologicalSpace β] [T2Space β] (Φ : ℝ → α → β) (T : ℝ) :
    ∃ Φbar : ℝ → α → β, (∀ t, t ≠ T → Φbar t = Φ t) ∧
      ∀ m v, Tendsto (fun s => Φ s m) (𝓝[<] T) (𝓝 v) → Φbar T m = v := by
  classical
  refine ⟨fun t m => if t = T then
      (if h : ∃ v, Tendsto (fun s => Φ s m) (𝓝[<] T) (𝓝 v) then h.choose else Φ t m) else Φ t m,
    fun t ht => funext fun m => if_neg ht, fun m v hv => ?_⟩
  simp only [if_true]
  have h : ∃ v, Tendsto (fun s => Φ s m) (𝓝[<] T) (𝓝 v) := ⟨v, hv⟩
  rw [dif_pos h]
  exact tendsto_nhds_unique h.choose_spec hv

section Glue

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
  {A : AKMfd ι N}

/-- **The hypotheses on one chart of the limit.**  `Y` is a smooth extension to `[t₁, T] × B̄_ρ` of the family
`Yfam Φ σ p Υ` of the parametrization `σ` in the net chart `(p, Υ, r)`; the persistence conclusions: the flow stays
in the chart region (`good`), `‖Y‖ ≤ 15/2` (`bdd`), and the graph bound `‖D(horC ∘ Y_t) − 1‖ ≤ 1/8` (`hq`). -/
structure LimChartAK (A : AKMfd ι N) (I : Set ℝ) (Φ : ℝ → M → N) (t₁ T ρ r : ℝ)
    (σ : 𝔼 → M) (p : N) (Υ : 𝕎 → 𝕍) (Y : ℝ × 𝔼 → 𝕎) : Prop where
  one_le : 1 ≤ ρ
  r_pos : 0 < r
  param : IsParam (ide n) (ball (0 : 𝔼) 6) σ
  ok : NetChartOKS A r p Υ
  lt : t₁ < T
  sub : Ioo t₁ T ⊆ I
  good : ∀ t ∈ Ioo t₁ T, ∀ y ∈ ball (0 : 𝔼) ρ, (t, y) ∈ GoodSet I (ball (0 : 𝔼) 6) Φ σ p Υ
  bdd : ∀ t ∈ Ioo t₁ T, ∀ y ∈ ball (0 : 𝔼) ρ, ‖Yfam Φ σ p Υ (t, y)‖ ≤ 15 / 2
  hq : ∃ y₀ : 𝕎, ∀ t ∈ Ioo t₁ T, ∀ y ∈ ball (0 : 𝔼) ρ,
    ‖fderiv ℝ (fun y' => horC U0 y₀ (Yfam Φ σ p Υ (t, y'))) y - ContinuousLinearMap.id ℝ _‖ ≤ 1 / 8
  smooth : ContDiffOn ℝ ∞ Y (Icc t₁ T ×ˢ closedBall (0 : 𝔼) ρ)
  eq : EqOn Y (Yfam Φ σ p Υ) (Ioo t₁ T ×ˢ ball (0 : 𝔼) ρ)

/-- The facts on one chart needed by `lgA_local_T`. -/
theorem lgA_chart_all [T2Space N] (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A)
    {I : Set ℝ} {Φ Φbar : ℝ → M → N} {T t₁ ρ r : ℝ} {σ : 𝔼 → M} {p : N} {Υ : 𝕎 → 𝕍}
    {Y : ℝ × 𝔼 → 𝕎} (hΦ : IsFlowAKM (n := n) A I Φ) (hP1 : ∀ t, t ≠ T → Φbar t = Φ t)
    (hlim : ∀ m v, Tendsto (fun s => Φ s m) (𝓝[<] T) (𝓝 v) → Φbar T m = v)
    (h : LimChartAK (n := n) A I Φ t₁ T ρ r σ p Υ Y) :
    IsLagH (scPull (n := n) (A.d p) r Υ) (fun y => Y (T, y)) (ball (0 : 𝔼) ρ) ∧
    (∀ s ∈ Ioc t₁ T, ∀ y ∈ ball (0 : 𝔼) ρ, Y (s, y) ∈ closedBall (0 : 𝕎) (15 / 2)) ∧
    (∀ s ∈ Ioc t₁ T, ∀ y ∈ ball (0 : 𝔼) ρ, Φbar s (σ y) ∈ (chart (EuclideanSpace ℝ ι) p).source ∧
      chart (EuclideanSpace ℝ ι) p (Φbar s (σ y)) = Υ (Y (s, y))) ∧
    (∀ y ∈ ball (0 : 𝔼) ρ, HasDerivWithinAt (fun s => Y (s, y))
      (((r ^ 2)⁻¹) ^ 2 • velH (scPull (n := n) (A.d p) r Υ) (fun y' => Y (T, y')) y)
      (Icc t₁ T) T) := by
  classical
  have hρ0 : 0 < ρ := lt_of_lt_of_le one_pos h.one_le
  obtain ⟨y₀, hq⟩ := h.hq
  have hKc : IsClosed (closedBall (0 : 𝕎) (15 / 2)) := isClosed_closedBall
  have hKO : closedBall (0 : 𝕎) (15 / 2) ⊆ ball (0 : 𝕎) 10 := closedBall_subset_ball (by norm_num)
  have hYK : ∀ t ∈ Ioo t₁ T, ∀ y ∈ ball (0 : 𝔼) ρ,
      Yfam Φ σ p Υ (t, y) ∈ closedBall (0 : 𝕎) (15 / 2) := fun t ht y hy =>
    mem_closedBall_zero_iff.2 (h.bdd t ht y hy)
  obtain ⟨hLag, hT⟩ := lgA_chart_T hρ0 hdim hA hΦ h.param h.r_pos h.ok h.lt h.sub h.good hKc hKO hYK
    hq h.smooth h.eq
  have hYK' : ∀ s ∈ Ioc t₁ T, ∀ y ∈ ball (0 : 𝔼) ρ, Y (s, y) ∈ closedBall (0 : 𝕎) (15 / 2) := by
    intro s hs y hy
    rcases eq_or_ne s T with e | e
    · rw [e]; exact (hT y hy).1
    · have hsI : s ∈ Ioo t₁ T := ⟨hs.1, lt_of_le_of_ne hs.2 e⟩
      rw [h.eq (show ((s, y) : ℝ × 𝔼) ∈ _ from ⟨hsI, hy⟩)]
      exact hYK s hsI y hy
  have hlow : ∀ s ∈ Ioo t₁ T, ∀ y ∈ ball (0 : 𝔼) ρ,
      Φ s (σ y) ∈ (chart (EuclideanSpace ℝ ι) p).source ∧
        chart (EuclideanSpace ℝ ι) p (Φ s (σ y)) = Υ (Y (s, y)) := by
    intro s hs y hy
    have hg := h.good s hs y hy
    refine ⟨hg.1.2, ?_⟩
    rw [h.eq (show ((s, y) : ℝ × 𝔼) ∈ _ from ⟨hs, hy⟩)]
    exact (Function.invFunOn_eq hg.2).symm
  refine ⟨hLag, hYK', ?_, fun y hy => (hT y hy).2.2⟩
  intro s hs y hy
  rcases eq_or_ne s T with e | e
  · subst e
    have hK := (hT y hy).1
    have hΥ : ContinuousAt Υ (Y (s, y)) :=
      h.ok.smooth.continuousOn.continuousAt (isOpen_ball.mem_nhds (hKO hK))
    have hmem : Υ (Y (s, y)) ∈ (chart (EuclideanSpace ℝ ι) p).target :=
      h.ok.maps_target _ (hKO hK)
    have hsym : ContinuousAt (chart (EuclideanSpace ℝ ι) p).symm (Υ (Y (s, y))) :=
      (continuousOn_extChartAt_symm (I := 𝓘(ℝ, EuclideanSpace ℝ ι)) p).continuousAt
        ((isOpen_extChartAt_target (I := 𝓘(ℝ, EuclideanSpace ℝ ι)) p).mem_nhds hmem)
    have hTt : s ∈ Icc t₁ s := right_mem_Icc.mpr h.lt.le
    have hmaps : MapsTo (fun s' : ℝ => ((s', y) : ℝ × 𝔼)) (Icc t₁ s)
        (Icc t₁ s ×ˢ closedBall (0 : 𝔼) ρ) := fun s' hs' => ⟨hs', ball_subset_closedBall hy⟩
    have hcY : ContinuousWithinAt (fun s' : ℝ => Y (s', y)) (Icc t₁ s) s :=
      ContinuousWithinAt.comp (g := Y) (f := fun s' : ℝ => ((s', y) : ℝ × 𝔼))
        (h.smooth.continuousOn (s, y) ⟨hTt, ball_subset_closedBall hy⟩)
        (continuous_id.prodMk continuous_const).continuousWithinAt hmaps
    have hY1 : Tendsto (fun s' : ℝ => Y (s', y)) (𝓝[<] s) (𝓝 (Y (s, y))) := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT h.lt]
      exact (hcY.mono Ioo_subset_Icc_self).tendsto
    have hten : Tendsto (fun s' : ℝ => (chart (EuclideanSpace ℝ ι) p).symm (Υ (Y (s', y))))
        (𝓝[<] s) (𝓝 ((chart (EuclideanSpace ℝ ι) p).symm (Υ (Y (s, y))))) :=
      hsym.tendsto.comp (hΥ.tendsto.comp hY1)
    have hEv : ∀ᶠ s' in 𝓝[<] s, Φ s' (σ y) =
        (chart (EuclideanSpace ℝ ι) p).symm (Υ (Y (s', y))) := by
      filter_upwards [Ioo_mem_nhdsLT h.lt] with s' hs'
      obtain ⟨h1, h2⟩ := hlow s' hs' y hy
      rw [← h2]
      exact ((chart (EuclideanSpace ℝ ι) p).left_inv h1).symm
    have hl := hten.congr' (hEv.mono fun s' hs' => hs'.symm)
    rw [hlim _ _ hl]
    exact ⟨(chart (EuclideanSpace ℝ ι) p).map_target hmem,
      (chart (EuclideanSpace ℝ ι) p).right_inv hmem⟩
  · rw [hP1 s e]
    exact hlow s ⟨hs.1, lt_of_le_of_ne hs.2 e⟩ y hy

/-- **Gluing the limit at `T`** (almost Kähler `exists_limit_flow`, from the chart limits). -/
theorem lgA_glue [T2Space N] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N] (hdim : Fintype.card ι = n + n) (hA : IsAKMfd A) {a T t₀ : ℝ}
    {Φ : ℝ → M → N} (hΦ : IsFlowAKM (n := n) A (Ioo a T) Φ) (ht₀ : t₀ ∈ Ioo a T)
    {J : ℕ} {σ : Fin J → 𝔼 → M} {r ρ t₁j : Fin J → ℝ} {p : Fin J → N} {Υ : Fin J → 𝕎 → 𝕍}
    {Y : Fin J → ℝ × 𝔼 → 𝕎}
    (hcov : ∀ x : M, ∃ j, x ∈ σ j '' ball (0 : 𝔼) 1)
    (hch : ∀ j, LimChartAK (n := n) A (Ioo a T) Φ (t₁j j) T (ρ j) (r j) (σ j) (p j) (Υ j) (Y j)) :
    ∃ t₁ ∈ Ioo a T, ∃ Φbar : ℝ → M → N, (∀ t, t ≠ T → Φbar t = Φ t) ∧
      IsFlowAKI (n := n) A t₁ T Φbar := by
  classical
  obtain ⟨m, hm0, hmT, hmj⟩ := lgA_exists_bound t₁j ht₀.2 (fun j => (hch j).lt)
  set t₁ : ℝ := (m + T) / 2 with ht₁def
  have ht₁T : t₁ < T := by rw [ht₁def]; linarith
  have ht₁m : m < t₁ := by rw [ht₁def]; linarith
  have ht₁a : t₁ ∈ Ioo a T := ⟨by linarith [ht₀.1], ht₁T⟩
  have ht₁j : ∀ j, t₁j j < t₁ := fun j => lt_of_le_of_lt (hmj j) ht₁m
  obtain ⟨Φbar, hP1, hlim⟩ := lgA_exists_ext Φ T
  have hall := fun j => lgA_chart_all hdim hA hΦ hP1 hlim (hch j)
  -- the local statement in the net chart `p j`
  have hloc : ∀ (j : Fin J) (α : M) (y x₀ : 𝔼), y ∈ (chart 𝔼 α).target → x₀ ∈ ball (0 : 𝔼) 1 →
      σ j x₀ = (chart 𝔼 α).symm y →
      ∃ N' : Set 𝔼, LocalAtT (n := n) A t₁ T Φbar α (p j) y N' ∧
        ∀ s ∈ Icc t₁ T, ∀ w ∈ N', Φbar s ((chart 𝔼 α).symm w) ∈ (chart (EuclideanSpace ℝ ι) (p j)).source := by
    intro j α y x₀ hy hx₀ hσx
    obtain ⟨hLag, hYK, hYF, hvl⟩ := hall j
    have hIcc : Icc t₁ T ⊆ Ioc (t₁j j) T := fun s hs => ⟨lt_of_lt_of_le (ht₁j j) hs.1, hs.2⟩
    have hsub : Icc t₁ T ⊆ Icc (t₁j j) T := fun s hs => ⟨(ht₁j j).le.trans hs.1, hs.2⟩
    obtain ⟨N', hN, hyN, hNdom, hsm, hlag, hvel, hsrc⟩ := lgA_local_T (hch j).one_le hdim hA
      (hch j).param (hch j).r_pos (hch j).ok
      (closedBall_subset_ball (by norm_num) : closedBall (0 : 𝕎) (15 / 2) ⊆ ball (0 : 𝕎) 10) ht₁T
      ((hch j).smooth.mono (prod_mono hsub subset_rfl))
      (fun s hs y hy => hYK s (hIcc hs) y hy) (fun s hs y hy => hYF s (hIcc hs) y hy) hLag
      (fun y hy => (hvl y hy).mono hsub) hy hx₀ hσx
    exact ⟨N', ⟨hN, hyN, hNdom, hsm, hlag, hvel⟩, hsrc⟩
  have hAtT : ∀ α : M, ∀ q : N, ∀ y ∈ chartDomF (n := n) (ι := ι) (Φbar T) α q,
      ∃ N' : Set 𝔼, LocalAtT (n := n) A t₁ T Φbar α q y N' := by
    intro α q y hy
    obtain ⟨j, x₀, hx₀, hσx⟩ := hcov ((chart 𝔼 α).symm y)
    obtain ⟨N', hL, hsrc⟩ := hloc j α y x₀ hy.1 hx₀ hσx
    obtain ⟨N'', -, hL'⟩ := tcA_change hA ht₁T.le hL hsrc hy.2
    exact ⟨N'', hL'⟩
  have hcT : ∀ x : M, ContinuousWithinAt (fun q : ℝ × M => Φbar q.1 q.2) (Icc t₁ T ×ˢ univ) (T, x) := by
    intro x
    obtain ⟨j, x₀, hx₀, hσx⟩ := hcov x
    have hxs : x ∈ (chart 𝔼 x).source := mem_extChartAt_source (I := 𝓘(ℝ, 𝔼)) x
    have hyt : chart 𝔼 x x ∈ (chart 𝔼 x).target := (chart 𝔼 x).map_source hxs
    have hls : (chart 𝔼 x).symm (chart 𝔼 x x) = x := (chart 𝔼 x).left_inv hxs
    obtain ⟨N', hL, hsrc⟩ := hloc j x (chart 𝔼 x x) x₀ hyt hx₀ (by rw [hls]; exact hσx)
    have hc := tcA_cont ht₁T.le hL hsrc
    -- transfer to `M`
    set U : Set M := (chart 𝔼 x).source ∩ (chart 𝔼 x) ⁻¹' N' with hU
    have hUn : U ∈ 𝓝 x := by
      refine inter_mem (isOpen_extChartAt_source (I := 𝓘(ℝ, 𝔼)) x |>.mem_nhds hxs) ?_
      exact (continuousAt_extChartAt (I := 𝓘(ℝ, 𝔼)) x).preimage_mem_nhds (hL.isOpen.mem_nhds hL.mem)
    have hφ : ContinuousAt (fun q : ℝ × M => ((q.1, chart 𝔼 x q.2) : ℝ × 𝔼)) (T, x) :=
      continuousAt_fst.prodMk ((continuousAt_extChartAt (I := 𝓘(ℝ, 𝔼)) x).comp continuousAt_snd)
    have hS : Icc t₁ T ×ˢ U ∈ 𝓝[Icc t₁ T ×ˢ (univ : Set M)] (T, x) := by
      rw [nhdsWithin_prod_eq]
      refine prod_mem_prod self_mem_nhdsWithin ?_
      rw [nhdsWithin_univ]
      exact hUn
    have hmaps : MapsTo (fun q : ℝ × M => ((q.1, chart 𝔼 x q.2) : ℝ × 𝔼)) (Icc t₁ T ×ˢ U)
        (Icc t₁ T ×ˢ N') := fun q hq => ⟨hq.1, hq.2.2⟩
    have h2 : ContinuousWithinAt
        ((fun q : ℝ × 𝔼 => Φbar q.1 ((chart 𝔼 x).symm q.2)) ∘
          fun q : ℝ × M => ((q.1, chart 𝔼 x q.2) : ℝ × 𝔼)) (Icc t₁ T ×ˢ U) (T, x) :=
      ContinuousWithinAt.comp (hls ▸ hc : ContinuousWithinAt _ (Icc t₁ T ×ˢ N') ((T, chart 𝔼 x x) : ℝ × 𝔼))
        hφ.continuousWithinAt hmaps
    refine (h2.congr (fun q hq => ?_) ?_).mono_of_mem_nhdsWithin hS
    · show Φbar q.1 q.2 = Φbar q.1 ((chart 𝔼 x).symm (chart 𝔼 x q.2))
      rw [(chart 𝔼 x).left_inv hq.2.1]
    · show Φbar T x = Φbar T ((chart 𝔼 x).symm (chart 𝔼 x x))
      rw [hls]
  exact ⟨t₁, ht₁a, Φbar, hP1, lgA_flow_of_atT hΦ ht₁a hP1 hcT hAtT⟩

end Glue

end CWFlow.AK

/-- info: 'CWFlow.AK.lgA_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.lgA_glue
