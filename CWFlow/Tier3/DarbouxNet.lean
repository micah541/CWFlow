import CWFlow.Tier3.DarbouxNetLocal
import CWFlow.AK.Manifold

/-!
# A finite net of scaled Darboux charts on a compact almost Kähler manifold (tier 3, blueprint P13d)

* `DarbouxNet n A r`: finitely many base points `p k : N` and maps `Υ k : 𝕎 → 𝕍` (`𝕎 = ℝ^{2n}`, `𝕍` the model of
  `N`); the data of the chart is `scaledPull (A.d (p k)) r (Υ k)`.
* `NetProps`/`IsDarbouxNet D c δ`: for each `k`, `Υ k` maps `ball 0 10` into the chart target of `p k`, is injective,
  smooth, with invertible derivative there, the scaled data are Darboux, and `|h − 1| ≤ c`, `|Dh| ≤ c` (the `C¹` part
  of (U1)); and the **net property**: for every `y : N` and every Lagrangian subspace `L` of `T_yN` there are `k` and
  `z ∈ 𝕎`, `‖z‖ < δ`, with `chart (p k) y = Υ k z` and the slope of `(DΥ_k z)⁻¹ L` over the horizontal subspace `< δ`.
  Here `L ⊆ 𝕍` is read in the chart of `q` (any `q` with `y` in its chart source, e.g. `q = y`), Lagrangian for
  `(A.d q).om (chart q y)`, and `L` is transported to the chart `p k` by `D(transition q (p k))`.  The slope of a
  subspace `L'` of `𝕎` is `< δ` when every `u ∈ L'`, `u ≠ 0` satisfies `‖(T0 u).2‖ < δ ‖(T0 u).1‖` (vertical part
  against horizontal part, through `T0 : 𝕎 → 𝔼 × 𝔼*`).
* `exists_darbouxNet`: the main theorem.
-/

open Set Filter Function
open scoped ContDiff Matrix Topology Manifold

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

universe u

section Net

variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : Type u} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ ι) N]

/-- A finite family of base points and chart maps `Υ k : ℝ^{2n} → 𝕍`. -/
structure DarbouxNet (n : ℕ) (A : AKMfd ι N) (r : ℝ) where
  /-- number of charts -/
  K : ℕ
  /-- the chart (of `N`) in which the `k`-th chart map is read -/
  p : Fin K → N
  /-- the `k`-th chart map -/
  Υ : Fin K → EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ ι

/-- The scaled data of the `k`-th chart. -/
def DarbouxNet.data {n : ℕ} {A : AKMfd ι N} {r : ℝ} (D : DarbouxNet n A r) (k : Fin D.K) :
    AKData (Fin n ⊕ Fin n) :=
  scaledPull (A.d (D.p k)) r (D.Υ k)

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)
local notation "𝒬" => (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
local notation "𝒫" => (EuclideanSpace ℝ ι × ((EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) →L[ℝ]
  EuclideanSpace ℝ ι))

/-- The properties of a net, for a family indexed by an arbitrary type `κ`. -/
structure NetProps {κ : Type*} (A : AKMfd ι N) (r c δ : ℝ) (p : κ → N) (Υ : κ → 𝕎 → 𝕍) : Prop where
  maps_target : ∀ k, ∀ w ∈ Metric.ball (0 : 𝕎) 10, Υ k w ∈ (chart (EuclideanSpace ℝ ι) (p k)).target
  injOn : ∀ k, Set.InjOn (Υ k) (Metric.ball (0 : 𝕎) 10)
  smooth : ∀ k, ContDiffOn ℝ ∞ (Υ k) (Metric.ball (0 : 𝕎) 10)
  bijective : ∀ k, ∀ w ∈ Metric.ball (0 : 𝕎) 10, Function.Bijective (fderiv ℝ (Υ k) w)
  darboux : ∀ k, IsDarboux (scaledPull (A.d (p k)) r (Υ k)) (Metric.ball (0 : 𝕎) 10)
  h_close : ∀ k, ∀ w ∈ Metric.ball (0 : 𝕎) 10, ∀ a b,
    |(scaledPull (A.d (p k)) r (Υ k)).h w a b - (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) a b| ≤ c
  dh_bound : ∀ k, ∀ w ∈ Metric.ball (0 : 𝕎) 10, ∀ a b,
    ‖fderiv ℝ (fun w' => (scaledPull (A.d (p k)) r (Υ k)).h w' a b) w‖ ≤ c
  net : ∀ y q : N, y ∈ (chart (EuclideanSpace ℝ ι) q).source → ∀ L : Submodule ℝ 𝕍,
    Module.finrank ℝ L = n → (∀ u ∈ L, ∀ w ∈ L, bilW ((A.d q).om (chart (EuclideanSpace ℝ ι) q y)) u w = 0) →
    ∃ (k : κ) (z : 𝕎), ‖z‖ < δ ∧ y ∈ (chart (EuclideanSpace ℝ ι) (p k)).source ∧
      chart (EuclideanSpace ℝ ι) (p k) y = Υ k z ∧
      ∀ u : 𝕎, u ≠ 0 → ∀ v ∈ L,
        fderiv ℝ (transition (EuclideanSpace ℝ ι) q (p k)) (chart (EuclideanSpace ℝ ι) q y) v =
          fderiv ℝ (Υ k) z u → ‖(T0 u).2‖ < δ * ‖(T0 u).1‖

/-- `D` is a Darboux net with constants `c` (for `|h − 1|`, `|Dh|`) and `δ` (net fineness). -/
abbrev IsDarbouxNet {A : AKMfd ι N} {r : ℝ} (D : DarbouxNet n A r) (c δ : ℝ) : Prop :=
  NetProps A r c δ D.p D.Υ

theorem NetProps.reindex {κ κ' : Type*} {A : AKMfd ι N} {r c δ : ℝ} {p : κ → N} {Υ : κ → 𝕎 → 𝕍}
    (e : κ ≃ κ') (h : NetProps A r c δ p Υ) :
    NetProps A r c δ (fun k => p (e.symm k)) (fun k => Υ (e.symm k)) where
  maps_target k := h.maps_target _
  injOn k := h.injOn _
  smooth k := h.smooth _
  bijective k := h.bijective _
  darboux k := h.darboux _
  h_close k := h.h_close _
  dh_bound k := h.dh_bound _
  net y q hq L hL hlag := by
    obtain ⟨k, z, hz, hy, hch, hs⟩ := h.net y q hq L hL hlag
    refine ⟨e k, z, hz, ?_, ?_, ?_⟩ <;> simpa only [Equiv.symm_apply_apply] using ‹_›

/-- The adapted-frame predicate: the chart `Υ` serves the frame `π'` with `‖z‖ < δ` and small slope. -/
def Serves (Υ : 𝕎 → 𝕍) (δ : ℝ) (π' : 𝒫) : Prop :=
  ∃ z : 𝕎, ‖z‖ < δ ∧ Υ z = π'.1 ∧
    ∀ (x : 𝔼) (u : 𝕎), fderiv ℝ Υ z u = π'.2 (x, 0) → u ≠ 0 → ‖(T0 u).2‖ < δ * ‖(T0 u).1‖

/-! ### Transport of Lagrangian subspaces under a change of chart -/

theorem lag_transport {A : AKMfd ι N} (hA : IsAKMfd A) {q p y : N}
    (hq : y ∈ (chart (EuclideanSpace ℝ ι) q).source) (hp : y ∈ (chart (EuclideanSpace ℝ ι) p).source) :
    Function.Injective (fderiv ℝ (transition (EuclideanSpace ℝ ι) q p) (chart (EuclideanSpace ℝ ι) q y)) ∧
    ∀ u w : 𝕍, bilW ((A.d q).om (chart (EuclideanSpace ℝ ι) q y)) u w =
      bilW ((A.d p).om (chart (EuclideanSpace ℝ ι) p y))
        (fderiv ℝ (transition (EuclideanSpace ℝ ι) q p) (chart (EuclideanSpace ℝ ι) q y) u)
        (fderiv ℝ (transition (EuclideanSpace ℝ ι) q p) (chart (EuclideanSpace ℝ ι) q y) w) := by
  set x : 𝕍 := chart (EuclideanSpace ℝ ι) q y with hx
  have hxt : x ∈ (chart (EuclideanSpace ℝ ι) q).target := (chart (EuclideanSpace ℝ ι) q).map_source hq
  have hxo : x ∈ overlap (EuclideanSpace ℝ ι) q p :=
    Set.mem_inter hxt (by rw [mem_preimage, (chart (EuclideanSpace ℝ ι) q).left_inv hq]; exact hp)
  have hτ : transition (EuclideanSpace ℝ ι) q p x = chart (EuclideanSpace ℝ ι) p y := by
    show chart (EuclideanSpace ℝ ι) p ((chart (EuclideanSpace ℝ ι) q).symm x) = _
    rw [hx, (chart (EuclideanSpace ℝ ι) q).left_inv hq]
  obtain ⟨hh, -, hom⟩ := hA.compat q p x hxo
  have hom' : ∀ u w : 𝕍, bilW ((A.d q).om x) u w =
      bilW ((A.d p).om (chart (EuclideanSpace ℝ ι) p y))
        (fderiv ℝ (transition (EuclideanSpace ℝ ι) q p) x u)
        (fderiv ℝ (transition (EuclideanSpace ℝ ι) q p) x w) := by
    intro u w
    rw [hom, ← hτ]
    exact bilW_conj _ _ _ _ _ _ (jacW_mulVec (T := transition (EuclideanSpace ℝ ι) q p) x u)
      (jacW_mulVec (T := transition (EuclideanSpace ℝ ι) q p) x w)
  refine ⟨?_, hom'⟩
  rw [injective_iff_map_eq_zero]
  intro u hu
  by_contra hne
  have hpos := bilW_pos ((hA.isAK q).h_pos x hxt) hne
  have h2 : bilW ((A.d q).h x) u u =
      bilW ((A.d p).h (transition (EuclideanSpace ℝ ι) q p x))
        (fderiv ℝ (transition (EuclideanSpace ℝ ι) q p) x u)
        (fderiv ℝ (transition (EuclideanSpace ℝ ι) q p) x u) := by
    rw [hh]
    exact bilW_conj _ _ _ _ _ _ (jacW_mulVec (T := transition (EuclideanSpace ℝ ι) q p) x u)
      (jacW_mulVec (T := transition (EuclideanSpace ℝ ι) q p) x u)
  rw [h2, hu] at hpos
  simp [bilW] at hpos

/-! ### Main theorem -/

set_option maxHeartbeats 4000000 in
/-- Index-type version of `exists_darbouxNet`. -/
theorem exists_netProps [CompactSpace N] {A : AKMfd ι N} (hA : IsAKMfd A) (hdim : Fintype.card ι = n + n) :
    ∃ r₀ > 0, ∃ c > 0, ∀ r ∈ Ioc 0 r₀, ∀ δ > 0, ∃ (κ : Type u) (_ : Fintype κ) (p : κ → N) (Υ : κ → 𝕎 → 𝕍),
      NetProps A r (c * r) δ p Υ := by
  classical
  have hAK := hA.isAK
  -- Step 1: a finite cover of `N` by chart balls
  have hε : ∀ p : N, ∃ ε > 0, Metric.closedBall (chart (EuclideanSpace ℝ ι) p p) ε ⊆
      (chart (EuclideanSpace ℝ ι) p).target := by
    intro p
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 (hAK p).isOpen (chart (EuclideanSpace ℝ ι) p p)
      (mem_extChartAt_target p)
    exact ⟨ε / 2, by positivity, (Metric.closedBall_subset_ball (half_lt_self hε)).trans hsub⟩
  choose ε hεpos hεsub using hε
  set V : N → Set N := fun p => (chart (EuclideanSpace ℝ ι) p).source ∩
    (chart (EuclideanSpace ℝ ι) p) ⁻¹' Metric.ball (chart (EuclideanSpace ℝ ι) p p) (ε p) with hV
  have hVo : ∀ p, IsOpen (V p) := fun p =>
    (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) Metric.isOpen_ball
  have hVp : ∀ p, p ∈ V p := fun p =>
    Set.mem_inter (mem_extChartAt_source p) (Metric.mem_ball_self (hεpos p))
  obtain ⟨t, -, htcov⟩ := isCompact_univ.elim_nhds_subcover V (fun p _ => (hVo p).mem_nhds (hVp p))
  -- Step 2: uniform constants
  have hLoc := fun p : N => exists_scaledChartsFrame (hAK p) hdim
    (isCompact_closedBall (chart (EuclideanSpace ℝ ι) p p) (ε p)) (hεsub p)
  choose R₀ hR₀ C₀ hC₀ hLoc' using hLoc
  set Mf : ℝ := 1 + ∑ p ∈ t, (R₀ p)⁻¹ with hMf
  have hMfpos : 0 < Mf := by
    have : 0 ≤ ∑ p ∈ t, (R₀ p)⁻¹ := Finset.sum_nonneg fun p _ => (inv_pos.2 (hR₀ p)).le
    positivity
  have hrle : ∀ p ∈ t, Mf⁻¹ ≤ R₀ p := by
    intro p hp
    refine inv_le_of_inv_le₀ (hR₀ p) ?_
    have : (R₀ p)⁻¹ ≤ ∑ p ∈ t, (R₀ p)⁻¹ :=
      Finset.single_le_sum (f := fun p => (R₀ p)⁻¹) (fun p _ => (inv_pos.2 (hR₀ p)).le) hp
    linarith
  set cc : ℝ := 1 + ∑ p ∈ t, C₀ p with hcc
  have hccpos : 0 < cc := by
    have : 0 ≤ ∑ p ∈ t, C₀ p := Finset.sum_nonneg fun p _ => (hC₀ p).le
    positivity
  have hcle : ∀ p ∈ t, C₀ p ≤ cc := by
    intro p hp
    have : C₀ p ≤ ∑ p ∈ t, C₀ p :=
      Finset.single_le_sum (f := fun p => C₀ p) (fun p _ => (hC₀ p).le) hp
    linarith
  refine ⟨Mf⁻¹, inv_pos.2 hMfpos, cc, hccpos, ?_⟩
  intro r hr δ hδ
  have hr0 : 0 < r := hr.1
  -- Step 3: the charts centred at the frames
  have hU : ∀ p ∈ t, ∀ π ∈ FrameSet n (A.d p) (Metric.closedBall (chart (EuclideanSpace ℝ ι) p p) (ε p)),
      ∃ Υ : 𝕎 → 𝕍, Υ 0 = π.1 ∧ (∀ u : 𝕎, fderiv ℝ Υ 0 u = r • π.2 (T0 u)) ∧
        (∀ w ∈ Metric.ball (0 : 𝕎) 10, Υ w ∈ (chart (EuclideanSpace ℝ ι) p).target) ∧
        Set.InjOn Υ (Metric.ball (0 : 𝕎) 10) ∧ ContDiffOn ℝ ∞ Υ (Metric.ball (0 : 𝕎) 10) ∧
        IsDarboux (scaledPull (A.d p) r Υ) (Metric.ball (0 : 𝕎) 10) ∧
        (∀ w ∈ Metric.ball (0 : 𝕎) 10, ∀ a b,
          |(scaledPull (A.d p) r Υ).h w a b - (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) a b| ≤ cc * r) ∧
        (∀ w ∈ Metric.ball (0 : 𝕎) 10, ∀ a b,
          ‖fderiv ℝ (fun w' => (scaledPull (A.d p) r Υ).h w' a b) w‖ ≤ cc * r) := by
    intro p hp π hπ
    obtain ⟨Υ, h0, hD, hO, hinj, hsm, hdar, h1, h2⟩ := hLoc' p π hπ r hr0 (hr.2.trans (hrle p hp))
    have hcr : C₀ p * r ≤ cc * r := mul_le_mul_of_nonneg_right (hcle p hp) hr0.le
    exact ⟨Υ, h0, hD, hO, hinj, hsm, hdar, fun w hw a b => (h1 w hw a b).trans hcr,
      fun w hw a b => (h2 w hw a b).trans hcr⟩
  choose! Ups hUps using hU
  have hW : ∀ p ∈ t, ∀ π ∈ FrameSet n (A.d p) (Metric.closedBall (chart (EuclideanSpace ℝ ι) p p) (ε p)),
      ∀ᶠ π' in 𝓝 π, Serves (Ups p π) δ π' := by
    intro p hp π hπ
    obtain ⟨h0, hD, -, -, hsm, hdar, -, -⟩ := hUps p hp π hπ
    exact local_cover (P := 𝒫) (a := Prod.fst) (B := Prod.snd) continuous_fst continuous_snd
      (hsm.contDiffAt (Metric.ball_mem_nhds _ (by norm_num))) hr0 h0 hD
      (bijective_fderiv_of_darboux hdim hdar (Metric.mem_ball_self (by norm_num))) hδ
  have hcov : ∀ p ∈ t, ∃ tt : Finset 𝒫,
      (∀ π ∈ tt, π ∈ FrameSet n (A.d p) (Metric.closedBall (chart (EuclideanSpace ℝ ι) p p) (ε p))) ∧
      FrameSet n (A.d p) (Metric.closedBall (chart (EuclideanSpace ℝ ι) p p) (ε p)) ⊆
        ⋃ π ∈ tt, {π' | Serves (Ups p π) δ π'} := by
    intro p hp
    exact (isCompact_frameSet (hAK p) (isCompact_closedBall (chart (EuclideanSpace ℝ ι) p p) (ε p))
      (hεsub p)).elim_nhds_subcover (fun π => {π' | Serves (Ups p π) δ π'}) (fun π hπ => hW p hp π hπ)
  choose! tt htt1 htt2 using hcov
  -- the index type
  refine ⟨(q : t) × (tt q.1), inferInstance, fun k => k.1.1, fun k => Ups k.1.1 k.2.1, ?_⟩
  have hk : ∀ k : (q : t) × (tt q.1), k.2.1 ∈ FrameSet n (A.d k.1.1) (Metric.closedBall
      (chart (EuclideanSpace ℝ ι) k.1.1 k.1.1) (ε k.1.1)) := fun k => htt1 _ k.1.2 _ k.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; exact (hUps _ k.1.2 _ (hk k)).2.2.1
  · intro k; exact (hUps _ k.1.2 _ (hk k)).2.2.2.1
  · intro k; exact (hUps _ k.1.2 _ (hk k)).2.2.2.2.1
  · intro k w hw
    exact bijective_fderiv_of_darboux hdim (hUps _ k.1.2 _ (hk k)).2.2.2.2.2.1 hw
  · intro k; exact (hUps _ k.1.2 _ (hk k)).2.2.2.2.2.1
  · intro k; exact (hUps _ k.1.2 _ (hk k)).2.2.2.2.2.2.1
  · intro k; exact (hUps _ k.1.2 _ (hk k)).2.2.2.2.2.2.2
  · -- the net property
    intro y q hq L hL hlag
    obtain ⟨p, hpt, hyV⟩ := mem_iUnion₂.1 (htcov (mem_univ y))
    have hyp : y ∈ (chart (EuclideanSpace ℝ ι) p).source := hyV.1
    have hyK : chart (EuclideanSpace ℝ ι) p y ∈
        Metric.closedBall (chart (EuclideanSpace ℝ ι) p p) (ε p) := Metric.ball_subset_closedBall hyV.2
    obtain ⟨hinj, hom⟩ := lag_transport hA hq hyp
    set T := fderiv ℝ (transition (EuclideanSpace ℝ ι) q p) (chart (EuclideanSpace ℝ ι) q y) with hT
    set L' : Submodule ℝ 𝕍 := L.map (T : 𝕍 →ₗ[ℝ] 𝕍) with hL'
    have hL'fin : Module.finrank ℝ L' = n :=
      (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (T : 𝕍 →ₗ[ℝ] 𝕍) hinj L)).symm.trans hL
    have hL'lag : ∀ u ∈ L', ∀ w ∈ L', bilW ((A.d p).om (chart (EuclideanSpace ℝ ι) p y)) u w = 0 := by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩
      exact (hom u w).symm.trans (hlag u hu w hw)
    have hypt : chart (EuclideanSpace ℝ ι) p y ∈ (chart (EuclideanSpace ℝ ι) p).target :=
      (chart (EuclideanSpace ℝ ι) p).map_source hyp
    have hdp := hAK p
    obtain ⟨v, hv1, hv2, hv3, hv4⟩ := exists_lagFrame (hdp.h_pos _ hypt) (hdp.h_symm _ hypt)
      (hdp.J_sq _ hypt) (hdp.h_J _ hypt) (hdp.om_eq _ hypt) L' hL'fin hL'lag
    have hπ' : ((chart (EuclideanSpace ℝ ι) p y, v) : 𝒫) ∈ FrameSet n (A.d p)
        (Metric.closedBall (chart (EuclideanSpace ℝ ι) p p) (ε p)) := ⟨hyK, hv1, hv2⟩
    obtain ⟨π, hπt, hπmem⟩ := mem_iUnion₂.1 (htt2 p hpt hπ')
    obtain ⟨z, hz, hzeq, hzs⟩ := hπmem
    refine ⟨⟨⟨p, hpt⟩, ⟨π, hπt⟩⟩, z, hz, hyp, hzeq.symm, ?_⟩
    intro u hu0 v₀ hv₀ hv₀u
    obtain ⟨x, hx⟩ := hv4 _ (Submodule.mem_map_of_mem (f := (T : 𝕍 →ₗ[ℝ] 𝕍)) hv₀)
    exact hzs x u (by rw [hx]; exact hv₀u.symm) hu0

/-- **A finite net of scaled Darboux charts** on a compact almost Kähler manifold (blueprint P13d). -/
theorem exists_darbouxNet [CompactSpace N] [T2Space N] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ N]
    {A : AKMfd ι N} (hA : IsAKMfd A) (hdim : Fintype.card ι = n + n) :
    ∃ r₀ > 0, ∃ c > 0, ∀ r ∈ Ioc 0 r₀, ∀ δ > 0, ∃ D : DarbouxNet n A r, IsDarbouxNet D (c * r) δ := by
  obtain ⟨r₀, hr₀, c, hc, h⟩ := exists_netProps hA hdim
  refine ⟨r₀, hr₀, c, hc, fun r hr δ hδ => ?_⟩
  obtain ⟨κ, hκ, p, Υ, hP⟩ := h r hr δ hδ
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  exact ⟨⟨Fintype.card κ, fun k => p (e.symm k), fun k => Υ (e.symm k)⟩, hP.reindex e⟩

end Net

end CWFlow.AK

/-- info: 'CWFlow.AK.exists_darbouxNet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.exists_darbouxNet
