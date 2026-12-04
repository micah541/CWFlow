import CWFlow.Tier3.DarbouxMain
import CWFlow.Tier3.LagFrame

/-!
# Compactness of the set of adapted frames (tier 3, blueprint P13c)

`FrameSet n d K₀` is the set of parameters `π = (y, v) ∈ 𝒫 = 𝕍 × (𝒬 →L[ℝ] 𝕍)` with `y ∈ K₀` and `v` symplectic
(`bilW (d.om y) (v a) (v b) = omegaCanVal a b`) and `h`-orthonormal through `fromW`
(`bilW (d.h y) (v (fromW a)) (v (fromW b)) = Σ_k a_k b_k`).  For `K₀ ⊆ O` compact, `IsAK d O`, it is compact:
closed, and bounded because `h` is uniformly positive on `K₀` (`exists_h_lower`).
-/

open Set Filter Function
open scoped ContDiff Matrix Topology

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

/-- A positive continuous function on a compact set is bounded below by a positive constant. -/
theorem exists_pos_lower {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsCompact S) {g : X → ℝ}
    (hg : ContinuousOn g S) (hpos : ∀ x ∈ S, 0 < g x) : ∃ δ > 0, ∀ x ∈ S, δ ≤ g x := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx => absurd hx (Set.notMem_empty x)⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := hS.exists_isMinOn hne hg
    exact ⟨g x₀, hpos x₀ hx₀, fun x hx => hmin hx⟩

section Frames

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)
local notation "𝒬" => (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
local notation "𝒫" => (EuclideanSpace ℝ ι × ((EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) →L[ℝ]
  EuclideanSpace ℝ ι))

variable (n) in
/-- The adapted symplectic `h`-orthonormal frames over `K₀`. -/
def FrameSet (d : AKData ι) (K₀ : Set 𝕍) : Set 𝒫 :=
  {π | π.1 ∈ K₀ ∧ (∀ a b : 𝒬, bilW (d.om π.1) (π.2 a) (π.2 b) = omegaCanVal a b) ∧
    ∀ a b : 𝕎, bilW (d.h π.1) (π.2 (fromW a)) (π.2 (fromW b)) = ∑ k, a k * b k}

theorem continuousOn_bilW {X : Type*} [TopologicalSpace X] {S : Set X} {M : X → Matrix ι ι ℝ}
    {u w : X → EuclideanSpace ℝ ι} (hM : ∀ k l, ContinuousOn (fun x => M x k l) S)
    (hu : Continuous u) (hw : Continuous w) : ContinuousOn (fun x => bilW (M x) (u x) (w x)) S := by
  unfold bilW
  refine continuousOn_finset_sum _ fun k _ => continuousOn_finset_sum _ fun l _ => ?_
  have hk : Continuous fun x => u x k := (EuclideanSpace.proj k).continuous.comp hu
  have hl : Continuous fun x => w x l := (EuclideanSpace.proj l).continuous.comp hw
  exact ((hM k l).mul hk.continuousOn).mul hl.continuousOn

/-- `h` is uniformly positive on a compact subset of `O`. -/
theorem exists_h_lower {d : AKData ι} {O : Set 𝕍} (hd : IsAK d O) {K₀ : Set 𝕍} (hK₀ : IsCompact K₀)
    (hK₀O : K₀ ⊆ O) :
    ∃ lam > 0, ∀ y ∈ K₀, ∀ x : 𝕍, lam * ‖x‖ ^ 2 ≤ bilW (d.h y) x x := by
  have hS : IsCompact (K₀ ×ˢ Metric.sphere (0 : 𝕍) 1) := hK₀.prod (isCompact_sphere _ _)
  have hcont : ContinuousOn (fun z : 𝕍 × 𝕍 => bilW (d.h z.1) z.2 z.2) (K₀ ×ˢ Metric.sphere (0 : 𝕍) 1) :=
    continuousOn_bilW (S := K₀ ×ˢ Metric.sphere (0 : 𝕍) 1) (M := fun z : 𝕍 × 𝕍 => d.h z.1)
      (fun k l => ((hd.smooth_h k l).continuousOn.comp continuous_fst.continuousOn
        (fun z hz => hK₀O hz.1))) continuous_snd continuous_snd
  obtain ⟨lam, hlam, hle⟩ := exists_pos_lower hS hcont (fun z hz => by
    have : z.2 ≠ 0 := by
      intro h0; have := hz.2; rw [mem_sphere_zero_iff_norm, h0] at this; simp at this
    exact bilW_pos (hd.h_pos z.1 (hK₀O hz.1)) this)
  refine ⟨lam, hlam, fun y hy x => ?_⟩
  by_cases hx : x = 0
  · subst hx; simp [bilW]
  · have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have h1 := hle (y, ‖x‖⁻¹ • x) ⟨hy, by simp [norm_smul, hn.ne']⟩
    have e1 : bilW (d.h y) (‖x‖⁻¹ • x) (‖x‖⁻¹ • x) = (‖x‖⁻¹) ^ 2 * bilW (d.h y) x x := by
      simp only [← bfW_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
    simp only at h1
    rw [e1] at h1
    have : lam * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 * ((‖x‖⁻¹) ^ 2 * bilW (d.h y) x x) := by
      have := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖x‖)
      linarith
    calc lam * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 * ((‖x‖⁻¹) ^ 2 * bilW (d.h y) x x) := this
      _ = bilW (d.h y) x x := by field_simp

theorem isClosed_frameSet {d : AKData ι} {O : Set 𝕍} (hd : IsAK d O) {K₀ : Set 𝕍} (hK₀ : IsCompact K₀)
    (hK₀O : K₀ ⊆ O) : IsClosed (FrameSet n d K₀) := by
  have hS : IsClosed (Prod.fst ⁻¹' K₀ : Set 𝒫) := hK₀.isClosed.preimage continuous_fst
  have hmem : ∀ π ∈ (Prod.fst ⁻¹' K₀ : Set 𝒫), π.1 ∈ O := fun π hπ => hK₀O hπ
  have key : ∀ (M : EuclideanSpace ℝ ι → Matrix ι ι ℝ), (∀ k l, ContinuousOn (fun y => M y k l) O) →
      ∀ (a b : 𝒬), ContinuousOn (fun π : 𝒫 => bilW (M π.1) (π.2 a) (π.2 b)) (Prod.fst ⁻¹' K₀) := by
    intro M hM a b
    refine continuousOn_bilW (M := fun π : 𝒫 => M π.1) (fun k l =>
      (hM k l).comp continuous_fst.continuousOn hmem) ?_ ?_
    · exact (ContinuousLinearMap.apply ℝ _ a).continuous.comp continuous_snd
    · exact (ContinuousLinearMap.apply ℝ _ b).continuous.comp continuous_snd
  have e : FrameSet n d K₀ = (⋂ a : 𝒬, ⋂ b : 𝒬, (Prod.fst ⁻¹' K₀ : Set 𝒫) ∩
      {π : 𝒫 | bilW (d.om π.1) (π.2 a) (π.2 b) = omegaCanVal a b}) ∩
      ⋂ a : 𝕎, ⋂ b : 𝕎, (Prod.fst ⁻¹' K₀ : Set 𝒫) ∩
      {π : 𝒫 | bilW (d.h π.1) (π.2 (fromW a)) (π.2 (fromW b)) = ∑ k, a k * b k} := by
    ext π
    simp only [FrameSet, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_preimage]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun a b => ⟨h1, h2 a b⟩, fun a b => ⟨h1, h3 a b⟩⟩
    · rintro ⟨h2, h3⟩
      exact ⟨(h2 0 0).1, fun a b => (h2 a b).2, fun a b => (h3 a b).2⟩
  rw [e]
  refine IsClosed.inter (isClosed_iInter fun a => isClosed_iInter fun b => ?_)
    (isClosed_iInter fun a => isClosed_iInter fun b => ?_)
  · exact (key d.om (fun k l => (hd.smooth_om k l).continuousOn) a b).preimage_isClosed_of_isClosed hS isClosed_singleton
  · exact (key d.h (fun k l => (hd.smooth_h k l).continuousOn) (fromW a) (fromW b)).preimage_isClosed_of_isClosed hS isClosed_singleton

theorem sum_mul_self_eq_norm_sq (a : 𝕎) : ∑ k, a k * a k = ‖a‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

/-- The coordinate functional `q ↦ (toW q)_k` of `𝒬`. -/
def coordK (k : Fin n ⊕ Fin n) : 𝒬 →L[ℝ] ℝ :=
  (EuclideanSpace.proj k : 𝕎 →L[ℝ] ℝ).comp (toWL' : 𝒬 →L[ℝ] 𝕎)

/-- The frame with columns `w k`: `q ↦ Σ_k (toW q)_k • w_k`. -/
def frameFun (w : (Fin n ⊕ Fin n) → 𝕍) : 𝒬 →L[ℝ] 𝕍 := ∑ k, (coordK k).smulRight (w k)

theorem frameFun_apply (w : (Fin n ⊕ Fin n) → 𝕍) (q : 𝒬) :
    frameFun w q = ∑ k, (toW q k) • w k := by
  simp [frameFun, coordK, toWL'_apply, ContinuousLinearMap.sum_apply]

theorem frame_eq_frameFun (v : 𝒬 →L[ℝ] 𝕍) :
    v = frameFun (fun k => v (fromW (ebW k))) := by
  refine ContinuousLinearMap.ext fun q => ?_
  rw [frameFun_apply]
  have h1 : fromW (toW q) = q := fromW_toW q
  conv_lhs => rw [← h1, iv_expand (toW q)]
  have : fromW (∑ k, toW q k • ebW k) = ∑ k, toW q k • fromW (ebW k) := by
    have := map_sum (fromWL' : 𝕎 →L[ℝ] 𝒬) (fun k => toW q k • ebW k) Finset.univ
    simpa [fromWL'_apply] using this
  rw [this]
  simp [map_sum, map_smul]

theorem continuous_frameFun : Continuous (frameFun (n := n) (ι := ι)) := by
  refine continuous_clm_apply.2 fun q => ?_
  simp only [frameFun_apply]
  exact continuous_finset_sum _ fun k _ =>
    ((continuous_apply (A := fun _ : Fin n ⊕ Fin n => 𝕍) k).const_smul (toW q k))

/-- **The set of adapted frames over a compact set is compact.** -/
theorem isCompact_frameSet {d : AKData ι} {O : Set 𝕍} (hd : IsAK d O) {K₀ : Set 𝕍} (hK₀ : IsCompact K₀)
    (hK₀O : K₀ ⊆ O) : IsCompact (FrameSet n d K₀) := by
  obtain ⟨lam, hlam, hlow⟩ := exists_h_lower hd hK₀ hK₀O
  have hsq : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  set B : ℝ := (Real.sqrt lam)⁻¹ with hB
  have hcpt : IsCompact (Set.pi Set.univ fun _ : Fin n ⊕ Fin n => Metric.closedBall (0 : 𝕍) B) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hcont : Continuous (frameFun (n := n) (ι := ι)) := continuous_frameFun
  have hsub : FrameSet n d K₀ ⊆ K₀ ×ˢ (frameFun '' Set.pi Set.univ fun _ : Fin n ⊕ Fin n =>
      Metric.closedBall (0 : 𝕍) B) := by
    intro π hπ
    obtain ⟨h1, -, h3⟩ := hπ
    refine ⟨h1, _, ?_, (frame_eq_frameFun π.2).symm⟩
    intro k _
    rw [mem_closedBall_zero_iff]
    have h4 := hlow π.1 h1 (π.2 (fromW (ebW k)))
    rw [h3 (ebW k) (ebW k)] at h4
    have h5 : ∑ j, (ebW k : 𝕎) j * (ebW k : 𝕎) j = 1 := by
      simp [ebW_apply]
    rw [h5] at h4
    have h5 : (Real.sqrt lam * ‖π.2 (fromW (ebW k))‖) ^ 2 ≤ 1 := by
      rw [mul_pow, Real.sq_sqrt hlam.le]; exact h4
    have h6 := (pow_le_pow_iff_left₀ (mul_nonneg hsq.le (norm_nonneg _)) zero_le_one
      two_ne_zero).1 (by simpa using h5)
    rw [hB, inv_eq_one_div, le_div_iff₀ hsq]
    linarith
  exact (hK₀.prod (hcpt.image hcont)).of_isClosed_subset (isClosed_frameSet hd hK₀ hK₀O) hsub

/-- info: 'CWFlow.AK.isCompact_frameSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isCompact_frameSet

end Frames

end CWFlow.AK
