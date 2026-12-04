import CWFlow.Tier3.FrameCompact
import CWFlow.Tier3.ScaleData

/-!
# Pointwise facts for the scaled charts (tier 3, P13c)

* `exists_h_upper`: `h ≤ Λ` uniformly on a compact subset of `O`.
* `frame_orth_T0`, `frame_lower`: an adapted frame `v` composed with `T₀` is `h`-isometric, hence bounded below.
* `om_identity`: if `F^*ω = ω_can` at `q` then `ω(D_k, D_l) = ω_can(e_k, e_l)` (entries in `𝕎`).
* `scaledPull d r Υ = pullData (scaleAK (r²)⁻¹ d) Υ`, and its entries for `Υ w = Hπ (r • w)`.
-/

open Set Filter Function
open scoped ContDiff Matrix Topology

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

section Geom

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕍" => EuclideanSpace ℝ ι
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)
local notation "𝒬" => (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
local notation "𝒫" => (EuclideanSpace ℝ ι × ((EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) →L[ℝ]
  EuclideanSpace ℝ ι))

theorem exists_h_upper {d : AKData ι} {O : Set 𝕍} (hd : IsAK d O) {K₀ : Set 𝕍} (hK₀ : IsCompact K₀)
    (hK₀O : K₀ ⊆ O) : ∃ Lam > 0, ∀ y ∈ K₀, ∀ x : 𝕍, bilW (d.h y) x x ≤ Lam * ‖x‖ ^ 2 := by
  have hS : IsCompact (K₀ ×ˢ Metric.sphere (0 : 𝕍) 1) := hK₀.prod (isCompact_sphere _ _)
  have hcont : ContinuousOn (fun z : 𝕍 × 𝕍 => bilW (d.h z.1) z.2 z.2) (K₀ ×ˢ Metric.sphere (0 : 𝕍) 1) :=
    continuousOn_bilW (S := K₀ ×ˢ Metric.sphere (0 : 𝕍) 1) (M := fun z : 𝕍 × 𝕍 => d.h z.1)
      (fun k l => ((hd.smooth_h k l).continuousOn.comp continuous_fst.continuousOn
        (fun z hz => hK₀O hz.1))) continuous_snd continuous_snd
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hcont
  refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun y hy x => ?_⟩
  by_cases hx : x = 0
  · subst hx; simp [bilW]
  · have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have h1 := (le_abs_self _).trans (hC (y, ‖x‖⁻¹ • x) ⟨hy, by simp [norm_smul, hn.ne']⟩)
    have e1 : bilW (d.h y) (‖x‖⁻¹ • x) (‖x‖⁻¹ • x) = (‖x‖⁻¹) ^ 2 * bilW (d.h y) x x := by
      simp only [← bfW_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
    simp only at h1
    rw [e1] at h1
    have h2 : bilW (d.h y) x x ≤ ‖x‖ ^ 2 * C := by
      have := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖x‖)
      calc bilW (d.h y) x x = ‖x‖ ^ 2 * ((‖x‖⁻¹) ^ 2 * bilW (d.h y) x x) := by field_simp
        _ ≤ ‖x‖ ^ 2 * C := this
    calc bilW (d.h y) x x ≤ ‖x‖ ^ 2 * C := h2
      _ ≤ ‖x‖ ^ 2 * max C 1 := mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _)
      _ = max C 1 * ‖x‖ ^ 2 := mul_comm _ _

theorem frame_orth_T0 {d : AKData ι} {K₀ : Set 𝕍} {π : 𝒫} (hπ : π ∈ FrameSet n d K₀) (u v : 𝕎) :
    bilW (d.h π.1) (π.2 (T0 u)) (π.2 (T0 v)) = ∑ k, u k * v k := by
  rw [T0_apply, T0_apply, hπ.2.2 (Rm u) (Rm v)]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp

theorem frame_lower {d : AKData ι} {K₀ : Set 𝕍} {Lam : ℝ} (hLpos : 0 < Lam)
    (hLam : ∀ y ∈ K₀, ∀ x : 𝕍, bilW (d.h y) x x ≤ Lam * ‖x‖ ^ 2) {π : 𝒫} (hπ : π ∈ FrameSet n d K₀)
    (u : 𝕎) : (Real.sqrt Lam)⁻¹ * ‖u‖ ≤ ‖π.2 (T0 u)‖ := by
  have hsq : 0 < Real.sqrt Lam := Real.sqrt_pos.2 hLpos
  have h1 := hLam π.1 hπ.1 (π.2 (T0 u))
  rw [frame_orth_T0 hπ u u, sum_mul_self_eq_norm_sq] at h1
  have h2 : ‖u‖ ^ 2 ≤ (Real.sqrt Lam * ‖π.2 (T0 u)‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hLpos.le]; exact h1
  have h3 := (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hsq.le (norm_nonneg _)) two_ne_zero).1 h2
  rw [inv_mul_le_iff₀ hsq]
  exact h3

theorem om_identity {d : AKData ι} {O : Set 𝕍} (hd : IsAK d O) {F : 𝒬 → 𝕍} {q : 𝒬} (hq : F q ∈ O)
    (hpb : pullback2 (omForm d) F q = omCanForm (E := 𝔼)) (k l : Fin n ⊕ Fin n) :
    bilW (d.om (F q)) (fderiv ℝ F q (T0 (ebW k))) (fderiv ℝ F q (T0 (ebW l))) = omegaCan n k l := by
  rw [← omForm_apply_of_antisymm (hd.om_antisymm hq)]
  calc omForm d (F q) ![fderiv ℝ F q (T0 (ebW k)), fderiv ℝ F q (T0 (ebW l))]
      = pullback2 (omForm d) F q ![T0 (ebW k), T0 (ebW l)] := (pullback2_apply _ _ _ _ _).symm
    _ = omCanForm (E := 𝔼) ![T0 (ebW k), T0 (ebW l)] := by rw [hpb]
    _ = omegaCanVal (T0 (ebW k)) (T0 (ebW l)) := omCanForm_apply _ _
    _ = omCanW (ebW k) (ebW l) := omegaCanVal_T0 _ _
    _ = bilW (omegaCan n) (ebW k) (ebW l) := omCanW_eq_bilW _ _
    _ = omegaCan n k l := bilW_basis _ _ _

theorem bilW_smul_mat (c : ℝ) (M : Matrix ι ι ℝ) (u w : 𝕍) : bilW (c • M) u w = c * bilW M u w := by
  simp [bilW_eq_dot, Matrix.smul_mulVec, dotProduct_smul]

theorem bilW_scaled (r : ℝ) (hr : 0 < r) (M : Matrix ι ι ℝ) (a b : 𝕍) :
    bilW ((r ^ 2)⁻¹ • M) (r • a) (r • b) = bilW M a b := by
  rw [bilW_smul_mat]
  simp only [← bfW_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  field_simp

/-- The data pulled back by `Υ` and rescaled by `r⁻²`. -/
def scaledPull (d : AKData ι) (r : ℝ) (Υ : 𝕎 → 𝕍) : AKData (Fin n ⊕ Fin n) :=
  pullData (scaleAK ((r ^ 2)⁻¹) d) Υ

theorem fderiv_scaled_apply {Hπ : 𝕎 → 𝕍} {r : ℝ} {w : 𝕎} (hdf : DifferentiableAt ℝ Hπ (r • w)) (u : 𝕎) :
    fderiv ℝ (fun w' => Hπ (r • w')) w u = r • fderiv ℝ Hπ (r • w) u := by
  have h := hdf.hasFDerivAt.comp w ((hasFDerivAt_id w).const_smul r)
  have h2 : fderiv ℝ (fun w' => Hπ (r • w')) w = (fderiv ℝ Hπ (r • w)).comp (r • ContinuousLinearMap.id ℝ 𝕎) :=
    h.fderiv
  rw [h2]
  simp

theorem scaledPull_h_apply (d : AKData ι) {Hπ : 𝕎 → 𝕍} {r : ℝ} (hr : 0 < r) {w : 𝕎}
    (hdf : DifferentiableAt ℝ Hπ (r • w)) (k l : Fin n ⊕ Fin n) :
    (scaledPull d r (fun w' => Hπ (r • w'))).h w k l =
      bilW (d.h (Hπ (r • w))) (fderiv ℝ Hπ (r • w) (ebW k)) (fderiv ℝ Hπ (r • w) (ebW l)) := by
  unfold scaledPull
  rw [pullData_h_apply, fderiv_scaled_apply hdf, fderiv_scaled_apply hdf]
  exact bilW_scaled r hr _ _ _

theorem scaledPull_om_apply (d : AKData ι) {Hπ : 𝕎 → 𝕍} {r : ℝ} (hr : 0 < r) {w : 𝕎}
    (hdf : DifferentiableAt ℝ Hπ (r • w)) (k l : Fin n ⊕ Fin n) :
    (scaledPull d r (fun w' => Hπ (r • w'))).om w k l =
      bilW (d.om (Hπ (r • w))) (fderiv ℝ Hπ (r • w) (ebW k)) (fderiv ℝ Hπ (r • w) (ebW l)) := by
  unfold scaledPull
  rw [pullData_om_apply, fderiv_scaled_apply hdf, fderiv_scaled_apply hdf]
  exact bilW_scaled r hr _ _ _

end Geom

end CWFlow.AK
