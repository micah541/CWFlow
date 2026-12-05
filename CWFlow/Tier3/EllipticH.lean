import CWFlow.Tier3.EnergySymbolH

/-!
# Uniform ellipticity of the induced metric on a compact set of low-order data (P14e, part 0)

For `IsAK` data `d` on `O` and a compact `K ⊆ UH n O`, the inverse induced metric `(gQ d q)⁻¹` and
`√det g = volQ d q` are bounded above and below uniformly in `q ∈ K`:

* `exists_ginvQ_bounds`: `lam |v|² ≤ v·g⁻¹v ≤ Lam |v|²`, `0 < lam`;
* `exists_volQ_bounds`: `c⁻¹ ≤ √det g ≤ c`;
* `exists_gNormSq_ginvSymH_bounds`: `lam^m ‖T‖² ≤ |T|²_{g⁻¹} ≤ Lam^m ‖T‖²` for jets with `lowH p ∈ K`;
* `exists_eSymH_bounds`: `c⁻¹ ‖tSymH d k p‖² ≤ eSymH d k p ≤ c ‖tSymH d k p‖²`.

These replace the flat facts `one_le_volFun`, `gMat = 1 + uuᵀ` and `(1+K²)⁻¹ ≤ g⁻¹`.
-/

open scoped ContDiff Matrix
open Metric

namespace CWFlow.AK

open CWFlow.Extension

variable {n N : ℕ} {d : AKData (Fin n ⊕ Fin n)} {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}

/-- The quadratic form of a matrix. -/
noncomputable def qfM (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ :=
  ∑ a, ∑ b, M a b * v a * v b

theorem qfM_smul (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (v : Fin n → ℝ) :
    qfM M (c • v) = c ^ 2 * qfM M v := by
  simp only [qfM, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem qfM_eq_dot (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    qfM M v = v ⬝ᵥ (M *ᵥ v) := by
  simp only [qfM, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem continuousOn_ginvQ_apply (hd : IsAK d O) (a b : Fin n) :
    ContinuousOn (fun q : QH n => (gQ d q)⁻¹ a b) (UH n O) :=
  fun _ hq => (cdAt_ginv hd hq a b).continuousAt.continuousWithinAt

theorem continuousOn_volQ (hd : IsAK d O) : ContinuousOn (fun q : QH n => volQ d q) (UH n O) :=
  fun _ hq => (cdAt_vol hd hq).continuousAt.continuousWithinAt

/-- Uniform two-sided bounds of the quadratic form of the inverse metric. -/
theorem exists_ginvQ_bounds (hd : IsAK d O) {K : Set (QH n)} (hK : IsCompact K)
    (hKU : K ⊆ UH n O) :
    ∃ lam Lam : ℝ, 0 < lam ∧ ∀ q ∈ K, ∀ v : Fin n → ℝ,
      lam * ∑ a, v a ^ 2 ≤ qfM (gQ d q)⁻¹ v ∧ qfM (gQ d q)⁻¹ v ≤ Lam * ∑ a, v a ^ 2 := by
  classical
  set S : Set (EuclideanSpace ℝ (Fin n)) := sphere 0 1 with hS
  have hKS : IsCompact (K ×ˢ S) := hK.prod (isCompact_sphere 0 1)
  set F : QH n × EuclideanSpace ℝ (Fin n) → ℝ := fun z => qfM (gQ d z.1)⁻¹ (fun a => z.2 a) with hF
  have hv : ∀ a, Continuous fun z : QH n × EuclideanSpace ℝ (Fin n) => z.2 a := fun a =>
    (EuclideanSpace.proj a).continuous.comp continuous_snd
  have hFc : ContinuousOn F (K ×ˢ S) := by
    refine continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ => ?_
    have h1 : ContinuousOn (fun z : QH n × EuclideanSpace ℝ (Fin n) => (gQ d z.1)⁻¹ a b)
        (K ×ˢ S) :=
      (continuousOn_ginvQ_apply hd a b).comp continuousOn_fst (fun z hz => hKU hz.1)
    exact (h1.mul (hv a).continuousOn).mul (hv b).continuousOn
  have hpos : ∀ z ∈ K ×ˢ S, 0 < F z := by
    intro z hz
    have hz0 : (fun a => z.2 a) ≠ 0 := by
      intro h0
      have : z.2 = 0 := by ext a; exact congrFun h0 a
      have h1 : ‖z.2‖ = 1 := by simpa [hS] using hz.2
      rw [this] at h1
      simp at h1
    have := (gQ_posDef hd (hKU hz.1)).inv.dotProduct_mulVec_pos hz0
    simpa [hF, qfM_eq_dot] using this
  obtain ⟨lam, hlam0, hlam⟩ := hKS.exists_forall_le' hFc hpos
  obtain ⟨Lam, hLam⟩ := (hKS.image_of_continuousOn hFc).bddAbove
  refine ⟨lam, Lam, hlam0, fun q hq v => ?_⟩
  set r : ℝ := Real.sqrt (∑ a, v a ^ 2) with hr
  have hsum : ∑ a, v a ^ 2 = r ^ 2 := by
    rw [hr, Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)]
  by_cases h0 : r = 0
  · have hv0 : ∀ a, v a = 0 := by
      intro a
      have : ∑ a, v a ^ 2 = 0 := by rw [hsum, h0]; ring
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (v a))).1 this a
        (Finset.mem_univ a)
      exact (pow_eq_zero_iff (two_ne_zero)).1 h2
    have : v = 0 := funext hv0
    subst this
    simp [qfM]
  · set u : Fin n → ℝ := r⁻¹ • v with hu
    have hvu : v = r • u := by
      rw [hu, smul_smul, mul_inv_cancel₀ h0, one_smul]
    have hu1 : ∑ a, u a ^ 2 = 1 := by
      simp only [hu, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hsum]
      field_simp
    have hmem : (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n)) ∈ S := by
      rw [hS, mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      have : ∑ a, (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n)) a ^ 2 = 1 := hu1
      rw [this, Real.sqrt_one]
    have hlo := hlam (q, WithLp.toLp 2 u) ⟨hq, hmem⟩
    have hhi := hLam ⟨(q, WithLp.toLp 2 u), ⟨hq, hmem⟩, rfl⟩
    have hFu : F (q, WithLp.toLp 2 u) = qfM (gQ d q)⁻¹ u := rfl
    rw [hFu] at hlo hhi
    have e : ∑ a, v a ^ 2 = r ^ 2 * ∑ a, u a ^ 2 := by rw [hu1, hsum, mul_one]
    have e2 : qfM (gQ d q)⁻¹ v = r ^ 2 * qfM (gQ d q)⁻¹ u := by
      conv_lhs => rw [hvu]
      exact qfM_smul _ _ _
    rw [e, e2]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hlo (sq_nonneg r)]
    · nlinarith [mul_le_mul_of_nonneg_left hhi (sq_nonneg r)]

/-- Uniform bounds of `√det g`. -/
theorem exists_volQ_bounds (hd : IsAK d O) {K : Set (QH n)} (hK : IsCompact K)
    (hKU : K ⊆ UH n O) :
    ∃ c : ℝ, 0 < c ∧ ∀ q ∈ K, c⁻¹ ≤ volQ d q ∧ volQ d q ≤ c := by
  have hc : ContinuousOn (fun q : QH n => volQ d q) K := (continuousOn_volQ hd).mono hKU
  have hp : ∀ q ∈ K, (0 : ℝ) < volQ d q := fun q hq =>
    Real.sqrt_pos.2 (gQ_posDef hd (hKU hq)).det_pos
  obtain ⟨a, ha0, ha⟩ := hK.exists_forall_le' hc hp
  obtain ⟨b, hb⟩ := (hK.image_of_continuousOn hc).bddAbove
  have hcpos : 0 < max a⁻¹ (max b 1) := lt_of_lt_of_le (inv_pos.2 ha0) (le_max_left _ _)
  refine ⟨max a⁻¹ (max b 1), hcpos, fun q hq => ⟨?_, ?_⟩⟩
  · have h1 : (max a⁻¹ (max b 1))⁻¹ ≤ a := by
      rw [inv_le_comm₀ hcpos ha0]
      exact le_max_left _ _
    exact h1.trans (ha q hq)
  · exact (hb ⟨q, hq, rfl⟩).trans ((le_max_left b 1).trans (le_max_right _ _))

theorem gNormSq_smul_scalar {m : ℕ} (c : ℝ) (h : Z n 2) (T : Z n m) :
    gNormSq (c • h) T = c ^ m * gNormSq h T := by
  unfold gNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  have : ∏ i, (c • h) ![I i, J i] = c ^ m * ∏ i, h ![I i, J i] := by
    simp only [PiLp.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  rw [this]
  ring

/-- Two-sided bounds `lam^m ‖T‖² ≤ |T|²_{g⁻¹} ≤ Lam^m ‖T‖²` for jets with `lowH p ∈ K`. -/
theorem exists_gNormSq_ginvSymH_bounds (hd : IsAK d O) {K : Set (QH n)} (hK : IsCompact K)
    (hKU : K ⊆ UH n O) :
    ∃ lam Lam : ℝ, 0 < lam ∧ 0 < Lam ∧ ∀ (m : ℕ) (p : P n N), lowH p ∈ K → ∀ T : Z n m,
      lam ^ m * ‖T‖ ^ 2 ≤ gNormSq (ginvSymH d p) T ∧
        gNormSq (ginvSymH d p) T ≤ Lam ^ m * ‖T‖ ^ 2 := by
  obtain ⟨lam, Lam, hlam, hb⟩ := exists_ginvQ_bounds hd hK hKU
  have hLam : 0 < max Lam 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨lam, max Lam 1, hlam, hLam, fun m p hp T => ⟨?_, ?_⟩⟩
  · refine le_gNormSq hlam.le (ginvSymH_symm hd (hKU hp)) (ginvSymH_nonneg hd (hKU hp)) ?_ T
    intro v
    have := (hb _ hp v).1
    simpa [ginvSymH_apply, qfM] using this
  · have hc : 0 < (max Lam 1)⁻¹ := inv_pos.2 hLam
    have hsy : ∀ a b, ((max Lam 1)⁻¹ • ginvSymH d p) ![a, b] =
        ((max Lam 1)⁻¹ • ginvSymH d p) ![b, a] := by
      intro a b
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [ginvSymH_symm hd (hKU hp) a b]
    have hnn : ∀ v : Fin n → ℝ,
        0 ≤ ∑ a, ∑ b, ((max Lam 1)⁻¹ • ginvSymH d p) ![a, b] * v a * v b := by
      intro v
      have := ginvSymH_nonneg hd (hKU hp) v
      have h2 : ∑ a, ∑ b, ((max Lam 1)⁻¹ • ginvSymH d p) ![a, b] * v a * v b =
          (max Lam 1)⁻¹ * ∑ a, ∑ b, ginvSymH d p ![a, b] * v a * v b := by
        simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [h2]
      positivity
    have hle : ∀ v : Fin n → ℝ,
        ∑ a, ∑ b, ((max Lam 1)⁻¹ • ginvSymH d p) ![a, b] * v a * v b ≤ ∑ a, v a ^ 2 := by
      intro v
      have h2 : ∑ a, ∑ b, ((max Lam 1)⁻¹ • ginvSymH d p) ![a, b] * v a * v b =
          (max Lam 1)⁻¹ * qfM (gQ d (lowH p))⁻¹ v := by
        simp only [qfM, ginvSymH_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [h2, inv_mul_le_iff₀ hLam]
      exact (hb _ hp v).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Finset.sum_nonneg fun a _ => sq_nonneg _))
    have := gNormSq_le hsy hnn hle T
    rw [gNormSq_smul_scalar] at this
    rw [inv_pow, inv_mul_le_iff₀ (by positivity)] at this
    linarith

/-- Two-sided comparison of the energy density with `‖tSymH‖²` (the constant depends on `k`). -/
theorem exists_eSymH_bounds (hd : IsAK d O) {K : Set (QH n)} (hK : IsCompact K)
    (hKU : K ⊆ UH n O) (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ p : P n N, lowH p ∈ K →
      c⁻¹ * ‖tSymH d k p‖ ^ 2 ≤ eSymH d k p ∧ eSymH d k p ≤ c * ‖tSymH d k p‖ ^ 2 := by
  obtain ⟨lam, Lam, hlam, hLam, hb⟩ := exists_gNormSq_ginvSymH_bounds (N := N) hd hK hKU
  obtain ⟨cv, hcv, hv⟩ := exists_volQ_bounds hd hK hKU
  have hL0 : 0 < lam ^ (k + 3) * cv⁻¹ := by positivity
  have hU0 : 0 < Lam ^ (k + 3) * cv := by positivity
  refine ⟨max (lam ^ (k + 3) * cv⁻¹)⁻¹ (Lam ^ (k + 3) * cv), lt_max_of_lt_left (inv_pos.2 hL0),
    fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := hb (k + 3) p hp (tSymH d k p)
  obtain ⟨hv1, hv2⟩ := hv _ hp
  have hvol : volSymH d p = volQ d (lowH p) := rfl
  rw [← hvol] at hv1 hv2
  have hT0 : 0 ≤ ‖tSymH d k p‖ ^ 2 := sq_nonneg _
  have hv0 : 0 < volSymH d p := (inv_pos.2 hcv).trans_le hv1
  rw [eSymH]
  constructor
  · have hc : (max (lam ^ (k + 3) * cv⁻¹)⁻¹ (Lam ^ (k + 3) * cv))⁻¹ ≤ lam ^ (k + 3) * cv⁻¹ := by
      rw [inv_le_comm₀ (lt_max_of_lt_left (inv_pos.2 hL0)) hL0]
      exact le_max_left _ _
    calc (max (lam ^ (k + 3) * cv⁻¹)⁻¹ (Lam ^ (k + 3) * cv))⁻¹ * ‖tSymH d k p‖ ^ 2
        ≤ (lam ^ (k + 3) * cv⁻¹) * ‖tSymH d k p‖ ^ 2 := mul_le_mul_of_nonneg_right hc hT0
      _ = cv⁻¹ * (lam ^ (k + 3) * ‖tSymH d k p‖ ^ 2) := by ring
      _ ≤ volSymH d p * gNormSq (ginvSymH d p) (tSymH d k p) :=
          mul_le_mul hv1 h1 (by positivity) hv0.le
      _ = gNormSq (ginvSymH d p) (tSymH d k p) * volSymH d p := mul_comm _ _
  · calc gNormSq (ginvSymH d p) (tSymH d k p) * volSymH d p
        ≤ (Lam ^ (k + 3) * ‖tSymH d k p‖ ^ 2) * cv := mul_le_mul h2 hv2 hv0.le (by positivity)
      _ = (Lam ^ (k + 3) * cv) * ‖tSymH d k p‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hT0

/-- info: 'CWFlow.AK.exists_ginvQ_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_ginvQ_bounds

/-- info: 'CWFlow.AK.exists_gNormSq_ginvSymH_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_gNormSq_ginvSymH_bounds

/-- info: 'CWFlow.AK.exists_eSymH_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_eSymH_bounds

end CWFlow.AK
