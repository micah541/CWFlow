import CWFlow.Tier3.ChartEnergyH
import CWFlow.Extension.ChartAbsorb

/-!
# Absorbing the top-order terms with variable metric: chart inequalities (G2), (G3) (P14f, part 2)

Variable-`h` version of `Extension/ChartAbsorb.lean`.  For a graph function `φ` with jets in
`admSetH n N K B` on `ball 0 3` and a cutoff `ρ` supported in `ball 0 2`:

* (G2) `∫ ρ² eSymH (k+2) ≤ C ∫ ρ² |D^{k+5} φ|² + C (1 + energy3 (k+1) 3 φ)`;
* (G3) `∫ ρ² eSymH (k+1) ≤ ε ∫_{B_3} |D^{k+5} φ|² + C (1 + energy3 k 3 φ)`.

The pointwise bound `eSymH (m+1) ≤ C |D^{m+4} φ|² + C Ω_m^{≤ m}(aJet φ)²` uses the upper bound of
`exists_eSymH_bounds` and `tSymH = slotN + sSymH`.
-/

open Metric Set MeasureTheory
open CWFlow.Interp
open scoped ContDiff

namespace CWFlow.AK

open CWFlow.Extension

variable {n N : ℕ} {d : AKData (Fin n ⊕ Fin n)} {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}

/-- Pointwise bound of the energy density by the top jet and the weight function. -/
theorem caH_pt (hd : IsDarboux d O) {K : Set (QH n)} (hK : IsCompact K) (hKU : K ⊆ UH n O)
    {B : ℝ} {A : Set (P n N)} (hAd : AdmH O A) (hsub : admSetH n N K B ⊆ A) (m : ℕ)
    (hN : m + 4 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)),
      jp N φ x ∈ admSetH n N K B →
      eSymH d (m + 1) (jp N φ x) ≤
        C * ‖jet (m + 1 + 3) φ x‖ ^ 2 + C * (Om m m (aJet φ x)) ^ 2 := by
  have hN' : m + 1 + 3 ≤ N := by omega
  obtain ⟨Cs, hCs⟩ := norm_symbol_jp_le (isSymbol_sSymH hd hAd (m + 1) (by omega) hN')
  obtain ⟨c, hc0, hc⟩ := exists_eSymH_bounds (N := N) hd.toIsAK hK hKU (m + 1)
  refine ⟨2 * c * (1 + Cs ^ 2), by positivity, fun φ x hx => ?_⟩
  set p := jp N φ x with hp
  have hjet : tSymH d (m + 1) p = jet (m + 1 + 3) φ x + sSymH d (m + 1) p := by
    have := slotN_jp (n := n) (m + 1 + 3) hN' φ x
    unfold sSymH
    rw [← hp] at this
    rw [this]; abel
  have hs := hCs φ x (hsub hx)
  simp only [Nat.add_sub_cancel] at hs
  have hOm : Om m m (fun j => if 3 + j ≤ N then ‖jet (3 + j) φ x‖ else 0) =
      Om m m (aJet φ x) := by
    refine evp_Om_congr fun j _ hj2 => ?_
    have : 3 + j ≤ N := by omega
    simp [aJet, this]
  rw [hOm] at hs
  have hs' : ‖sSymH d (m + 1) p‖ ≤ |Cs| * Om m m (aJet φ x) :=
    hs.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (zero_le_one.trans (one_le_Om _ _ (aJet_nonneg φ x))))
  have hs2 : ‖sSymH d (m + 1) p‖ ^ 2 ≤ Cs ^ 2 * (Om m m (aJet φ x)) ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hs' 2
    rwa [mul_pow, sq_abs] at this
  have hsub' : ‖tSymH d (m + 1) p‖ ≤ ‖jet (m + 1 + 3) φ x‖ + ‖sSymH d (m + 1) p‖ := by
    rw [hjet]; exact norm_add_le _ _
  have hsq : ‖tSymH d (m + 1) p‖ ^ 2 ≤
      2 * ‖jet (m + 1 + 3) φ x‖ ^ 2 + 2 * ‖sSymH d (m + 1) p‖ ^ 2 := by
    have h0 := norm_nonneg (tSymH d (m + 1) p)
    nlinarith [sq_nonneg (‖jet (m + 1 + 3) φ x‖ - ‖sSymH d (m + 1) p‖),
      norm_nonneg (jet (m + 1 + 3) φ x),
      norm_nonneg (sSymH d (m + 1) p), mul_self_le_mul_self h0 hsub']
  have h1 : eSymH d (m + 1) p ≤ c * ‖tSymH d (m + 1) p‖ ^ 2 := (hc p hx.1).2
  have h3 : c * ‖tSymH d (m + 1) p‖ ^ 2 ≤
      c * (2 * ‖jet (m + 1 + 3) φ x‖ ^ 2 + 2 * (Cs ^ 2 * (Om m m (aJet φ x)) ^ 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) hc0.le
  have e1 := mul_nonneg (mul_nonneg hc0.le (sq_nonneg Cs)) (sq_nonneg ‖jet (m + 1 + 3) φ x‖)
  have e2 := mul_nonneg hc0.le (sq_nonneg (Om m m (aJet φ x)))
  nlinarith [h1.trans h3]

theorem caH_main (hd : IsDarboux d O) {K : Set (QH n)} (hK : IsCompact K) (hKU : K ⊆ UH n O)
    {B : ℝ} {A : Set (P n N)} (hAd : AdmH O A) (hsub : admSetH n N K B ⊆ A) {m : ℕ}
    (hN : m + 4 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : ℝ) (ρ : EuclideanSpace ℝ (Fin n) → ℝ), IsCutoff ρ Λ →
      ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 3, jp N φ x ∈ admSetH n N K B) →
      ∫ x, ρ x ^ 2 * eSymH d (m + 1) (jp N φ x) ≤
        C * (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 2, ρ x ^ 2 * ‖jet (m + 4) φ x‖ ^ 2) +
        C * ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 2, (Om m m (aJet φ x)) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := caH_pt hd hK hKU hAd hsub m hN
  refine ⟨C, hC0, fun Λ ρ hρ φ hφ hadm => ?_⟩
  rw [ca_integral_eq hρ]
  have hc : ContinuousOn (fun x => eSymH d (m + 1) (jp N φ x))
      (ball (0 : EuclideanSpace ℝ (Fin n)) 3) :=
    (contDiffOn_symbol_jp (isSymbol_eSymH hd.toIsAK hAd (m + 1) (by omega)) hφ).continuousOn.mono
      (fun x hx => hsub (hadm x hx))
  have hF : ContinuousOn (fun x => ρ x ^ 2 * eSymH d (m + 1) (jp N φ x))
      (ball (0 : EuclideanSpace ℝ (Fin n)) 3) :=
    ((hρ.smooth.continuous.pow 2).continuousOn).mul hc
  have hFint : IntegrableOn (fun x => ρ x ^ 2 * eSymH d (m + 1) (jp N φ x))
      (ball (0 : EuclideanSpace ℝ (Fin n)) 2) :=
    ((hF.mono (closedBall_subset_ball (by norm_num))).integrableOn_compact
      (isCompact_closedBall 0 2)).mono_set ball_subset_closedBall
  have hJ : IntegrableOn (fun x => ρ x ^ 2 * ‖jet (m + 4) φ x‖ ^ 2)
      (ball (0 : EuclideanSpace ℝ (Fin n)) 2) :=
    CWFlow.Extension.integrableOn_ball_of_continuous ((hρ.smooth.continuous.pow 2).mul
      ((contDiff_jet hφ (m + 4)).continuous.norm.pow 2)) 2
  have hO : IntegrableOn (fun x => (Om m m (aJet φ x)) ^ 2)
      (ball (0 : EuclideanSpace ℝ (Fin n)) 2) :=
    CWFlow.Extension.integrableOn_ball_of_continuous ((continuous_Om hφ m m).pow 2) 2
  have hsb : ball (0 : EuclideanSpace ℝ (Fin n)) 2 ⊆ ball 0 3 := ball_subset_ball (by norm_num)
  calc ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 2, ρ x ^ 2 * eSymH d (m + 1) (jp N φ x)
      ≤ ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 2,
          (C * (ρ x ^ 2 * ‖jet (m + 4) φ x‖ ^ 2) + C * (Om m m (aJet φ x)) ^ 2) := by
        refine setIntegral_mono_on hFint ((hJ.const_mul C).add (hO.const_mul C))
          measurableSet_ball fun x hx => ?_
        have h1 := hC φ x (hadm x (hsb hx))
        have h2 := ca_rho_sq_le hρ x
        have h3 : 0 ≤ C * (Om m m (aJet φ x)) ^ 2 := by positivity
        have h4 : (0 : ℝ) ≤ ρ x ^ 2 := sq_nonneg _
        have h5 := mul_le_mul_of_nonneg_left h1 h4
        have h6 : ρ x ^ 2 * (C * (Om m m (aJet φ x)) ^ 2) ≤ C * (Om m m (aJet φ x)) ^ 2 := by
          nlinarith
        show ρ x ^ 2 * eSymH d (m + 1) (jp N φ x) ≤ _
        have : jet (m + 1 + 3) φ x = jet (m + 4) φ x := rfl
        rw [this] at h5
        nlinarith
    _ = _ := by
        rw [integral_add (hJ.const_mul C) (hO.const_mul C), integral_const_mul,
          integral_const_mul]

/-- (G2) The energy two orders up is controlled by the dissipation and lower energies. -/
theorem exists_const_eSymH_top_le (hd : IsDarboux d O) {K : Set (QH n)} (hK : IsCompact K)
    (hKU : K ⊆ UH n O) (B : ℝ) {k : ℕ} (hN : k + 7 ≤ N) (Λ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : EuclideanSpace ℝ (Fin n) → ℝ, IsCutoff ρ Λ →
      ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 3, jp N φ x ∈ admSetH n N K B) →
      ∫ x, ρ x ^ 2 * eSymH d (k + 2) (jp N φ x) ≤
        C * (∫ x, ρ x ^ 2 * ‖jet (k + 5) φ x‖ ^ 2) + C * (1 + energy3 (k + 1) 3 φ) := by
  obtain ⟨A, hAd, hsub⟩ := exists_admH_of_compact (N := N) hd.toIsAK.isOpen hK hKU B
  obtain ⟨K3, hK3⟩ := hAd.norm3 (by omega : 3 ≤ N)
  obtain ⟨C, hC0, hC⟩ := caH_main hd hK hKU hAd hsub (m := k + 1) (by omega)
  obtain ⟨C2, hC2, h2⟩ := exists_const_integral_Om_sq (n := n) (k + 1) (k + 1)
    (ρ := 2) (R := 3) (by norm_num) (by norm_num) K3
  refine ⟨C + C * C2, by positivity, fun ρ hρ φ hφ hadm => ?_⟩
  have h1 := hC Λ ρ hρ φ hφ hadm
  have hbd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 3, ‖jet 3 φ x‖ ≤ K3 := fun x hx =>
    hK3 φ x (hsub (hadm x hx))
  have h3 := h2 φ hφ hbd
  have hI : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 2, ρ x ^ 2 * ‖jet (k + 1 + 4) φ x‖ ^ 2 =
      ∫ x, ρ x ^ 2 * ‖jet (k + 5) φ x‖ ^ 2 :=
    (ca_integral_eq hρ (fun x => ‖jet (k + 5) φ x‖ ^ 2)).symm
  have hI0 : 0 ≤ ∫ x, ρ x ^ 2 * ‖jet (k + 5) φ x‖ ^ 2 :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hE0 := energy3_nonneg (k + 1) 3 φ
  rw [hI] at h1
  have h4 := mul_le_mul_of_nonneg_left h3 hC0
  nlinarith [mul_nonneg (mul_nonneg hC0 hC2) hI0, mul_nonneg (mul_nonneg hC0 hC2) hE0]

/-- (G3) The energy one order up is controlled by a small multiple of the top derivatives and lower
energies. -/
theorem exists_const_eSymH_next_le (hd : IsDarboux d O) {K : Set (QH n)} (hK : IsCompact K)
    (hKU : K ⊆ UH n O) (B : ℝ) {k : ℕ} (hN : k + 7 ≤ N) (Λ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : EuclideanSpace ℝ (Fin n) → ℝ, IsCutoff ρ Λ →
      ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 3, jp N φ x ∈ admSetH n N K B) →
      ∫ x, ρ x ^ 2 * eSymH d (k + 1) (jp N φ x) ≤
        ε * (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 3, ‖jet (k + 5) φ x‖ ^ 2) +
          C * (1 + energy3 k 3 φ) := by
  obtain ⟨A, hAd, hsub⟩ := exists_admH_of_compact (N := N) hd.toIsAK.isOpen hK hKU B
  obtain ⟨K3, hK3⟩ := hAd.norm3 (by omega : 3 ≤ N)
  obtain ⟨C, hC0, hC⟩ := caH_main hd hK hKU hAd hsub (m := k) (by omega)
  obtain ⟨C2, hC2, h2⟩ := exists_const_integral_Om_sq (n := n) k k
    (ρ := 2) (R := 3) (by norm_num) (by norm_num) K3
  obtain ⟨C3, hC3, h3⟩ := exists_const_jet_three_orders (V := ℝ) (n := n) (ρ := 2) (R := 3)
    (ε := ε / (C + 1)) (by norm_num) (by norm_num) (by positivity)
  refine ⟨C * C3 + C * C2, by positivity, fun ρ hρ φ hφ hadm => ?_⟩
  have h1 := hC Λ ρ hρ φ hφ hadm
  have hbd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 3, ‖jet 3 φ x‖ ≤ K3 := fun x hx =>
    hK3 φ x (hsub (hadm x hx))
  have h4 := h2 φ hφ hbd
  have h5 := h3 (k + 3) φ hφ
  have hE0 := energy3_nonneg k 3 φ
  have h6 : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 2, ρ x ^ 2 * ‖jet (k + 4) φ x‖ ^ 2 ≤
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 2, ‖jet (k + 4) φ x‖ ^ 2 := by
    refine setIntegral_mono_on
      (CWFlow.Extension.integrableOn_ball_of_continuous ((hρ.smooth.continuous.pow 2).mul
        ((contDiff_jet hφ (k + 4)).continuous.norm.pow 2)) 2)
      (CWFlow.Extension.integrableOn_ball_of_continuous ((contDiff_jet hφ (k + 4)).continuous.norm.pow 2) 2)
      measurableSet_ball fun x _ => ?_
    have := ca_rho_sq_le hρ x
    nlinarith [sq_nonneg ‖jet (k + 4) φ x‖]
  have h7 : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 3, ‖jet (k + 3) φ x‖ ^ 2 ≤
      energy3 k 3 φ := by
    unfold energy3
    have := Finset.single_le_sum (f := fun i => ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 3,
      ‖jet (3 + i) φ x‖ ^ 2) (s := Finset.range (k + 1))
      (fun i _ => setIntegral_nonneg measurableSet_ball fun x _ => sq_nonneg _)
      (Finset.self_mem_range_succ k)
    rw [add_comm k 3]
    exact this
  have h8 : 0 ≤ ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 3, ‖jet (k + 5) φ x‖ ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun x _ => sq_nonneg _
  have h5' : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 2, ‖jet (k + 4) φ x‖ ^ 2 ≤
      ε / (C + 1) * (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 3, ‖jet (k + 5) φ x‖ ^ 2) +
        C3 * (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 3, ‖jet (k + 3) φ x‖ ^ 2) := h5
  have hq : C * (ε / (C + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have e1 := mul_le_mul_of_nonneg_left (h6.trans h5') hC0
  have e2 := mul_le_mul_of_nonneg_left h4 hC0
  have e3 := mul_le_mul_of_nonneg_left h7 (mul_nonneg hC0 hC3)
  have e4 := mul_le_mul_of_nonneg_right hq h8
  nlinarith [mul_nonneg (mul_nonneg hC0 hC3) hE0, mul_nonneg (mul_nonneg hC0 hC2) hE0]

/-- info: 'CWFlow.AK.exists_const_eSymH_top_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_const_eSymH_top_le

/-- info: 'CWFlow.AK.exists_const_eSymH_next_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_const_eSymH_next_le

end CWFlow.AK
