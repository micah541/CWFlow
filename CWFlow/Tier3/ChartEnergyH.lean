import CWFlow.Tier3.EllipticH
import CWFlow.Tier3.EvolPointwiseH
import CWFlow.Tier3.IBPBoundsH
import CWFlow.Extension.ChartEnergy

/-!
# Chart energy with variable metric: derivatives of order `3, …, m+3` controlled by `eSymH` (P14f, part 1)

Variable-`h` version of `Extension/ChartEnergy.lean`.  The jets of `φ` lie in `admSetH n N K B` (`K ⊆ UH n O`
compact) on `ball 0 (R+1)`; then the `L²` norms on `ball 0 ρ` of `D³φ, …, D^{m+3}φ` are bounded by
`C (1 + Σ_{l ≤ m} ∫_{ball 0 R} eSymH d l)`.  The flat identity `eSym ≈ |jet|²` is replaced by
`exists_eSymH_bounds` and `tSymH = slotN + sSymH`.
-/

open CWFlow.Interp Metric MeasureTheory
open scoped ContDiff

namespace CWFlow.AK

open CWFlow.Extension

variable {n N : ℕ} {d : AKData (Fin n ⊕ Fin n)} {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}

/-- The energy densities along `jp N φ` are integrable on `ball 0 R` if admissibility holds on
`ball 0 (R+1)`. -/
theorem ceH_integrableOn_eSymH (hd : IsAK d O) {A : Set (P n N)} (hAd : AdmH O A) {l : ℕ}
    (hN : l + 3 ≤ N) {R : ℝ} {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hadm : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (R + 1), jp N φ x ∈ A) :
    IntegrableOn (fun x => eSymH d l (jp N φ x)) (ball (0 : EuclideanSpace ℝ (Fin n)) R) := by
  have hc : ContinuousOn (fun x => eSymH d l (jp N φ x))
      (ball (0 : EuclideanSpace ℝ (Fin n)) (R + 1)) :=
    (contDiffOn_symbol_jp (isSymbol_eSymH hd hAd l hN) hφ).continuousOn.mono hadm
  exact (hc.mono (closedBall_subset_ball (by linarith))).integrableOn_compact
    (isCompact_closedBall 0 R) |>.mono_set ball_subset_closedBall

/-- Pointwise comparison for the top derivative. -/
theorem ceH_pointwise {A : Set (P n N)} {K : Set (QH n)} {k : ℕ} (hN : k + 3 ≤ N) {c Cs : ℝ} (hc0 : 0 < c)
    (hc : ∀ p : P n N, lowH p ∈ K → c⁻¹ * ‖tSymH d k p‖ ^ 2 ≤ eSymH d k p)
    (hCs : ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)),
      jp N φ x ∈ A →
      ‖sSymH d k (jp N φ x)‖ ≤ Cs * Om (k - 1) (k - 1)
        (fun j => if 3 + j ≤ N then ‖jet (3 + j) φ x‖ else 0))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hxA : jp N φ x ∈ A) (hxK : lowH (jp N φ x) ∈ K) :
    ‖jet (k + 3) φ x‖ ^ 2 ≤ 2 * c * eSymH d k (jp N φ x) +
      2 * Cs ^ 2 * (Om (k - 1) (k - 1) (aJet φ x)) ^ 2 := by
  set p := jp N φ x with hp
  have hjet : jet (k + 3) φ x = tSymH d k p - sSymH d k p := by
    have := slotN_jp (n := n) (k + 3) hN φ x
    unfold sSymH
    rw [← hp] at this
    rw [this]; abel
  have ht : ‖tSymH d k p‖ ^ 2 ≤ c * eSymH d k p :=
    (inv_mul_le_iff₀ hc0).1 (hc p hxK)
  have hs := hCs φ x hxA
  have hOm : Om (k - 1) (k - 1) (fun j => if 3 + j ≤ N then ‖jet (3 + j) φ x‖ else 0) =
      Om (k - 1) (k - 1) (aJet φ x) := by
    refine evp_Om_congr fun j _ hj2 => ?_
    have : 3 + j ≤ N := by omega
    simp [aJet, this]
  rw [hOm] at hs
  have hs' : ‖sSymH d k p‖ ≤ |Cs| * Om (k - 1) (k - 1) (aJet φ x) :=
    hs.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (zero_le_one.trans (one_le_Om _ _ (aJet_nonneg φ x))))
  have hs2 : ‖sSymH d k p‖ ^ 2 ≤ Cs ^ 2 * (Om (k - 1) (k - 1) (aJet φ x)) ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hs' 2
    rwa [mul_pow, sq_abs] at this
  have hsub : ‖jet (k + 3) φ x‖ ≤ ‖tSymH d k p‖ + ‖sSymH d k p‖ := by
    rw [hjet]; exact norm_sub_le _ _
  have hsq : ‖jet (k + 3) φ x‖ ^ 2 ≤ 2 * ‖tSymH d k p‖ ^ 2 + 2 * ‖sSymH d k p‖ ^ 2 := by
    have h0 := norm_nonneg (jet (k + 3) φ x)
    nlinarith [sq_nonneg (‖tSymH d k p‖ - ‖sSymH d k p‖), norm_nonneg (tSymH d k p),
      norm_nonneg (sSymH d k p), mul_self_le_mul_self h0 hsub]
  calc ‖jet (k + 3) φ x‖ ^ 2 ≤ 2 * ‖tSymH d k p‖ ^ 2 + 2 * ‖sSymH d k p‖ ^ 2 := hsq
    _ ≤ 2 * (c * eSymH d k p) + 2 * (Cs ^ 2 * (Om (k - 1) (k - 1) (aJet φ x)) ^ 2) := by
        linarith
    _ = _ := by ring

/-- One step: the top derivative on `ball ρ` is bounded by `eSymH k` and the energy of lower order. -/
theorem ceH_step (hd : IsDarboux d O) {K : Set (QH n)} (hK : IsCompact K) (hKU : K ⊆ UH n O)
    {B : ℝ} {A : Set (P n N)} (hAd : AdmH O A) (hsub : admSetH n N K B ⊆ A) {k : ℕ} (hk : 1 ≤ k)
    (hN : k + 3 ≤ N) {ρ r' R : ℝ} (hρ : 0 < ρ) (hρr : ρ < r') (hr'R : r' ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R, jp N φ x ∈ admSetH n N K B) →
      IntegrableOn (fun x => eSymH d k (jp N φ x)) (ball (0 : EuclideanSpace ℝ (Fin n)) R) →
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) ρ, ‖jet (k + 3) φ x‖ ^ 2 ≤
        C * ((∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, eSymH d k (jp N φ x)) + 1 +
          energy3 (k - 1) r' φ) := by
  have hdK := hd.toIsAK
  obtain ⟨Cs, hCs⟩ := norm_symbol_jp_le (isSymbol_sSymH hd hAd k hk hN)
  obtain ⟨c, hc0, hc⟩ := exists_eSymH_bounds (N := N) hdK hK hKU k
  obtain ⟨K3, hK3⟩ := hAd.norm3 (by omega : 3 ≤ N)
  obtain ⟨C2, hC2, h2⟩ := exists_const_integral_Om_sq (n := n) (k - 1) (k - 1) hρ hρr K3
  set D : ℝ := c with hD
  have hD0 : 0 ≤ D := hc0.le
  refine ⟨2 * D + 2 * Cs ^ 2 * C2, by positivity, fun φ hφ hadm hint => ?_⟩
  have hρR : ρ ≤ R := (hρr.trans_le hr'R).le
  have hsubb : ball (0 : EuclideanSpace ℝ (Fin n)) ρ ⊆ ball 0 R := ball_subset_ball hρR
  have hint' : IntegrableOn (fun x => eSymH d k (jp N φ x))
      (ball (0 : EuclideanSpace ℝ (Fin n)) ρ) := hint.mono_set hsubb
  have hOmint : IntegrableOn (fun x => (Om (k - 1) (k - 1) (aJet φ x)) ^ 2)
      (ball (0 : EuclideanSpace ℝ (Fin n)) ρ) :=
    integrableOn_ball_of_continuous ((continuous_Om hφ _ _).pow 2) ρ
  have hpt : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ,
      ‖jet (k + 3) φ x‖ ^ 2 ≤ 2 * D * eSymH d k (jp N φ x) +
        2 * Cs ^ 2 * (Om (k - 1) (k - 1) (aJet φ x)) ^ 2 := fun x hx =>
    ceH_pointwise hN hc0 (fun p hp => (hc p hp).1) hCs φ x
      (hsub (hadm x (hsubb hx))) (hadm x (hsubb hx)).1
  have hbd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r', ‖jet 3 φ x‖ ≤ K3 := fun x hx =>
    hK3 φ x (hsub (hadm x (ball_subset_ball hr'R hx)))
  have hOm2 := h2 φ hφ hbd
  have hI0 : 0 ≤ ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, eSymH d k (jp N φ x) :=
    setIntegral_nonneg measurableSet_ball fun x hx =>
      eSymH_nonneg hdK (hKU (hadm x hx).1) k
  have hE0 := energy3_nonneg (k - 1) r' φ
  have hmono : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) ρ, eSymH d k (jp N φ x) ≤
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, eSymH d k (jp N φ x) :=
    setIntegral_mono_set hint
      (Filter.eventually_of_mem (self_mem_ae_restrict measurableSet_ball) fun x hx =>
        eSymH_nonneg hdK (hKU (hadm x hx).1) k)
      (ball_subset_ball hρR).eventuallyLE
  have hlhs : IntegrableOn (fun x => ‖jet (k + 3) φ x‖ ^ 2)
      (ball (0 : EuclideanSpace ℝ (Fin n)) ρ) :=
    integrableOn_ball_of_continuous ((contDiff_jet hφ (k + 3)).continuous.norm.pow 2) ρ
  have hrhs : IntegrableOn (fun x => 2 * D * eSymH d k (jp N φ x) +
      2 * Cs ^ 2 * (Om (k - 1) (k - 1) (aJet φ x)) ^ 2)
      (ball (0 : EuclideanSpace ℝ (Fin n)) ρ) :=
    (hint'.const_mul (2 * D)).add (hOmint.const_mul (2 * Cs ^ 2))
  calc ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) ρ, ‖jet (k + 3) φ x‖ ^ 2
      ≤ ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) ρ, (2 * D * eSymH d k (jp N φ x) +
          2 * Cs ^ 2 * (Om (k - 1) (k - 1) (aJet φ x)) ^ 2) :=
        setIntegral_mono_on hlhs hrhs measurableSet_ball hpt
    _ = 2 * D * (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) ρ, eSymH d k (jp N φ x)) +
          2 * Cs ^ 2 * ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) ρ,
            (Om (k - 1) (k - 1) (aJet φ x)) ^ 2 := by
        rw [integral_add (hint'.const_mul _) (hOmint.const_mul _), integral_const_mul,
          integral_const_mul]
    _ ≤ _ := by
        have h3 : 2 * D * (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) ρ, eSymH d k (jp N φ x)) ≤
            2 * D * ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, eSymH d k (jp N φ x) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
        have h4 : 2 * Cs ^ 2 * ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) ρ,
            (Om (k - 1) (k - 1) (aJet φ x)) ^ 2 ≤ 2 * Cs ^ 2 * (C2 * (1 + energy3 (k - 1) r' φ)) :=
          mul_le_mul_of_nonneg_left hOm2 (by positivity)
        have h5 : 0 ≤ 2 * Cs ^ 2 * C2 := by positivity
        nlinarith [mul_nonneg hD0 hE0, mul_nonneg h5 hE0, mul_nonneg h5 hI0, mul_nonneg hD0 hI0]

/-- Induction on the order. -/
theorem ceH_induct (hd : IsDarboux d O) {K : Set (QH n)} (hK : IsCompact K) (hKU : K ⊆ UH n O)
    {B : ℝ} {A : Set (P n N)} (hAd : AdmH O A) (hsub : admSetH n N K B ⊆ A) (m : ℕ)
    (hN : m + 3 ≤ N) {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (R + 1), jp N φ x ∈ admSetH n N K B) →
      energy3 m ρ φ ≤
        C * (1 + ∑ l ∈ Finset.range (m + 1),
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, eSymH d l (jp N φ x)) := by
  have hdK := hd.toIsAK
  obtain ⟨K3, hK3⟩ := hAd.norm3 (by omega : 3 ≤ N)
  induction m generalizing ρ R with
  | zero =>
    refine ⟨K3 ^ 2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) ρ), by positivity,
      fun φ hφ hadm => ?_⟩
    have hsum : 0 ≤ ∑ l ∈ Finset.range (0 + 1),
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, eSymH d l (jp N φ x) :=
      Finset.sum_nonneg fun l _ => setIntegral_nonneg measurableSet_ball fun x hx =>
        eSymH_nonneg hdK (hKU (hadm x (ball_subset_ball (by linarith) hx)).1) l
    have hsb : ball (0 : EuclideanSpace ℝ (Fin n)) ρ ⊆ ball 0 (R + 1) :=
      ball_subset_ball (by linarith)
    have hb : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) ρ, ‖jet 3 φ x‖ ^ 2 ≤
        K3 ^ 2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) ρ) := by
      calc ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) ρ, ‖jet 3 φ x‖ ^ 2
          ≤ ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) ρ, K3 ^ 2 :=
            setIntegral_mono_on
              (integrableOn_ball_of_continuous ((contDiff_jet hφ 3).continuous.norm.pow 2) ρ)
              (integrableOn_const_ball _ ρ) measurableSet_ball fun x hx =>
              pow_le_pow_left₀ (norm_nonneg _) (hK3 φ x (hsub (hadm x (hsb hx)))) 2
        _ = _ := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
    have he : energy3 0 ρ φ = ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) ρ, ‖jet 3 φ x‖ ^ 2 := by
      unfold energy3
      simp
    rw [he]
    have hV : 0 ≤ K3 ^ 2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) ρ) := by positivity
    nlinarith
  | succ m ih =>
    have hr0 : 0 < (ρ + R) / 2 := by linarith
    obtain ⟨C1, hC1, h1⟩ := ih (by omega) hρ hρR
    obtain ⟨C2, hC2, h2⟩ := ih (by omega) hr0 (show (ρ + R) / 2 < R by linarith)
    obtain ⟨Cs, hCs, hs⟩ := ceH_step (N := N) hd hK hKU hAd hsub (k := m + 1) (by omega) hN
      (ρ := ρ) (r' := (ρ + R) / 2) (R := R) hρ (by linarith) (by linarith)
    refine ⟨C1 + Cs + Cs * C2, by positivity, fun φ hφ hadm => ?_⟩
    have hadmR : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R, jp N φ x ∈ admSetH n N K B :=
      fun x hx => hadm x (ball_subset_ball (by linarith) hx)
    have hint := ceH_integrableOn_eSymH (l := m + 1) hdK hAd hN hφ
      (fun x hx => hsub (hadm x hx))
    have hs' := hs φ hφ hadmR hint
    rw [Nat.add_sub_cancel] at hs'
    have hA := h1 φ hφ hadm
    have hB := h2 φ hφ hadm
    have he : energy3 (m + 1) ρ φ = energy3 m ρ φ +
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) ρ, ‖jet (m + 1 + 3) φ x‖ ^ 2 := by
      unfold energy3
      rw [Finset.sum_range_succ _ (m + 1), show 3 + (m + 1) = m + 1 + 3 from by omega]
    rw [he, Finset.sum_range_succ _ (m + 1)]
    set S := ∑ l ∈ Finset.range (m + 1),
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, eSymH d l (jp N φ x) with hS
    set I := ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, eSymH d (m + 1) (jp N φ x) with hI
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ => setIntegral_nonneg measurableSet_ball
      fun x hx => eSymH_nonneg hdK (hKU (hadmR x hx).1) l
    have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_ball fun x hx =>
      eSymH_nonneg hdK (hKU (hadmR x hx).1) _
    have h3 : Cs * energy3 m ((ρ + R) / 2) φ ≤ Cs * (C2 * (1 + S)) :=
      mul_le_mul_of_nonneg_left hB hCs
    nlinarith [mul_nonneg hC1 hI0, mul_nonneg hCs hS0, mul_nonneg (mul_nonneg hCs hC2) hI0]

/-- Chart part of CW Lemma 4.13 with variable metric: the `L²` norms of `D³φ, …, D^{m+3}φ` on `ball 0 ρ`
are bounded by `C (1 + Σ_{l ≤ m} ∫_{ball 0 R} eSymH d l)` when the jets lie in `admSetH n N K B` on
`ball 0 (R+1)`. -/
theorem exists_const_energy3_le_eSymH (hd : IsDarboux d O) {K : Set (QH n)} (hK : IsCompact K)
    (hKU : K ⊆ UH n O) (B : ℝ) (m : ℕ) (hN : m + 3 ≤ N) {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (R + 1), jp N φ x ∈ admSetH n N K B) →
      energy3 m ρ φ ≤
        C * (1 + ∑ l ∈ Finset.range (m + 1),
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, eSymH d l (jp N φ x)) := by
  obtain ⟨A, hAd, hsub⟩ := exists_admH_of_compact (N := N) hd.toIsAK.isOpen hK hKU B
  exact ceH_induct hd hK hKU hAd hsub m hN hρ hρR

/-- info: 'CWFlow.AK.exists_const_energy3_le_eSymH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_const_energy3_le_eSymH

end CWFlow.AK
