import CWFlow.Tier3.IBPBoundsH
import CWFlow.Tier3.EllipticH
import CWFlow.Extension.LeadingMain

/-!
# The main (coercive) estimate, variable metric (P14e)

The variable-metric version of `Extension/LeadingMain.lean`.  The top order part
`2 Σ_I topPotH_I · wSymH_I` of the energy inequality is integrated by parts twice and identified, up to errors
controlled by `ε ∫_{B₂} |D^{k+5} φ|² + C (1 + energy)`, with `-2 ∫ ρ² √det g · |D^{k+5} φ|²_{g⁻¹}`, which is
bounded by `-2 μ ∫ ρ² |D^{k+5} φ|²` where `μ = (min √det g) · λ^{k+5}` comes from the uniform ellipticity of
`g` on the compact set (`EllipticH`): `exists_const_main_leH`.

Metric independent material (index permutations, `lm_algebra`, `lm_Dc`, `lm_DD_mul`, the `lm_S5` calculus,
`lm_integral_S5`, `lm_integrable_sym`) is imported from `Extension/LeadingMain.lean`.
-/

set_option linter.unusedSectionVars false

open CWFlow.Interp Metric MeasureTheory
open scoped ContDiff

namespace CWFlow.AK

open CWFlow.Extension

variable {n N : ℕ} {d : AKData (Fin n ⊕ Fin n)} {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}
  {A : Set (P n N)}

/-! ### Part 1: the coefficient of the top term -/

/-- The top order coefficient `√det g · Σ_J (Π_i g^{I_i J_i}) ζ_{k+5}(a, c, J)`. -/
noncomputable def lmH_M (d : AKData (Fin n ⊕ Fin n)) (k : ℕ) (a c : Fin n)
    (I : Fin (k + 3) → Fin n) (p : P n N) : ℝ :=
  volSymH d p * ∑ J : Fin (k + 3) → Fin n,
    (∏ i, ginvSymH d p ![I i, J i]) * slotN (k + 3 + 1 + 1) p (Fin.cons a (Fin.cons c J))

theorem lmH_wTop_eq (d : AKData (Fin n ⊕ Fin n)) (k : ℕ) (a c : Fin n) (I : Fin (k + 3) → Fin n)
    (p : P n N) : wTopH d k p (Fin.cons a (Fin.cons c I)) = lmH_M d k a c I p := by
  unfold wTopH lmH_M
  rw [liftTail_apply]
  simp only [Fin.cons_zero, Fin.tail_cons]
  rw [liftTail_apply]
  simp only [Fin.cons_zero, Fin.tail_cons]
  simp only [wtcH, wCoefH, smul_apply, PiLp.smul_apply, smul_eq_mul, sharp_apply, sliceZ_apply]
  rfl

theorem lmH_DD_wSym (hd : IsAK d O) (hAd : AdmH O A) (k : ℕ) (hN : k + 5 ≤ N) (a c : Fin n)
    (I : Fin (k + 3) → Fin n) {p : P n N} (hp : p ∈ A) :
    lm_Dc (lm_Dc (fun q => wSymH d k q I) c) a p =
      Dz (Dz (wSymH d k : P n N → Z n (k + 3))) p (Fin.cons a (Fin.cons c I)) := by
  have hA := hAd.isOpen
  have hdz : DifferentiableAt ℝ (Dz (wSymH d k : P n N → Z n (k + 3))) p :=
    wt_diff (isSymbol_Dz_wSymH hd hAd k (by omega)) hp
  rw [Dz_apply_eq]
  simp only [Fin.cons_zero, Fin.tail_cons]
  rw [totalD_apply_coord hdz]
  show totalD (fun q => totalD (fun r => wSymH d k r I) q (EuclideanSpace.single c 1)) p
    (EuclideanSpace.single a 1) = totalD (fun q => Dz (wSymH d k : P n N → Z n (k + 3)) q
      (Fin.cons c I)) p (EuclideanSpace.single a 1)
  refine lm_totalD_congr ?_ _
  filter_upwards [hA.mem_nhds hp] with q hq
  have hw : DifferentiableAt ℝ (wSymH d k : P n N → Z n (k + 3)) q :=
    wt_diff (isSymbol_wSymH hd hAd k (by omega)) hq
  rw [Dz_apply_eq]
  simp only [Fin.cons_zero, Fin.tail_cons]
  rw [totalD_apply_coord hw]

/-! ### Part 2: the error symbol -/

/-- The scalar symbol `γ ω` with `γ = g^{ce} g^{ab}` and `ω = w_I`. -/
noncomputable def lmH_F (d : AKData (Fin n ⊕ Fin n)) (k : ℕ) (I : Fin (k + 3) → Fin n)
    (a b c e : Fin n) : P n N → ℝ :=
  fun q => ggH d a b c e q * wSymH d k q I

/-- `D_a D_c (γ ω)`. -/
noncomputable def lmH_G (d : AKData (Fin n ⊕ Fin n)) (k : ℕ) (I : Fin (k + 3) → Fin n)
    (a b c e : Fin n) : P n N → ℝ :=
  lm_Dc (lm_Dc (lmH_F d k I a b c e) c) a

/-- `D_a D_c (γ ω) - γ · (top coefficient)`: the lower order error of the second derivative. -/
noncomputable def lmH_err (d : AKData (Fin n ⊕ Fin n)) (k : ℕ) (I : Fin (k + 3) → Fin n)
    (a b c e : Fin n) : P n N → ℝ :=
  fun p => lmH_G d k I a b c e p - ggH d a b c e p * lmH_M d k a c I p

theorem lmH_isSymbol_F (hd : IsAK d O) (hAd : AdmH O A) (k : ℕ) (hN : k + 3 ≤ N)
    (I : Fin (k + 3) → Fin n) (a b c e : Fin n) :
    IsSymbol A k k (lmH_F d k I a b c e) :=
  ((isSymbol_ggH hd hAd a b c e).mul (isSymbol_wSymH_apply hd hAd k hN I)).mono (by omega)
    (by omega)

theorem lmH_isSymbol_err (hd : IsDarboux d O) (hAd : AdmH O A) (k : ℕ) (hN : k + 5 ≤ N)
    (I : Fin (k + 3) → Fin n) (a b c e : Fin n) :
    IsSymbol A (k + 1) (k + 1) (lmH_err d k I a b c e) := by
  have hA := hAd.isOpen
  have hlow := hAd.hlow
  have hγ : IsSymbol A 0 0 (ggH d a b c e : P n N → ℝ) := isSymbol_ggH hd.toIsAK hAd a b c e
  have hω : IsSymbol A k k (fun q : P n N => wSymH d k q I) :=
    isSymbol_wSymH_apply hd.toIsAK hAd k (by omega) I
  have hDγ : ∀ f : Fin n, IsSymbol A 0 0 (lm_Dc (ggH d a b c e : P n N → ℝ) f) :=
    fun f => isSymbol_totalD_ggH hd.toIsAK hAd a b c e f
  have hDDγ : IsSymbol A 1 1 (lm_Dc (lm_Dc (ggH d a b c e : P n N → ℝ) c) a) :=
    lm_isSymbol_Dc (w := 0) (hDγ c) (by omega) hlow a
  have hDω : ∀ f : Fin n, IsSymbol A (k + 1) (k + 1)
      (lm_Dc (fun q : P n N => wSymH d k q I) f) := fun f => lm_isSymbol_Dc hω (by omega) hlow f
  have hR : IsSymbol A (k + 1) (k + 1) (fun p : P n N =>
      (Dz (Dz (wSymH d k : P n N → Z n (k + 3))) p - wTopH d k p) (Fin.cons a (Fin.cons c I))) :=
    (isSymbol_Dz_Dz_wSymH_sub hd hAd k hN).clm_comp
      (PiLp.proj 2 (fun _ : Fin (k + 3 + 1 + 1) → Fin n => ℝ) (Fin.cons a (Fin.cons c I)))
  have S1 := (hγ.mul hR).mono (w' := k + 1) (ℓ' := k + 1) (by omega) (by omega)
  have S2 := ((hDγ c).mul (hDω a)).mono (w' := k + 1) (ℓ' := k + 1) (by omega) (by omega)
  have S3 := ((hDγ a).mul (hDω c)).mono (w' := k + 1) (ℓ' := k + 1) (by omega) (by omega)
  have S4 := (hDDγ.mul hω).mono (w' := k + 1) (ℓ' := k + 1) (by omega) (by omega)
  refine (((S1.add S2).add S3).add S4).congr fun p hp => ?_
  have key := lm_DD_mul hA hγ.smooth hω.smooth a c
    (hDγ c).smooth (hDω c).smooth hp
  have hG : lmH_G d k I a b c e p = _ := key
  unfold lmH_err
  rw [hG, lmH_DD_wSym hd.toIsAK hAd k hN a c I hp, ← lmH_wTop_eq d k a c I p, PiLp.sub_apply]
  ring

/-! ### Part 3: error terms -/

/-- Generic bound for an error term: a symbol of weight `(k+1, k+1)` against a jet coordinate of order
`k + 5`. -/
theorem lmH_error_bound {k : ℕ} (hN : k + 7 ≤ N) (hAd : AdmH O A) {𝔢 : P n N → ℝ}
    (h𝔢 : IsSymbol A (k + 1) (k + 1) 𝔢) {ε : ℝ} (hε : 0 < ε) (Λ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : EuclideanSpace ℝ (Fin n) → ℝ, IsCutoff ρ Λ →
      ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 3, jp N φ x ∈ A) →
      ∀ L : Fin (k + 5) → Fin n,
        |∫ x, jet (k + 5) φ x L * locWeight ρ 𝔢 φ x| ≤
          ε * (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 2, ‖jet (k + 5) φ x‖ ^ 2) +
          C * (1 + energy3 (k + 1) 3 φ) := by
  obtain ⟨K, hKn⟩ := hAd.norm3 (by omega)
  obtain ⟨C₀, hC₀, hpt⟩ := ibb_pt h𝔢 (by omega : 3 + min (k + 1) (k + 1) ≤ N)
  obtain ⟨C₂, hC₂, hom⟩ := exists_const_integral_Om_sq (n := n) (k + 1) (k + 1) (ρ := 2) (R := 3)
    (by norm_num) (by norm_num) K
  refine ⟨C₀ ^ 2 / (4 * ε) * C₂, by positivity, fun ρ hρ φ hφ hadm L => ?_⟩
  have hK : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 3, ‖jet 3 φ x‖ ≤ K :=
    fun x hx => hKn φ x (hadm x hx)
  have hsupp : ∀ x ∈ tsupport ρ, jp N φ x ∈ A :=
    fun x hx => hadm x (ibb_ball_sub x (hρ.supp hx))
  have hw := contDiff_locWeight h𝔢 hφ hρ.smooth hsupp
  have := ibb_young (k := k) (ε := ε) (C₁ := C₀) (C₂ := C₂) hε hφ (hom φ hφ hK)
    (h := fun x => jet (k + 5) φ x L * locWeight ρ 𝔢 φ x)
    ((ibb_coord_contDiff hφ _ L).continuous.mul hw.continuous)
    (fun x hx => by
      have hxs : x ∉ tsupport ρ := fun h => hx (hρ.supp h)
      simp [locWeight_eq_zero 𝔢 φ hxs])
    (fun x hx => by
      by_cases hxs : x ∈ tsupport ρ
      · rw [abs_mul]
        have h1 := hpt φ x (hsupp x hxs)
        rw [Real.norm_eq_abs] at h1
        have h2 : |ρ x ^ 2| ≤ 1 := by
          rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hρ.le_one x)
        refine mul_le_mul (ibb_coord_le _ x L) ?_ (abs_nonneg _) (norm_nonneg _)
        unfold locWeight
        rw [abs_mul]
        calc |ρ x ^ 2| * |𝔢 (jp N φ x)| ≤ 1 * (C₀ * Om (k + 1) (k + 1) (aJet φ x)) :=
              mul_le_mul h2 h1 (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      · simp only [locWeight_eq_zero 𝔢 φ hxs, mul_zero, abs_zero]
        exact mul_nonneg (norm_nonneg _) (mul_nonneg hC₀
          (zero_le_one.trans (one_le_Om _ _ (aJet_nonneg φ x)))))
  refine this.trans (le_of_eq ?_)
  ring

theorem isSymbol_lmH_M (hd : IsAK d O) (hAd : AdmH O A) (k : ℕ) (hN : k + 3 ≤ N) (a c : Fin n)
    (I : Fin (k + 3) → Fin n) : IsSymbol A (k + 2) (k + 2) (lmH_M d k a c I : P n N → ℝ) :=
  ((isSymbol_wTopH hd hAd k hN).clm_comp
    (PiLp.proj 2 (fun _ : Fin (k + 3 + 1 + 1) → Fin n => ℝ) (Fin.cons a (Fin.cons c I)))).congr
    fun p _ => (lmH_wTop_eq d k a c I p).symm

theorem isSymbol_lmH_gM (hd : IsAK d O) (hAd : AdmH O A) (k : ℕ) (hN : k + 3 ≤ N)
    (a b c e : Fin n) (I : Fin (k + 3) → Fin n) :
    IsSymbol A (k + 2) (k + 2) (fun q : P n N => ggH d a b c e q * lmH_M d k a c I q) :=
  ((isSymbol_ggH hd hAd a b c e).mul (isSymbol_lmH_M hd hAd k hN a c I)).mono (by omega)
    (by omega)

/-- The bound for one term of the sum: two integrations by parts, up to controlled errors, give the main
term. -/
theorem lmH_term_bound (hd : IsDarboux d O) {k : ℕ} (hN : k + 7 ≤ N) (hAd : AdmH O A) (Λ : ℝ)
    {ε : ℝ} (hε : 0 < ε) (I : Fin (k + 3) → Fin n) (a b c e : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : EuclideanSpace ℝ (Fin n) → ℝ, IsCutoff ρ Λ →
      ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 3, jp N φ x ∈ A) →
      |(∫ x, jet (k + 5 + 2) φ x (Fin.cons a (Fin.cons c
            (Fin.append I ![e, b] : Fin (k + 3 + 2) → Fin n))) *
              locWeight ρ (lmH_F (N := N) d k I a b c e) φ x) -
        ∫ x, jet (k + 5) φ x (Fin.append I ![e, b] : Fin (k + 3 + 2) → Fin n) *
          (ρ x ^ 2 * (ggH d a b c e (jp N φ x) * lmH_M d k a c I (jp N φ x)))| ≤
        ε * (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 2, ‖jet (k + 5) φ x‖ ^ 2) +
        C * (1 + energy3 (k + 1) 3 φ) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_const_integral_jet2_locWeightH (by omega : k + 5 ≤ N) hAd Λ
    (lmH_isSymbol_F hd.toIsAK hAd k (by omega) I a b c e) (ε := ε / 2) (by positivity)
  obtain ⟨C₂, hC₂, h2⟩ := lmH_error_bound hN hAd (lmH_isSymbol_err hd hAd k (by omega) I a b c e)
    (ε := ε / 2) (by positivity) Λ
  refine ⟨C₁ + C₂, by positivity, fun ρ hρ φ hφ hadm => ?_⟩
  set L : Fin (k + 3 + 2) → Fin n := Fin.append I ![e, b] with hL
  have t1 := h1 ρ hρ φ hφ hadm a c L
  have t2 := h2 ρ hρ φ hφ hadm L
  have hsupp : ∀ x ∈ tsupport ρ, jp N φ x ∈ A :=
    fun x hx => hadm x (ibb_ball_sub x (hρ.supp hx))
  have i1 := lm_integrable_sym (lmH_isSymbol_err hd hAd k (by omega) I a b c e) hρ hφ hsupp
    (k + 5) L
  have i2 : Integrable (fun x => jet (k + 5) φ x L *
      (ρ x ^ 2 * (ggH d a b c e (jp N φ x) * lmH_M d k a c I (jp N φ x)))) :=
    lm_integrable_sym (isSymbol_lmH_gM hd.toIsAK hAd k (by omega) a b c e I) hρ hφ hsupp
      (k + 5) L
  have hsplit : (∫ x, jet (k + 5) φ x L *
      (ρ x ^ 2 * totalD (fun q => totalD (lmH_F (N := N) d k I a b c e) q
        (EuclideanSpace.single c 1)) (jp N φ x) (EuclideanSpace.single a 1))) =
      (∫ x, jet (k + 5) φ x L *
        (ρ x ^ 2 * (ggH d a b c e (jp N φ x) * lmH_M d k a c I (jp N φ x)))) +
        ∫ x, jet (k + 5) φ x L * locWeight ρ (lmH_err (N := N) d k I a b c e) φ x := by
    rw [← integral_add i2 i1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show jet (k + 5) φ x L * (ρ x ^ 2 * lmH_G d k I a b c e (jp N φ x)) = _
    unfold locWeight lmH_err
    ring
  have hdiff : (∫ x, jet (k + 5) φ x L * (ρ x ^ 2 * totalD (fun q => totalD (lmH_F (N := N) d k I a b c e) q
      (EuclideanSpace.single c 1)) (jp N φ x) (EuclideanSpace.single a 1))) -
      (∫ x, jet (k + 5) φ x L *
        (ρ x ^ 2 * (ggH d a b c e (jp N φ x) * lmH_M d k a c I (jp N φ x)))) =
      ∫ x, jet (k + 5) φ x L * locWeight ρ (lmH_err (N := N) d k I a b c e) φ x := by
    rw [hsplit]
    ring
  have key := abs_sub_le
    (∫ x, jet (k + 5 + 2) φ x (Fin.cons a (Fin.cons c L)) *
      locWeight ρ (lmH_F (N := N) d k I a b c e) φ x)
    (∫ x, jet (k + 5) φ x L * (ρ x ^ 2 * totalD (fun q => totalD (lmH_F (N := N) d k I a b c e) q
      (EuclideanSpace.single c 1)) (jp N φ x) (EuclideanSpace.single a 1)))
    (∫ x, jet (k + 5) φ x L *
      (ρ x ^ 2 * (ggH d a b c e (jp N φ x) * lmH_M d k a c I (jp N φ x))))
  rw [hdiff] at key
  have := key.trans (add_le_add t1 t2)
  refine this.trans (le_of_eq ?_)
  ring

/-! ### Part 4: pointwise identities for the sums -/

/-- The integrand of the left hand side as a sum of localized weights against `(k+7)`-jets. -/
theorem lmH_lhs_pointwise {k : ℕ} (hN : k + 7 ≤ N) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ρ x ^ 2 * (2 * ∑ I : Fin (k + 3) → Fin n,
        topPotH d (k + 3) (jp N φ x) I * wSymH d k (jp N φ x) I) =
      ∑ I : Fin (k + 3) → Fin n, ∑ a, ∑ b, ∑ c, ∑ e, (-2) *
        (jet (k + 5 + 2) φ x (Fin.cons a (Fin.cons c
          (Fin.append I ![e, b] : Fin (k + 3 + 2) → Fin n))) *
          locWeight ρ (lmH_F (N := N) d k I a b c e) φ x) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hR : (∑ a, ∑ b, ∑ c, ∑ e, (-2 : ℝ) *
        (jet (k + 5 + 2) φ x (Fin.cons a (Fin.cons c
          (Fin.append I ![e, b] : Fin (k + 3 + 2) → Fin n))) *
          locWeight ρ (lmH_F (N := N) d k I a b c e) φ x)) =
      (-2 * ρ x ^ 2 * wSymH d k (jp N φ x) I) * ∑ a, ∑ b, ∑ c, ∑ e,
        ggH d a b c e (jp N φ x) * slotN (k + 3 + 4) (jp N φ x) (Fin.append I ![e, a, b, c]) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
    rw [lm_jet_perm1 hφ k x I a b c e, slotN_jp (k + 3 + 4) (by omega)]
    unfold locWeight lmH_F
    ring
  rw [hR, topPotH_apply]
  ring

/-- The main term: `Σ_{I,a,b,c,e} φ_L ρ² γ M = ρ² √det g |D^{k+5} φ|²_{g⁻¹}`. -/
theorem lmH_main_pointwise {k : ℕ} (hN : k + 5 ≤ N) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (x : EuclideanSpace ℝ (Fin n))
    (hsymm : ∀ a b : Fin n, ginvSymH d (jp N φ x) ![a, b] = ginvSymH d (jp N φ x) ![b, a])
    (r : ℝ) :
    ∑ I : Fin (k + 3) → Fin n, ∑ a, ∑ b, ∑ c, ∑ e,
      jet (k + 5) φ x (Fin.append I ![e, b] : Fin (k + 3 + 2) → Fin n) *
        (r * (ggH d a b c e (jp N φ x) * lmH_M d k a c I (jp N φ x))) =
    r * (volSymH d (jp N φ x) *
      gNormSq (ginvSymH d (jp N φ x)) (jet (k + 5) φ x)) := by
  set G := ginvSymH d (jp N φ x) with hG
  have h1 : ∀ (I : Fin (k + 3) → Fin n) (a b c e : Fin n),
      jet (k + 5) φ x (Fin.append I ![e, b] : Fin (k + 3 + 2) → Fin n) *
        (r * (ggH d a b c e (jp N φ x) * lmH_M d k a c I (jp N φ x))) =
      ∑ J : Fin (k + 3) → Fin n, (r * volSymH d (jp N φ x)) *
        (((G ![c, e] * G ![a, b] * ∏ i, G ![I i, J i]) *
          jet (k + 5) φ x (Fin.append I ![e, b] : Fin (k + 3 + 2) → Fin n)) *
          jet (k + 5) φ x (Fin.append J ![c, a] : Fin (k + 3 + 2) → Fin n)) := by
    intro I a b c e
    simp only [lmH_M, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [← lm_jet_perm2 hφ k x J a c, slotN_jp (k + 3 + 1 + 1) (by omega)]
    simp only [ggH, hG]
    ring
  simp only [h1, ← Finset.mul_sum]
  rw [lm_algebra (fun a b => G ![a, b]) hsymm
    (fun L => jet (k + 5) φ x L) (fun L => jet (k + 5) φ x L)]
  rw [mul_assoc]
  rfl

/-! ### Part 5: coercivity -/

/-- Uniform coercivity on an `AdmH` set: `μ ‖T‖² ≤ √det g · |T|²_{g⁻¹}` for `T : Z n (k+5)`. -/
theorem exists_lmH_coercive (hd : IsAK d O) (hAd : AdmH O A) (m : ℕ) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ p ∈ A, ∀ T : Z n m,
      μ * ‖T‖ ^ 2 ≤ volSymH d p * gNormSq (ginvSymH d p) T := by
  obtain ⟨K, hK, hKU, hAK⟩ := hAd.compact
  obtain ⟨lam, Lam, hlam, hLam, hb⟩ := exists_gNormSq_ginvSymH_bounds (N := N) hd hK hKU
  obtain ⟨cv, hcv, hv⟩ := exists_volQ_bounds hd hK hKU
  refine ⟨cv⁻¹ * lam ^ m, by positivity, fun p hp T => ?_⟩
  have hpK : lowH p ∈ K := hAK ⟨p, hp, rfl⟩
  have h1 := (hb m p hpK T).1
  have h2 := (hv _ hpK).1
  have hvol : volSymH d p = volQ d (lowH p) := rfl
  rw [← hvol] at h2
  have hv0 : 0 < volSymH d p := (inv_pos.2 hcv).trans_le h2
  calc cv⁻¹ * lam ^ m * ‖T‖ ^ 2 = cv⁻¹ * (lam ^ m * ‖T‖ ^ 2) := by ring
    _ ≤ volSymH d p * gNormSq (ginvSymH d p) T := mul_le_mul h2 h1 (by positivity) hv0.le

/-! ### Part 6: finite sums -/

theorem lmH_integrable_rho_sym {k : ℕ} (hd : IsAK d O) (hAd : AdmH O A) (hN : k + 5 ≤ N) {Λ : ℝ}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : IsCutoff ρ Λ) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : ∀ x ∈ tsupport ρ, jp N φ x ∈ A) :
    Integrable (fun x => ρ x ^ 2 * (volSymH d (jp N φ x) *
      gNormSq (ginvSymH d (jp N φ x)) (jet (k + 5) φ x))) := by
  have hq := isSymbol_qSymH hd hAd (k + 5)
  have hT := isSymbol_slotN (n := n) hAd.isOpen (k + 5) (by omega)
  have h1 := IsSymbol.bilin (ContinuousLinearMap.apply ℝ (Z n (k + 5) →L[ℝ] ℝ)).flip hq hT
  have h2 := IsSymbol.bilin
    (ContinuousLinearMap.apply ℝ ℝ : Z n (k + 5) →L[ℝ] (Z n (k + 5) →L[ℝ] ℝ) →L[ℝ] ℝ).flip h1 hT
  have h3 := h2.mul (isSymbol_volSymH hd hAd)
  have hw := contDiff_locWeight h3 hφ hρ.smooth hsupp
  refine (hw.continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_locWeight (ibb_hasCompactSupport hρ) _ φ)).congr
    (Filter.Eventually.of_forall fun x => ?_)
  show ρ x ^ 2 * (qSymH d (k + 5) (jp N φ x) (slotN (k + 5) (jp N φ x))
      (slotN (k + 5) (jp N φ x)) * volSymH d (jp N φ x)) = _
  rw [slotN_jp (k + 5) hN]
  unfold qSymH
  beta_reduce
  rw [gForm_apply, gNormSq_eq_gInner]
  ring

/-- The term `∫ φ_{a c L} · ρ² γ w_I`. -/
noncomputable def lmH_Tf (d : AKData (Fin n ⊕ Fin n)) (k : ℕ) (ρ φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    (Fin (k + 3) → Fin n) → Fin n → Fin n → Fin n → Fin n → ℝ := fun I a b c e =>
  ∫ x, jet (k + 5 + 2) φ x (Fin.cons a (Fin.cons c
      (Fin.append I ![e, b] : Fin (k + 3 + 2) → Fin n))) *
    locWeight ρ (lmH_F (N := N) d k I a b c e) φ x

/-- The main part `∫ φ_L ρ² γ M` of the term. -/
noncomputable def lmH_Mf (d : AKData (Fin n ⊕ Fin n)) (k : ℕ) (ρ φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    (Fin (k + 3) → Fin n) → Fin n → Fin n → Fin n → Fin n → ℝ := fun I a b c e =>
  ∫ x, jet (k + 5) φ x (Fin.append I ![e, b] : Fin (k + 3 + 2) → Fin n) *
    (ρ x ^ 2 * (ggH d a b c e (jp N φ x) * lmH_M d k a c I (jp N φ x)))

theorem lmH_hLHS (hd : IsDarboux d O) (hAd : AdmH O A) {k : ℕ} (hN : k + 7 ≤ N) {Λ : ℝ}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : IsCutoff ρ Λ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : ∀ x ∈ tsupport ρ, jp N φ x ∈ A) :
    (∫ x, ρ x ^ 2 * (2 * ∑ I : Fin (k + 3) → Fin n,
      topPotH d (k + 3) (jp N φ x) I * wSymH d k (jp N φ x) I)) =
      -2 * lm_S5 k (lmH_Tf (N := N) d k ρ φ) := by
  rw [integral_congr_ae (Filter.Eventually.of_forall (lmH_lhs_pointwise (d := d) hN hφ ρ))]
  have := lm_integral_S5 (k := k) (F := fun I a b c e x => (-2 : ℝ) *
    (jet (k + 5 + 2) φ x (Fin.cons a (Fin.cons c
      (Fin.append I ![e, b] : Fin (k + 3 + 2) → Fin n))) *
      locWeight ρ (lmH_F (N := N) d k I a b c e) φ x))
    (fun I a b c e => (lm_integrable_sym (lmH_isSymbol_F hd.toIsAK hAd k (by omega) I a b c e)
      hρ hφ hsupp (k + 5 + 2) _).const_mul (-2))
  refine this.trans ?_
  simp only [integral_const_mul]
  rw [lm_S5_const_mul]
  rfl

theorem lmH_hM (hd : IsDarboux d O) (hAd : AdmH O A) {k : ℕ} (hN : k + 5 ≤ N) {Λ : ℝ}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : IsCutoff ρ Λ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : ∀ x ∈ tsupport ρ, jp N φ x ∈ A) :
    lm_S5 k (lmH_Mf (N := N) d k ρ φ) = ∫ x, ρ x ^ 2 * (volSymH d (jp N φ x) *
      gNormSq (ginvSymH d (jp N φ x)) (jet (k + 5) φ x)) := by
  have := lm_integral_S5 (k := k) (F := fun I a b c e x =>
    jet (k + 5) φ x (Fin.append I ![e, b] : Fin (k + 3 + 2) → Fin n) *
      (ρ x ^ 2 * (ggH d a b c e (jp N φ x) * lmH_M d k a c I (jp N φ x))))
    (fun I a b c e => lm_integrable_sym (isSymbol_lmH_gM hd.toIsAK hAd k (by omega) a b c e I)
      hρ hφ hsupp (k + 5) _)
  refine this.symm.trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : ρ x = 0
  · simp [lm_S5, hx]
  · have hxA : jp N φ x ∈ A := hsupp x (subset_tsupport ρ (Function.mem_support.2 hx))
    have hsy : ∀ a b : Fin n, ginvSymH d (jp N φ x) ![a, b] = ginvSymH d (jp N φ x) ![b, a] :=
      fun a b => ginvSymH_symm hd.toIsAK (hAd.lowH_mem hxA) a b
    exact lmH_main_pointwise hN hφ x hsy (ρ x ^ 2)

theorem lmH_hlow (hd : IsDarboux d O) (hAd : AdmH O A) {k : ℕ} (hN : k + 7 ≤ N) {Λ : ℝ}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : IsCutoff ρ Λ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : ∀ x ∈ tsupport ρ, jp N φ x ∈ A) {μ : ℝ}
    (hμ : ∀ p ∈ A, ∀ T : Z n (k + 5), μ * ‖T‖ ^ 2 ≤ volSymH d p * gNormSq (ginvSymH d p) T) :
    μ * (∫ x, ρ x ^ 2 * ‖jet (k + 5) φ x‖ ^ 2) ≤ lm_S5 k (lmH_Mf (N := N) d k ρ φ) := by
  have hQint := lmH_integrable_rho_sym (k := k) hd.toIsAK hAd (by omega) hρ hφ hsupp
  have hI1 : Integrable (fun x => ρ x ^ 2 * ‖jet (k + 5) φ x‖ ^ 2) :=
    lm_integrable_rho hρ ((contDiff_jet hφ (k + 5)).continuous.norm.pow 2)
  rw [lmH_hM hd hAd (by omega) hρ hφ hsupp, ← integral_const_mul]
  refine integral_mono (hI1.const_mul _) hQint fun x => ?_
  by_cases h : ρ x = 0
  · simp [h]
  · have hx : jp N φ x ∈ A := hsupp x (subset_tsupport ρ (Function.mem_support.2 h))
    have := hμ _ hx (jet (k + 5) φ x)
    calc μ * (ρ x ^ 2 * ‖jet (k + 5) φ x‖ ^ 2)
        = ρ x ^ 2 * (μ * ‖jet (k + 5) φ x‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (sq_nonneg _)

/-- **The main estimate, variable metric.**  There is `μ > 0` (the coercivity constant of `√det g · |·|²_{g⁻¹}`
on the compact set) such that for every `ε > 0` and cutoff bound `Λ` the top order term is at most
`-2μ ∫ ρ² |D^{k+5} φ|²` up to `ε ∫_{B₂} |D^{k+5} φ|²` and `C (1 + energy)`. -/
theorem exists_const_main_leH (hd : IsDarboux d O) (hAd : AdmH O A) {k : ℕ} (hN : k + 7 ≤ N) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (Λ : ℝ) {ε : ℝ}, 0 < ε →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : EuclideanSpace ℝ (Fin n) → ℝ, IsCutoff ρ Λ →
      ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 3, jp N φ x ∈ A) →
      ∫ x, ρ x ^ 2 * (2 * ∑ I : Fin (k + 3) → Fin n,
          topPotH d (k + 3) (jp N φ x) I * wSymH d k (jp N φ x) I) ≤
        -(2 * μ) * (∫ x, ρ x ^ 2 * ‖jet (k + 5) φ x‖ ^ 2)
        + ε * (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 2, ‖jet (k + 5) φ x‖ ^ 2)
        + C * (1 + energy3 (k + 1) 3 φ) := by
  classical
  obtain ⟨μ, hμ0, hμ⟩ := exists_lmH_coercive hd.toIsAK hAd (N := N) (k + 5)
  refine ⟨μ, hμ0, fun Λ ε hε => ?_⟩
  obtain ⟨cd, hcd⟩ : ∃ cd : ℝ, cd = lm_S5 (n := n) k (fun _ _ _ _ _ => (1 : ℝ)) := ⟨_, rfl⟩
  have hcd0 : 0 ≤ cd := by
    rw [hcd]
    exact lm_S5_nonneg fun _ _ _ _ _ => zero_le_one
  obtain ⟨ε₀, hε₀⟩ : ∃ ε₀ : ℝ, ε₀ = ε / (2 * (cd + 1)) := ⟨_, rfl⟩
  have hε₀pos : 0 < ε₀ := by rw [hε₀]; positivity
  have h3 : 2 * cd * ε₀ ≤ ε := by
    have hpos : 0 < cd + 1 := by linarith
    rw [hε₀, show 2 * cd * (ε / (2 * (cd + 1))) = ε * (cd / (cd + 1)) by field_simp]
    calc ε * (cd / (cd + 1)) ≤ ε * 1 :=
          mul_le_mul_of_nonneg_left (div_le_one_of_le₀ (by linarith) hpos.le) hε.le
      _ = ε := mul_one _
  choose Cf hCf0 hCf using fun (I : Fin (k + 3) → Fin n) (a b c e : Fin n) =>
    lmH_term_bound (N := N) hd hN hAd Λ hε₀pos I a b c e
  refine ⟨2 * lm_S5 k Cf, mul_nonneg zero_le_two (lm_S5_nonneg hCf0), fun ρ hρ φ hφ hadm => ?_⟩
  have hsupp : ∀ x ∈ tsupport ρ, jp N φ x ∈ A :=
    fun x hx => hadm x (ibb_ball_sub x (hρ.supp hx))
  have hB0 : 0 ≤ ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 2, ‖jet (k + 5) φ x‖ ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun x _ => by positivity
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 2,
      ‖jet (k + 5) φ x‖ ^ 2 := ⟨_, rfl⟩
  rw [← hB] at hB0 ⊢
  have hE0 : 0 ≤ 1 + energy3 (k + 1) 3 φ := by
    have := energy3_nonneg (n := n) (k + 1) 3 φ
    linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 1 + energy3 (k + 1) 3 φ := ⟨_, rfl⟩
  rw [← hE] at hE0 ⊢
  have hdiff : lm_S5 k (lmH_Mf (N := N) d k ρ φ) - lm_S5 k (lmH_Tf (N := N) d k ρ φ) ≤
      cd * (ε₀ * B) + lm_S5 k Cf * E := by
    rw [← lm_S5_sub]
    have h1 : lm_S5 k (fun I a b c e => lmH_Mf (N := N) d k ρ φ I a b c e -
        lmH_Tf (N := N) d k ρ φ I a b c e) ≤
        lm_S5 k (fun I a b c e => ε₀ * B + Cf I a b c e * E) := by
      refine lm_S5_mono fun I a b c e => ?_
      have := hCf I a b c e ρ hρ φ hφ hadm
      rw [← hB, ← hE] at this
      have h2 : |lmH_Tf (N := N) d k ρ φ I a b c e - lmH_Mf (N := N) d k ρ φ I a b c e| ≤ _ := this
      rw [abs_sub_comm] at h2
      exact (le_abs_self _).trans h2
    refine h1.trans (le_of_eq ?_)
    rw [lm_S5_add, lm_S5_const, lm_S5_mul_const, ← hcd]
  have hfin := mul_le_mul_of_nonneg_right h3 hB0
  have hlow := lmH_hlow hd hAd hN hρ hφ hsupp (fun p hp T => hμ p hp T)
  rw [lmH_hLHS hd hAd hN hρ hφ hsupp]
  nlinarith [hlow, hdiff, hfin]

/-- info: 'CWFlow.AK.exists_const_main_leH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_const_main_leH

end CWFlow.AK
