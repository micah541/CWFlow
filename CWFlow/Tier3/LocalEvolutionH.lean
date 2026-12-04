import CWFlow.Tier3.LeadingLowerH
import CWFlow.Extension.LocalEvolution

/-!
# The local evolution inequality, variable metric (P14e)

The variable-metric version of `Extension/LocalEvolution.lean`: assembly of the pointwise time derivative of
the energy density (`exists_const_dt_eSymH_sub_le`), the main term estimate (`exists_const_main_leH`) and the
lower order estimate (`exists_const_lower_leH`) into a differential inequality for the cut-off energy
`∫ ρ² eSymH d k (jp N φ_s)` of a `GraphEvolH` on the ball of radius `3`:

`exists_const_local_evolutionH`.
-/

open CWFlow.Interp Metric MeasureTheory
open scoped ContDiff

namespace CWFlow.AK

open CWFlow.Extension

variable {n N : ℕ} {d : AKData (Fin n ⊕ Fin n)} {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}
  {A : Set (P n N)}

/-! ### Additivity of `cTopH` -/

theorem leH_cTop_add (d : AKData (Fin n ⊕ Fin n)) (k : ℕ) (q : P n N) (z₁ z₂ : Z n (k + 2)) :
    cTopH d k q (z₁ + z₂) = cTopH d k q z₁ + cTopH d k q z₂ := by
  unfold cTopH
  rw [← map_add]
  congr 1
  refine Prod.ext (by simp) ?_
  funext m
  by_cases h : (m : ℕ) = k + 2
  · obtain ⟨m, hm⟩ := m
    simp only at h
    subst h
    simp
  · simp [h]

/-! ### Decomposition of the main expression -/

theorem leH_decomp (hd : IsDarboux d O) (hAd : AdmH O A) {k : ℕ} (hN : k + 7 ≤ N) {q : P n N}
    (hq : q ∈ A) :
    2 * qSymH d (k + 3) q (jetSym (potSymH d) (k + 3) q +
        cTopH d k q (jetSym (potSymH d) (k + 2) q)) (tSymH d k q) * volSymH d q
      = 2 * ∑ I : Fin (k + 3) → Fin n, topPotH d (k + 3) q I * wSymH d k q I
        + 2 * ∑ I : Fin (k + 3) → Fin n,
          (rPotH d (k + 2) q I
            + Dz (fun r : P n N => jetSym (potSymH d) (k + 2) r - topPotH d (k + 2) r) q I
            + cTopH d k q (topPotH d (k + 2) q) I
            + cTopH d k q (jetSym (potSymH d) (k + 2) q - topPotH d (k + 2) q) I) *
            wSymH d k q I := by
  have hA := hAd.isOpen
  have hnhds : A ∈ nhds q := hA.mem_nhds hq
  have hd1 : DifferentiableAt ℝ (topPotH d (k + 2) : P n N → Z n (k + 2)) q :=
    wt_diff (isSymbol_topPotH hd.toIsAK hAd (k + 2)) hq
  have hd2 : DifferentiableAt ℝ
      (fun r : P n N => jetSym (potSymH d) (k + 2) r - topPotH d (k + 2) r) q :=
    wt_diff (isSymbol_jetSym_potSymH_sub hd hAd (k + 2) (by omega)) hq
  have hfun : (jetSym (potSymH d) (k + 2) : P n N → Z n (k + 2)) =
      fun r => topPotH d (k + 2) r + (jetSym (potSymH d) (k + 2) r - topPotH d (k + 2) r) := by
    funext r; abel
  have hD1 : jetSym (potSymH d) (k + 3) q = topPotH d (k + 3) q + rPotH d (k + 2) q +
      Dz (fun r : P n N => jetSym (potSymH d) (k + 2) r - topPotH d (k + 2) r) q := by
    have e1 : jetSym (potSymH d) (k + 3) q = Dz (jetSym (potSymH d) (k + 2)) q := rfl
    have e2 := Dz_topPotH_sub d (k + 2) (by omega) q hd1
      (differentiableAt_ggH hd.toIsAK hAd hq)
    rw [e1, hfun, Dz_add hd1 hd2]
    rw [← hfun]
    have : Dz (topPotH d (k + 2)) q = topPotH d (k + 3) q + rPotH d (k + 2) q := by
      rw [← e2]; abel
    rw [this]
  have hC : cTopH d k q (jetSym (potSymH d) (k + 2) q) = cTopH d k q (topPotH d (k + 2) q) +
      cTopH d k q (jetSym (potSymH d) (k + 2) q - topPotH d (k + 2) q) := by
    rw [← leH_cTop_add]; congr 1; abel
  set S2 : Z n (k + 3) := rPotH d (k + 2) q
    + Dz (fun r : P n N => jetSym (potSymH d) (k + 2) r - topPotH d (k + 2) r) q
    + cTopH d k q (topPotH d (k + 2) q)
    + cTopH d k q (jetSym (potSymH d) (k + 2) q - topPotH d (k + 2) q) with hS2
  have hS : jetSym (potSymH d) (k + 3) q + cTopH d k q (jetSym (potSymH d) (k + 2) q) =
      topPotH d (k + 3) q + S2 := by
    rw [hD1, hC, hS2]; abel
  have h1 := qSymH_mul_vol_eq d k q (topPotH d (k + 3) q)
  have h2 := qSymH_mul_vol_eq d k q S2
  rw [hS, map_add, add_apply,
    show ∀ a b V : ℝ, 2 * (a + b) * V = 2 * (a * V) + 2 * (b * V) from fun a b V => by ring, h1, h2]
  have h3 : ∀ I : Fin (k + 3) → Fin n, S2 I = rPotH d (k + 2) q I
      + Dz (fun r : P n N => jetSym (potSymH d) (k + 2) r - topPotH d (k + 2) r) q I
      + cTopH d k q (topPotH d (k + 2) q) I
      + cTopH d k q (jetSym (potSymH d) (k + 2) q - topPotH d (k + 2) q) I := fun I => by
    rw [hS2]; simp
  simp only [h3]

/-! ### Differentiation under the integral -/

theorem leH_hasDerivAt_integral (hd : IsAK d O) (hAd : AdmH O A) {k : ℕ} (hN : k + 3 ≤ N)
    {T : Set ℝ} {Φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hT : IsOpen T)
    (hΦ : ContDiffOn ℝ ∞ Φ (T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))))
    (hadm : ∀ t ∈ T, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 3,
      jp N (fun y => Φ (t, y)) x ∈ A)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {Λ : ℝ} (hρ : IsCutoff ρ Λ) {t : ℝ} (ht : t ∈ T) :
    HasDerivAt (fun s : ℝ => ∫ x, ρ x ^ 2 * eSymH d k (jp N (fun y => Φ (s, y)) x))
      (∫ x, ρ x ^ 2 * fderiv ℝ
        (fun q : ℝ × EuclideanSpace ℝ (Fin n) => eSymH d k (jp N (fun y => Φ (q.1, y)) q.2))
        (t, x) (1, 0)) t := by
  have hO := isOpen_symbol_slice_dom (N := N) hAd.isOpen hT hΦ
  have hF := contDiffOn_symbol_slice (isSymbol_eSymH hd hAd k hN) hT hΦ
  exact hasDerivAt_integral_mul_slice hO hF (ρ := fun x => ρ x ^ 2)
    (hρ.smooth.continuous.pow 2) (le_compactSupport_sq hρ) (t := t) (fun x hx => by
      have hx' : x ∈ tsupport ρ := le_tsupport_sq ρ hx
      exact ⟨⟨ht, Set.mem_univ _⟩, hadm t ht x (ibb_ball_sub x (hρ.supp hx'))⟩)

theorem leH_integrable_deriv (hd : IsAK d O) (hAd : AdmH O A) {k : ℕ} (hN : k + 3 ≤ N)
    {T : Set ℝ} {Φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hT : IsOpen T)
    (hΦ : ContDiffOn ℝ ∞ Φ (T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))))
    (hadm : ∀ t ∈ T, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 3,
      jp N (fun y => Φ (t, y)) x ∈ A)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {Λ : ℝ} (hρ : IsCutoff ρ Λ) {t : ℝ} (ht : t ∈ T) :
    Integrable (fun x => ρ x ^ 2 * fderiv ℝ
        (fun q : ℝ × EuclideanSpace ℝ (Fin n) => eSymH d k (jp N (fun y => Φ (q.1, y)) q.2))
        (t, x) (1, 0)) := by
  have hO := isOpen_symbol_slice_dom (N := N) hAd.isOpen hT hΦ
  have hF := contDiffOn_symbol_slice (isSymbol_eSymH hd hAd k hN) hT hΦ
  have hGc := ((hF.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))))).continuousOn
  have hc := slc_continuous_mul hO hGc (ρ := fun x => ρ x ^ 2) (hρ.smooth.continuous.pow 2)
    (s := t) (fun x hx => by
      have hx' : x ∈ tsupport ρ := le_tsupport_sq ρ hx
      exact ⟨⟨ht, Set.mem_univ _⟩, hadm t ht x (ibb_ball_sub x (hρ.supp hx'))⟩)
  exact hc.integrable_of_hasCompactSupport (le_compactSupport_sq hρ).mul_right

theorem leH_fderiv_eq (hd : IsAK d O) (hAd : AdmH O A) {k : ℕ} (hN : k + 3 ≤ N)
    {T : Set ℝ} {Φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hT : IsOpen T)
    (hΦ : ContDiffOn ℝ ∞ Φ (T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))))
    (hadm : ∀ t ∈ T, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 3,
      jp N (fun y => Φ (t, y)) x ∈ A)
    {t : ℝ} (ht : t ∈ T)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 3) {E : ℝ}
    (hE : HasDerivAt (fun s : ℝ => eSymH d k (jp N (fun y => Φ (s, y)) x)) E t) :
    fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
      eSymH d k (jp N (fun y => Φ (q.1, y)) q.2)) (t, x) (1, 0) = E := by
  have hO := isOpen_symbol_slice_dom (N := N) hAd.isOpen hT hΦ
  have hF := contDiffOn_symbol_slice (isSymbol_eSymH hd hAd k hN) hT hΦ
  have hmem : (t, x) ∈ {q : ℝ × EuclideanSpace ℝ (Fin n) |
      q ∈ T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ∧
        jp N (fun y => Φ (q.1, y)) q.2 ∈ A} :=
    ⟨⟨ht, Set.mem_univ _⟩, hadm t ht x hx⟩
  have hdiff : DifferentiableAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
      eSymH d k (jp N (fun y => Φ (q.1, y)) q.2)) (t, x) :=
    (hF.contDiffAt (hO.mem_nhds hmem)).differentiableAt (by simp)
  have hc : HasDerivAt (fun r : ℝ => (r, x)) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have h3 := hdiff.hasFDerivAt.comp_hasDerivAt t hc
  exact h3.unique hE

/-! ### Integrability of the two pieces -/

theorem leH_integrable_P (hd : IsDarboux d O) (hAd : AdmH O A) {k : ℕ} (hN : k + 7 ≤ N)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {Λ : ℝ} (hρ : IsCutoff ρ Λ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : ∀ x ∈ tsupport ρ, jp N φ x ∈ A) :
    Integrable (fun x => ρ x ^ 2 * (2 * ∑ I : Fin (k + 3) → Fin n,
      topPotH d (k + 3) (jp N φ x) I * wSymH d k (jp N φ x) I)) := by
  have hA := hAd.isOpen
  have hlow := hAd.hlow
  have s := llH_isSymbol_pair hd hAd hA hlow k (by omega)
    (isSymbol_topPotH hd.toIsAK hAd (k + 3))
  exact (contDiff_locWeight s hφ hρ.smooth hsupp).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_locWeight (ibb_hasCompactSupport hρ) _ φ)

theorem leH_integrable_Q (hd : IsDarboux d O) (hAd : AdmH O A) {k : ℕ} (hk : 1 ≤ k)
    (hN : k + 7 ≤ N) {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {Λ : ℝ} (hρ : IsCutoff ρ Λ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : ∀ x ∈ tsupport ρ, jp N φ x ∈ A) :
    Integrable (fun x => ρ x ^ 2 * (2 * ∑ I : Fin (k + 3) → Fin n,
          (rPotH d (k + 2) (jp N φ x) I
            + Dz (fun q : P n N => jetSym (potSymH d) (k + 2) q - topPotH d (k + 2) q)
                (jp N φ x) I
            + cTopH d k (jp N φ x) (topPotH d (k + 2) (jp N φ x)) I
            + cTopH d k (jp N φ x) (jetSym (potSymH d) (k + 2) (jp N φ x) -
                topPotH d (k + 2) (jp N φ x)) I)
          * wSymH d k (jp N φ x) I)) := by
  have hA := hAd.isOpen
  have hlow := hAd.hlow
  have hRm := llH_isSymbol_Rm hd hAd hA hlow k (by omega : k + 6 ≤ N)
  have s2 := llH_isSymbol_pair hd hAd hA hlow k (by omega)
    (isSymbol_rPotH hd.toIsAK hAd (k + 2))
  have s3 := llH_isSymbol_pair hd hAd hA hlow k (by omega) (hRm.Dz (by omega) hlow)
  have s4 := llH_isSymbol_pair hd hAd hA hlow k (by omega)
    (llH_isSymbol_cTop hd hAd hA hlow k hk (by omega) (isSymbol_topPotH hd.toIsAK hAd (k + 2)))
  have s5 := llH_isSymbol_pair hd hAd hA hlow k (by omega)
    (llH_isSymbol_cTop hd hAd hA hlow k hk (by omega) hRm)
  have hI : ∀ {w ℓ : ℕ} {𝔣 : P n N → ℝ}, IsSymbol A w ℓ 𝔣 →
      Integrable (fun x => ρ x ^ 2 * 𝔣 (jp N φ x)) := fun hs =>
    (contDiff_locWeight hs hφ hρ.smooth hsupp).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_locWeight (ibb_hasCompactSupport hρ) _ φ)
  have i2 := hI s2
  have i3 : Integrable (fun x => ρ x ^ 2 * (2 * ∑ I : Fin (k + 3) → Fin n,
          Dz (fun q : P n N => jetSym (potSymH d) (k + 2) q - topPotH d (k + 2) q) (jp N φ x) I *
            wSymH d k (jp N φ x) I)) := hI s3
  have i4 := hI s4
  have i5 : Integrable (fun x => ρ x ^ 2 * (2 * ∑ I : Fin (k + 3) → Fin n,
          cTopH d k (jp N φ x) (jetSym (potSymH d) (k + 2) (jp N φ x) -
              topPotH d (k + 2) (jp N φ x)) I *
            wSymH d k (jp N φ x) I)) := hI s5
  have e : (fun x => ρ x ^ 2 * (2 * ∑ I : Fin (k + 3) → Fin n,
          (rPotH d (k + 2) (jp N φ x) I
            + Dz (fun q : P n N => jetSym (potSymH d) (k + 2) q - topPotH d (k + 2) q)
                (jp N φ x) I
            + cTopH d k (jp N φ x) (topPotH d (k + 2) (jp N φ x)) I
            + cTopH d k (jp N φ x) (jetSym (potSymH d) (k + 2) (jp N φ x) -
                topPotH d (k + 2) (jp N φ x)) I)
          * wSymH d k (jp N φ x) I)) =
      fun x => ρ x ^ 2 * (2 * ∑ I : Fin (k + 3) → Fin n,
          rPotH d (k + 2) (jp N φ x) I * wSymH d k (jp N φ x) I)
        + ρ x ^ 2 * (2 * ∑ I : Fin (k + 3) → Fin n,
          Dz (fun q : P n N => jetSym (potSymH d) (k + 2) q - topPotH d (k + 2) q) (jp N φ x) I *
            wSymH d k (jp N φ x) I)
        + ρ x ^ 2 * (2 * ∑ I : Fin (k + 3) → Fin n,
          cTopH d k (jp N φ x) (topPotH d (k + 2) (jp N φ x)) I * wSymH d k (jp N φ x) I)
        + ρ x ^ 2 * (2 * ∑ I : Fin (k + 3) → Fin n,
          cTopH d k (jp N φ x) (jetSym (potSymH d) (k + 2) (jp N φ x) -
              topPotH d (k + 2) (jp N φ x)) I * wSymH d k (jp N φ x) I) := by
    funext x
    simp only [add_mul, Finset.sum_add_distrib, mul_add]
  rw [e]
  exact ((i2.fun_add i3).fun_add i4).fun_add i5

/-! ### The local evolution inequality -/

/-- **The local evolution inequality, variable metric.**  For Darboux data `d` on `O`, a compact set
`K ⊆ UH n O` of low-order data and a bound `B` of the value slot, there is `μ > 0` (the coercivity constant
of `√det g · |·|²_{g⁻¹}`) such that for every cutoff bound `Λ` and `ε > 0` there is `C` with: for every
`GraphEvolH d N K B 3 T Φ`, cutoff `ρ` and `t ∈ T`, the cut-off energy `∫ ρ² eSymH d k` has a time derivative
`D` at `t`, bounded by `-2μ` times the cut-off energy two orders higher, plus small multiples of higher energies
on larger balls, plus lower order energy. -/
theorem exists_const_local_evolutionH (hd : IsDarboux d O) {N k : ℕ} (hk : 1 ≤ k)
    (hN : k + 7 ≤ N) {K : Set (QH n)} (hK : IsCompact K) (hKU : K ⊆ UH n O) (B : ℝ) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (Λ : ℝ) {ε : ℝ}, 0 < ε →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : Set ℝ) (Φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ),
      GraphEvolH d N K B 3 T Φ →
      ∀ ρ : EuclideanSpace ℝ (Fin n) → ℝ, IsCutoff ρ Λ → ∀ t ∈ T,
      ∃ D : ℝ,
        HasDerivAt (fun s : ℝ => ∫ x, ρ x ^ 2 * eSymH d k (jp N (fun y => Φ (s, y)) x)) D t ∧
        D ≤ -(2 * μ) *
              (∫ x, ρ x ^ 2 * ‖jet (k + 5) (fun y => Φ (t, y)) x‖ ^ 2)
            + ε * (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 2,
                ‖jet (k + 5) (fun y => Φ (t, y)) x‖ ^ 2)
            + ε * energy3 (k + 2) 3 (fun y => Φ (t, y))
            + C * (1 + energy3 (k + 1) 3 (fun y => Φ (t, y))) := by
  classical
  have hdK := hd.toIsAK
  obtain ⟨A, hAd, hsub⟩ := exists_admH_of_compact (N := N) hdK.isOpen hK hKU B
  obtain ⟨K3, hK3⟩ := hAd.norm3 (by omega : 3 ≤ N)
  obtain ⟨μ, hμ0, hμ⟩ := exists_const_main_leH hd hAd hN
  refine ⟨μ, hμ0, fun Λ ε hε => ?_⟩
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_const_dt_eSymH_sub_le hd N k hk hN hK hKU B
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_const_integral_Om_odd (n := n) (m := k + 2) (by omega)
    (ρ := 2) (R := 3) (by norm_num) (by norm_num) K3 (ε := ε / (2 * (C₀ + 1))) (by positivity)
  obtain ⟨C₂, hC₂0, hC₂⟩ := hμ Λ hε2
  obtain ⟨C₃, hC₃0, hC₃⟩ := exists_const_lower_leH (n := n) (N := N) (k := k) hk hN hd hAd Λ hε2
  refine ⟨C₀ * C₁ + C₂ + C₃, by positivity, fun T Φ h ρ hρ t ht => ?_⟩
  have hφ : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) => Φ (t, y)) :=
    contDiff_slice h.isOpen h.smooth ht
  have hadm' : ∀ t ∈ T, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 3,
      jp N (fun y => Φ (t, y)) x ∈ A := fun t ht x hx => hsub (h.adm t ht x hx)
  have hadm : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 3,
      jp N (fun y => Φ (t, y)) x ∈ A := fun x hx => hadm' t ht x hx
  have hsupp : ∀ x ∈ tsupport ρ, jp N (fun y => Φ (t, y)) x ∈ A :=
    fun x hx => hadm x (ibb_ball_sub x (hρ.supp hx))
  refine ⟨_, leH_hasDerivAt_integral hdK hAd (by omega) h.isOpen h.smooth hadm' hρ ht, ?_⟩
  -- pointwise bound of the derivative
  have hpt : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 3,
      fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
          eSymH d k (jp N (fun y => Φ (q.1, y)) q.2)) (t, x) (1, 0) ≤
        (2 * ∑ I : Fin (k + 3) → Fin n, topPotH d (k + 3) (jp N (fun y => Φ (t, y)) x) I *
            wSymH d k (jp N (fun y => Φ (t, y)) x) I
          + 2 * ∑ I : Fin (k + 3) → Fin n,
          (rPotH d (k + 2) (jp N (fun y => Φ (t, y)) x) I
            + Dz (fun q : P n N => jetSym (potSymH d) (k + 2) q - topPotH d (k + 2) q)
                (jp N (fun y => Φ (t, y)) x) I
            + cTopH d k (jp N (fun y => Φ (t, y)) x)
                (topPotH d (k + 2) (jp N (fun y => Φ (t, y)) x)) I
            + cTopH d k (jp N (fun y => Φ (t, y)) x) (jetSym (potSymH d) (k + 2)
                (jp N (fun y => Φ (t, y)) x) - topPotH d (k + 2) (jp N (fun y => Φ (t, y)) x)) I)
          * wSymH d k (jp N (fun y => Φ (t, y)) x) I)
        + C₀ * Om (2 * k + 3) (k + 2) (aJet (fun y => Φ (t, y)) x) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hC₀ 3 T Φ h t ht x hx
    rw [leH_fderiv_eq hdK hAd (by omega) h.isOpen h.smooth hadm' ht hx h1]
    rw [h.jet_dt_eq hdK hK hKU ht hx (k + 3) (by omega),
      h.jet_dt_eq hdK hK hKU ht hx (k + 2) (by omega),
      leH_decomp hd hAd hN (hadm x hx)] at h2
    have := (abs_le.1 h2).2
    linarith
  set φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => Φ (t, y) with hφdef
  have hOm0 : ∀ x, 0 ≤ C₀ * Om (2 * k + 3) (k + 2) (aJet φ x) := fun x =>
    mul_nonneg hC₀0 (evp_Om_nonneg _ _ (aJet_nonneg φ x))
  have hbound : ∀ x, ρ x ^ 2 * fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
          eSymH d k (jp N (fun y => Φ (q.1, y)) q.2)) (t, x) (1, 0) ≤
      (ρ x ^ 2 * (2 * ∑ I : Fin (k + 3) → Fin n,
          topPotH d (k + 3) (jp N φ x) I * wSymH d k (jp N φ x) I)
        + ρ x ^ 2 * (2 * ∑ I : Fin (k + 3) → Fin n,
          (rPotH d (k + 2) (jp N φ x) I
            + Dz (fun q : P n N => jetSym (potSymH d) (k + 2) q - topPotH d (k + 2) q)
                (jp N φ x) I
            + cTopH d k (jp N φ x) (topPotH d (k + 2) (jp N φ x)) I
            + cTopH d k (jp N φ x) (jetSym (potSymH d) (k + 2) (jp N φ x) -
                topPotH d (k + 2) (jp N φ x)) I)
          * wSymH d k (jp N φ x) I))
      + (ball (0 : EuclideanSpace ℝ (Fin n)) 2).indicator
          (fun y => C₀ * Om (2 * k + 3) (k + 2) (aJet φ y)) x := by
    intro x
    by_cases hx : x ∈ tsupport ρ
    · have hx2 : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 2 := hρ.supp hx
      have hx3 := ibb_ball_sub x hx2
      rw [Set.indicator_of_mem hx2]
      have h1 := hpt x hx3
      have hsq0 : 0 ≤ ρ x ^ 2 := sq_nonneg _
      have hsq1 : ρ x ^ 2 ≤ 1 := by
        have := hρ.le_one x
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) this
      have h2 := mul_le_mul_of_nonneg_left h1 hsq0
      have h3 := mul_le_of_le_one_left (hOm0 x) hsq1
      nlinarith [h2, h3]
    · have h0 : ρ x ^ 2 = 0 := by rw [image_eq_zero_of_notMem_tsupport hx]; norm_num
      rw [h0]
      have hi : 0 ≤ (ball (0 : EuclideanSpace ℝ (Fin n)) 2).indicator
          (fun y => C₀ * Om (2 * k + 3) (k + 2) (aJet φ y)) x :=
        Set.indicator_nonneg (fun y _ => hOm0 y) x
      simpa using hi
  have iP := leH_integrable_P hd hAd (k := k) hN hρ hφ hsupp
  have iQ := leH_integrable_Q hd hAd hk hN hρ hφ hsupp
  have iInd : Integrable ((ball (0 : EuclideanSpace ℝ (Fin n)) 2).indicator
      (fun y => C₀ * Om (2 * k + 3) (k + 2) (aJet φ y))) :=
    (integrable_indicator_iff measurableSet_ball).2
      (integrableOn_ball_of_continuous (continuous_const.mul (continuous_Om hφ _ _)) 2)
  have hmono := integral_mono (leH_integrable_deriv hdK hAd (by omega) h.isOpen h.smooth hadm' hρ ht)
    ((iP.fun_add iQ).fun_add iInd) hbound
  rw [integral_add (iP.fun_add iQ) iInd, integral_add iP iQ,
    integral_indicator measurableSet_ball, integral_const_mul] at hmono
  have bP := hC₂ ρ hρ φ hφ hadm
  have bQ := hC₃ ρ hρ φ hφ hadm
  have hK3' : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 3, ‖jet 3 φ x‖ ≤ K3 :=
    fun x hx => hK3 φ x (hadm x hx)
  have bO : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 2, Om (2 * k + 3) (k + 2) (aJet φ x) ≤
      ε / (2 * (C₀ + 1)) * energy3 (k + 2) 3 φ + C₁ := by
    have := hC₁ φ hφ hK3'
    have e : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
    rwa [e] at this
  have hq : C₀ * (ε / (2 * (C₀ + 1))) ≤ ε / 2 := by
    calc C₀ * (ε / (2 * (C₀ + 1))) = ε / 2 * (C₀ / (C₀ + 1)) := by field_simp
      _ ≤ ε / 2 * 1 :=
        mul_le_mul_of_nonneg_left (div_le_one_of_le₀ (by linarith) (by positivity)) hε2.le
      _ = ε / 2 := mul_one _
  have hE2 := energy3_nonneg (n := n) (k + 2) 3 φ
  have hE1 := energy3_nonneg (n := n) (k + 1) 3 φ
  have hm1 := mul_le_mul_of_nonneg_left bO hC₀0
  have hm2 := mul_le_mul_of_nonneg_right hq hE2
  have hm3 := mul_nonneg (mul_nonneg hC₀0 hC₁0) hE1
  have hQ' := (le_abs_self _).trans bQ
  nlinarith [hmono, bP, hQ', hm1, hm2, hm3]

/-- info: 'CWFlow.AK.exists_const_local_evolutionH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_const_local_evolutionH

end CWFlow.AK
