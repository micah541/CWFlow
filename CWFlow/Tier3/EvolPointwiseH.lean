import CWFlow.Tier3.EnergySymbolH
import CWFlow.Extension.EvolPointwise

/-!
# Pointwise time derivative of the energy density, variable metric (P14d)

The variable-metric version of `Extension/EvolPointwise.lean`.  Everything metric independent (`jetSym`,
`jet_symbol_jp`, the weight calculus `Om`, `evp_Om_mul3`, `evp_slot`, ...) is imported from tier 1.

* `admSetH n N K B`: jets `p` with `lowH p ∈ K` (a compact subset of `UH n O`, so `(x, Dφ)` stays in a
  compact part of the chart and `ζ₁, ζ₂, ζ₃` are bounded) and `‖ζ₀‖ ≤ B`;
  `exists_admH_of_compact`: it lies in an open set `A` with `AdmH O A`.
* `GraphEvolH d N K B R T Φ`: a time family of graph functions with jets in `admSetH n N K B` solving
  `∂ₜφ = potSymH d (jp N φ)` (equal to `potH d (graphH φ)` by `potH_graphH_eq_potSymH`).
* `fderiv_eSymH_split`, `evpH_core`, and the main theorem `exists_const_dt_eSymH_sub_le`.
-/

open CWFlow.Interp Metric
open scoped ContDiff

namespace CWFlow.AK

open CWFlow.Extension

variable {n N : ℕ}

/-! ### Part 1: the setting -/

/-- Admissible jets: `lowH p` in the compact set `K` and the value slot bounded by `B`. -/
def admSetH (n N : ℕ) (K : Set (QH n)) (B : ℝ) : Set (P n N) :=
  {p | lowH p ∈ K ∧ ‖p.2 0‖ ≤ B}

/-- The admissible jets lie in an open set `A` satisfying `AdmH O A`. -/
theorem exists_admH_of_compact {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hO : IsOpen O)
    {K : Set (QH n)} (hK : IsCompact K) (hKU : K ⊆ UH n O) (B : ℝ) :
    ∃ A : Set (P n N), AdmH O A ∧ admSetH n N K B ⊆ A := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open (isOpen_UH hO) hKU
  refine ⟨{p | lowH p ∈ Metric.thickening δ K ∧ ‖p.2 0‖ < B + 1}, ⟨?_, ⟨cthickening δ K,
    hK.cthickening, hsub, ?_⟩, ⟨B + 1, ?_⟩⟩, ?_⟩
  · exact (Metric.isOpen_thickening.preimage (lowH : P n N →L[ℝ] QH n).continuous).inter
      (isOpen_lt (continuous_norm.comp ((continuous_apply 0).comp continuous_snd))
        continuous_const)
  · rintro _ ⟨p, hp, rfl⟩
    exact Metric.thickening_subset_cthickening _ _ hp.1
  · intro p hp
    exact hp.2.le
  · intro p hp
    exact ⟨Metric.self_subset_thickening hδ K hp.1, lt_of_le_of_lt hp.2 (by linarith)⟩

theorem AdmH.lowH_mem {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} {A : Set (P n N)} (h : AdmH O A)
    {p : P n N} (hp : p ∈ A) : lowH p ∈ UH n O := by
  obtain ⟨K, -, hKU, hAK⟩ := h.compact
  exact hKU (hAK ⟨p, hp, rfl⟩)

/-- A time-dependent graph function solving `∂ₜφ = potSymH` on the ball of radius `R`, with admissible
jets there. -/
structure GraphEvolH (d : AKData (Fin n ⊕ Fin n)) (N : ℕ) (K : Set (QH n)) (B R : ℝ) (T : Set ℝ)
    (Φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  isOpen : IsOpen T
  smooth : ContDiffOn ℝ ∞ Φ (T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n))))
  adm : ∀ t ∈ T, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R,
    jp N (fun y => Φ (t, y)) x ∈ admSetH n N K B
  eqn : ∀ t ∈ T, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R,
    dt Φ (t, x) = potSymH d (jp N (fun y => Φ (t, y)) x)

/-! ### Part 2: the jets of the time derivative -/

theorem GraphEvolH.jet_dt_eq {d : AKData (Fin n ⊕ Fin n)}
    {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hd : IsAK d O) {K : Set (QH n)}
    (hK : IsCompact K) (hKU : K ⊆ UH n O) {B R : ℝ} {T : Set ℝ}
    {Φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (h : GraphEvolH d N K B R T Φ) {t : ℝ} (ht : t ∈ T) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R) (m : ℕ) (hN : m + 4 ≤ N) :
    jet m (fun y => dt Φ (t, y)) x = jetSym (potSymH d) m (jp N (fun y => Φ (t, y)) x) := by
  obtain ⟨A, hA, hsub⟩ := exists_admH_of_compact (N := N) hd.isOpen hK hKU B
  have hφ := contDiff_slice h.isOpen h.smooth ht
  have hev : (fun y => dt Φ (t, y)) =ᶠ[nhds x]
      (fun y => potSymH d (jp N (fun y => Φ (t, y)) y)) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy using h.eqn t ht y hy
  rw [jet_congr_of_eventuallyEq hev m]
  exact jet_symbol_jp (isSymbol_potSymH hd hA (by omega)) hA.hlow m (by omega) hφ
    (hsub (h.adm t ht x hx))

/-! ### Part 3: the derivative of the density, split -/

theorem evpH_qSymH_comm (d : AKData (Fin n ⊕ Fin n)) {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}
    (hd : IsAK d O) {p : P n N} (hp : lowH p ∈ UH n O) (m : ℕ) (S T : Z n m) :
    qSymH d m p S T = qSymH d m p T S := by
  unfold qSymH
  rw [gForm_apply, gForm_apply]
  exact evp_gInner_comm _ (ginvSymH_symm hd hp) S T

/-- The part of the derivative of `sSymH d k` in the `(k+2)`-jet slot. -/
noncomputable def cTopH (d : AKData (Fin n ⊕ Fin n)) (k : ℕ) (p : P n N) (z : Z n (k + 2)) :
    Z n (k + 3) :=
  fderiv ℝ (sSymH (N := N) d k) p ((0 : EuclideanSpace ℝ (Fin n)),
    fun m : Fin (N + 1) => if h : (m : ℕ) = k + 2 then h ▸ z else 0)

theorem fderiv_eSymH_split {d : AKData (Fin n ⊕ Fin n)}
    {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hd : IsAK d O) {A : Set (P n N)}
    (hA : AdmH O A) (k : ℕ) (hN : k + 3 ≤ N) {p : P n N} (hp : p ∈ A) (ζ' : J n N) :
    fderiv ℝ (eSymH (N := N) d k) p ((0 : EuclideanSpace ℝ (Fin n)), ζ') =
      2 * qSymH d (k + 3) p (slotN (k + 3) ((0 : EuclideanSpace ℝ (Fin n)), ζ') +
            fderiv ℝ (sSymH (N := N) d k) p ((0 : EuclideanSpace ℝ (Fin n)), ζ')) (tSymH d k p)
          * volSymH d p
      + (fderiv ℝ (fun r : P n N => qSymH d (k + 3) r) p ((0 : EuclideanSpace ℝ (Fin n)), ζ'))
          (tSymH d k p) (tSymH d k p) * volSymH d p
      + qSymH d (k + 3) p (tSymH d k p) (tSymH d k p)
          * fderiv ℝ (fun r : P n N => volSymH d r) p ((0 : EuclideanSpace ℝ (Fin n)), ζ') := by
  have hq := isSymbol_qSymH hd hA (n := n) (k + 3)
  have ht := isSymbol_tSymH hd hA k hN
  have hv := isSymbol_volSymH hd hA
  have hnhds := hA.isOpen.mem_nhds hp
  have hqd : DifferentiableAt ℝ (fun r : P n N => qSymH d (k + 3) r) p :=
    (hq.smooth.contDiffAt hnhds).differentiableAt (by simp)
  have htd : DifferentiableAt ℝ (tSymH (N := N) d k) p :=
    (ht.smooth.contDiffAt hnhds).differentiableAt (by simp)
  have hvd : DifferentiableAt ℝ (fun r : P n N => volSymH d r) p :=
    (hv.smooth.contDiffAt hnhds).differentiableAt (by simp)
  have h1 := hqd.hasFDerivAt.clm_apply htd.hasFDerivAt
  have h2 := h1.clm_apply htd.hasFDerivAt
  have h3 := h2.fun_mul hvd.hasFDerivAt
  have hfe : (eSymH (n := n) (N := N) d k) =
      fun r => qSymH d (k + 3) r (tSymH d k r) (tSymH d k r) * volSymH d r :=
    funext (eSymH_eq d k)
  have hs : fderiv ℝ (sSymH (N := N) d k) p = fderiv ℝ (tSymH (N := N) d k) p - slotN (k + 3) := by
    have e : (sSymH (n := n) (N := N) d k) = fun r => tSymH d k r - slotN (k + 3) r := rfl
    rw [e, fderiv_fun_sub htd (slotN (k + 3)).differentiableAt, ContinuousLinearMap.fderiv]
  rw [hfe, h3.fderiv, hs]
  have e : ∀ a b : Z n (k + 3), a + (b - a) = b := fun a b => by abel
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul]
  rw [e]
  have hsym := evpH_qSymH_comm d hd (hA.lowH_mem hp) (k + 3) (tSymH d k p)
    (fderiv ℝ (tSymH (N := N) d k) p ((0 : EuclideanSpace ℝ (Fin n)), ζ'))
  rw [hsym]
  ring

/-! ### Part 4: the remainder is of odd weight -/

theorem evpH_Dlow (d : AKData (Fin n ⊕ Fin n)) (k : ℕ) (p : P n N) (ζ' : J n N)
    (h2 : k + 2 < N + 1) :
    fderiv ℝ (sSymH (N := N) d k) p ((0 : EuclideanSpace ℝ (Fin n)), ζ') -
        cTopH d k p (ζ' ⟨k + 2, h2⟩) =
      fderiv ℝ (sSymH (N := N) d k) p ((0 : EuclideanSpace ℝ (Fin n)),
        fun m : Fin (N + 1) => if (m : ℕ) = k + 2 then 0 else ζ' m) := by
  have cast : ∀ (m : Fin (N + 1)) (h : (m : ℕ) = k + 2),
      (h ▸ ζ' ⟨k + 2, h2⟩ : Z n m) = ζ' m := by
    rintro ⟨m, hm⟩ h
    simp only at h
    subst h
    rfl
  have e : ((0 : EuclideanSpace ℝ (Fin n)), ζ') =
      ((0 : EuclideanSpace ℝ (Fin n)), fun m : Fin (N + 1) => if (m : ℕ) = k + 2 then 0 else ζ' m)
      + ((0 : EuclideanSpace ℝ (Fin n)), fun m : Fin (N + 1) =>
          if h : (m : ℕ) = k + 2 then h ▸ ζ' ⟨k + 2, h2⟩ else 0) := by
    refine Prod.ext (by simp) ?_
    funext m
    by_cases h : (m : ℕ) = k + 2
    · simp only [Prod.snd_add, Pi.add_apply, if_pos h, dif_pos h, cast m h, zero_add]
    · simp [h]
  unfold cTopH
  rw [e, map_add]
  abel

theorem qSymH_eq_comp (d : AKData (Fin n ⊕ Fin n)) (m : ℕ) :
    (fun r : P n N => qSymH d m r) =
      fun r : P n N => (fun s : Q2H n => (gForm (ginvQ d (embH s)) :
        Z n m →L[ℝ] Z n m →L[ℝ] ℝ)) (prH (lowH r)) := rfl

theorem volSymH_eq_comp (d : AKData (Fin n ⊕ Fin n)) :
    (fun r : P n N => volSymH d r) =
      fun r : P n N => (fun s : Q2H n => volQ d (embH s)) (prH (lowH r)) := rfl

/-- A function of `(x, ζ₁, ζ₂)` that is smooth near the compact set has derivative, in the directions with
`x`-component `0`, bounded by the `ζ₁, ζ₂` components of the variation. -/
theorem evpH_fderiv_le {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hO : IsOpen O)
    {A : Set (P n N)} (hA : AdmH O A) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (c : Q2H n → W) (hc : ContDiffOn ℝ ∞ c (U2H n O)) (h2N : 2 < N + 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ A, ∀ ζ' : J n N,
      ‖fderiv ℝ (fun r : P n N => c (prH (lowH r))) p ((0 : EuclideanSpace ℝ (Fin n)), ζ')‖ ≤
        C * (‖ζ' ⟨1, by omega⟩‖ + ‖ζ' ⟨2, h2N⟩‖) := by
  obtain ⟨K, hK, hKU, hAK⟩ := hA.compact
  have hcont : ContinuousOn (fderiv ℝ c) (U2H n O) :=
    (hc.fderiv_of_isOpen (isOpen_U2H hO) (m := ∞) (by simp)).continuousOn
  have hKc : IsCompact (prH '' K : Set (Q2H n)) := hK.image prH.continuous
  obtain ⟨C0, hC0⟩ := hKc.exists_bound_of_continuousOn
    (hcont.mono (by
      rintro _ ⟨q, hq, rfl⟩
      have h' : q ∈ UH n O := hKU hq
      exact h'))
  refine ⟨max C0 0, le_max_right _ _, fun p hp ζ' => ?_⟩
  have hpK : lowH p ∈ K := hAK ⟨p, hp, rfl⟩
  have hpU : prH (lowH p) ∈ U2H n O := by
    have h' : lowH p ∈ UH n O := hKU hpK
    exact h'
  have hd : DifferentiableAt ℝ c (prH (lowH p)) :=
    (hc.contDiffAt ((isOpen_U2H hO).mem_nhds hpU)).differentiableAt (by simp)
  have hL : HasFDerivAt (fun r : P n N => prH (lowH r))
      ((prH : QH n →L[ℝ] Q2H n).comp (lowH : P n N →L[ℝ] QH n)) p :=
    ((prH : QH n →L[ℝ] Q2H n).comp (lowH : P n N →L[ℝ] QH n)).hasFDerivAt
  have hf := hd.hasFDerivAt.comp p hL
  rw [show (fun r : P n N => c (prH (lowH r))) = c ∘ (fun r : P n N => prH (lowH r)) from rfl,
    hf.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  have h1 : ‖fderiv ℝ c (prH (lowH p))‖ ≤ max C0 0 :=
    (hC0 _ ⟨lowH p, hpK, rfl⟩).trans (le_max_left _ _)
  have hx1 : slotOrZero (n := n) N 1 ((0 : EuclideanSpace ℝ (Fin n)), ζ') = ζ' ⟨1, by omega⟩ :=
    slotOrZero_fin ⟨1, by omega⟩ _
  have hx2 : (low23 (((0 : EuclideanSpace ℝ (Fin n)), ζ') : P n N)).1 = ζ' ⟨2, h2N⟩ :=
    low23_fst _ h2N
  have hv : ‖prH (lowH (((0 : EuclideanSpace ℝ (Fin n)), ζ') : P n N))‖ ≤
      ‖ζ' ⟨1, by omega⟩‖ + ‖ζ' ⟨2, h2N⟩‖ := by
    rw [prH_apply, lowH_apply]
    simp only
    rw [hx1, hx2]
    simp only [Prod.norm_def, norm_zero]
    refine max_le (by positivity) (max_le ?_ ?_)
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
  exact mul_le_mul h1 hv (norm_nonneg _) (le_max_right _ _)

/-- The jet-space estimate behind Part 4. -/
theorem evpH_core {d : AKData (Fin n ⊕ Fin n)} {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}
    (hd : IsDarboux d O) {A : Set (P n N)} (hA : AdmH O A) (k : ℕ) (hk : 1 ≤ k) (hN : k + 7 ≤ N)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ A, ∀ ζ' : J n N,
      (∀ m : Fin (N + 1), (m : ℕ) ≤ k + 1 → ‖ζ' m‖ ≤ B * Om (1 + (m : ℕ)) (1 + (m : ℕ)) (aOf p)) →
      |fderiv ℝ (eSymH (N := N) d k) p ((0 : EuclideanSpace ℝ (Fin n)), ζ')
          - 2 * qSymH d (k + 3) p (ζ' ⟨k + 3, by omega⟩ + cTopH d k p (ζ' ⟨k + 2, by omega⟩))
              (tSymH d k p) * volSymH d p|
        ≤ C * Om (2 * k + 3) (k + 2) (aOf p) := by
  have hdA := hd.toIsAK
  have hlow := hA.hlow
  have h2N' : 2 < N + 1 := by omega
  obtain ⟨Cq, hCq0, hCq⟩ := evp_norm_le' (isSymbol_qSymH hdA hA (n := n) (k + 3))
  obtain ⟨CT, hCT0, hCT⟩ := evp_norm_le' (isSymbol_tSymH hdA hA k (by omega))
  obtain ⟨Cv, hCv0, hCv⟩ := evp_norm_le' (isSymbol_volSymH hdA hA)
  obtain ⟨Cs, hCs0, hCs⟩ := (isSymbol_sSymH hd hA k hk (by omega)).fderiv_jets_le
  obtain ⟨Cdq, hCdq0, hCdq⟩ := evpH_fderiv_le hdA.isOpen hA
    (fun s : Q2H n => (gForm (ginvQ d (embH s)) : Z n (k + 3) →L[ℝ] Z n (k + 3) →L[ℝ] ℝ))
    (contDiff_gForm.comp_contDiffOn ((cdOn_ginvQ hdA).comp contDiff_embH.contDiffOn
      (fun _ hr => hr))) h2N'
  obtain ⟨Cdv, hCdv0, hCdv⟩ := evpH_fderiv_le hdA.isOpen hA
    (fun s : Q2H n => volQ d (embH s))
    ((cdOn_volQ hdA).comp contDiff_embH.contDiffOn (fun _ hr => hr)) h2N'
  obtain ⟨C3, hC30, hC3⟩ := evp_Om_mul3 k 3 k k 3 k k (by omega) (by omega)
  obtain ⟨C2, hC20, hC2⟩ := evp_Om_mul3 k 2 k k 2 k k (by omega) (by omega)
  have hslot : ∀ m : Fin (N + 1), ∃ C : ℝ, 0 ≤ C ∧ ((m : ℕ) ≤ k + 1 → ∀ a : ℕ → ℝ,
      (∀ j, 0 ≤ a j) →
      OmZ (((k - 1 : ℕ) : ℤ) - (((m : ℕ) - 3 : ℕ) : ℤ)) (k - 1) a * Om (1 + (m : ℕ)) (1 + (m : ℕ)) a
        * Om k k a ≤ C * Om (2 * k + 3) (k + 2) a) := by
    intro m
    by_cases hm : (m : ℕ) ≤ k + 1
    · obtain ⟨C, hC0, hC⟩ := evp_slot k hk m hm
      exact ⟨C, hC0, fun _ => hC⟩
    · exact ⟨0, le_rfl, fun h => absurd h hm⟩
  choose Cm hCm0 hCm using hslot
  refine ⟨2 * Cq * Cs * CT * Cv * (B * ∑ m, Cm m) + Cdq * B * CT * CT * Cv * (C2 + C3)
    + Cq * CT * CT * (Cdv * B) * (C2 + C3), ?_, fun p hp ζ' hζ => ?_⟩
  · have : 0 ≤ ∑ m, Cm m := Finset.sum_nonneg fun m _ => hCm0 m
    positivity
  have ha : ∀ j, 0 ≤ aOf p j := aOf_nonneg p
  set a := aOf p with ha_def
  set Ω := Om (2 * k + 3) (k + 2) a with hΩ
  set wk := Om k k a with hwk
  have hΩ0 : 0 ≤ Ω := evp_Om_nonneg _ _ ha
  have hwk0 : 0 ≤ wk := evp_Om_nonneg _ _ ha
  have h2N : k + 2 < N + 1 := by omega
  have h3N : k + 3 < N + 1 := by omega
  -- the split
  have hsplit := fderiv_eSymH_split hdA hA k (by omega) hp ζ'
  have hs3 : slotN (k + 3) ((0 : EuclideanSpace ℝ (Fin n)), ζ') = ζ' ⟨k + 3, h3N⟩ :=
    slotN_apply (k + 3) h3N _
  have hD := evpH_Dlow d k p ζ' h2N
  set D := fderiv ℝ (sSymH (N := N) d k) p ((0 : EuclideanSpace ℝ (Fin n)),
    fun m : Fin (N + 1) => if (m : ℕ) = k + 2 then 0 else ζ' m) with hDdef
  set Dq := (fderiv ℝ (fun r : P n N => qSymH d (k + 3) r) p ((0 : EuclideanSpace ℝ (Fin n)), ζ'))
    with hDq
  set DV := fderiv ℝ (fun r : P n N => volSymH d r) p
    ((0 : EuclideanSpace ℝ (Fin n)), ζ') with hDV
  set V := volSymH d p with hV
  set T := tSymH d k p with hT
  have hE : fderiv ℝ (eSymH (N := N) d k) p ((0 : EuclideanSpace ℝ (Fin n)), ζ')
          - 2 * qSymH d (k + 3) p (ζ' ⟨k + 3, by omega⟩ + cTopH d k p (ζ' ⟨k + 2, by omega⟩)) T * V
      = 2 * qSymH d (k + 3) p D T * V + Dq T T * V + qSymH d (k + 3) p T T * DV := by
    rw [hsplit, hs3, ← hD]
    simp only [map_add, map_sub, add_apply, sub_apply]
    ring
  rw [hE]
  -- bounds on the factors
  have hq : ‖qSymH d (k + 3) p‖ ≤ Cq := by
    have := hCq p hp
    rwa [Om_zero, mul_one] at this
  have hVb : |V| ≤ Cv := by
    have := hCv p hp
    rwa [Om_zero, mul_one, Real.norm_eq_abs] at this
  have hTb : ‖T‖ ≤ CT * wk := hCT p hp
  have hζ1 : ‖ζ' ⟨1, by omega⟩‖ ≤ B * Om 2 2 a := hζ ⟨1, by omega⟩ (by simp <;> omega)
  have hζ2 : ‖ζ' ⟨2, h2N'⟩‖ ≤ B * Om 3 3 a := hζ ⟨2, h2N'⟩ (by simp <;> omega)
  have hsum12 : ‖ζ' ⟨1, by omega⟩‖ + ‖ζ' ⟨2, h2N'⟩‖ ≤ B * (Om 2 2 a + Om 3 3 a) := by
    have := add_le_add hζ1 hζ2
    linarith
  have hDqb : ‖Dq‖ ≤ Cdq * (B * (Om 2 2 a + Om 3 3 a)) := by
    have := hCdq p hp ζ'
    rw [← qSymH_eq_comp] at this
    exact this.trans (mul_le_mul_of_nonneg_left hsum12 hCdq0)
  have hDVb : |DV| ≤ Cdv * (B * (Om 2 2 a + Om 3 3 a)) := by
    have := hCdv p hp ζ'
    rw [← volSymH_eq_comp] at this
    rw [← Real.norm_eq_abs]
    exact this.trans (mul_le_mul_of_nonneg_left hsum12 hCdv0)
  -- the slot sum
  set X := ∑ m : Fin (N + 1), OmZ (((k - 1 : ℕ) : ℤ) - (wt (some m : Slot N) : ℤ)) (k - 1) a *
    ‖(fun m : Fin (N + 1) => if (m : ℕ) = k + 2 then (0 : Z n m) else ζ' m) m‖ with hXdef
  have hDb : ‖D‖ ≤ Cs * X := hCs p hp _
  have hX : X * wk ≤ (B * ∑ m, Cm m) * Ω := by
    rw [hXdef, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun m _ => ?_
    have hO0 : 0 ≤ OmZ (((k - 1 : ℕ) : ℤ) - (wt (some m : Slot N) : ℤ)) (k - 1) a :=
      OmZ_nonneg ha
    have hwt : (wt (some m : Slot N) : ℕ) = (m : ℕ) - 3 := rfl
    by_cases h1 : (m : ℕ) = k + 2
    · simp only [h1, if_true, norm_zero, mul_zero, zero_mul]
      exact mul_nonneg (mul_nonneg hB (hCm0 m)) hΩ0
    by_cases h2 : (m : ℕ) ≤ k + 1
    · simp only [h1, if_false]
      have hz := hζ m h2
      have hc := hCm m h2 a ha
      rw [hwt]
      calc OmZ (((k - 1 : ℕ) : ℤ) - (((m : ℕ) - 3 : ℕ) : ℤ)) (k - 1) a * ‖ζ' m‖ * wk
          ≤ OmZ (((k - 1 : ℕ) : ℤ) - (((m : ℕ) - 3 : ℕ) : ℤ)) (k - 1) a *
              (B * Om (1 + (m : ℕ)) (1 + (m : ℕ)) a) * wk :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hO0) hwk0
        _ = B * (OmZ (((k - 1 : ℕ) : ℤ) - (((m : ℕ) - 3 : ℕ) : ℤ)) (k - 1) a *
              Om (1 + (m : ℕ)) (1 + (m : ℕ)) a * wk) := by ring
        _ ≤ B * (Cm m * Ω) := mul_le_mul_of_nonneg_left hc hB
        _ = B * Cm m * Ω := by ring
    · have hneg : OmZ (((k - 1 : ℕ) : ℤ) - (wt (some m : Slot N) : ℤ)) (k - 1) a = 0 := by
        apply OmZ_of_neg
        rw [hwt]
        omega
      rw [hneg]
      simp only [zero_mul]
      exact mul_nonneg (mul_nonneg hB (hCm0 m)) hΩ0
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun m _ =>
    mul_nonneg (OmZ_nonneg ha) (norm_nonneg _)
  have hO3 : 0 ≤ Om 3 3 a := evp_Om_nonneg _ _ ha
  have hO2 : 0 ≤ Om 2 2 a := evp_Om_nonneg _ _ ha
  -- the three terms
  have hqD : |qSymH d (k + 3) p D T| ≤ Cq * (Cs * X) * (CT * wk) := by
    have h := ContinuousLinearMap.le_opNorm₂ (qSymH d (k + 3) p) D T
    rw [← Real.norm_eq_abs]
    refine h.trans ?_
    refine mul_le_mul (mul_le_mul hq hDb (norm_nonneg _) hCq0) hTb (norm_nonneg _) ?_
    positivity
  have hDqT : |Dq T T| ≤ Cdq * (B * (Om 2 2 a + Om 3 3 a)) * (CT * wk) * (CT * wk) := by
    have h' : ‖Dq T T‖ ≤ ‖Dq‖ * ‖T‖ * ‖T‖ := ContinuousLinearMap.le_opNorm₂ Dq T T
    rw [← Real.norm_eq_abs]
    refine h'.trans ?_
    refine mul_le_mul (mul_le_mul hDqb hTb (norm_nonneg _) (by positivity)) hTb (norm_nonneg _)
      (by positivity)
  have hqTT : |qSymH d (k + 3) p T T| ≤ Cq * (CT * wk) * (CT * wk) := by
    have h' : ‖qSymH d (k + 3) p T T‖ ≤ ‖qSymH d (k + 3) p‖ * ‖T‖ * ‖T‖ :=
      ContinuousLinearMap.le_opNorm₂ _ T T
    rw [← Real.norm_eq_abs]
    refine h'.trans ?_
    exact mul_le_mul (mul_le_mul hq hTb (norm_nonneg _) hCq0) hTb (norm_nonneg _) (by positivity)
  have hC3a := hC3 a ha
  have hC2a := hC2 a ha
  have hW : (Om 2 2 a + Om 3 3 a) * wk * wk ≤ (C2 + C3) * Ω := by
    have e : (Om 2 2 a + Om 3 3 a) * wk * wk = Om 2 2 a * wk * wk + Om 3 3 a * wk * wk := by ring
    rw [e]
    calc Om 2 2 a * wk * wk + Om 3 3 a * wk * wk ≤ C2 * Ω + C3 * Ω := add_le_add hC2a hC3a
      _ = (C2 + C3) * Ω := by ring
  have hSum : 0 ≤ ∑ m, Cm m := Finset.sum_nonneg fun m _ => hCm0 m
  -- term 1
  have t1 : |2 * qSymH d (k + 3) p D T * V| ≤
      2 * Cq * Cs * CT * Cv * (B * ∑ m, Cm m) * Ω := by
    calc |2 * qSymH d (k + 3) p D T * V| = 2 * |qSymH d (k + 3) p D T| * |V| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * (Cq * (Cs * X) * (CT * wk)) * Cv :=
          mul_le_mul (mul_le_mul_of_nonneg_left hqD (by norm_num)) hVb (abs_nonneg _)
            (by positivity)
      _ = 2 * Cq * Cs * CT * Cv * (X * wk) := by ring
      _ ≤ 2 * Cq * Cs * CT * Cv * ((B * ∑ m, Cm m) * Ω) :=
          mul_le_mul_of_nonneg_left hX (by positivity)
      _ = _ := by ring
  have t2 : |Dq T T * V| ≤ Cdq * B * CT * CT * Cv * (C2 + C3) * Ω := by
    calc |Dq T T * V| = |Dq T T| * |V| := abs_mul _ _
      _ ≤ (Cdq * (B * (Om 2 2 a + Om 3 3 a)) * (CT * wk) * (CT * wk)) * Cv :=
          mul_le_mul hDqT hVb (abs_nonneg _) (by positivity)
      _ = Cdq * B * CT * CT * Cv * ((Om 2 2 a + Om 3 3 a) * wk * wk) := by ring
      _ ≤ Cdq * B * CT * CT * Cv * ((C2 + C3) * Ω) :=
          mul_le_mul_of_nonneg_left hW (by positivity)
      _ = _ := by ring
  have t3 : |qSymH d (k + 3) p T T * DV| ≤ Cq * CT * CT * (Cdv * B) * (C2 + C3) * Ω := by
    calc |qSymH d (k + 3) p T T * DV| = |qSymH d (k + 3) p T T| * |DV| := abs_mul _ _
      _ ≤ (Cq * (CT * wk) * (CT * wk)) * (Cdv * (B * (Om 2 2 a + Om 3 3 a))) :=
          mul_le_mul hqTT hDVb (abs_nonneg _) (by positivity)
      _ = Cq * CT * CT * (Cdv * B) * ((Om 2 2 a + Om 3 3 a) * wk * wk) := by ring
      _ ≤ Cq * CT * CT * (Cdv * B) * ((C2 + C3) * Ω) :=
          mul_le_mul_of_nonneg_left hW (by positivity)
      _ = _ := by ring
  calc |2 * qSymH d (k + 3) p D T * V + Dq T T * V + qSymH d (k + 3) p T T * DV|
      ≤ |2 * qSymH d (k + 3) p D T * V| + |Dq T T * V| + |qSymH d (k + 3) p T T * DV| :=
        (abs_add_three _ _ _)
    _ ≤ _ := by linarith

/-- The jets of the time derivative are bounded by weight functions, uniformly on `A`. -/
theorem evpH_jet_const {d : AKData (Fin n ⊕ Fin n)}
    {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hd : IsAK d O) {A : Set (P n N)}
    (hA : AdmH O A) (k : ℕ) (hN : k + 7 ≤ N) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ A, ∀ m : ℕ, m ≤ k + 1 →
      ‖jetSym (potSymH d) m p‖ ≤ B * Om (1 + m) (1 + m) (aOf p) := by
  have hjet : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (m ≤ k + 1 → ∀ p ∈ A,
      ‖jetSym (potSymH d) m p‖ ≤ C * Om (1 + m) (1 + m) (aOf p)) := by
    intro m
    by_cases hm : m ≤ k + 1
    · obtain ⟨C, hC0, hC⟩ := evp_norm_le'
        (isSymbol_jetSym (isSymbol_potSymH hd hA (by omega : 4 ≤ N)) hA.hlow m (by omega))
      have e : max 1 1 + m = 1 + m := by omega
      rw [e] at hC
      exact ⟨C, hC0, fun _ => hC⟩
    · exact ⟨0, le_rfl, fun h => absurd h hm⟩
  choose Cj hCj0 hCj using hjet
  refine ⟨∑ m ∈ Finset.range (k + 2), Cj m, Finset.sum_nonneg fun m _ => hCj0 m,
    fun p hp m hm => ?_⟩
  refine (hCj m hm p hp).trans (mul_le_mul_of_nonneg_right ?_ (evp_Om_nonneg _ _ (aOf_nonneg p)))
  exact Finset.single_le_sum (f := Cj) (fun i _ => hCj0 i) (Finset.mem_range.2 (by omega))

/-- **Pointwise evolution of the energy density, variable metric.**  For Darboux data `d` on `O`, a compact
set `K ⊆ UH n O` of admissible low-order data and a bound `B₀` of the value slot, the time derivative of
`eSymH d k` along a `GraphEvolH` is, up to `C · Om (2k+3) (k+2)`, the top order term
`2 q_{g⁻¹}(D^{k+3}∂ₜφ + cTopH(D^{k+2}∂ₜφ), ∇^k C) √det g`. -/
theorem exists_const_dt_eSymH_sub_le {d : AKData (Fin n ⊕ Fin n)}
    {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hd : IsDarboux d O) (N k : ℕ) (hk : 1 ≤ k)
    (hN : k + 7 ≤ N) {K : Set (QH n)} (hK : IsCompact K) (hKU : K ⊆ UH n O) (B₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ) (T : Set ℝ) (Φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ),
      GraphEvolH d N K B₀ R T Φ → ∀ t ∈ T, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R,
        HasDerivAt (fun s : ℝ => eSymH d k (jp N (fun y => Φ (s, y)) x))
          (fderiv ℝ (eSymH (N := N) d k) (jp N (fun y => Φ (t, y)) x)
            ((0 : EuclideanSpace ℝ (Fin n)),
              fun m : Fin (N + 1) => jet (m : ℕ) (fun y => dt Φ (t, y)) x)) t ∧
        |fderiv ℝ (eSymH (N := N) d k) (jp N (fun y => Φ (t, y)) x)
            ((0 : EuclideanSpace ℝ (Fin n)),
              fun m : Fin (N + 1) => jet (m : ℕ) (fun y => dt Φ (t, y)) x)
          - 2 * qSymH d (k + 3) (jp N (fun y => Φ (t, y)) x)
              (jet (k + 3) (fun y => dt Φ (t, y)) x
                + cTopH d k (jp N (fun y => Φ (t, y)) x) (jet (k + 2) (fun y => dt Φ (t, y)) x))
              (tSymH d k (jp N (fun y => Φ (t, y)) x))
            * volSymH d (jp N (fun y => Φ (t, y)) x)|
          ≤ C * Om (2 * k + 3) (k + 2) (aJet (fun y => Φ (t, y)) x) := by
  have hdA := hd.toIsAK
  obtain ⟨A, hA, hsub⟩ := exists_admH_of_compact (N := N) hdA.isOpen hK hKU B₀
  obtain ⟨B, hB0, hB⟩ := evpH_jet_const hdA hA k hN
  obtain ⟨C, hC0, hC⟩ := evpH_core hd hA k hk hN B hB0
  refine ⟨C, hC0, fun R T Φ h t ht x hx => ⟨?_, ?_⟩⟩
  · exact hasDerivAt_symbol_slice (isSymbol_eSymH hdA hA k (by omega))
      (h.isOpen.prod isOpen_univ) h.smooth ⟨ht, Set.mem_univ _⟩ (hsub (h.adm t ht x hx))
  · have hp := hsub (h.adm t ht x hx)
    have hζ : ∀ m : Fin (N + 1), (m : ℕ) ≤ k + 1 →
        ‖(fun m : Fin (N + 1) => jet (m : ℕ) (fun y => dt Φ (t, y)) x) m‖ ≤
          B * Om (1 + (m : ℕ)) (1 + (m : ℕ)) (aOf (jp N (fun y => Φ (t, y)) x)) := by
      intro m hm
      show ‖jet (m : ℕ) (fun y => dt Φ (t, y)) x‖ ≤ _
      rw [h.jet_dt_eq hdA hK hKU ht hx (m : ℕ) (by omega)]
      exact hB _ hp (m : ℕ) hm
    have key := hC _ hp _ hζ
    have e : Om (2 * k + 3) (k + 2) (aOf (jp N (fun y => Φ (t, y)) x)) =
        Om (2 * k + 3) (k + 2) (aJet (fun y => Φ (t, y)) x) := by
      refine evp_Om_congr fun j hj1 hj2 => ?_
      have hj : j ≤ k + 2 := hj2.trans ((min_le_right _ _))
      rw [aOf_jp, if_pos (by omega)]
      rfl
    rw [e] at key
    exact key

/-- info: 'CWFlow.AK.GraphEvolH.jet_dt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms GraphEvolH.jet_dt_eq

/-- info: 'CWFlow.AK.fderiv_eSymH_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fderiv_eSymH_split

/-- info: 'CWFlow.AK.evpH_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms evpH_core

/-- info: 'CWFlow.AK.exists_const_dt_eSymH_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_const_dt_eSymH_sub_le

end CWFlow.AK
