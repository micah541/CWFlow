import CWFlow.Extension.SymbolLow

/-!
# Symbols with a base point (P14c1, part 1)

Tier 1's jet space `P n N = ℝⁿ × J n N` already contains the base point `x` (the slot `none`, weight `0`).
For the graph `(x, Dφ(x)) ∈ 𝕎` in a chart with variable `h(w)`, `J(w)` the coefficients are functions of
`(x, ζ₁, ζ₂, ζ₃)`; we package these as `lowH p ∈ QH n = ℝⁿ × Z₁ × Z₂ × Z₃`.

* `isSymbol_compH`: a function `c (lowH p)` with `c` smooth only on an open set `U ⊆ QH n` is a symbol of
  weight `0` on `A` as soon as `lowH '' A` lies in a compact subset of `U` (replacement of tier 1's
  `isSymbol_comp_low`, where `c` was globally smooth and `low23 '' A` bounded).
* `isSymbol_totalD_compH`: the total derivative of `c (pr (lowH p))`, `c` a function of `(x, ζ₁, ζ₂)` only, is a
  symbol of weight `0` (replacement of `isSymbol_totalD_comp_low2`).
-/

open scoped ContDiff

namespace CWFlow.Extension

variable {n N : ℕ}

/-- The low-order data `(x, ζ₁, ζ₂, ζ₃)`. -/
abbrev QH (n : ℕ) : Type := EuclideanSpace ℝ (Fin n) × (Z n 1 × Z n 2 × Z n 3)

/-- The data `(x, ζ₁, ζ₂)`. -/
abbrev Q2H (n : ℕ) : Type := EuclideanSpace ℝ (Fin n) × (Z n 1 × Z n 2)

/-- `p ↦ (x, ζ₁, ζ₂, ζ₃)` (a missing slot is `0`). -/
noncomputable def lowH : P n N →L[ℝ] QH n :=
  (ContinuousLinearMap.fst ℝ _ _).prod ((slotOrZero N 1).prod low23)

/-- `(x, ζ₁, ζ₂, ζ₃) ↦ (x, ζ₁, ζ₂)`. -/
noncomputable def prH : QH n →L[ℝ] Q2H n :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
        (ContinuousLinearMap.snd ℝ _ _))))

theorem lowH_apply (p : P n N) :
    lowH p = (p.1, (slotOrZero N 1 p, low23 p)) := rfl

theorem prH_apply (q : QH n) : prH q = (q.1, (q.2.1, q.2.2.1)) := rfl

theorem slotOrZero_high (m : ℕ) (δ : P n N)
    (hδ : δ.1 = 0 ∧ ∀ m : Fin (N + 1), (m : ℕ) ≤ 3 → δ.2 m = 0) (hm : m ≤ 3) :
    slotOrZero (n := n) N m δ = 0 := by
  unfold slotOrZero
  by_cases h : m < N + 1
  · rw [dif_pos h, slotProjL_apply]
    exact hδ.2 ⟨m, h⟩ hm
  · rw [dif_neg h]; rfl

theorem lowH_high (δ : P n N)
    (hδ : δ.1 = 0 ∧ ∀ m : Fin (N + 1), (m : ℕ) ≤ 3 → δ.2 m = 0) : lowH δ = 0 := by
  rw [lowH_apply]
  refine Prod.ext hδ.1 (Prod.ext ?_ (low23_high δ hδ))
  exact slotOrZero_high 1 δ hδ (by norm_num)

theorem slotOrZero_shift (m : ℕ) (e x : EuclideanSpace ℝ (Fin n)) (ζ : J n N) :
    slotOrZero (n := n) N m ((e, shift e ζ) : P n N) =
      contract e (slotOrZero (n := n) N (m + 1) ((x, ζ) : P n N)) := by
  by_cases h : m + 1 < N + 1
  · have hm : m < N + 1 := by omega
    have e1 : slotOrZero (n := n) N m ((e, shift e ζ) : P n N) = shift e ζ ⟨m, hm⟩ := by
      unfold slotOrZero; rw [dif_pos hm]; rfl
    have e2 : slotOrZero (n := n) N (m + 1) ((x, ζ) : P n N) = ζ ⟨m + 1, h⟩ := by
      unfold slotOrZero; rw [dif_pos h]; rfl
    rw [e1, e2]
    unfold shift
    rw [dif_pos h]
  · have e2 : slotOrZero (n := n) N (m + 1) ((x, ζ) : P n N) = 0 := by
      unfold slotOrZero; rw [dif_neg h]; rfl
    rw [e2, map_zero]
    by_cases hm : m < N + 1
    · have e1 : slotOrZero (n := n) N m ((e, shift e ζ) : P n N) = shift e ζ ⟨m, hm⟩ := by
        unfold slotOrZero; rw [dif_pos hm]; rfl
      rw [e1]
      unfold shift
      rw [dif_neg h]
    · unfold slotOrZero; rw [dif_neg hm]; rfl

/-- Composition of a function that is smooth only on an open set of `QH n` with `lowH`. -/
theorem isSymbol_compH {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : Set (P n N)} (hA : IsOpen A) {U : Set (QH n)} (hU : IsOpen U) {K : Set (QH n)}
    (hK : IsCompact K) (hKU : K ⊆ U) (hAK : lowH '' A ⊆ K) {c : QH n → W}
    (hc : ContDiffOn ℝ ∞ c U) : IsSymbol A 0 0 (fun p : P n N => c (lowH p)) := by
  have hmaps : Set.MapsTo (lowH : P n N →L[ℝ] QH n) A U := fun p hp => hKU (hAK ⟨p, hp, rfl⟩)
  have hcπ : ContDiffOn ℝ ∞ (fun p : P n N => c (lowH p)) A :=
    hc.comp (lowH : P n N →L[ℝ] QH n).contDiff.contDiffOn hmaps
  have key : ∀ (r : ℕ) (p : P n N), p ∈ A → iteratedFDeriv ℝ r (fun p => c (lowH p)) p =
      (iteratedFDeriv ℝ r c (lowH p)).compContinuousLinearMap fun _ => (lowH : P n N →L[ℝ] QH n) := by
    intro r p hp
    have h1 := (lowH : P n N →L[ℝ] QH n).iteratedFDerivWithin_comp_right (f := c) (s := U) (n := ∞)
      hc hU.uniqueDiffOn (hU.preimage lowH.continuous).uniqueDiffOn (hmaps hp)
      (i := r) (by exact_mod_cast le_top)
    rw [iteratedFDerivWithin_of_isOpen r hU (hmaps hp)] at h1
    have h2 : iteratedFDerivWithin ℝ r (c ∘ lowH) (⇑lowH ⁻¹' U) p = iteratedFDeriv ℝ r (c ∘ lowH) p :=
      iteratedFDerivWithin_of_isOpen r (hU.preimage lowH.continuous) (hmaps hp)
    rw [h2] at h1
    exact h1
  refine isSymbol_of_low hA hcπ (fun r => ?_) (fun r p hp δ hδ => ?_)
  · have hcont : ContinuousOn (iteratedFDeriv ℝ r c) U :=
      (hc.continuousOn_iteratedFDerivWithin (m := r) (by exact_mod_cast le_top)
        hU.uniqueDiffOn).congr (iteratedFDerivWithin_of_isOpen r hU).symm
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hcont.mono hKU)
    refine ⟨M * ‖(lowH : P n N →L[ℝ] QH n)‖ ^ r, fun p hp => ?_⟩
    rw [key r p hp]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (hM _ (hAK ⟨p, hp, rfl⟩)) (by positivity)
  · obtain ⟨i, hi1, hi2⟩ := hδ
    rw [key r p hp]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    exact ContinuousMultilinearMap.map_coord_zero _ i (lowH_high _ ⟨hi1, hi2⟩)

/-- The map `(ζ₂, ζ₃) ↦ (e ↦ (e, e ⌟ ζ₂, e ⌟ ζ₃))`, with values in `𝔼 →L Q2H n` (affine). -/
noncomputable def PsiH (n : ℕ) (ζ : Z n 2 × Z n 3) : EuclideanSpace ℝ (Fin n) →L[ℝ] Q2H n :=
  (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (Z n 1 × Z n 2)) +
  (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (Z n 1) (Q2H n)
    ((ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (Z n 1 × Z n 2)).comp
      (ContinuousLinearMap.inl ℝ (Z n 1) (Z n 2)))) (contractFlip n 1 ζ.1) +
  (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (Z n 2) (Q2H n)
    ((ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (Z n 1 × Z n 2)).comp
      (ContinuousLinearMap.inr ℝ (Z n 1) (Z n 2)))) (contractFlip n 2 ζ.2)

theorem PsiH_apply (ζ : Z n 2 × Z n 3) (e : EuclideanSpace ℝ (Fin n)) :
    PsiH n ζ e = (e, (contract e ζ.1, contract e ζ.2)) := by
  simp [PsiH, contractFlip_apply]

theorem contDiff_PsiH : ContDiff ℝ ∞ (PsiH n) := by
  unfold PsiH
  refine (contDiff_const.add ?_).add ?_
  · exact (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (Z n 1) (Q2H n)
      ((ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (Z n 1 × Z n 2)).comp
        (ContinuousLinearMap.inl ℝ (Z n 1) (Z n 2)))).contDiff.comp
      ((contractFlip n 1).contDiff.comp contDiff_fst)
  · exact (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (Z n 2) (Q2H n)
      ((ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (Z n 1 × Z n 2)).comp
        (ContinuousLinearMap.inr ℝ (Z n 1) (Z n 2)))).contDiff.comp
      ((contractFlip n 2).contDiff.comp contDiff_snd)

theorem prH_lowH_shift (p : P n N) (e : EuclideanSpace ℝ (Fin n)) :
    prH (lowH ((e, shift e p.2) : P n N)) = PsiH n (low23 p) e := by
  rw [PsiH_apply, prH_apply, lowH_apply]
  have h1 := slotOrZero_shift (n := n) (N := N) 1 e p.1 p.2
  have h2 := slotOrZero_shift (n := n) (N := N) 2 e p.1 p.2
  have h3 : (low23 p).1 = slotOrZero (n := n) N 2 p := rfl
  have h4 : (low23 p).2 = slotOrZero (n := n) N 3 p := rfl
  have h5 : (low23 ((e, shift e p.2) : P n N)).1 = slotOrZero (n := n) N 2 ((e, shift e p.2) : P n N) := rfl
  simp only [h5, h1, h2, h3, h4]

/-- The total derivative of a function of `(x, ζ₁, ζ₂)` is a symbol of weight `0`. -/
theorem isSymbol_totalD_compH {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : Set (P n N)} (hA : IsOpen A) {U2 : Set (Q2H n)} (hU2 : IsOpen U2) {K : Set (QH n)}
    (hK : IsCompact K) (hKU : ∀ q ∈ K, prH q ∈ U2) (hAK : lowH '' A ⊆ K) {c : Q2H n → W}
    (hc : ContDiffOn ℝ ∞ c U2) :
    IsSymbol A 0 0 (totalD (fun p : P n N => c (prH (lowH p)))) := by
  let ct : QH n → (EuclideanSpace ℝ (Fin n) →L[ℝ] W) := fun q =>
    (fderiv ℝ c (prH q)).comp (PsiH n q.2.2)
  have hU : IsOpen (prH ⁻¹' U2 : Set (QH n)) := hU2.preimage prH.continuous
  have hct : ContDiffOn ℝ ∞ ct (prH ⁻¹' U2) := by
    have h1 : ContDiffOn ℝ ∞ (fun q : QH n => fderiv ℝ c (prH q)) (prH ⁻¹' U2) :=
      (hc.fderiv_of_isOpen hU2 (m := ∞) (by simp)).comp prH.contDiff.contDiffOn
        (fun q hq => hq)
    have h2 : ContDiff ℝ ∞ (fun q : QH n => PsiH n q.2.2) :=
      contDiff_PsiH.comp (contDiff_snd.comp contDiff_snd)
    exact (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (Q2H n) W).isBoundedBilinearMap.contDiff.comp_contDiffOn
      (h1.prodMk h2.contDiffOn)
  have := isSymbol_compH hA hU hK (fun q hq => hKU q hq) hAK hct
  refine this.congr fun p hp => ?_
  have hpU : prH (lowH p) ∈ U2 := hKU _ (hAK ⟨p, hp, rfl⟩)
  have hd : DifferentiableAt ℝ c (prH (lowH p)) :=
    (hc.contDiffAt (hU2.mem_nhds hpU)).differentiableAt (by simp)
  ext e
  rw [totalD_apply]
  have hL : (fun p : P n N => c (prH (lowH p))) = c ∘ ⇑(prH.comp (lowH : P n N →L[ℝ] QH n)) := rfl
  rw [hL, fderiv_comp p (by exact hd) (ContinuousLinearMap.differentiableAt _),
    ContinuousLinearMap.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  rw [prH_lowH_shift]
  rfl

/-- info: 'CWFlow.Extension.isSymbol_compH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isSymbol_compH

/-- info: 'CWFlow.Extension.isSymbol_totalD_compH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isSymbol_totalD_compH

end CWFlow.Extension
