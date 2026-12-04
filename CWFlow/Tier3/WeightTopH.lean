import CWFlow.Tier3.JetOfSymbolH
import CWFlow.Extension.WeightTop

/-!
# The weight tensor `√det g · ♯(∇^k C)` and the top part of its second derivative, variable metric (P14e, part 2)

The variable-metric version of `Extension/EvolWeights.lean` and `Extension/WeightTop.lean`:

* `wCoefH d m q = √det g(q) • ♯_{g(q)⁻¹}` for `q ∈ QH n`; `wSymH d k = wCoefH (lowH p) (tSymH d k p)`;
* `qSymH_mul_vol_eq`: `q_{g⁻¹}(S, ∇^k C) √det g = Σ_I S_I (wSymH d k)_I`;
* `isSymbol_wSymH`, `isSymbol_Dz_wSymH`, `isSymbol_Dz_Dz_wSymH` (weights `k, k+1, k+2`);
* `wTopH d k p`: the coefficient applied to the `(k+5)`-jet slot, and
  `isSymbol_Dz_Dz_wSymH_sub`: `Dz (Dz (wSymH d k)) − wTopH d k` is a symbol of weight `k+1`.
-/

set_option linter.unusedSectionVars false

open scoped ContDiff

namespace CWFlow.AK

open CWFlow.Extension

variable {n N : ℕ} {d : AKData (Fin n ⊕ Fin n)} {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}
  {A : Set (P n N)}

/-! ### Part 1: the weight coefficient -/

/-- `√det g(q) · ♯_{g(q)⁻¹}`. -/
noncomputable def wCoefH (d : AKData (Fin n ⊕ Fin n)) (m : ℕ) (q : QH n) : Z n m →L[ℝ] Z n m :=
  volQ d q • sharp (ginvQ d q)

theorem cdOn_wCoefH (hd : IsAK d O) (m : ℕ) : ContDiffOn ℝ ∞ (wCoefH (n := n) d m) (UH n O) :=
  (cdOn_volQ hd).smul (contDiff_sharp.comp_contDiffOn (cdOn_ginvQ hd))

theorem wCoefH_embH_prH (d : AKData (Fin n ⊕ Fin n)) (m : ℕ) (q : QH n) :
    wCoefH d m (embH (prH q)) = wCoefH d m q := rfl

/-- The weight coefficient as a function on jet space. -/
noncomputable def wtcH (d : AKData (Fin n ⊕ Fin n)) (m : ℕ) (q : P n N) : Z n m →L[ℝ] Z n m :=
  wCoefH d m (lowH q)

/-- The weight tensor `√det g · ♯(∇^k C)` on jet space. -/
noncomputable def wSymH (d : AKData (Fin n ⊕ Fin n)) (k : ℕ) (p : P n N) : Z n (k + 3) :=
  wtcH d (k + 3) p (tSymH d k p)

theorem wSymH_eq (d : AKData (Fin n ⊕ Fin n)) (k : ℕ) (p : P n N) :
    wSymH d k p = volSymH d p • sharp (ginvSymH d p) (tSymH d k p) := rfl

/-- The density pairing in terms of the weight tensor. -/
theorem qSymH_mul_vol_eq (d : AKData (Fin n ⊕ Fin n)) (k : ℕ) (p : P n N) (S : Z n (k + 3)) :
    qSymH d (k + 3) p S (tSymH d k p) * volSymH d p =
      ∑ I : Fin (k + 3) → Fin n, S I * wSymH d k p I := by
  unfold qSymH
  rw [gForm_apply, gInner_eq_sum_sharp, Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [wSymH_eq, PiLp.smul_apply, smul_eq_mul]
  ring

theorem isSymbol_wtcH (hd : IsAK d O) (h : AdmH O A) (m : ℕ) :
    IsSymbol A 0 0 (wtcH d m : P n N → Z n m →L[ℝ] Z n m) :=
  h.symbol hd.isOpen (cdOn_wCoefH hd m)

theorem isSymbol_totalD_wtcH (hd : IsAK d O) (h : AdmH O A) (m : ℕ) :
    IsSymbol A 0 0 (totalD (wtcH d m : P n N → Z n m →L[ℝ] Z n m)) :=
  isSymbol_totalD_lowH hd h (cdOn_wCoefH hd m) (fun q => wCoefH_embH_prH d m q)

theorem isSymbol_wSymH (hd : IsAK d O) (h : AdmH O A) (k : ℕ) (hN : k + 3 ≤ N) :
    IsSymbol A k k (wSymH d k : P n N → Z n (k + 3)) := by
  have hc := isSymbol_wtcH hd h (k + 3)
  have ht := isSymbol_tSymH hd h k hN
  have h1 := IsSymbol.bilin
    (ContinuousLinearMap.apply ℝ (Z n (k + 3)) :
      Z n (k + 3) →L[ℝ] (Z n (k + 3) →L[ℝ] Z n (k + 3)) →L[ℝ] Z n (k + 3)).flip hc ht
  have h2 := h1.mono (w' := k) (ℓ' := k) (by omega) (by simp)
  exact h2.congr fun p _ => rfl

theorem isSymbol_Dz_wSymH (hd : IsAK d O) (h : AdmH O A) (k : ℕ) (hN : k + 4 ≤ N) :
    IsSymbol A (k + 1) (k + 1) (Dz (wSymH d k : P n N → Z n (k + 3))) := by
  have := (isSymbol_wSymH hd h k (by omega)).Dz (by omega) h.hlow
  exact this.mono (le_refl _) (by simp)

theorem isSymbol_Dz_Dz_wSymH (hd : IsAK d O) (h : AdmH O A) (k : ℕ) (hN : k + 5 ≤ N) :
    IsSymbol A (k + 2) (k + 2) (Dz (Dz (wSymH d k : P n N → Z n (k + 3)))) := by
  have := (isSymbol_Dz_wSymH hd h k (by omega)).Dz (by omega) h.hlow
  exact this.mono (le_refl _) (by simp)

theorem isSymbol_wSymH_apply (hd : IsAK d O) (h : AdmH O A) (k : ℕ) (hN : k + 3 ≤ N)
    (I : Fin (k + 3) → Fin n) : IsSymbol A k k (fun p : P n N => wSymH d k p I) :=
  (isSymbol_wSymH hd h k hN).clm_comp (PiLp.proj 2 (fun _ : Fin (k + 3) → Fin n => ℝ) I)

/-! ### Part 2: lower order parts of `Dz` of `sSymH` -/

theorem Dz_sSymH_zero_eq (hd : IsDarboux d O) (h : AdmH O A) {p : P n N} (hp : p ∈ A) :
    Dz (sSymH d 0 : P n N → Z n 3) p = Dz (fSymH d : P n N → Z n 3) p :=
  Dz_congr_eventually
    (Filter.eventuallyEq_of_mem (h.isOpen.mem_nhds hp) fun q hq => sSymH_zero_eq hd h hq)

theorem wt_isSymbol_sSymH (hd : IsDarboux d O) (h : AdmH O A) (k : ℕ) (hN : k + 3 ≤ N) :
    IsSymbol A k k (sSymH d k : P n N → Z n (k + 3)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact isSymbol_sSymH_zero hd h
  · exact (isSymbol_sSymH hd h k hk hN).mono (by omega) (by omega)

theorem wt_isSymbol_Dz_sSymH (hd : IsDarboux d O) (h : AdmH O A) (k : ℕ) (hN : k + 4 ≤ N) :
    IsSymbol A (k + 1) (k + 1) (Dz (sSymH d k : P n N → Z n (k + 3))) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h1 : IsSymbol A 0 0 (Dz (fSymH d : P n N → Z n 3)) :=
      (isSymbol_totalD_fSymH hd.toIsAK h).clm_comp curryZ
    exact (h1.mono (w' := 1) (ℓ' := 1) (by omega) (by omega)).congr
      fun p hp => Dz_sSymH_zero_eq hd h hp
  · have := isSymbol_sSymH hd h k hk (by omega)
    exact (this.Dz (by omega) h.hlow).mono (by omega) (by omega)

theorem wt_isSymbol_Dz_Dz_sSymH (hd : IsDarboux d O) (h : AdmH O A) (k : ℕ) (hN : k + 5 ≤ N) :
    IsSymbol A (k + 1) (k + 1) (Dz (Dz (sSymH d k : P n N → Z n (k + 3)))) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h1 : IsSymbol A 0 0 (Dz (fSymH d : P n N → Z n 3)) :=
      (isSymbol_totalD_fSymH hd.toIsAK h).clm_comp curryZ
    have h2 := (h1.Dz (by omega) h.hlow).mono (w' := 1) (ℓ' := 1) (by omega) (by omega)
    refine h2.congr fun p hp => ?_
    exact Dz_congr_eventually
      (Filter.eventuallyEq_of_mem (h.isOpen.mem_nhds hp) fun q hq => Dz_sSymH_zero_eq hd h hq)
  · have h0 := isSymbol_sSymH hd h k hk (by omega)
    have h1 := h0.Dz (by omega) h.hlow
    have h2 := h1.Dz (by omega) h.hlow
    refine h2.mono ?_ ?_ <;> omega

theorem wt_Dz_Dz_tSymH (hd : IsDarboux d O) (h : AdmH O A) (k : ℕ) (hN : k + 5 ≤ N) {p : P n N}
    (hp : p ∈ A) :
    Dz (Dz (tSymH d k : P n N → Z n (k + 3))) p =
      Dz (Dz (sSymH d k : P n N → Z n (k + 3))) p + slotN (k + 3 + 1 + 1) p := by
  have hS := wt_isSymbol_sSymH hd h k (by omega)
  have eT : (tSymH d k : P n N → Z n (k + 3)) = fun q => sSymH d k q + slotN (k + 3) q := by
    funext q
    simp [sSymH]
  have eDT : Dz (tSymH d k : P n N → Z n (k + 3)) =ᶠ[nhds p]
      fun q => Dz (sSymH d k : P n N → Z n (k + 3)) q + slotN (k + 3 + 1) q := by
    refine Filter.eventuallyEq_of_mem (h.isOpen.mem_nhds hp) fun q hq => ?_
    have hadd := Dz_add (wt_diff hS hq) (slotN (n := n) (N := N) (k + 3)).differentiableAt
    rw [Dz_slotN (n := n) (k + 3) (by omega)] at hadd
    rw [eT]
    exact hadd
  rw [Dz_congr_of_eventuallyEq eDT]
  have hadd := Dz_add (wt_diff (wt_isSymbol_Dz_sSymH hd h k (by omega)) hp)
    (slotN (n := n) (N := N) (k + 3 + 1)).differentiableAt
  rw [Dz_slotN (n := n) (k + 3 + 1) (by omega)] at hadd
  exact hadd

/-! ### Part 3: the top part of `Dz (Dz (wSymH k))` -/

/-- The weight coefficient applied, in the last `k+3` indices, to the `(k+5)`-jet coordinate. -/
noncomputable def wTopH (d : AKData (Fin n ⊕ Fin n)) (k : ℕ) (p : P n N) : Z n (k + 3 + 1 + 1) :=
  liftTail (liftTail (wtcH d (k + 3) p)) (slotN (k + 3 + 1 + 1) p)

theorem isSymbol_Dz_Dz_wSymH_sub (hd : IsDarboux d O) (h : AdmH O A) (k : ℕ) (hN : k + 5 ≤ N) :
    IsSymbol A (k + 1) (k + 1) (fun p => Dz (Dz (wSymH d k : P n N → Z n (k + 3))) p - wTopH d k p) := by
  have hA := h.isOpen
  have hlow := h.hlow
  have hdK := hd.toIsAK
  have hc0 : IsSymbol A 0 0 (wtcH (N := N) d (k + 3)) := isSymbol_wtcH hdK h (k + 3)
  have hdc : IsSymbol A 0 0 (totalD (wtcH (N := N) d (k + 3))) := isSymbol_totalD_wtcH hdK h (k + 3)
  have hcd : ∀ q ∈ A, DifferentiableAt ℝ (wtcH (N := N) d (k + 3)) q := fun q hq => wt_diff hc0 hq
  have hT : IsSymbol A k k (tSymH d k : P n N → Z n (k + 3)) := isSymbol_tSymH hdK h k (by omega)
  have hDT : IsSymbol A (k + 1) (k + 1) (Dz (tSymH d k : P n N → Z n (k + 3))) :=
    (hT.Dz (by omega) hlow).mono le_rfl (by omega)
  let E1 : P n N → Z n (k + 3 + 1) := fun p =>
    wt_pair (ContinuousLinearMap.id ℝ _) (totalD (wtcH d (k + 3)) p) (tSymH d k p)
  let E2 : P n N → Z n (k + 3 + 1 + 1) := fun p =>
    wt_pair liftTailL (totalD (wtcH d (k + 3)) p) (Dz (tSymH d k) p)
  have hE1 : IsSymbol A k k E1 :=
    (wt_isSymbol_pair hA (ContinuousLinearMap.id ℝ _) hdc hT).mono (by omega) (by omega)
  have hE2 : IsSymbol A (k + 1) (k + 1) E2 :=
    (wt_isSymbol_pair hA liftTailL hdc hDT).mono (by omega) (by omega)
  have hDE1 : IsSymbol A (k + 1) (k + 1) (Dz E1) :=
    (hE1.Dz (by omega) hlow).mono le_rfl (by omega)
  have hG : IsSymbol A (k + 1) (k + 1)
      (fun q => liftTail (wtcH d (k + 3) q) (Dz (tSymH d k) q)) := by
    have h1 := IsSymbol.bilin
      ((ContinuousLinearMap.apply ℝ (Z n (k + 3 + 1))).flip) (hc0.clm_comp liftTailL) hDT
    rw [zero_add] at h1
    exact (h1.mono le_rfl (by omega)).congr fun p _ => rfl
  have hLL : IsSymbol A 0 0 (fun q => liftTail (liftTail (wtcH (N := N) d (k + 3) q))) :=
    (hc0.clm_comp liftTailL).clm_comp liftTailL
  have hR1 : IsSymbol A (k + 1) (k + 1)
      (fun p => liftTail (liftTail (wtcH d (k + 3) p)) (Dz (Dz (sSymH d k)) p)) := by
    have h1 := IsSymbol.bilin
      ((ContinuousLinearMap.apply ℝ (Z n (k + 3 + 1 + 1))).flip) hLL
      (wt_isSymbol_Dz_Dz_sSymH hd h k hN)
    rw [zero_add] at h1
    exact (h1.mono le_rfl (by omega)).congr fun p _ => rfl
  have hR := (hR1.add hE2).add hDE1
  refine hR.congr fun p hp => ?_
  have hW1 : ∀ q ∈ A, Dz (wSymH d k : P n N → Z n (k + 3)) q =
      liftTail (wtcH d (k + 3) q) (Dz (tSymH d k) q) + E1 q := by
    intro q hq
    ext J
    exact Dz_clm_apply (𝔠 := wtcH (N := N) d (k + 3)) (𝔗 := tSymH d k) (hcd q hq)
      (wt_diff hT hq) J
  have hev : Dz (wSymH d k : P n N → Z n (k + 3)) =ᶠ[nhds p]
      fun q => liftTail (wtcH d (k + 3) q) (Dz (tSymH d k) q) + E1 q :=
    Filter.eventuallyEq_of_mem (hA.mem_nhds hp) hW1
  have hA1 := Dz_congr_of_eventuallyEq hev
  have hA2 := Dz_add (wt_diff hG hp) (wt_diff hE1 hp)
  have hc' : DifferentiableAt ℝ (fun q : P n N => liftTail (wtcH d (k + 3) q)) p := by
    have h1 : DifferentiableAt ℝ (⇑(liftTailL (n := n) (m := k + 3))) (wtcH d (k + 3) p) :=
      ContinuousLinearMap.differentiableAt _
    exact h1.comp p (hcd p hp)
  have hTotal : ∀ e : EuclideanSpace ℝ (Fin n),
      totalD (fun q : P n N => liftTail (wtcH d (k + 3) q)) p e =
        liftTailL (totalD (wtcH d (k + 3)) p e) := by
    intro e
    have := totalD_clm_comp (𝔭 := wtcH (N := N) d (k + 3)) liftTailL (hcd p hp)
    exact congrArg (fun L => L e) this
  have hA3 : Dz (fun q => liftTail (wtcH d (k + 3) q) (Dz (tSymH d k) q)) p =
      liftTail (liftTail (wtcH d (k + 3) p)) (Dz (Dz (tSymH d k)) p) + E2 p := by
    ext J
    have := Dz_clm_apply (𝔠 := fun q : P n N => liftTail (wtcH d (k + 3) q))
      (𝔗 := Dz (tSymH d k : P n N → Z n (k + 3))) hc' (wt_diff hDT hp) J
    rw [this, hTotal]
    rfl
  have hA4 := wt_Dz_Dz_tSymH hd h k hN hp
  have hw : wTopH d k p = liftTail (liftTail (wtcH d (k + 3) p)) (slotN (k + 3 + 1 + 1) p) := rfl
  rw [hA1, hA2, hA3, hA4, map_add, hw]
  abel

theorem isSymbol_wTopH (hd : IsAK d O) (h : AdmH O A) (k : ℕ) (hN : k + 3 ≤ N) :
    IsSymbol A (k + 2) (k + 2) (wTopH d k : P n N → Z n (k + 3 + 1 + 1)) := by
  have hc0 : IsSymbol A 0 0 (wtcH (N := N) d (k + 3)) := isSymbol_wtcH hd h (k + 3)
  have hLL : IsSymbol A 0 0 (fun q => liftTail (liftTail (wtcH (N := N) d (k + 3) q))) :=
    (hc0.clm_comp liftTailL).clm_comp liftTailL
  have hs := isSymbol_slotN (n := n) h.isOpen (k + 3 + 1 + 1) (by omega)
  have h1 := IsSymbol.bilin
    ((ContinuousLinearMap.apply ℝ (Z n (k + 3 + 1 + 1))).flip) hLL hs
  rw [zero_add] at h1
  exact (h1.mono (by omega) (by omega)).congr fun p _ => rfl

/-- info: 'CWFlow.AK.isSymbol_Dz_Dz_wSymH_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isSymbol_Dz_Dz_wSymH_sub

end CWFlow.AK
