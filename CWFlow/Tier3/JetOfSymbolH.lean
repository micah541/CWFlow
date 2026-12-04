import CWFlow.Tier3.EvolPointwiseH
import CWFlow.Extension.JetOfSymbol
import CWFlow.Extension.WeightTop

/-!
# Top order part of the jets of the potential, variable metric (P14e, part 1)

The variable-metric version of the `topPot`/`rPot` part of `Extension/JetOfSymbol.lean`:

* `isSymbol_totalD_lowH`: the total derivative of a function of `lowH` that does not involve `ζ₃`
  is a symbol of weight `0`;
* `ggH`, `topPotH d m p = −Σ g^{cd}g^{ab} ζ_{m+4}(I, d, a, b, c)`, `rPotH` (its derivative defect);
* `Dz_topPotH_sub`, `isSymbol_topPotH`, `isSymbol_rPotH`, `isSymbol_totalD_ggH`;
* `isSymbol_jetSym_potSymH_sub`: `jetSym (potSymH d) m − topPotH d m` is a symbol of weight `m`.
-/

set_option linter.unusedSectionVars false

open scoped ContDiff

namespace CWFlow.AK

open CWFlow.Extension

variable {n N : ℕ} {d : AKData (Fin n ⊕ Fin n)} {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}
  {A : Set (P n N)}

/-- The total derivative of a function of `lowH` not involving `ζ₃` is a symbol of weight `0`. -/
theorem isSymbol_totalD_lowH {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hd : IsAK d O) (h : AdmH O A) {c : QH n → W} (hc : ContDiffOn ℝ ∞ c (UH n O))
    (hc3 : ∀ q : QH n, c (embH (prH q)) = c q) :
    IsSymbol A 0 0 (totalD (fun p : P n N => c (lowH p))) := by
  obtain ⟨K, hK, hKU, hAK⟩ := h.compact
  have h1 := isSymbol_totalD_compH h.isOpen (isOpen_U2H hd.isOpen) hK
    (fun q hq => (hKU hq : wPt q ∈ O)) hAK (c := fun r : Q2H n => c (embH r))
    (hc.comp contDiff_embH.contDiffOn (fun _ hr => hr))
  have e : (fun p : P n N => c (embH (prH (lowH p)))) = fun p : P n N => c (lowH p) :=
    funext fun p => hc3 _
  rw [e] at h1
  exact h1

/-- `g^{cd} g^{ab}` on jet space. -/
@[reducible] noncomputable def ggH (d : AKData (Fin n ⊕ Fin n)) (a b c e : Fin n) (q : P n N) : ℝ :=
  ginvSymH d q ![c, e] * ginvSymH d q ![a, b]

theorem ginvQ_embH_prH (d : AKData (Fin n ⊕ Fin n)) (q : QH n) :
    ginvQ d (embH (prH q)) = ginvQ d q := rfl

theorem volQ_embH_prH (d : AKData (Fin n ⊕ Fin n)) (q : QH n) :
    volQ d (embH (prH q)) = volQ d q := rfl

theorem isSymbol_ggH (hd : IsAK d O) (h : AdmH O A) (a b c e : Fin n) :
    IsSymbol A 0 0 (ggH d a b c e : P n N → ℝ) := by
  have hG := isSymbol_ginvSymH hd h
  have hg : ∀ c e : Fin n, IsSymbol A 0 0 (fun p : P n N => ginvSymH d p ![c, e]) :=
    fun c e => hG.clm_comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 → Fin n => ℝ) ![c, e])
  exact ((hg c e).mul (hg a b)).mono (by omega) (by omega)

theorem isSymbol_totalD_ggH (hd : IsAK d O) (h : AdmH O A) (a b c e f : Fin n) :
    IsSymbol A 0 0 (fun p : P n N => totalD (ggH d a b c e) p (EuclideanSpace.single f 1)) := by
  have hcd : ContDiffOn ℝ ∞ (fun q : QH n => ginvQ d q ![c, e] * ginvQ d q ![a, b]) (UH n O) := by
    have h1 : ∀ c e : Fin n, ContDiffOn ℝ ∞ (fun q : QH n => ginvQ d q ![c, e]) (UH n O) :=
      fun c e => (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 → Fin n => ℝ) ![c, e]).contDiff.comp_contDiffOn
        (cdOn_ginvQ hd)
    exact (h1 c e).mul (h1 a b)
  have := (isSymbol_totalD_lowH hd h hcd (fun q => by rw [ginvQ_embH_prH])).clm_comp
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single f (1 : ℝ) :
      EuclideanSpace ℝ (Fin n)))
  exact this.congr fun p _ => rfl

/-- `−Σ g^{cd} g^{ab} ζ_{m+4}(I, d, a, b, c)`: the top order part of the `m`-jet of the potential. -/
noncomputable def topPotH (d : AKData (Fin n ⊕ Fin n)) (m : ℕ) (p : P n N) : Z n m :=
  WithLp.toLp 2 (fun I => -∑ a, ∑ b, ∑ c, ∑ e,
    ggH d a b c e p * slotN (m + 4) p (Fin.append I ![e, a, b, c]))

/-- The derivative of the top order part, minus the top order part of the next jet. -/
noncomputable def rPotH (d : AKData (Fin n ⊕ Fin n)) (m : ℕ) (p : P n N) : Z n (m + 1) :=
  WithLp.toLp 2 (fun J => -∑ a, ∑ b, ∑ c, ∑ e,
    totalD (ggH d a b c e) p (EuclideanSpace.single (J 0) 1) *
      slotN (m + 4) p (Fin.append (Fin.tail J) ![e, a, b, c]))

theorem topPotH_apply (d : AKData (Fin n ⊕ Fin n)) (m : ℕ) (p : P n N) (I : Fin m → Fin n) :
    topPotH d m p I = -∑ a, ∑ b, ∑ c, ∑ e,
      ggH d a b c e p * slotN (m + 4) p (Fin.append I ![e, a, b, c]) := rfl

theorem rPotH_apply (d : AKData (Fin n ⊕ Fin n)) (m : ℕ) (p : P n N) (J : Fin (m + 1) → Fin n) :
    rPotH d m p J = -∑ a, ∑ b, ∑ c, ∑ e,
      totalD (ggH d a b c e) p (EuclideanSpace.single (J 0) 1) *
        slotN (m + 4) p (Fin.append (Fin.tail J) ![e, a, b, c]) := rfl

theorem Dz_topPotH_sub (d : AKData (Fin n ⊕ Fin n)) (m : ℕ) (hN : m + 5 ≤ N) (p : P n N)
    (hd : DifferentiableAt ℝ (topPotH d m) p)
    (hdg : ∀ a b c e : Fin n, DifferentiableAt ℝ (ggH d a b c e : P n N → ℝ) p) :
    Dz (topPotH d m) p - topPotH d (m + 1) p = rPotH d m p := by
  ext J
  obtain ⟨e, I, rfl⟩ : ∃ (e : Fin n) (I : Fin m → Fin n), J = Fin.cons e I :=
    ⟨J 0, Fin.tail J, (Fin.cons_self_tail J).symm⟩
  have hD : Dz (topPotH d m) p (Fin.cons e I) =
      totalD (fun q => topPotH d m q I) p (EuclideanSpace.single e 1) := by
    rw [Dz, curryZ_apply]
    simp only [Fin.tail_cons, Fin.cons_zero]
    exact totalD_apply_coord hd _ I
  have hf : (fun q => topPotH d m q I) = fun q : P n N => -∑ a, ∑ b, ∑ c, ∑ f,
      ggH d a b c f q * slotN (m + 4) q (Fin.append I ![f, a, b, c]) :=
    funext fun q => topPotH_apply d m q I
  have hds : ∀ K : Fin (m + 4) → Fin n, DifferentiableAt ℝ (fun q : P n N => slotN (m + 4) q K) p :=
    fun K => ((contDiff_slotN_apply (m + 4) K).differentiable (by simp)) p
  have hT : totalD (fun q => topPotH d m q I) p (EuclideanSpace.single e 1) =
      -∑ a, ∑ b, ∑ c, ∑ f, (totalD (ggH d a b c f) p (EuclideanSpace.single e 1) *
          slotN (m + 4) p (Fin.append I ![f, a, b, c]) +
        ggH d a b c f p * slotN (m + 4 + 1) p (Fin.cons e (Fin.append I ![f, a, b, c]))) := by
    rw [hf, totalD_neg, neg_apply]
    congr 1
    rw [totalD_sum_apply _ (fun a _ => by fun_prop)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [totalD_sum_apply _ (fun b _ => by fun_prop)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [totalD_sum_apply _ (fun c _ => by fun_prop)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [totalD_sum_apply _ (fun f _ => by fun_prop)]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [totalD_mul (hdg a b c f) (hds _), totalD_slotN_apply (m + 4) (by omega)]
  have hR : topPotH d (m + 1) p (Fin.cons e I) =
      -∑ a, ∑ b, ∑ c, ∑ f, ggH d a b c f p *
        slotN (m + 4 + 1) p (Fin.cons e (Fin.append I ![f, a, b, c])) := by
    rw [topPotH_apply]
    simp only [slotN_append_cons]
  rw [PiLp.sub_apply, hD, hT, hR, rPotH_apply]
  simp only [Fin.tail_cons, Fin.cons_zero, Finset.sum_add_distrib]
  ring

theorem isSymbol_topPotH (hd : IsAK d O) (h : AdmH O A) (m : ℕ) :
    IsSymbol A (m + 1) (m + 1) (topPotH d m : P n N → Z n m) := by
  refine isSymbol_of_coord h.isOpen fun I => ?_
  have hs : IsSymbol A (m + 1) (m + 1) (fun p : P n N => ∑ a, ∑ b, ∑ c, ∑ e,
      ggH d a b c e p * slotN (m + 4) p (Fin.append I ![e, a, b, c])) :=
    IsSymbol.sum h.isOpen _ fun a _ => IsSymbol.sum h.isOpen _ fun b _ =>
      IsSymbol.sum h.isOpen _ fun c _ => IsSymbol.sum h.isOpen _ fun e _ =>
        ((isSymbol_ggH hd h a b c e).mul (isSymbol_slotN_apply h.isOpen m _)).mono (by omega)
          (by omega)
  exact hs.neg.congr fun p _ => topPotH_apply d m p I

theorem isSymbol_rPotH (hd : IsAK d O) (h : AdmH O A) (m : ℕ) :
    IsSymbol A (m + 1) (m + 1) (rPotH d m : P n N → Z n (m + 1)) := by
  refine isSymbol_of_coord h.isOpen fun J => ?_
  have hs : IsSymbol A (m + 1) (m + 1) (fun p : P n N => ∑ a, ∑ b, ∑ c, ∑ e,
      totalD (ggH d a b c e) p (EuclideanSpace.single (J 0) 1) *
        slotN (m + 4) p (Fin.append (Fin.tail J) ![e, a, b, c])) :=
    IsSymbol.sum h.isOpen _ fun a _ => IsSymbol.sum h.isOpen _ fun b _ =>
      IsSymbol.sum h.isOpen _ fun c _ => IsSymbol.sum h.isOpen _ fun e _ =>
        ((isSymbol_totalD_ggH hd h a b c e (J 0)).mul
          (isSymbol_slotN_apply h.isOpen m _)).mono (by omega) (by omega)
  exact hs.neg.congr fun p _ => rPotH_apply d m p J

theorem differentiableAt_ggH (hd : IsAK d O) (h : AdmH O A) {p : P n N} (hp : p ∈ A)
    (a b c e : Fin n) : DifferentiableAt ℝ (ggH d a b c e : P n N → ℝ) p :=
  wt_diff (isSymbol_ggH hd h a b c e) hp

theorem isSymbol_jetSym_potSymH_sub (hd : IsDarboux d O) (h : AdmH O A) (m : ℕ)
    (hN : m + 4 ≤ N) :
    IsSymbol A m m (fun p => jetSym (potSymH d) m p - topPotH d m p) := by
  induction m with
  | zero =>
    have h0 := (isSymbol_potSymH_sub hd h (by omega)).clm_comp (constZ n)
    refine h0.congr fun p _ => ?_
    ext I
    have hI : ∀ (I : Fin 0 → Fin n) (v : Fin 4 → Fin n),
        (Fin.append I v : Fin (0 + 4) → Fin n) = v := by
      intro I v
      rw [Fin.append_left_nil I v rfl]
      rfl
    rw [PiLp.sub_apply, topPotH_apply]
    simp only [hI]
    show potSymH d p - -∑ a, ∑ b, ∑ c, ∑ e, ggH d a b c e p * slotN 4 p ![e, a, b, c] = _
    rw [sub_neg_eq_add]
    rfl
  | succ m ih =>
    have ih := ih (by omega)
    have h1 : IsSymbol A (m + 1) (m + 1) (Dz (fun p => jetSym (potSymH d) m p - topPotH d m p)) :=
      (ih.Dz (by omega) h.hlow).mono le_rfl (by omega)
    have h2 := isSymbol_rPotH hd.toIsAK h m
    refine (h1.add h2).congr fun p hp => ?_
    have hj : DifferentiableAt ℝ (fun q => jetSym (potSymH d) m q - topPotH d m q) p :=
      wt_diff ih hp
    have ht : DifferentiableAt ℝ (topPotH d m : P n N → Z n m) p :=
      wt_diff (isSymbol_topPotH hd.toIsAK h m) hp
    have hadd := Dz_add hj ht
    have e : (fun q : P n N => (jetSym (potSymH d : P n N → ℝ) m q - topPotH d m q) +
        topPotH d m q) = jetSym (potSymH d : P n N → ℝ) m :=
      funext fun q => sub_add_cancel _ _
    rw [e] at hadd
    rw [← Dz_topPotH_sub d m (by omega) p ht (differentiableAt_ggH hd.toIsAK h hp)]
    show Dz (jetSym (potSymH d) m) p - topPotH d (m + 1) p = _
    rw [hadd]
    abel

/-- info: 'CWFlow.AK.Dz_topPotH_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dz_topPotH_sub

/-- info: 'CWFlow.AK.isSymbol_totalD_lowH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isSymbol_totalD_lowH

/-- info: 'CWFlow.AK.isSymbol_jetSym_potSymH_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isSymbol_jetSym_potSymH_sub

end CWFlow.AK
