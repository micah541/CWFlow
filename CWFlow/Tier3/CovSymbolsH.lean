import CWFlow.Tier3.GraphCoeffH
import CWFlow.Extension.CovSymbols

/-!
# Iterated covariant derivatives of `C` as symbols, variable metric (P14c1, part 3)

The variable-metric version of `Extension/CovSymbols.lean`.  `tSymH d k` is `∇^k C` of the graph on jet space:
`tSymH d 0 = c0SymH d` and `tSymH d (k+1) = Dz (tSymH d k) − Γ · tSymH d k` with the same recursion as
`SXH` (`ImmTensorsAK.lean`), so that along the jets of `φ` it will be `SXH d (graphH φ) k` (bridge: P14c2).

* `isSymbol_tSymH`: weight `k`;
* `sSymH d k = tSymH d k − ζ_{k+3}` is a symbol of weight `k − 1` for `k ≥ 1` (CW Lemma 4.7), and of weight `0`
  for `k = 0` (here `sSymH d 0 = F(x, ζ₁, ζ₂)`);
* `potSymH` is a symbol of weight `1` (`div_g (g⁻¹ μ) = −g^{cd} g^{ab} ∇_d C_{abc}`), with top part
  `−g^{cd} g^{ab} ζ₄(d, a, b, c)` up to weight `0`.
-/

open scoped ContDiff

namespace CWFlow.AK

open CWFlow.Extension

variable {n N : ℕ}

/-! ### Definitions -/

/-- `∇^k C` on jet space: `tSymH d 0 = C` and `tSymH d (k+1) = D(tSymH d k) − Γ · tSymH d k`. -/
noncomputable def tSymH (d : AKData (Fin n ⊕ Fin n)) : (k : ℕ) → P n N → Z n (k + 3)
  | 0 => fun p => c0SymH d p
  | k + 1 => fun p => Dz (tSymH d k) p - actG (gamSymH d p) (tSymH d k p)

/-- The lower order part `sSymH d k = tSymH d k − ζ_{k+3}`. -/
noncomputable def sSymH (d : AKData (Fin n ⊕ Fin n)) (k : ℕ) (p : P n N) : Z n (k + 3) :=
  tSymH d k p - slotN (k + 3) p

theorem tSymH_zero (d : AKData (Fin n ⊕ Fin n)) (p : P n N) : tSymH d 0 p = c0SymH d p := rfl

theorem tSymH_succ (d : AKData (Fin n ⊕ Fin n)) (k : ℕ) (p : P n N) :
    tSymH d (k + 1) p = Dz (tSymH d k) p - actG (gamSymH d p) (tSymH d k p) := rfl

/-! ### Weights -/

section Weights

variable {d : AKData (Fin n ⊕ Fin n)} {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}
  {A : Set (P n N)}

theorem isSymbol_actH (hd : IsAK d O) (h : AdmH O A) {k w ℓ : ℕ} {𝔭 : P n N → Z n k}
    (h𝔭 : IsSymbol A w ℓ 𝔭) :
    IsSymbol A w (max 0 ℓ) (fun p => actG (gamSymH d p) (𝔭 p)) := by
  have := IsSymbol.bilin (actG (n := n) (k := k)) (isSymbol_gamSymH hd h) h𝔭
  simpa using this

/-- `∇^k C` has weight `k`. -/
theorem isSymbol_tSymH (hd : IsAK d O) (h : AdmH O A) (k : ℕ) (hN : k + 3 ≤ N) :
    IsSymbol A k k (tSymH d k : P n N → Z n (k + 3)) := by
  revert hN
  induction k with
  | zero =>
    intro _
    exact isSymbol_c0SymH hd h
  | succ k ih =>
    intro hN
    have ih := ih (by omega)
    have h1 : IsSymbol A (k + 1) (k + 1) (Dz (tSymH d k)) :=
      (ih.Dz (by omega) h.hlow).mono le_rfl (by omega)
    have h2 : IsSymbol A (k + 1) (k + 1) (fun p => actG (gamSymH d p) (tSymH d k p)) :=
      (isSymbol_actH hd h ih).mono (by omega) (by omega)
    exact (h1.sub h2).congr fun p _ => rfl

theorem Dz_congr_eventually {k : ℕ} {𝔭 𝔮 : P n N → Z n k} {p : P n N}
    (hev : 𝔭 =ᶠ[nhds p] 𝔮) : Dz 𝔭 p = Dz 𝔮 p := by
  have : totalD 𝔭 p = totalD 𝔮 p := by
    unfold totalD
    rw [hev.fderiv_eq]
  unfold Dz
  rw [this]

theorem sSymH_zero_eq (hd : IsDarboux d O) (h : AdmH O A) {p : P n N} (hp : p ∈ A) :
    sSymH d 0 p = fSymH d p := by
  have := c0SymH_eq hd h hp
  show c0SymH d p - slotN 3 p = _
  rw [this]
  abel

theorem sSymH_one_eq (hd : IsDarboux d O) (h : AdmH O A) (hN : 4 ≤ N) {p : P n N} (hp : p ∈ A) :
    sSymH d 1 p = Dz (fSymH d) p - actG (gamSymH d p) (c0SymH d p) := by
  have hev : (c0SymH d : P n N → Z n 3) =ᶠ[nhds p] fun q => slotN 3 q + fSymH d q :=
    Filter.eventuallyEq_of_mem (h.isOpen.mem_nhds hp) fun q hq => c0SymH_eq hd h hq
  have hd1 : DifferentiableAt ℝ (fun q : P n N => slotN 3 q) p := (slotN 3).differentiableAt
  have hd2 : DifferentiableAt ℝ (fSymH d : P n N → Z n 3) p :=
    ((isSymbol_fSymH hd.toIsAK h).smooth.contDiffAt (h.isOpen.mem_nhds hp)).differentiableAt
      (by simp)
  have hDz : Dz (c0SymH d : P n N → Z n 3) p = slotN 4 p + Dz (fSymH d) p := by
    rw [Dz_congr_eventually hev, Dz_add hd1 hd2, Dz_slotN (n := n) 3 hN p]
  have e : sSymH d 1 p = Dz (c0SymH d : P n N → Z n 3) p -
      actG (gamSymH d p) (c0SymH d p) - slotN 4 p := rfl
  rw [e, hDz]
  abel

/-- `∇^0 C - ζ₃ = F(x, ζ₁, ζ₂)`. -/
theorem isSymbol_sSymH_zero (hd : IsDarboux d O) (h : AdmH O A) :
    IsSymbol A 0 0 (sSymH d 0 : P n N → Z n 3) :=
  (isSymbol_fSymH hd.toIsAK h).congr fun _ hp => sSymH_zero_eq hd h hp

/-- CW Lemma 4.7: `∇^k C = D^{k+3}φ +` terms of lower weight. -/
theorem isSymbol_sSymH (hd : IsDarboux d O) (h : AdmH O A) (k : ℕ) (hk : 1 ≤ k) (hN : k + 3 ≤ N) :
    IsSymbol A (k - 1) (k - 1) (sSymH d k : P n N → Z n (k + 3)) := by
  revert hN
  induction k, hk using Nat.le_induction with
  | base =>
    intro hN
    have h1 : IsSymbol A 0 0 (Dz (fSymH d : P n N → Z n 3)) :=
      (isSymbol_totalD_fSymH hd.toIsAK h).clm_comp curryZ
    have h2 := (isSymbol_actH hd.toIsAK h (isSymbol_c0SymH hd.toIsAK h)).mono (w' := 0) (ℓ' := 0)
      le_rfl (by omega)
    exact (h1.sub h2).congr fun p hp => sSymH_one_eq hd h (by omega) hp
  | succ k hk ih =>
    intro hN
    have ih := ih (by omega)
    have hDz : IsSymbol A k k (Dz (sSymH d k)) :=
      (ih.Dz (by omega) h.hlow).mono (by omega) (by omega)
    have hT := isSymbol_tSymH hd.toIsAK h k (by omega)
    have h2 : IsSymbol A k k (fun p => actG (gamSymH d p) (tSymH d k p)) :=
      (isSymbol_actH hd.toIsAK h hT).mono (by omega) (by omega)
    have h3 := hDz.sub h2
    show IsSymbol A k k (sSymH d (k + 1))
    refine h3.congr fun p hp => ?_
    have hd1 : DifferentiableAt ℝ (sSymH d k) p :=
      (ih.smooth.contDiffAt (ih.isOpen.mem_nhds hp)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (fun q : P n N => slotN (k + 3) q) p :=
      (slotN (k + 3)).differentiableAt
    have e : tSymH d k = fun q : P n N => sSymH d k q + slotN (k + 3) q := by
      funext q
      simp [sSymH]
    have hz := Dz_slotN (n := n) (k + 3) (by omega) p
    have hadd := Dz_add hd1 hd2
    rw [hz] at hadd
    have e2 : sSymH d (k + 1) p = Dz (tSymH d k) p - actG (gamSymH d p) (tSymH d k p) -
        slotN (k + 3 + 1) p := rfl
    rw [e2]
    have e3 : Dz (tSymH d k) p = Dz (sSymH d k) p + slotN (k + 3 + 1) p := by
      rw [← hadd, e]
    rw [e3]
    abel

/-! ### The potential -/

/-- `div_g (g⁻¹ μ) = −g^{cd} g^{ab} (∇C)(d, a, b, c)` on jet space. -/
noncomputable def potSymH (d : AKData (Fin n ⊕ Fin n)) (p : P n N) : ℝ :=
  -∑ a, ∑ b, ∑ c, ∑ e, ginvSymH d p ![c, e] * ginvSymH d p ![a, b] * tSymH d 1 p ![e, a, b, c]

theorem isSymbol_potSymH (hd : IsAK d O) (h : AdmH O A) (hN : 4 ≤ N) :
    IsSymbol A 1 1 (potSymH d : P n N → ℝ) := by
  have hG := isSymbol_ginvSymH hd h
  have hg : ∀ c e : Fin n, IsSymbol A 0 0 (fun p : P n N => ginvSymH d p ![c, e]) :=
    fun c e => hG.clm_comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 → Fin n => ℝ) ![c, e])
  have hT0 := isSymbol_tSymH hd h 1 (by omega)
  have hT : ∀ I : Fin 4 → Fin n, IsSymbol A 1 1 (fun p : P n N => tSymH d 1 p I) :=
    fun I => hT0.clm_comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 → Fin n => ℝ) I)
  have hterm : ∀ a b c e : Fin n, IsSymbol A 1 1 (fun p : P n N =>
      ginvSymH d p ![c, e] * ginvSymH d p ![a, b] * tSymH d 1 p ![e, a, b, c]) :=
    fun a b c e => (((hg c e).mul (hg a b)).mul (hT ![e, a, b, c])).mono (by omega) (by omega)
  have hs : IsSymbol A 1 1 (fun p : P n N => ∑ a, ∑ b, ∑ c, ∑ e,
      ginvSymH d p ![c, e] * ginvSymH d p ![a, b] * tSymH d 1 p ![e, a, b, c]) :=
    IsSymbol.sum h.isOpen _ fun a _ => IsSymbol.sum h.isOpen _ fun b _ =>
      IsSymbol.sum h.isOpen _ fun c _ => IsSymbol.sum h.isOpen _ fun e _ => hterm a b c e
  exact hs.neg

/-- The top order part of the potential. -/
theorem isSymbol_potSymH_sub (hd : IsDarboux d O) (h : AdmH O A) (hN : 4 ≤ N) :
    IsSymbol A 0 0 (fun p : P n N => potSymH d p +
      ∑ a, ∑ b, ∑ c, ∑ e, ginvSymH d p ![c, e] * ginvSymH d p ![a, b] *
        slotN 4 p ![e, a, b, c]) := by
  have hG := isSymbol_ginvSymH hd.toIsAK h
  have hg : ∀ c e : Fin n, IsSymbol A 0 0 (fun p : P n N => ginvSymH d p ![c, e]) :=
    fun c e => hG.clm_comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 → Fin n => ℝ) ![c, e])
  have hS0 := isSymbol_sSymH hd h 1 le_rfl (by omega)
  have hS : ∀ I : Fin 4 → Fin n, IsSymbol A 0 0 (fun p : P n N => sSymH d 1 p I) :=
    fun I => hS0.clm_comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 → Fin n => ℝ) I)
  have hterm : ∀ a b c e : Fin n, IsSymbol A 0 0 (fun p : P n N =>
      ginvSymH d p ![c, e] * ginvSymH d p ![a, b] * sSymH d 1 p ![e, a, b, c]) :=
    fun a b c e => (((hg c e).mul (hg a b)).mul (hS ![e, a, b, c])).mono (by omega) (by omega)
  have hs : IsSymbol A 0 0 (fun p : P n N => ∑ a, ∑ b, ∑ c, ∑ e,
      ginvSymH d p ![c, e] * ginvSymH d p ![a, b] * sSymH d 1 p ![e, a, b, c]) :=
    IsSymbol.sum h.isOpen _ fun a _ => IsSymbol.sum h.isOpen _ fun b _ =>
      IsSymbol.sum h.isOpen _ fun c _ => IsSymbol.sum h.isOpen _ fun e _ => hterm a b c e
  refine hs.neg.congr fun p _ => ?_
  have e : ∀ I : Fin 4 → Fin n, sSymH d 1 p I = tSymH d 1 p I - slotN 4 p I := fun I => rfl
  simp only [potSymH, e, mul_sub, Finset.sum_sub_distrib]
  ring

end Weights

/-- info: 'CWFlow.AK.isSymbol_tSymH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isSymbol_tSymH

/-- info: 'CWFlow.AK.isSymbol_sSymH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isSymbol_sSymH

/-- info: 'CWFlow.AK.isSymbol_potSymH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isSymbol_potSymH

/-- info: 'CWFlow.AK.isSymbol_potSymH_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isSymbol_potSymH_sub

end CWFlow.AK
