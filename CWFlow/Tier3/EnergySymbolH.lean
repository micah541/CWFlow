import CWFlow.Tier3.CovSymbolsH
import CWFlow.Extension.EnergySymbol

/-!
# The energy density as a symbol, variable metric (P14c1, part 4)

The variable-metric version of `Extension/EnergySymbol.lean`: for the graph in Darboux data,
`eSymH d k = gNormSq (g⁻¹) (tSymH d k) * √det g`, with `g⁻¹ = ginvSymH d`, `√det g = volSymH d`.
It is a symbol of weights `(k + k, k)` on an admissible set, and is nonnegative.
(The two-sided comparison with `‖tSymH d k‖²` of tier 1 needs bounds `c⁻¹ ≤ h ≤ c` on the data and
is left for the consumer, P14d/e.)
-/

open scoped ContDiff Matrix

namespace CWFlow.AK

open CWFlow.Extension

variable {n N : ℕ}

/-- The form `|·|²_{g⁻¹}` on `Z n m`, on jet space. -/
noncomputable def qSymH (d : AKData (Fin n ⊕ Fin n)) (m : ℕ) (p : P n N) :
    Z n m →L[ℝ] Z n m →L[ℝ] ℝ :=
  gForm (ginvSymH d p)

/-- The energy density `|∇^k C|²_g √det g` on jet space. -/
noncomputable def eSymH (d : AKData (Fin n ⊕ Fin n)) (k : ℕ) (p : P n N) : ℝ :=
  gNormSq (ginvSymH d p) (tSymH d k p) * volSymH d p

section energy

variable {d : AKData (Fin n ⊕ Fin n)} {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}
  {A : Set (P n N)}

theorem isSymbol_qSymH (hd : IsAK d O) (h : AdmH O A) (m : ℕ) :
    IsSymbol A 0 0 (qSymH d m : P n N → Z n m →L[ℝ] Z n m →L[ℝ] ℝ) :=
  h.symbol hd.isOpen (c := fun q : QH n => (gForm (ginvQ d q) : Z n m →L[ℝ] Z n m →L[ℝ] ℝ))
    (contDiff_gForm.comp_contDiffOn (cdOn_ginvQ hd))

theorem eSymH_eq (d : AKData (Fin n ⊕ Fin n)) (k : ℕ) (p : P n N) :
    eSymH d k p = qSymH d (k + 3) p (tSymH d k p) (tSymH d k p) * volSymH d p := by
  unfold eSymH qSymH
  rw [gForm_apply, gNormSq_eq_gInner]

theorem isSymbol_eSymH (hd : IsAK d O) (h : AdmH O A) (k : ℕ) (hN : k + 3 ≤ N) :
    IsSymbol A (k + k) k (eSymH d k : P n N → ℝ) := by
  have hq := isSymbol_qSymH hd h (k + 3)
  have ht := isSymbol_tSymH hd h k hN
  have h1 := IsSymbol.bilin
    (ContinuousLinearMap.apply ℝ (Z n (k + 3) →L[ℝ] ℝ)).flip hq ht
  have h2 := IsSymbol.bilin
    (ContinuousLinearMap.apply ℝ ℝ : Z n (k + 3) →L[ℝ] (Z n (k + 3) →L[ℝ] ℝ) →L[ℝ] ℝ).flip h1 ht
  have hv := isSymbol_volSymH hd h
  have h3 := (h2.mul hv).mono (w' := k + k) (ℓ' := k) (by omega) (by simp)
  exact h3.congr fun p _ => by rw [eSymH_eq]; rfl

/-! ### Nonnegativity -/

theorem ginvSymH_apply (d : AKData (Fin n ⊕ Fin n)) (p : P n N) (a b : Fin n) :
    ginvSymH d p ![a, b] = (gQ d (lowH p))⁻¹ a b := by
  simp [ginvSymH, ginvQ]

theorem ginvSymH_symm (hd : IsAK d O) {p : P n N} (hp : lowH p ∈ UH n O) (a b : Fin n) :
    ginvSymH d p ![a, b] = ginvSymH d p ![b, a] := by
  rw [ginvSymH_apply, ginvSymH_apply]
  have hH := (gQ_posDef hd hp).isHermitian
  have h2 := congrFun (congrFun hH.inv a) b
  simpa [Matrix.conjTranspose_apply] using h2.symm

theorem ginvSymH_nonneg (hd : IsAK d O) {p : P n N} (hp : lowH p ∈ UH n O) (v : Fin n → ℝ) :
    0 ≤ ∑ a, ∑ b, ginvSymH d p ![a, b] * v a * v b := by
  simp only [ginvSymH_apply]
  set M := gQ d (lowH p) with hM
  have hP := gQ_posDef hd hp
  have hq : ∑ a, ∑ b, M⁻¹ a b * v a * v b = v ⬝ᵥ (M⁻¹ *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hq]
  set w := M⁻¹ *ᵥ v with hw
  have hv : M *ᵥ w = v := by
    rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.2 hP.det_pos.ne'), Matrix.one_mulVec]
  have := hP.posSemidef.dotProduct_mulVec_nonneg w
  rw [hv] at this
  rw [dotProduct_comm v w]
  simpa using this

theorem eSymH_nonneg (hd : IsAK d O) {p : P n N} (hp : lowH p ∈ UH n O) (k : ℕ) :
    0 ≤ eSymH d k p := by
  refine mul_nonneg (gNormSq_nonneg (ginvSymH_symm hd hp) (ginvSymH_nonneg hd hp) _) ?_
  exact (Real.sqrt_pos.2 (gQ_posDef hd hp).det_pos).le

end energy

/-- info: 'CWFlow.AK.isSymbol_eSymH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isSymbol_eSymH

/-- info: 'CWFlow.AK.eSymH_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eSymH_nonneg

end CWFlow.AK
