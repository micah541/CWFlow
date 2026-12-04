import CWFlow.Tier3.ImmTensorsAK
import CWFlow.AK.InvarianceTarget
import CWFlow.AK.InvarianceDomain

/-!
# Coordinate tensors of an immersion in an AK target (P14a, part 2: changes of chart)

* `eDensH_target`, `aNormSqH_target` (and `gamH_target`, `SXH_target`): under `IsPullback d d' T O`,
  the tensors of `T ∘ X` in `d'` are those of `X` in `d`.
* `eDensH_comp`, `aNormSqH_comp` (and `gamH_comp`, `SXH_comp`): for a smooth `τ` with invertible Jacobian,
  `eDensH d (X ∘ τ) k z = eDensH d X k (τ z) * |det Dτ z|`, `aNormSqH` is invariant. Mirrors
  `Extension/ImmReparam.lean` (`gamH` transforms with the inhomogeneous term `∂∂τ`, `SXH` is tensorial).
-/

open scoped ContDiff Matrix Topology

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

open CWFlow.Extension

variable {n : ℕ}

/-! ### Algebra -/

theorem ita_lin_comb {ι κ : Type*} [Fintype ι] [Fintype κ] (h : ι → ι → ℝ) (v : ι → ℝ)
    (k : κ → κ → ℝ) (Bm : κ → κ → ι → ℝ) (D : κ → ℝ) (U : κ → ι → ℝ) :
    ∑ i, ∑ j, h i j * ((∑ a, ∑ b, k a b * Bm a b i) + ∑ e, D e * U e i) * v j =
      (∑ a, ∑ b, k a b * ∑ i, ∑ j, h i j * Bm a b i * v j) +
        ∑ e, D e * ∑ i, ∑ j, h i j * U e i * v j := by
  have h0 : ∀ B : ι → ℝ, ∑ i, ∑ j, h i j * B i * v j = ∑ i, (∑ j, h i j * v j) * B i := by
    intro B
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [mul_add, add_mul, Finset.sum_add_distrib, h0]
  congr 1
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => ?_
    ring

theorem ita_pull_right {ι κ : Type*} [Fintype ι] [Fintype κ] (h : ι → ι → ℝ) (B : ι → ℝ)
    (α : κ → ℝ) (U : κ → ι → ℝ) :
    ∑ i, ∑ j, h i j * B i * (∑ d', α d' * U d' j) =
      ∑ d', α d' * ∑ i, ∑ j, h i j * B i * U d' j := by
  calc ∑ i, ∑ j, h i j * B i * (∑ d', α d' * U d' j)
      = ∑ i, ∑ j, ∑ d', h i j * B i * (α d' * U d' j) := by simp only [Finset.mul_sum]
    _ = ∑ i, ∑ d', ∑ j, h i j * B i * (α d' * U d' j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ d', ∑ i, ∑ j, h i j * B i * (α d' * U d' j) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun d' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring

theorem ita_ginv_A {A g g' : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A.det) (hg' : g' = Aᵀ * g * A) :
    g'⁻¹ * Aᵀ = A⁻¹ * g⁻¹ := by
  have hAt : IsUnit (Aᵀ).det := by rwa [Matrix.det_transpose]
  have h1 : g'⁻¹ = A⁻¹ * (g⁻¹ * (Aᵀ)⁻¹) := by
    rw [hg', Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  rw [h1, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hAt, Matrix.mul_one]

theorem ita_gam_alg {A g g' : Matrix (Fin n) (Fin n) ℝ} (hAu : IsUnit A.det)
    (hg' : g' = Aᵀ * g * A) (hGi : g⁻¹ * g = 1) (hgs : ∀ p q, g p q = g q p)
    (a b c : Fin n) (W : Fin n → ℝ) (V Γ : Fin n → Fin n → Fin n → ℝ)
    (hΓ : ∀ a' b' p, Γ a' b' p = ∑ e, g⁻¹ p e * V a' b' e) (D : Fin n → ℝ)
    (hw : ∀ d', W d' = (∑ a', ∑ b', A a' a * A b' b * V a' b' d') + ∑ e, D e * g e d') :
    ∑ e, g'⁻¹ c e * ∑ d', A d' e * W d' =
      ∑ c', A⁻¹ c c' * ((∑ a', ∑ b', A a' a * A b' b * Γ a' b' c') + D c') := by
  have hkey : ∀ p, ∑ d', g⁻¹ p d' * W d' =
      (∑ a', ∑ b', A a' a * A b' b * Γ a' b' p) + D p := by
    intro p
    simp only [hw, mul_add, Finset.sum_add_distrib]
    congr 1
    · simp only [hΓ, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => ?_
      refine Finset.sum_congr rfl fun d' _ => ?_
      ring
    · have h1 : ∀ e, ∑ d', g⁻¹ p d' * g e d' = if p = e then 1 else 0 := by
        intro e
        have := congrFun (congrFun hGi p) e
        rw [Matrix.mul_apply, Matrix.one_apply] at this
        rw [← this]
        refine Finset.sum_congr rfl fun d' _ => ?_
        rw [hgs e d']
      have h2 : ∀ e, ∑ d', g⁻¹ p d' * (D e * g e d') = D e * (if p = e then 1 else 0) := by
        intro e
        rw [← h1 e, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d' _ => ?_
        ring
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp [h2]
  have hAB := ita_ginv_A hAu hg'
  have h2 : ∀ d', ∑ d, g'⁻¹ c d * A d' d = ∑ p, A⁻¹ c p * g⁻¹ p d' := by
    intro d'
    have := congrFun (congrFun hAB c) d'
    rw [Matrix.mul_apply, Matrix.mul_apply] at this
    simpa [Matrix.transpose_apply] using this
  calc ∑ e, g'⁻¹ c e * ∑ d', A d' e * W d'
      = ∑ d', (∑ d, g'⁻¹ c d * A d' d) * W d' := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        ring
    _ = ∑ d', ∑ p, A⁻¹ c p * (g⁻¹ p d' * W d') := by
        refine Finset.sum_congr rfl fun d' _ => ?_
        rw [h2, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        ring
    _ = ∑ p, A⁻¹ c p * ∑ d', g⁻¹ p d' * W d' := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
    _ = _ := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hkey]


/-! ### Change of target chart -/

section target

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {d : AKData ι} {d' : AKData ι'} {O : Set (EuclideanSpace ℝ ι)} {O' : Set (EuclideanSpace ℝ ι')}
  {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι'}
  {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {x : EuclideanSpace ℝ (Fin n)}

theorem gamH_target (hd : IsAK d O) (hd' : IsAK d' O') (hT : ContDiffOn ℝ ∞ T O)
    (hTO : ∀ y ∈ O, T y ∈ O') (hpb : IsPullback d d' T O)
    (hinv : ∀ y ∈ O, ∃ B : Matrix ι ι' ℝ, B * jacW T y = 1 ∧ jacW T y * B = 1)
    (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ ∞ X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω) :
    gamH d' (T ∘ X) x = gamH d X x := by
  ext I
  simp only [gamH, PiLp.toLp_apply, Function.comp_apply, gH_target hd.isOpen hT hpb hΩ hX hXO hx,
    BH_target hd hd' hT hTO hpb hinv hΩ hX hXO hx, dXi_target hd.isOpen hT hΩ hX hXO hx]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  rw [iv_quad (jacW T (X x)) (d'.h (T (X x))) (BH d X x (I 0) (I 1)) (dXi X x e),
    (hpb _ (hXO x hx)).1]

theorem cHZ_target (hd : IsAK d O) (hd' : IsAK d' O') (hT : ContDiffOn ℝ ∞ T O)
    (hTO : ∀ y ∈ O, T y ∈ O') (hpb : IsPullback d d' T O)
    (hinv : ∀ y ∈ O, ∃ B : Matrix ι ι' ℝ, B * jacW T y = 1 ∧ jacW T y * B = 1)
    (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ ∞ X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω) :
    cHZ d' (T ∘ X) x = cHZ d X x := by
  ext I
  exact CH_target hd hd' hT hTO hpb hinv hΩ hX hXO hx (I 0) (I 1) (I 2)

theorem SXH_target (hd : IsAK d O) (hd' : IsAK d' O') (hT : ContDiffOn ℝ ∞ T O)
    (hTO : ∀ y ∈ O, T y ∈ O') (hpb : IsPullback d d' T O)
    (hinv : ∀ y ∈ O, ∃ B : Matrix ι ι' ℝ, B * jacW T y = 1 ∧ jacW T y * B = 1)
    (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ ∞ X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (k : ℕ) :
    ∀ x ∈ Ω, SXH d' (T ∘ X) k x = SXH d X k x := by
  induction k with
  | zero => exact fun x hx => cHZ_target hd hd' hT hTO hpb hinv hΩ hX hXO hx
  | succ k ih =>
    intro x hx
    have hev : SXH d' (T ∘ X) k =ᶠ[𝓝 x] SXH d X k := by
      filter_upwards [hΩ.mem_nhds hx] with y hy using ih y hy
    rw [SXH_succ, SXH_succ, hev.fderiv_eq, ih x hx,
      gamH_target hd hd' hT hTO hpb hinv hΩ hX hXO hx]

theorem eDensH_target (hd : IsAK d O) (hd' : IsAK d' O') (hT : ContDiffOn ℝ ∞ T O)
    (hTO : ∀ y ∈ O, T y ∈ O') (hpb : IsPullback d d' T O)
    (hinv : ∀ y ∈ O, ∃ B : Matrix ι ι' ℝ, B * jacW T y = 1 ∧ jacW T y * B = 1)
    (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ ∞ X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (k : ℕ) (hx : x ∈ Ω) :
    eDensH d' (T ∘ X) k x = eDensH d X k x := by
  have hg := gH_target hd.isOpen hT hpb hΩ hX hXO hx
  unfold eDensH ginvZH volH
  rw [hg, SXH_target hd hd' hT hTO hpb hinv hΩ hX hXO k x hx]

theorem aNormSqH_target (hd : IsAK d O) (hd' : IsAK d' O') (hT : ContDiffOn ℝ ∞ T O)
    (hTO : ∀ y ∈ O, T y ∈ O') (hpb : IsPullback d d' T O)
    (hinv : ∀ y ∈ O, ∃ B : Matrix ι ι' ℝ, B * jacW T y = 1 ∧ jacW T y * B = 1)
    (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ ∞ X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω) :
    aNormSqH d' (T ∘ X) x = aNormSqH d X x := by
  have hg := gH_target hd.isOpen hT hpb hΩ hX hXO hx
  unfold aNormSqH ginvZH
  rw [hg, cHZ_target hd hd' hT hTO hpb hinv hΩ hX hXO hx]

end target

/-! ### Change of domain chart -/

section domain

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {d : AKData ι} {O : Set (EuclideanSpace ℝ ι)}
  {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι}
  {τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {Ω N : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)}

theorem ita_sum3 (g : (Fin 3 → Fin n) → ℝ) :
    ∑ K, g K = ∑ a, ∑ b, ∑ c, g ![a, b, c] := by
  rw [sum_cons' 2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_cons' 1]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_cons' 0]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_unique]
  congr 1

theorem ita_fderiv_tau (τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    fderiv ℝ τ z (eb i) = ∑ j, jacW τ z j i • eb j := by
  conv_lhs => rw [iv_expand (fderiv ℝ τ z (ebW i))]
  rfl

theorem ita_pullZ_sum {m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (v : Fin n → Z n m)
    (I : Fin m → Fin n) :
    pullZ A (∑ a', c a' • v a') I = ∑ a', c a' * pullZ A (v a') I := by
  have h : pullZ A (∑ a', c a' • v a') = ∑ a', c a' • pullZ A (v a') := by
    have h := map_sum (pullZL A) (fun a' => c a' • v a') Finset.univ
    simp only [map_smul, pullZL_apply] at h
    exact h
  rw [h]
  simp

theorem ita_pullZ_curry {m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] Z n m) (a : Fin n) (I : Fin m → Fin n) :
    pullZ A (curryZ L) (Fin.cons a I) = ∑ a', A a' a * pullZ A (L (eb a')) I := by
  rw [pullZ_cons]
  refine Finset.sum_congr rfl fun a' _ => ?_
  congr 1

theorem volH_comp (hX : IsLagH d X Ω) (hN : IsOpen N)
    (hτ : ContDiffOn ℝ ∞ τ N) (hmaps : ∀ z ∈ N, τ z ∈ Ω) (hz : z ∈ N) :
    volH d (X ∘ τ) z = |(jacW τ z).det| * volH d X (τ z) := by
  unfold volH
  exact sqrt_det_conj (gH_comp d hX.isOpen hX.smooth hN hτ hmaps hz)

theorem cHZ_comp (hX : IsLagH d X Ω) (hN : IsOpen N)
    (hτ : ContDiffOn ℝ ∞ τ N) (hmaps : ∀ z ∈ N, τ z ∈ Ω) (hz : z ∈ N) :
    cHZ d (X ∘ τ) z = pullZ (jacW τ z) (cHZ d X (τ z)) := by
  ext I
  rw [pullZ_apply, ita_sum3]
  show CH d (X ∘ τ) z (I 0) (I 1) (I 2) = _
  rw [CH_comp d hX hN hτ hmaps hz]
  simp only [Fin.prod_univ_three, cHZ_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]

theorem gamH_comp (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hN : IsOpen N)
    (hτ : ContDiffOn ℝ ∞ τ N) (hmaps : ∀ z ∈ N, τ z ∈ Ω)
    (hdet : ∀ z ∈ N, (jacW τ z).det ≠ 0) (hz : z ∈ N) (a b c : Fin n) :
    gamH d (X ∘ τ) z ![a, b, c] =
      ∑ c', (jacW τ z)⁻¹ c c' *
        ((∑ a', ∑ b', jacW τ z a' a * jacW τ z b' b * gamH d X (τ z) ![a', b', c'])
          + fderiv ℝ (fun y => jacW τ y c' b) z (eb a)) := by
  have hΩ := hX.isOpen
  have hXs := hX.smooth
  have hmz := hmaps z hz
  have hAu : IsUnit (jacW τ z).det := isUnit_iff_ne_zero.2 (hdet z hz)
  have hg' := gH_comp d hΩ hXs hN hτ hmaps hz
  have hGi : (gH d X (τ z))⁻¹ * gH d X (τ z) = 1 :=
    Matrix.nonsing_inv_mul _ (iv_gH_unit hd hX hXO hmz)
  have hgs : ∀ p q, gH d X (τ z) p q = gH d X (τ z) q p := by
    intro p q
    have h := congrFun (congrFun (iv_gH_posdef hd hX hXO hmz).isHermitian.eq p) q
    simpa [Matrix.conjTranspose_apply] using h.symm
  set V : Fin n → Fin n → Fin n → ℝ := fun a' b' d' =>
    ∑ i, ∑ j, d.h (X (τ z)) i j * BH d X (τ z) a' b' i * dXi X (τ z) d' j with hV
  set W : Fin n → ℝ := fun d' =>
    ∑ i, ∑ j, d.h (X (τ z)) i j * BH d (X ∘ τ) z a b i * dXi X (τ z) d' j with hW
  have hΓ : ∀ a' b' p, gamH d X (τ z) ![a', b', p] = ∑ e, (gH d X (τ z))⁻¹ p e * V a' b' e :=
    fun _ _ _ => rfl
  have hw : ∀ d', W d' = (∑ a', ∑ b', jacW τ z a' a * jacW τ z b' b * V a' b' d') +
      ∑ e, d2W τ z a b e * gH d X (τ z) e d' := by
    intro d'
    simp only [hW, BH_comp d hΩ hXs hN hτ hmaps hz a b]
    exact ita_lin_comb (fun i j => d.h (X (τ z)) i j) (dXi X (τ z) d')
      (fun a' b' => jacW τ z a' a * jacW τ z b' b) (fun a' b' i => BH d X (τ z) a' b' i)
      (d2W τ z a b) (fun e i => dXi X (τ z) e i)
  have hin : ∀ e, ∑ i, ∑ j, d.h ((X ∘ τ) z) i j * BH d (X ∘ τ) z a b i * dXi (X ∘ τ) z e j =
      ∑ d', jacW τ z d' e * W d' := by
    intro e
    simp only [Function.comp_apply, dXi_comp hΩ hXs hN hτ hmaps hz]
    exact ita_pull_right (fun i j => d.h (X (τ z)) i j) (fun i => BH d (X ∘ τ) z a b i)
      (fun d' => jacW τ z d' e) (fun d' j => dXi X (τ z) d' j)
  have h1 := ita_gam_alg hAu hg' hGi hgs a b c W V (fun a' b' p => gamH d X (τ z) ![a', b', p]) hΓ
    (fun e => d2W τ z a b e) hw
  show ∑ e, (gH d (X ∘ τ) z)⁻¹ c e *
    ∑ i, ∑ j, d.h ((X ∘ τ) z) i j * BH d (X ∘ τ) z a b i * dXi (X ∘ τ) z e j = _
  simp only [hin]
  rw [h1]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [(iv_pd_jac hN hτ hz a b c').2]

theorem SXH_comp (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hN : IsOpen N)
    (hτ : ContDiffOn ℝ ∞ τ N) (hmaps : ∀ z ∈ N, τ z ∈ Ω)
    (hdet : ∀ z ∈ N, (jacW τ z).det ≠ 0) (k : ℕ) (hz : z ∈ N) :
    SXH d (X ∘ τ) k z = pullZ (jacW τ z) (SXH d X k (τ z)) := by
  induction k generalizing z with
  | zero => exact cHZ_comp hX hN hτ hmaps hz
  | succ k ih =>
    have hBA : (jacW τ z)⁻¹ * jacW τ z = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hdet z hz))
    have hev : SXH d (X ∘ τ) k =ᶠ[𝓝 z] fun y => pullZ (jacW τ y) (SXH d X k (τ y)) := by
      filter_upwards [hN.mem_nhds hz] with y hy using ih hy
    have hτd := iv_diff hN hτ hz
    have hSd : DifferentiableAt ℝ (SXH d X k) (τ z) :=
      ((contDiffOn_SXH hd hX hXO k).contDiffAt
        (hX.isOpen.mem_nhds (hmaps z hz))).differentiableAt (by simp)
    have hT : DifferentiableAt ℝ (fun y => SXH d X k (τ y)) z := hSd.comp z hτd
    have hjac : ∀ j i : Fin n, DifferentiableAt ℝ (fun y => jacW τ y j i) z :=
      fun j i => (iv_pd_jac hN hτ hz i i j).1
    have hF : DifferentiableAt ℝ (fun y => pullZ (jacW τ y) (SXH d X k (τ y))) z := by
      refine (differentiableAt_piLp 2).2 fun I => ?_
      simp only [pullZ_apply, PiLp.toLp_apply]
      refine DifferentiableAt.fun_sum fun K _ => ?_
      refine DifferentiableAt.fun_mul (HasFDerivAt.finsetProd (u := Finset.univ)
        (g := fun l y => jacW τ y (K l) (I l)) (fun l _ => (hjac _ _).hasFDerivAt)).differentiableAt ?_
      exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (k + 3) → Fin n => ℝ) K).differentiableAt.comp z hT
    suffices h : ∀ (a : Fin n) (I : Fin (k + 3) → Fin n),
        SXH d (X ∘ τ) (k + 1) z (Fin.cons a I) =
          pullZ (jacW τ z) (SXH d X (k + 1) (τ z)) (Fin.cons a I) by
      ext I
      have := h (I 0) (Fin.tail I)
      rwa [Fin.cons_self_tail] at this
    intro a I
    have hL : SXH d (X ∘ τ) (k + 1) z (Fin.cons a I) =
        fderiv ℝ (fun y => pullZ (jacW τ y) (SXH d X k (τ y)) I) z (eb a)
          - actG (gamH d (X ∘ τ) z) (SXH d (X ∘ τ) k z) (Fin.cons a I) := by
      rw [SXH_succ, PiLp.sub_apply, curryZ_apply, hev.fderiv_eq]
      simp only [Fin.cons_zero, Fin.tail_cons]
      rw [CWFlow.Interp.fderiv_piLp_apply hF]
    have hR : pullZ (jacW τ z) (SXH d X (k + 1) (τ z)) (Fin.cons a I) =
        pullZ (jacW τ z) (curryZ (fderiv ℝ (SXH d X k) (τ z))) (Fin.cons a I)
          - pullZ (jacW τ z) (actG (gamH d X (τ z)) (SXH d X k (τ z))) (Fin.cons a I) := by
      rw [SXH_succ, pullZ_sub]
      rfl
    have hP : pullZ (jacW τ z) (fderiv ℝ (fun y => SXH d X k (τ y)) z (eb a)) I =
        pullZ (jacW τ z) (curryZ (fderiv ℝ (SXH d X k) (τ z))) (Fin.cons a I) := by
      have hc : fderiv ℝ (fun y => SXH d X k (τ y)) z =
          (fderiv ℝ (SXH d X k) (τ z)).comp (fderiv ℝ τ z) := fderiv_comp z hSd hτd
      rw [ita_pullZ_curry, hc]
      simp only [ContinuousLinearMap.comp_apply]
      rw [ita_fderiv_tau]
      simp only [map_sum, map_smul]
      exact ita_pullZ_sum _ _ (fun a' => fderiv ℝ (SXH d X k) (τ z) (eb a')) I
    have hF1 := fderiv_pullZ_apply (A := jacW τ) (T := fun y => SXH d X k (τ y))
      hjac hT (eb a) I
    have hG1 := actG_pullZ hBA (gamH d X (τ z)) (gamH d (X ∘ τ) z)
      (fun a b c' => fderiv ℝ (fun y => jacW τ y c' b) z (eb a))
      (gamH_comp hd hX hXO hN hτ hmaps hdet hz) (SXH d X k (τ z)) a I
    rw [hL, hR, hF1, ih hz, hG1, hP]
    ring

theorem gNormSq_SXH_comp (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O)
    (hN : IsOpen N) (hτ : ContDiffOn ℝ ∞ τ N) (hmaps : ∀ z ∈ N, τ z ∈ Ω)
    (hdet : ∀ z ∈ N, (jacW τ z).det ≠ 0) (k : ℕ) (hz : z ∈ N) :
    gNormSq (ginvZH d (X ∘ τ) z) (SXH d (X ∘ τ) k z) =
      gNormSq (ginvZH d X (τ z)) (SXH d X k (τ z)) := by
  rw [SXH_comp hd hX hXO hN hτ hmaps hdet k hz]
  exact gNormSq_pullZ_inv (isUnit_iff_ne_zero.2 (hdet z hz))
    (iv_gH_unit hd hX hXO (hmaps z hz)) (gH_comp d hX.isOpen hX.smooth hN hτ hmaps hz) _

theorem eDensH_comp (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O)
    (hN : IsOpen N) (hτ : ContDiffOn ℝ ∞ τ N) (hmaps : ∀ z ∈ N, τ z ∈ Ω)
    (hdet : ∀ z ∈ N, (jacW τ z).det ≠ 0) (k : ℕ) (hz : z ∈ N) :
    eDensH d (X ∘ τ) k z = eDensH d X k (τ z) * |(jacW τ z).det| := by
  unfold eDensH
  rw [gNormSq_SXH_comp hd hX hXO hN hτ hmaps hdet k hz, volH_comp hX hN hτ hmaps hz]
  ring

theorem aNormSqH_comp (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O)
    (hN : IsOpen N) (hτ : ContDiffOn ℝ ∞ τ N) (hmaps : ∀ z ∈ N, τ z ∈ Ω)
    (hdet : ∀ z ∈ N, (jacW τ z).det ≠ 0) (hz : z ∈ N) :
    aNormSqH d (X ∘ τ) z = aNormSqH d X (τ z) := by
  unfold aNormSqH
  rw [cHZ_comp hX hN hτ hmaps hz]
  exact gNormSq_pullZ_inv (isUnit_iff_ne_zero.2 (hdet z hz))
    (iv_gH_unit hd hX hXO (hmaps z hz)) (gH_comp d hX.isOpen hX.smooth hN hτ hmaps hz) _

end domain

/-- info: 'CWFlow.AK.eDensH_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eDensH_comp

/-- info: 'CWFlow.AK.aNormSqH_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms aNormSqH_comp

/-- info: 'CWFlow.AK.eDensH_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eDensH_target

/-- info: 'CWFlow.AK.aNormSqH_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms aNormSqH_target

end CWFlow.AK
