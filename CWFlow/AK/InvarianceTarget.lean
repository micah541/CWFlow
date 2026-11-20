import CWFlow.AK.Invariance

/-!
# Invariance of the geometry of an immersion under a change of target (blueprint Lemma `lem:inv`(ii))

If the almost Kähler data `d` on `O` are the pullback of `d'` on `O'` by `T` (`IsPullback`: `h = DTᵀ h'(T) DT`,
`J' DT = DT J`, `ω = DTᵀ ω'(T) DT`), then for an immersion `X` the induced metric `g`, the form `C`, `μ` and the
potential of `T ∘ X` in `d'` equal those of `X` in `d`, while `B` and the velocity are mapped by `DT`.

The key identity is the transformation law of the Christoffel symbols (`chr_target`),
`DT Γ(u, v) = Γ'(DT u, DT v) + D²T(u, v)`, obtained by differentiating `h = DTᵀ h'(T) DT` (here the
symmetry of `h'` and of the second derivatives of `T` enter). Since `ι ≠ ι'` is allowed, we assume that
`DT y` has a two-sided inverse (`T` is a local diffeomorphism), which is necessary.
-/

open scoped ContDiff Matrix Topology

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
variable {ι' : Type*} [Fintype ι'] [DecidableEq ι']

/-! ### Part 0: reordering of finite sums -/

section sums
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

theorem iv_s312 (f : α → β → γ → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c :=
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm

theorem iv_s231 (f : α → β → γ → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c :=
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, f a b c := Finset.sum_congr rfl fun b _ => Finset.sum_comm

theorem iv_s132 (f : α → β → γ → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c :=
  Finset.sum_congr rfl fun a _ => Finset.sum_comm

theorem iv_swap22 {δ : Type*} [Fintype δ] (f : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d :=
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun c _ => Finset.sum_comm

end sums

/-! ### Part 1: the algebra of the transformation law of the Christoffel symbols -/

/-- Pure algebra: if `Dh i p q = ∂_i (Aᵀ H A)_{pq}` is given by the product rule, with `D t r s = ∂_t H_{rs}`
and `S i p r = ∂_i A_{rp}` symmetric in `(i, p)`, then the first-kind symbol of `Dh` is the transform of the
one of `D` plus the term with `S`. -/
theorem iv_alg (A : Matrix ι' ι ℝ) (H : Matrix ι' ι' ℝ) (hH : Hᵀ = H) (D : ι' → ι' → ι' → ℝ)
    (S : ι → ι → ι' → ℝ) (hS : ∀ p q r, S p q r = S q p r) (Dh : ι → ι → ι → ℝ)
    (hDh : ∀ i p q, Dh i p q = ∑ r, ∑ s, ((S i p r * H r s + A r p * (∑ t, D t r s * A t i)) * A s q +
      A r p * H r s * S i q s)) (p q l : ι) :
    (Dh p q l + Dh q p l - Dh l p q) / 2 =
      ∑ t, A t l * (∑ r, ∑ s, ((D r s t + D s r t - D t r s) / 2) * A r p * A s q +
        ∑ r, H t r * S p q r) := by
  have hHs : ∀ r s, H s r = H r s := fun r s => by
    simpa using congrFun (congrFun hH r) s
  -- the pieces of `Dh`
  obtain ⟨M3, hM3def⟩ : ∃ M3 : ι → ι → ι → ℝ, ∀ i p q,
      M3 i p q = ∑ r, ∑ s, ∑ t, D t r s * A t i * A r p * A s q := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨N1, hN1def⟩ : ∃ N1 : ι → ι → ι → ℝ, ∀ i p q,
      N1 i p q = ∑ r, ∑ s, S i p r * H r s * A s q := ⟨_, fun _ _ _ => rfl⟩
  have hM3' : ∀ i p q, M3 i p q = ∑ r, ∑ s, (A r p * (∑ t, D t r s * A t i)) * A s q := by
    intro i p q
    rw [hM3def]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  have hN1' : ∀ i p q, N1 i q p = ∑ r, ∑ s, A r p * H r s * S i q s := by
    intro i p q
    rw [hN1def, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [hHs s r]; ring
  have hsplit : ∀ i p q, Dh i p q = M3 i p q + N1 i p q + N1 i q p := by
    intro i p q
    rw [hDh, hM3', hN1' i p q, hN1def i p q]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    ring
  have hN1 : ∀ i p q, N1 i p q = N1 p i q := by
    intro i p q
    rw [hN1def, hN1def]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [hS i p r]
  -- the `S`-part
  have hNpart : (N1 p q l + N1 p l q + (N1 q p l + N1 q l p) - (N1 l p q + N1 l q p)) / 2 =
      N1 p q l := by
    have e1 := hN1 p q l
    have e2 := hN1 p l q
    have e3 := hN1 q l p
    have e4 := hN1 q p l
    have e5 := hN1 l p q
    have e6 := hN1 l q p
    linarith
  -- the `D`-part
  have hM1 : M3 p q l = ∑ r, ∑ s, ∑ t, D r s t * A t l * A r p * A s q := by
    rw [hM3def, iv_s312]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun s _ => ?_
    ring
  have hM2 : M3 q p l = ∑ r, ∑ s, ∑ t, D s r t * A t l * A r p * A s q := by
    rw [hM3def, iv_s132]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun s _ => ?_
    ring
  have hM3 : M3 l p q = ∑ r, ∑ s, ∑ t, D t r s * A t l * A r p * A s q := by
    rw [hM3def]
  have hR1 : ∑ t, A t l * ∑ r, ∑ s, ((D r s t + D s r t - D t r s) / 2) * A r p * A s q =
      ((∑ r, ∑ s, ∑ t, D r s t * A t l * A r p * A s q) +
        (∑ r, ∑ s, ∑ t, D s r t * A t l * A r p * A s q) -
        (∑ r, ∑ s, ∑ t, D t r s * A t l * A r p * A s q)) / 2 := by
    simp only [Finset.mul_sum]
    rw [iv_s231]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun t _ => ?_
    ring
  have hR2 : ∑ t, A t l * ∑ r, H t r * S p q r = N1 p q l := by
    rw [hN1def]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
    rw [hHs t r]; ring
  rw [hsplit p q l, hsplit q p l, hsplit l p q]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [hR1, hR2]
  linarith

/-! ### Part 2: pullback data and the transformation law of `chr` -/

/-- `d` is the pullback of `d'` by `T` on `O`: `h = DTᵀ h'(T) DT`, `J' DT = DT J`, `ω = DTᵀ ω'(T) DT`
(in matrices, with `DT y` the Jacobian matrix of `T` at `y`). -/
def IsPullback (d : AKData ι) (d' : AKData ι') (T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι')
    (O : Set (EuclideanSpace ℝ ι)) : Prop :=
  ∀ y ∈ O, d.h y = (jacW T y)ᵀ * d'.h (T y) * jacW T y ∧
    d'.J (T y) * jacW T y = jacW T y * d.J y ∧
    d.om y = (jacW T y)ᵀ * d'.om (T y) * jacW T y

section target

variable {d : AKData ι} {d' : AKData ι'} {O : Set (EuclideanSpace ℝ ι)}
  {O' : Set (EuclideanSpace ℝ ι')} {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι'}

theorem iv_h_entry (hpb : IsPullback d d' T O) {y : EuclideanSpace ℝ ι} (hy : y ∈ O) (p q : ι) :
    d.h y p q = ∑ r, ∑ s, jacW T y r p * d'.h (T y) r s * jacW T y s q := by
  rw [(hpb y hy).1]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- The product rule for `h = DTᵀ h'(T) DT`. -/
theorem iv_pd_h (hd : IsAK d O) (hd' : IsAK d' O') (hT : ContDiffOn ℝ ∞ T O)
    (hTO : ∀ y ∈ O, T y ∈ O') (hpb : IsPullback d d' T O) {y : EuclideanSpace ℝ ι} (hy : y ∈ O)
    (i p q : ι) :
    pd (fun y' => d.h y' p q) y i = ∑ r, ∑ s, ((d2W T y i p r * d'.h (T y) r s +
      jacW T y r p * (∑ t, pd (fun y' => d'.h y' r s) (T y) t * jacW T y t i)) * jacW T y s q +
      jacW T y r p * d'.h (T y) r s * d2W T y i q s) := by
  have hev : (fun y' => d.h y' p q) =ᶠ[𝓝 y]
      fun y' => ∑ r, ∑ s, jacW T y' r p * d'.h (T y') r s * jacW T y' s q := by
    filter_upwards [hd.isOpen.mem_nhds hy] with y' hy'
    exact iv_h_entry hpb hy' p q
  have hA : ∀ r p, DifferentiableAt ℝ (fun y' => jacW T y' r p) y := fun r p =>
    (iv_pd_jac hd.isOpen hT hy i p r).1
  have hH : ∀ r s, DifferentiableAt ℝ (fun y' => d'.h (T y') r s) y := fun r s =>
    (iv_diff hd'.isOpen (hd'.smooth_h r s) (hTO y hy)).comp y (iv_diff hd.isOpen hT hy)
  have hHd : ∀ r s, fderiv ℝ (fun y' => d'.h (T y') r s) y (ebW i) =
      ∑ t, pd (fun y' => d'.h y' r s) (T y) t * jacW T y t i := by
    intro r s
    have h1 : fderiv ℝ (fun y' => d'.h (T y') r s) y =
        (fderiv ℝ (fun y' => d'.h y' r s) (T y)).comp (fderiv ℝ T y) :=
      fderiv_comp y (iv_diff hd'.isOpen (hd'.smooth_h r s) (hTO y hy)) (iv_diff hd.isOpen hT hy)
    rw [h1]
    show fderiv ℝ (fun y' => d'.h y' r s) (T y) (fderiv ℝ T y (ebW i)) = _
    rw [iv_lin_expand (fderiv ℝ (fun y' => d'.h y' r s) (T y)) (fderiv ℝ T y (ebW i))]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [pd, jacW, mul_comm]
  have hs : HasFDerivAt (fun y' => ∑ r, ∑ s, jacW T y' r p * d'.h (T y') r s * jacW T y' s q)
      (∑ r, ∑ s, ((jacW T y r p * d'.h (T y) r s) • fderiv ℝ (fun y' => jacW T y' s q) y +
        jacW T y s q • (jacW T y r p • fderiv ℝ (fun y' => d'.h (T y') r s) y +
          d'.h (T y) r s • fderiv ℝ (fun y' => jacW T y' r p) y))) y := by
    refine HasFDerivAt.fun_sum fun r _ => HasFDerivAt.fun_sum fun s _ => ?_
    exact ((hA r p).hasFDerivAt.mul (hH r s).hasFDerivAt).mul (hA s q).hasFDerivAt
  show fderiv ℝ (fun y' => d.h y' p q) y (ebW i) = _
  rw [hev.fderiv_eq, hs.fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [(iv_pd_jac hd.isOpen hT hy i q s).2, hHd r s, (iv_pd_jac hd.isOpen hT hy i p r).2]
  ring

theorem iv_hinv_entry (hd' : IsAK d' O') (hTO : ∀ y ∈ O, T y ∈ O') (hpb : IsPullback d d' T O)
    (hinv : ∀ y ∈ O, ∃ B : Matrix ι ι' ℝ, B * jacW T y = 1 ∧ jacW T y * B = 1)
    {y : EuclideanSpace ℝ ι} (hy : y ∈ O) (j t : ι') :
    ∑ k, ∑ l, jacW T y j k * (d.h y)⁻¹ k l * jacW T y t l = (d'.h (T y))⁻¹ j t := by
  obtain ⟨B, hBA, hAB⟩ := hinv y hy
  have hU : IsUnit (d'.h (T y)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (hd'.h_pos _ (hTO y hy)).isUnit
  have hH : d'.h (T y) * (d'.h (T y))⁻¹ = 1 := Matrix.mul_nonsing_inv _ hU
  have hh : d.h y * (B * (d'.h (T y))⁻¹ * Bᵀ) = 1 := by
    rw [(hpb y hy).1]
    calc (jacW T y)ᵀ * d'.h (T y) * jacW T y * (B * (d'.h (T y))⁻¹ * Bᵀ)
        = (jacW T y)ᵀ * (d'.h (T y) * ((jacW T y * B) * (d'.h (T y))⁻¹)) * Bᵀ := by
          simp only [Matrix.mul_assoc]
      _ = (B * jacW T y)ᵀ := by
          rw [hAB, Matrix.one_mul, hH, Matrix.mul_one, Matrix.transpose_mul]
      _ = 1 := by rw [hBA]; simp
  have hinvh : (d.h y)⁻¹ = B * (d'.h (T y))⁻¹ * Bᵀ := Matrix.inv_eq_right_inv hh
  have hmat : jacW T y * (d.h y)⁻¹ * (jacW T y)ᵀ = (d'.h (T y))⁻¹ := by
    rw [hinvh]
    calc jacW T y * (B * (d'.h (T y))⁻¹ * Bᵀ) * (jacW T y)ᵀ
        = (jacW T y * B) * (d'.h (T y))⁻¹ * (Bᵀ * (jacW T y)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = (d'.h (T y))⁻¹ := by
          rw [hAB, ← Matrix.transpose_mul, hAB]; simp
  have := congrFun (congrFun hmat j) t
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul] at this
  rw [← this]
  exact Finset.sum_comm

/-- The transformation law of the Christoffel symbols in coordinates:
`DT Γ(e_p, e_q) = Γ'(DT e_p, DT e_q) + D²T(e_p, e_q)`. -/
theorem chr_target (hd : IsAK d O) (hd' : IsAK d' O') (hT : ContDiffOn ℝ ∞ T O)
    (hTO : ∀ y ∈ O, T y ∈ O') (hpb : IsPullback d d' T O)
    (hinv : ∀ y ∈ O, ∃ B : Matrix ι ι' ℝ, B * jacW T y = 1 ∧ jacW T y * B = 1)
    {y : EuclideanSpace ℝ ι} (hy : y ∈ O) (p q : ι) (j : ι') :
    ∑ k, jacW T y j k * chr d y p q k =
      ∑ r, ∑ s, chr d' (T y) r s j * jacW T y r p * jacW T y s q + d2W T y p q j := by
  have hHsymm : (d'.h (T y))ᵀ = d'.h (T y) := hd'.h_symm _ (hTO y hy)
  have halg := fun l => iv_alg (jacW T y) (d'.h (T y)) hHsymm
    (fun t r s => pd (fun y' => d'.h y' r s) (T y) t) (fun i p r => d2W T y i p r)
    (fun p q r => iv_d2_symm hd.isOpen hT hy p q r) (fun i p q => pd (fun y' => d.h y' p q) y i)
    (fun i p q => iv_pd_h hd hd' hT hTO hpb hy i p q) p q l
  have hU : IsUnit (d'.h (T y)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (hd'.h_pos _ (hTO y hy)).isUnit
  have hHH : (d'.h (T y))⁻¹ * d'.h (T y) = 1 := Matrix.nonsing_inv_mul _ hU
  have hid : ∀ j r, ∑ t, (d'.h (T y))⁻¹ j t * d'.h (T y) t r = if j = r then 1 else 0 := by
    intro j r
    have := congrFun (congrFun hHH j) r
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  set F : ι' → ℝ := fun t => ∑ r, ∑ s, ((pd (fun y' => d'.h y' s t) (T y) r +
      pd (fun y' => d'.h y' r t) (T y) s - pd (fun y' => d'.h y' r s) (T y) t) / 2) *
        jacW T y r p * jacW T y s q + ∑ r, d'.h (T y) t r * d2W T y p q r with hF
  have hchr : ∀ k, chr d y p q k = ∑ l, (d.h y)⁻¹ k l * ∑ t, jacW T y t l * F t := by
    intro k
    unfold chr
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [halg l]
  calc ∑ k, jacW T y j k * chr d y p q k
      = ∑ k, ∑ l, ∑ t, jacW T y j k * ((d.h y)⁻¹ k l * (jacW T y t l * F t)) := by
        simp only [hchr, Finset.mul_sum]
    _ = ∑ t, ∑ k, ∑ l, jacW T y j k * ((d.h y)⁻¹ k l * (jacW T y t l * F t)) := iv_s312 _
    _ = ∑ t, (d'.h (T y))⁻¹ j t * F t := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← iv_hinv_entry hd' hTO hpb hinv hy j t, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
    _ = _ := by
        simp only [hF, mul_add, Finset.sum_add_distrib]
        congr 1
        · simp only [chr, Finset.mul_sum, Finset.sum_mul]
          rw [iv_s231]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
            Finset.sum_congr rfl fun t _ => ?_
          ring
        · simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          calc ∑ r, ∑ t, (d'.h (T y))⁻¹ j t * (d'.h (T y) t r * d2W T y p q r)
              = ∑ r, (∑ t, (d'.h (T y))⁻¹ j t * d'.h (T y) t r) * d2W T y p q r := by
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun t _ => by ring
            _ = d2W T y p q j := by
                simp only [hid, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
                  if_true]

end target

/-! ### Part 3: the geometry of `T ∘ X` -/

theorem iv_contract (A : Matrix ι' ι ℝ) (c : ι' → ι' → ℝ) (u v : ι → ℝ) :
    ∑ r, ∑ s, c r s * (∑ p, A r p * u p) * (∑ q, A s q * v q) =
      ∑ p, ∑ q, (∑ r, ∑ s, c r s * A r p * A s q) * u p * v q := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [iv_swap22, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  ring

theorem iv_quad (A : Matrix ι' ι ℝ) (M : Matrix ι' ι' ℝ) (u v : ι → ℝ) :
    ∑ k, ∑ l, M k l * (∑ i, A k i * u i) * (∑ m, A l m * v m) =
      ∑ i, ∑ m, (Aᵀ * M * A) i m * u i * v m := by
  have hAMA : ∀ i m, (Aᵀ * M * A) i m = ∑ r, ∑ s, M r s * A r i * A s m := by
    intro i m
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    ring
  simp only [hAMA]
  exact iv_contract A M u v

section targetX

variable {d : AKData ι} {d' : AKData ι'} {O : Set (EuclideanSpace ℝ ι)}
  {O' : Set (EuclideanSpace ℝ ι')} {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι'}
  {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {x : EuclideanSpace ℝ (Fin n)}

theorem dXi_target (hO : IsOpen O) (hT : ContDiffOn ℝ ∞ T O) (hΩ : IsOpen Ω)
    (hX : ContDiffOn ℝ ∞ X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω) (a : Fin n) (j : ι') :
    dXi (T ∘ X) x a j = ∑ i, jacW T (X x) j i * dXi X x a i := by
  unfold dXi
  rw [iv_fcomp hO hT hΩ hX hXO hx]
  exact iv_jac_apply T (X x) _ j

theorem ddXi_target (hO : IsOpen O) (hT : ContDiffOn ℝ ∞ T O) (hΩ : IsOpen Ω)
    (hX : ContDiffOn ℝ ∞ X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω) (a b : Fin n) (j : ι') :
    ddXi (T ∘ X) x a b j = ∑ i, jacW T (X x) j i * ddXi X x a b i +
      ∑ p, ∑ q, dXi X x a p * dXi X x b q * d2W T (X x) p q j := by
  unfold ddXi
  rw [iv_fd2_comp hO hT hΩ hX hXO hx]
  simp only [PiLp.add_apply]
  rw [iv_d2_apply, iv_jac_apply, add_comm]
  rfl

/-- The induced metric of `T ∘ X` in `d'` is that of `X` in `d`. -/
theorem gH_target (hO : IsOpen O) (hT : ContDiffOn ℝ ∞ T O) (hpb : IsPullback d d' T O)
    (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ ∞ X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω) :
    gH d' (T ∘ X) x = gH d X x := by
  ext a b
  unfold gH
  simp only [Function.comp_apply, dXi_target hO hT hΩ hX hXO hx]
  rw [iv_quad (jacW T (X x)) (d'.h (T (X x))) (dXi X x a) (dXi X x b),
    (hpb _ (hXO x hx)).1]

/-- `B` of `T ∘ X` is the image under `DT` of `B` of `X`. -/
theorem BH_target (hd : IsAK d O) (hd' : IsAK d' O') (hT : ContDiffOn ℝ ∞ T O)
    (hTO : ∀ y ∈ O, T y ∈ O') (hpb : IsPullback d d' T O)
    (hinv : ∀ y ∈ O, ∃ B : Matrix ι ι' ℝ, B * jacW T y = 1 ∧ jacW T y * B = 1)
    (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ ∞ X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω)
    (a b : Fin n) (j : ι') :
    BH d' (T ∘ X) x a b j = ∑ k, jacW T (X x) j k * BH d X x a b k := by
  have hy := hXO x hx
  have hchr := fun p q => chr_target hd hd' hT hTO hpb hinv hy p q j
  unfold BH
  simp only [Function.comp_apply, dXi_target hd.isOpen hT hΩ hX hXO hx,
    ddXi_target hd.isOpen hT hΩ hX hXO hx]
  rw [iv_contract (jacW T (X x)) (fun r s => chr d' (T (X x)) r s j) (dXi X x a) (dXi X x b)]
  simp only [mul_add, Finset.sum_add_distrib]
  have e1 : ∀ p q, ∑ r, ∑ s, chr d' (T (X x)) r s j * jacW T (X x) r p * jacW T (X x) s q =
      ∑ k, jacW T (X x) j k * chr d (X x) p q k - d2W T (X x) p q j := by
    intro p q
    rw [hchr p q]; ring
  simp only [e1, sub_mul, Finset.sum_sub_distrib]
  have e2 : ∑ k, jacW T (X x) j k * ∑ p, ∑ q, chr d (X x) p q k * dXi X x a p * dXi X x b q =
      ∑ p, ∑ q, (∑ k, jacW T (X x) j k * chr d (X x) p q k) * dXi X x a p * dXi X x b q := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [iv_s231]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [e2]
  have e3 : ∑ p, ∑ q, d2W T (X x) p q j * dXi X x a p * dXi X x b q =
      ∑ p, ∑ q, dXi X x a p * dXi X x b q * d2W T (X x) p q j := by
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [e3]
  ring

/-- `C` of `T ∘ X` equals `C` of `X`. -/
theorem CH_target (hd : IsAK d O) (hd' : IsAK d' O') (hT : ContDiffOn ℝ ∞ T O)
    (hTO : ∀ y ∈ O, T y ∈ O') (hpb : IsPullback d d' T O)
    (hinv : ∀ y ∈ O, ∃ B : Matrix ι ι' ℝ, B * jacW T y = 1 ∧ jacW T y * B = 1)
    (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ ∞ X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω)
    (a b c : Fin n) :
    CH d' (T ∘ X) x a b c = CH d X x a b c := by
  unfold CH
  simp only [Function.comp_apply, dXi_target hd.isOpen hT hΩ hX hXO hx,
    BH_target hd hd' hT hTO hpb hinv hΩ hX hXO hx]
  rw [iv_quad (jacW T (X x)) (d'.om (T (X x))) (dXi X x c) (BH d X x a b),
    (hpb _ (hXO x hx)).2.2]

/-- `μ` of `T ∘ X` equals `μ` of `X`. -/
theorem muH_target (hd : IsAK d O) (hd' : IsAK d' O') (hT : ContDiffOn ℝ ∞ T O)
    (hTO : ∀ y ∈ O, T y ∈ O') (hpb : IsPullback d d' T O)
    (hinv : ∀ y ∈ O, ∃ B : Matrix ι ι' ℝ, B * jacW T y = 1 ∧ jacW T y * B = 1)
    (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ ∞ X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω)
    (c : Fin n) :
    muH d' (T ∘ X) x c = muH d X x c := by
  unfold muH
  simp only [gH_target hd.isOpen hT hpb hΩ hX hXO hx, CH_target hd hd' hT hTO hpb hinv hΩ hX hXO hx]

end targetX

section targetMain

variable {d : AKData ι} {d' : AKData ι'} {O : Set (EuclideanSpace ℝ ι)}
  {O' : Set (EuclideanSpace ℝ ι')} {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι'}
  {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {x : EuclideanSpace ℝ (Fin n)}

/-- The potential `div(JH)` is unchanged under a change of target (blueprint `lem:inv`(ii)).
Compared with the blueprint statement, `hinv` (`DT y` has a two-sided inverse, i.e. `T` is a local
diffeomorphism) is added since `ι ≠ ι'` is allowed; it is needed for `chr_target`. -/
theorem potH_target (hd : IsAK d O) (hd' : IsAK d' O') (hT : ContDiffOn ℝ ∞ T O)
    (hTO : ∀ y ∈ O, T y ∈ O') (hpb : IsPullback d d' T O)
    (hinv : ∀ y ∈ O, ∃ B : Matrix ι ι' ℝ, B * jacW T y = 1 ∧ jacW T y * B = 1)
    (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω) :
    potH d' (T ∘ X) x = potH d X x := by
  have hvol : ∀ x' ∈ Ω, volH d' (T ∘ X) x' = volH d X x' := fun x' hx' => by
    unfold volH
    rw [gH_target hd.isOpen hT hpb hX.isOpen hX.smooth hXO hx']
  unfold potH
  rw [hvol x hx]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have hev : (fun x' => volH d' (T ∘ X) x' *
      ∑ b, (gH d' (T ∘ X) x')⁻¹ a b * muH d' (T ∘ X) x' b) =ᶠ[𝓝 x]
      fun x' => volH d X x' * ∑ b, (gH d X x')⁻¹ a b * muH d X x' b := by
    filter_upwards [hX.isOpen.mem_nhds hx] with x' hx'
    rw [hvol x' hx']
    simp only [gH_target hd.isOpen hT hpb hX.isOpen hX.smooth hXO hx',
      muH_target hd hd' hT hTO hpb hinv hX.isOpen hX.smooth hXO hx']
  rw [hev.fderiv_eq]

/-- The velocity `J∇div(JH)` is mapped by `DT` under a change of target. -/
theorem velH_target (hd : IsAK d O) (hd' : IsAK d' O') (hT : ContDiffOn ℝ ∞ T O)
    (hTO : ∀ y ∈ O, T y ∈ O') (hpb : IsPullback d d' T O)
    (hinv : ∀ y ∈ O, ∃ B : Matrix ι ι' ℝ, B * jacW T y = 1 ∧ jacW T y * B = 1)
    (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω) :
    velH d' (T ∘ X) x = fderiv ℝ T (X x) (velH d X x) := by
  have hev : potH d' (T ∘ X) =ᶠ[𝓝 x] potH d X := by
    filter_upwards [hX.isOpen.mem_nhds hx] with x' hx'
    exact potH_target hd hd' hT hTO hpb hinv hX hXO hx'
  ext j
  rw [iv_jac_apply]
  unfold velH
  simp only [PiLp.toLp_apply, Function.comp_apply, gH_target hd.isOpen hT hpb hX.isOpen hX.smooth hXO hx,
    hev.fderiv_eq, dXi_target hd.isOpen hT hX.isOpen hX.smooth hXO hx]
  set V : ι → ℝ := fun m => ∑ a, ∑ b, dXi X x a m * (gH d X x)⁻¹ a b *
    fderiv ℝ (potH d X) x (ebn b) with hVdef
  have hV : ∀ k, ∑ a, ∑ b, (∑ i, jacW T (X x) k i * dXi X x a i) * (gH d X x)⁻¹ a b *
      fderiv ℝ (potH d X) x (ebn b) = ∑ i, jacW T (X x) k i * V i := by
    intro k
    simp only [hVdef, Finset.sum_mul, Finset.mul_sum]
    rw [iv_s312]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    ring
  have hJ : ∀ i, ∑ k, d'.J (T (X x)) j k * jacW T (X x) k i =
      ∑ m, jacW T (X x) j m * d.J (X x) m i := by
    intro i
    have := congrFun (congrFun (hpb _ (hXO x hx)).2.1 j) i
    simpa [Matrix.mul_apply] using this
  calc ∑ k, d'.J (T (X x)) j k * ∑ a, ∑ b, (∑ i, jacW T (X x) k i * dXi X x a i) *
          (gH d X x)⁻¹ a b * fderiv ℝ (potH d X) x (ebn b)
      = ∑ k, d'.J (T (X x)) j k * ∑ i, jacW T (X x) k i * V i := by simp only [hV]
    _ = ∑ i, (∑ k, d'.J (T (X x)) j k * jacW T (X x) k i) * V i := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        ring
    _ = ∑ i, (∑ m, jacW T (X x) j m * d.J (X x) m i) * V i := by simp only [hJ]
    _ = ∑ m, jacW T (X x) j m * ∑ i, d.J (X x) m i * V i := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
        ring

end targetMain

/-- info: 'CWFlow.AK.gH_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gH_target

/-- info: 'CWFlow.AK.chr_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chr_target

/-- info: 'CWFlow.AK.BH_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BH_target

/-- info: 'CWFlow.AK.CH_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CH_target

/-- info: 'CWFlow.AK.muH_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms muH_target

/-- info: 'CWFlow.AK.potH_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms potH_target

/-- info: 'CWFlow.AK.velH_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms velH_target

end CWFlow.AK
