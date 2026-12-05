import CWFlow.Tier3.GraphRadiusHJ0
import CWFlow.Tier3.GraphRadiusHAlg

/-!
# Flat versus almost Kähler second fundamental form at an orthonormal frame (P14g, part 4)

`core_cmp`: let `d` be Darboux data on `O ∋ X x` with `|h − 1| ≤ ε`, `‖D h‖ ≤ ε` at `X x` and
`(n + n) ε ≤ 1/4`.  If the columns `∂ₐ X(x)` of `D X(x)` are orthonormal then
`|A^flat|² ≤ (2 |A^h| + K ε)²` with `K = 3 (n+n)⁴ n²`, where `|A^h|² = aNormSqH d X x`.
(`|C^h − C^flat| ≤ 3 (n+n)⁴ ε` entrywise: `C^h = C^flat + ω(∂_c X, Γ(∂_a X, ∂_b X))`.)
-/

open scoped ContDiff Matrix RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

open CWFlow.Extension

variable {n : ℕ} {d : AKData (Fin n ⊕ Fin n)} {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}
  {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)} {x : EuclideanSpace ℝ (Fin n)}

theorem J0_coord (u : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (l : Fin n ⊕ Fin n) :
    J0 u l = ∑ k, omegaCan n k l * u k := by
  rcases l with a | a <;>
    simp [J0_inl, J0_inr, Fintype.sum_sum_type, omegaCan, Matrix.fromBlocks, Matrix.one_apply]

theorem norm_J0 (u : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : ‖J0 u‖ = ‖u‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, J0_inner]

theorem CH_eq (hd : IsDarboux d O) (hxO : X x ∈ O) (a b c : Fin n) :
    CH d X x a b c = ⟪ddX X x a b, J0 (dX X x c)⟫ +
      ∑ l, J0 (dX X x c) l * ∑ i, ∑ j, chr d (X x) i j l * dXi X x a i * dXi X x b j := by
  have hom := hd.om_can _ hxO
  have e1 : CH d X x a b c = ∑ k, ∑ l, omegaCan n k l * dXi X x c k * ddXi X x a b l
      + ∑ k, ∑ l, omegaCan n k l * dXi X x c k *
        ∑ i, ∑ j, chr d (X x) i j l * dXi X x a i * dXi X x b j := by
    unfold CH BH
    rw [hom]
    simp only [mul_add, Finset.sum_add_distrib]
  rw [e1, real_inner_comm, inner_J0]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [J0_coord, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : (dX X x c).ofLp k = dXi X x c k := rfl
  rw [e]

/-- The columns of `D X(x)` are orthonormal. -/
def OrthCols (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ a b, ∑ i, dXi X x a i * dXi X x b i = if a = b then 1 else 0

theorem gX_eq_one (h : OrthCols X x) : gX X x = 1 := by
  ext a b
  simp only [gX, dX, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.one_apply]
  have := h a b
  simp only [dXi] at this
  rw [← this]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem aNormSq_eq_norm_cX (h : OrthCols X x) : aNormSq J0 X x = ‖cX J0 X x‖ ^ 2 := by
  unfold aNormSq ginvZ
  rw [gX_eq_one h, inv_one]
  exact gNormSq_one _

theorem norm_dX_eq_one (h : OrthCols X x) (c : Fin n) : ‖dX X x c‖ = 1 := by
  have h1 : ‖dX X x c‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have := h c c
    simp only [if_true] at this
    simp only [dXi] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
    rfl
  have h0 : 0 ≤ ‖dX X x c‖ := norm_nonneg _
  nlinarith

/-! ### The `h`-side -/

theorem qf_eq_dot {m : ℕ} (g : Matrix (Fin m) (Fin m) ℝ) (v w : Fin m → ℝ) :
    ∑ a, ∑ b, g a b * v a * w b = v ⬝ᵥ g *ᵥ w := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- `D X(x)` as a matrix. -/
def Bmat (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ :=
  Matrix.of fun i a => dXi X x a i

theorem gH_eq_Bmat (d : AKData (Fin n ⊕ Fin n)) :
    gH d X x = (Bmat X x)ᴴ * d.h (X x) * Bmat X x := by
  ext a b
  simp only [gH, Matrix.mul_apply, Matrix.conjTranspose_apply, Bmat, Matrix.of_apply, star_trivial,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem Bmat_mul (h : OrthCols X x) : (Bmat X x)ᴴ * Bmat X x = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Bmat, Matrix.of_apply, star_trivial,
    Matrix.one_apply]
  exact h a b

theorem gH_posDef (hd : IsAK d O) (hxO : X x ∈ O) (h : OrthCols X x) : (gH d X x).PosDef := by
  have hinj : Function.Injective (Bmat X x).mulVec := by
    intro v w hvw
    have h1 := congrArg (fun u => (Bmat X x)ᴴ *ᵥ u) hvw
    simp only [Matrix.mulVec_mulVec, Bmat_mul h, Matrix.one_mulVec] at h1
    exact h1
  rw [gH_eq_Bmat]
  exact (hd.h_pos _ hxO).conjTranspose_mul_mul_same hinj

theorem quad_le (h : OrthCols X x) {ε : ℝ} (hε : 0 ≤ ε)
    (hE : ∀ i j, |d.h (X x) i j - (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) i j| ≤ ε)
    (w : Fin n → ℝ) :
    ∑ a, ∑ b, gH d X x a b * w a * w b ≤
      (1 + (Fintype.card (Fin n ⊕ Fin n) : ℝ) * ε) * ∑ a, w a ^ 2 := by
  set B := Bmat X x with hB
  have hBt : Bᴴ = Bᵀ := Matrix.conjTranspose_eq_transpose_of_trivial B
  set s : Fin n ⊕ Fin n → ℝ := B *ᵥ w with hs
  have hww : ∑ a, w a ^ 2 = w ⬝ᵥ w := by simp [dotProduct, sq]
  have hss : s ⬝ᵥ s = w ⬝ᵥ w := by
    calc s ⬝ᵥ s = s ⬝ᵥ (B *ᵥ w) := rfl
      _ = (s ᵥ* B) ⬝ᵥ w := Matrix.dotProduct_mulVec _ _ _
      _ = (Bᵀ *ᵥ s) ⬝ᵥ w := by rw [Matrix.mulVec_transpose]
      _ = (Bᵀ *ᵥ (B *ᵥ w)) ⬝ᵥ w := rfl
      _ = ((Bᵀ * B) *ᵥ w) ⬝ᵥ w := by rw [Matrix.mulVec_mulVec]
      _ = w ⬝ᵥ w := by rw [← hBt, hB, Bmat_mul h, Matrix.one_mulVec]
  have hq : ∑ a, ∑ b, gH d X x a b * w a * w b = s ⬝ᵥ d.h (X x) *ᵥ s := by
    rw [qf_eq_dot, gH_eq_Bmat, ← hB, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hBt,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  set E : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := d.h (X x) - 1 with hEdef
  have hhs : d.h (X x) *ᵥ s = s + E *ᵥ s := by
    rw [hEdef, Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  have hEb : |s ⬝ᵥ E *ᵥ s| ≤ (Fintype.card (Fin n ⊕ Fin n) : ℝ) * ε * (s ⬝ᵥ s) := by
    have h1 : |s ⬝ᵥ E *ᵥ s| ≤ ∑ i, |s i| * ∑ j, ε * |s j| := by
      calc |s ⬝ᵥ E *ᵥ s| = |∑ i, s i * ∑ j, E i j * s j| := rfl
        _ ≤ ∑ i, |s i * ∑ j, E i j * s j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, |s i| * ∑ j, ε * |s j| := Finset.sum_le_sum fun i _ => by
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            calc |∑ j, E i j * s j| ≤ ∑ j, |E i j * s j| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ j, ε * |s j| := Finset.sum_le_sum fun j _ => by
                  rw [abs_mul]
                  exact mul_le_mul_of_nonneg_right (hE i j) (abs_nonneg _)
    have h2 : ∑ i, |s i| * ∑ j, ε * |s j| = ε * (∑ i, |s i|) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, sq]; ring
    have h3 : (∑ i, |s i|) ^ 2 ≤ (Fintype.card (Fin n ⊕ Fin n) : ℝ) * ∑ i, |s i| ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n ⊕ Fin n)))
        (f := fun i => |s i|)
      simpa using this
    have h4 : ∑ i, |s i| ^ 2 = s ⬝ᵥ s := by simp [dotProduct, sq_abs, sq]
    rw [h4] at h3
    calc |s ⬝ᵥ E *ᵥ s| ≤ ε * (∑ i, |s i|) ^ 2 := h1.trans h2.le
      _ ≤ ε * ((Fintype.card (Fin n ⊕ Fin n) : ℝ) * (s ⬝ᵥ s)) := mul_le_mul_of_nonneg_left h3 hε
      _ = _ := by ring
  rw [hq, hhs, dotProduct_add, hss, ← hww]
  have := (abs_le.1 hEb).2
  rw [hss, ← hww] at this
  nlinarith

theorem inv_symm_of_posDef {M : Matrix (Fin n) (Fin n) ℝ} (hP : M.PosDef) (a b : Fin n) :
    M⁻¹ a b = M⁻¹ b a := by
  have h2 := congrFun (congrFun hP.isHermitian.inv a) b
  simpa [Matrix.conjTranspose_apply] using h2.symm

theorem inv_nonneg_of_posDef {M : Matrix (Fin n) (Fin n) ℝ} (hP : M.PosDef) (v : Fin n → ℝ) :
    0 ≤ ∑ a, ∑ b, M⁻¹ a b * v a * v b := by
  rw [qf_eq_dot]
  set w := M⁻¹ *ᵥ v with hw
  have hv : M *ᵥ w = v := by
    rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.2 hP.det_pos.ne'), Matrix.one_mulVec]
  have := hP.posSemidef.dotProduct_mulVec_nonneg w
  rw [hv] at this
  rw [dotProduct_comm v w]
  simpa using this

/-! ### The correction tensor -/

/-- `Δ_{abc} = ω(∂_c X, Γ(∂_a X, ∂_b X))`, so that `C^h = C^flat + Δ`. -/
def deltaZ (d : AKData (Fin n ⊕ Fin n))
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Z n 3 :=
  WithLp.toLp 2 (fun I => ∑ l, J0 (dX X x (I 2)) l *
    ∑ i, ∑ j, chr d (X x) i j l * dXi X x (I 0) i * dXi X x (I 1) j)

theorem cHZ_eq (hd : IsDarboux d O) (hxO : X x ∈ O) :
    cHZ d X x = cX J0 X x + deltaZ d X x := by
  ext I
  show CH d X x (I 0) (I 1) (I 2) = _
  rw [PiLp.add_apply, CH_eq hd hxO]
  rfl

theorem abs_delta_le (hd : IsDarboux d O) (hxO : X x ∈ O) (h : OrthCols X x) {ε : ℝ} (hε : 0 ≤ ε)
    (hh : ∀ i j, |d.h (X x) i j - (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) i j| ≤ ε)
    (hdh : ∀ i j, ‖fderiv ℝ (fun y => d.h y i j) (X x)‖ ≤ ε)
    (hsm : (Fintype.card (Fin n ⊕ Fin n) : ℝ) * ε ≤ 1 / 4) (I : Fin 3 → Fin n) :
    |deltaZ d X x I| ≤ 3 * (Fintype.card (Fin n ⊕ Fin n) : ℝ) ^ 4 * ε := by
  have hH : IsUnit (d.h (X x)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (hd.h_pos _ hxO).isUnit
  set m : ℝ := (Fintype.card (Fin n ⊕ Fin n) : ℝ) with hm
  have hv : ∀ a i, |dXi X x a i| ≤ 1 := by
    intro a i
    have := PiLp.norm_apply_le (dX X x a) i
    rw [norm_dX_eq_one h a, Real.norm_eq_abs] at this
    exact this
  have hJ : ∀ c l, |J0 (dX X x c) l| ≤ 1 := by
    intro c l
    have := PiLp.norm_apply_le (J0 (dX X x c)) l
    rw [norm_J0, norm_dX_eq_one h c, Real.norm_eq_abs] at this
    exact this
  have hΓ : ∀ a b l, |∑ i, ∑ j, chr d (X x) i j l * dXi X x a i * dXi X x b j| ≤
      m ^ 3 * (3 * ε) := by
    intro a b l
    calc _ ≤ ∑ i, |∑ j, chr d (X x) i j l * dXi X x a i * dXi X x b j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |chr d (X x) i j l * dXi X x a i * dXi X x b j| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n ⊕ Fin n, ∑ _j : Fin n ⊕ Fin n, 3 * m * ε :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            rw [abs_mul, abs_mul]
            have h1 := abs_chr_le d hH hε hh hdh hsm i j l
            have h2 := hv a i
            have h3 := hv b j
            calc |chr d (X x) i j l| * |dXi X x a i| * |dXi X x b j|
                ≤ (3 * m * ε) * 1 * 1 := by
                  gcongr
              _ = 3 * m * ε := by ring
      _ = m ^ 3 * (3 * ε) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hm]
          ring
  unfold deltaZ
  show |∑ l, J0 (dX X x (I 2)) l * ∑ i, ∑ j, chr d (X x) i j l * dXi X x (I 0) i *
    dXi X x (I 1) j| ≤ _
  calc _ ≤ ∑ l, |J0 (dX X x (I 2)) l * ∑ i, ∑ j, chr d (X x) i j l * dXi X x (I 0) i *
          dXi X x (I 1) j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin n ⊕ Fin n, 1 * (m ^ 3 * (3 * ε)) := Finset.sum_le_sum fun l _ => by
        rw [abs_mul]
        exact mul_le_mul (hJ _ l) (hΓ _ _ l) (abs_nonneg _) zero_le_one
    _ = 3 * m ^ 4 * ε := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hm]
        ring

theorem norm_delta_le (hd : IsDarboux d O) (hxO : X x ∈ O) (h : OrthCols X x) {ε : ℝ} (hε : 0 ≤ ε)
    (hh : ∀ i j, |d.h (X x) i j - (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) i j| ≤ ε)
    (hdh : ∀ i j, ‖fderiv ℝ (fun y => d.h y i j) (X x)‖ ≤ ε)
    (hsm : (Fintype.card (Fin n ⊕ Fin n) : ℝ) * ε ≤ 1 / 4) :
    ‖deltaZ d X x‖ ≤ (n : ℝ) ^ 2 * (3 * (Fintype.card (Fin n ⊕ Fin n) : ℝ) ^ 4 * ε) := by
  set K : ℝ := 3 * (Fintype.card (Fin n ⊕ Fin n) : ℝ) ^ 4 * ε with hK
  have hK0 : 0 ≤ K := by positivity
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [normSq_eq_sum]
  calc ∑ I, (deltaZ d X x I) ^ 2 ≤ ∑ _I : Fin 3 → Fin n, K ^ 2 :=
        Finset.sum_le_sum fun I _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_delta_le hd hxO h hε hh hdh hsm I) 2
    _ = (n : ℝ) ^ 3 * K ^ 2 := by simp
    _ ≤ ((n : ℝ) ^ 2 * K) ^ 2 := by
        have e : ((n : ℝ) ^ 2 * K) ^ 2 = (n : ℝ) ^ 4 * K ^ 2 := by ring
        rw [e]
        have : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
          rcases Nat.eq_zero_or_pos n with h0 | h0
          · subst h0; simp
          · exact pow_le_pow_right₀ (by exact_mod_cast h0) (by norm_num)
        exact mul_le_mul_of_nonneg_right this (sq_nonneg _)

/-! ### The comparison at an orthonormal frame -/

theorem core_cmp (hd : IsDarboux d O) (hxO : X x ∈ O) (h : OrthCols X x) {ε : ℝ} (hε : 0 ≤ ε)
    (hsm : (Fintype.card (Fin n ⊕ Fin n) : ℝ) * ε ≤ 1 / 4)
    (hh : ∀ i j, |d.h (X x) i j - (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) i j| ≤ ε)
    (hdh : ∀ i j, ‖fderiv ℝ (fun y => d.h y i j) (X x)‖ ≤ ε) :
    aNormSq J0 X x ≤
      (2 * Real.sqrt (aNormSqH d X x) +
        (n : ℝ) ^ 2 * (3 * (Fintype.card (Fin n ⊕ Fin n) : ℝ) ^ 4 * ε)) ^ 2 := by
  set m : ℝ := (Fintype.card (Fin n ⊕ Fin n) : ℝ) with hm
  have hm0 : 0 ≤ m := by positivity
  have hpd := gH_posDef hd.toIsAK hxO h
  set Λ : ℝ := 1 + m * ε with hΛ
  have hΛ0 : 0 < Λ := by positivity
  have hΛ1 : Λ ≤ 5 / 4 := by rw [hΛ]; linarith
  have hqle := quad_le h hε hh
  have hinv := qf_inv_ge hpd hΛ0 hqle
  have hsy : ∀ a b : Fin n, (ginvZH d X x) ![a, b] = (ginvZH d X x) ![b, a] := by
    intro a b
    exact inv_symm_of_posDef hpd a b
  have hnn : ∀ v : Fin n → ℝ, 0 ≤ ∑ a, ∑ b, (ginvZH d X x) ![a, b] * v a * v b := by
    intro v
    have := inv_nonneg_of_posDef hpd v
    simpa [ginvZH] using this
  have hge : ∀ v : Fin n → ℝ, Λ⁻¹ * ∑ a, v a ^ 2 ≤ ∑ a, ∑ b, (ginvZH d X x) ![a, b] * v a * v b := by
    intro v
    simpa [ginvZH] using hinv v
  have h1 := le_gNormSq (lam := Λ⁻¹) (inv_nonneg.2 hΛ0.le) hsy hnn hge (cHZ d X x)
  have h2 : ‖cHZ d X x‖ ^ 2 ≤ 4 * aNormSqH d X x := by
    unfold aNormSqH
    have h3 : Λ⁻¹ ^ 3 * ‖cHZ d X x‖ ^ 2 ≤ gNormSq (ginvZH d X x) (cHZ d X x) := h1
    have h4 : (1 : ℝ) / 4 ≤ Λ⁻¹ ^ 3 := by
      have : (4 / 5 : ℝ) ≤ Λ⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) hΛ0]; linarith
      calc (1 : ℝ) / 4 ≤ (4 / 5) ^ 3 := by norm_num
        _ ≤ Λ⁻¹ ^ 3 := pow_le_pow_left₀ (by norm_num) this 3
    nlinarith [sq_nonneg ‖cHZ d X x‖]
  have h5 : ‖cHZ d X x‖ ≤ 2 * Real.sqrt (aNormSqH d X x) := by
    have hnn' : 0 ≤ aNormSqH d X x := by
      have := h2
      nlinarith [sq_nonneg ‖cHZ d X x‖]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, Real.sq_sqrt hnn']
    nlinarith
  have h6 : ‖cX J0 X x‖ ≤ ‖cHZ d X x‖ + ‖deltaZ d X x‖ := by
    have : cX J0 X x = cHZ d X x - deltaZ d X x := by rw [cHZ_eq hd hxO]; abel
    rw [this]; exact norm_sub_le _ _
  have h7 := norm_delta_le hd hxO h hε hh hdh hsm
  rw [aNormSq_eq_norm_cX h]
  exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2

end CWFlow.AK
