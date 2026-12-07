import CWFlow.AK.WeinsteinAKData

/-!
# Linear algebra: symplectic, `h`-orthonormal frames adapted to a Lagrangian subspace (tier 3, blueprint P13c)

At a point `y` of an almost Kähler chart, with `h = d.h y`, `J = d.J y`, `om = d.om y` and `L` a Lagrangian
subspace (`finrank L = n`, `om|_{L×L} = 0`), `exists_lagFrame` produces `v : 𝔼 × 𝔼* →L[ℝ] 𝕍` with

* `bilW om (v a) (v b) = omegaCanVal a b` (symplectic, the hypothesis `hKs` of `exists_darbouxFamily`),
* `bilW h (v (fromW a)) (v (fromW b)) = ∑ k, a k * b k` for `a b : 𝕎` (orthonormal through `toWL`),
* `v (x, 0) ∈ L` for all `x`, and every point of `L` is of this form.

Construction: an `h`-orthonormal basis `e_i` of `L` (orthogonal basis for the symmetric form `h|_L`, normalised),
and `v (x, ξ) = Σ xᵢ eᵢ − Σ ξ(eᵢ) J eᵢ`.
-/

open scoped Matrix
open Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

noncomputable section

namespace CWFlow.AK

section LagFrame

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- `bilW M` as a bilinear map. -/
def bfW (M : Matrix ι ι ℝ) : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (bilW M)
    (fun u u' w => by simp [bilW_eq_dot, add_dotProduct])
    (fun c u w => by simp [bilW_eq_dot, smul_dotProduct])
    (fun u w w' => by simp [bilW_eq_dot, Matrix.mulVec_add, dotProduct_add])
    (fun c u w => by simp [bilW_eq_dot, Matrix.mulVec_smul, dotProduct_smul])

theorem bfW_apply (M : Matrix ι ι ℝ) (u w : EuclideanSpace ℝ ι) : bfW M u w = bilW M u w := rfl

/-- The matrix `M` acting on `𝕍`. -/
def JvM (M : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (M *ᵥ WithLp.ofLp u)

theorem bilW_JvM_right (H M : Matrix ι ι ℝ) (u w : EuclideanSpace ℝ ι) :
    bilW H u (JvM M w) = bilW (H * M) u w := by
  simp [bilW_eq_dot, JvM, Matrix.mulVec_mulVec]

theorem bilW_JvM_left (H M : Matrix ι ι ℝ) (u w : EuclideanSpace ℝ ι) :
    bilW H (JvM M u) w = bilW (Mᵀ * H) u w := by
  rw [bilW_eq_dot, bilW_eq_dot]
  simp only [JvM, WithLp.ofLp_toLp]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (WithLp.ofLp u), Matrix.vecMul_transpose]

theorem JvM_JvM {M : Matrix ι ι ℝ} (hM : M * M = -1) (u : EuclideanSpace ℝ ι) : JvM M (JvM M u) = -u := by
  ext i
  simp [JvM, Matrix.mulVec_mulVec, hM, Matrix.neg_mulVec]

theorem bilW_symm_of {H : Matrix ι ι ℝ} (hH : Hᵀ = H) (u w : EuclideanSpace ℝ ι) :
    bilW H u w = bilW H w u := by
  calc bilW H u w = WithLp.ofLp u ⬝ᵥ (H *ᵥ WithLp.ofLp w) := bilW_eq_dot _ _ _
    _ = (H *ᵥ WithLp.ofLp w) ⬝ᵥ WithLp.ofLp u := dotProduct_comm _ _
    _ = (WithLp.ofLp w ᵥ* Hᵀ) ⬝ᵥ WithLp.ofLp u := by rw [Matrix.vecMul_transpose]
    _ = (WithLp.ofLp w ᵥ* H) ⬝ᵥ WithLp.ofLp u := by rw [hH]
    _ = WithLp.ofLp w ⬝ᵥ (H *ᵥ WithLp.ofLp u) := (Matrix.dotProduct_mulVec _ _ _).symm
    _ = bilW H w u := (bilW_eq_dot _ _ _).symm

theorem bilW_pos {H : Matrix ι ι ℝ} (hH : H.PosDef) {u : EuclideanSpace ℝ ι} (hu : u ≠ 0) :
    0 < bilW H u u := by
  rw [bilW_eq_dot]
  have hu' : WithLp.ofLp u ≠ 0 := fun h => hu (by ext i; simpa using congrFun h i)
  simpa using hH.dotProduct_mulVec_pos hu'

/-- An `H`-orthonormal basis of a subspace `L` (`H` symmetric positive definite). -/
theorem exists_orthonormal_sub {H : Matrix ι ι ℝ} (hH : H.PosDef) (hs : Hᵀ = H)
    (L : Submodule ℝ (EuclideanSpace ℝ ι)) :
    ∃ e : Fin (finrank ℝ L) → EuclideanSpace ℝ ι, (∀ i, e i ∈ L) ∧
      (∀ i j, bilW H (e i) (e j) = if i = j then 1 else 0) ∧
      ∀ u ∈ L, ∃ c : Fin (finrank ℝ L) → ℝ, u = ∑ i, c i • e i := by
  let B : LinearMap.BilinForm ℝ L := (bfW H).compl₁₂ L.subtype L.subtype
  have hB : B.IsSymm := ⟨fun x y => by simp [B, bfW_apply, bilW_symm_of hs]⟩
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.1 hB)
  have hBij : ∀ i j, B (b i) (b j) = bilW H (b i : EuclideanSpace ℝ ι) (b j) := fun i j => by
    simp [B, bfW_apply]
  have hN : ∀ i, 0 < bilW H (b i : EuclideanSpace ℝ ι) (b i) := fun i =>
    bilW_pos hH (by simpa using b.ne_zero i)
  refine ⟨fun i => (Real.sqrt (bilW H (b i : EuclideanSpace ℝ ι) (b i)))⁻¹ • (b i : EuclideanSpace ℝ ι),
    fun i => L.smul_mem _ (b i).2, ?_, ?_⟩
  · intro i j
    have e1 : ∀ (c c' : ℝ) (u w : EuclideanSpace ℝ ι), bilW H (c • u) (c' • w) = c * c' * bilW H u w := by
      intro c c' u w
      simp only [← bfW_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [e1]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      have h1 := Real.mul_self_sqrt (hN i).le
      have h2 : Real.sqrt (bilW H (b i : EuclideanSpace ℝ ι) (b i)) ≠ 0 := (Real.sqrt_pos.2 (hN i)).ne'
      field_simp
      linarith
    · have h0 : B (b i) (b j) = 0 := hb hij
      rw [hBij] at h0
      rw [if_neg hij, h0]
      simp
  · intro u hu
    set x : L := ⟨u, hu⟩ with hx
    refine ⟨fun i => b.repr x i * Real.sqrt (bilW H (b i : EuclideanSpace ℝ ι) (b i)), ?_⟩
    have h := congrArg (fun z : L => (z : EuclideanSpace ℝ ι)) (b.sum_repr x).symm
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    rw [show u = (x : EuclideanSpace ℝ ι) from rfl, h]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : Real.sqrt (bilW H (b i : EuclideanSpace ℝ ι) (b i)) ≠ 0 := (Real.sqrt_pos.2 (hN i)).ne'
    rw [smul_smul]
    congr 1
    field_simp

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)
local notation "𝒬" => (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))

/-- `(x, ξ) ↦ Σ xᵢ eᵢ − Σ ξ(eᵢ) fᵢ`. -/
def lagLin (e f : Fin n → EuclideanSpace ℝ ι) : 𝒬 →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun q := ∑ i, q.1 i • e i - ∑ i, q.2 (ebn i) • f i
  map_add' q q' := by
    simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, ContinuousLinearMap.add_apply, add_smul,
      Finset.sum_add_distrib]
    abel
  map_smul' c q := by
    simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      mul_smul, Finset.smul_sum, RingHom.id_apply, smul_sub]

/-- The frame as a continuous linear map. -/
def lagMap (e f : Fin n → EuclideanSpace ℝ ι) : 𝒬 →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap (lagLin e f)

theorem lagMap_apply (e f : Fin n → EuclideanSpace ℝ ι) (q : 𝒬) :
    lagMap e f q = ∑ i, q.1 i • e i - ∑ i, q.2 (ebn i) • f i := rfl

theorem lagMap_fromW (e f : Fin n → EuclideanSpace ℝ ι) (a : 𝕎) :
    lagMap e f (fromW a) = ∑ i, a (Sum.inl i) • e i - ∑ i, a (Sum.inr i) • f i := by
  simp [lagMap_apply, fromW, ContinuousLinearMap.sum_apply]

theorem bf_sum2 (B : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι →ₗ[ℝ] ℝ) (c c' : Fin n → ℝ)
    (e e' : Fin n → EuclideanSpace ℝ ι) :
    B (∑ i, c i • e i) (∑ j, c' j • e' j) = ∑ i, ∑ j, c i * c' j * B (e i) (e' j) := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem lagMap_bf (B : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι →ₗ[ℝ] ℝ) (e f : Fin n → EuclideanSpace ℝ ι)
    (q q' : 𝒬) :
    B (lagMap e f q) (lagMap e f q') =
      ∑ i, ∑ j, q.1 i * q'.1 j * B (e i) (e j) - ∑ i, ∑ j, q.1 i * q'.2 (ebn j) * B (e i) (f j)
      - ∑ i, ∑ j, q.2 (ebn i) * q'.1 j * B (f i) (e j)
      + ∑ i, ∑ j, q.2 (ebn i) * q'.2 (ebn j) * B (f i) (f j) := by
  simp only [lagMap_apply, map_sub, LinearMap.sub_apply, bf_sum2]
  ring

theorem sum_delta (c c' : Fin n → ℝ) :
    ∑ i, ∑ j, c i * c' j * (if i = j then (1 : ℝ) else 0) = ∑ i, c i * c' i := by
  simp [mul_ite, Finset.sum_ite_eq]

theorem clm_apply_expand (ξ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ξ x = ∑ i, x i * ξ (ebn i) := by
  conv_lhs => rw [cd_expand x]
  simp [map_sum, map_smul]

/-- **Frames adapted to a Lagrangian subspace.**  `H = h(y)`, `J = J(y)`, `Om = ω(y)`, `L` Lagrangian. -/
theorem exists_lagFrame {H J Om : Matrix ι ι ℝ} (hH : H.PosDef) (hs : Hᵀ = H) (hJJ : J * J = -1)
    (hhJ : Jᵀ * H * J = H) (hOm : Om = Jᵀ * H) (L : Submodule ℝ (EuclideanSpace ℝ ι))
    (hL : finrank ℝ L = n) (hlag : ∀ u ∈ L, ∀ w ∈ L, bilW Om u w = 0) :
    ∃ v : 𝒬 →L[ℝ] EuclideanSpace ℝ ι,
      (∀ a b : 𝒬, bilW Om (v a) (v b) = omegaCanVal a b) ∧
      (∀ a b : 𝕎, bilW H (v (fromW a)) (v (fromW b)) = ∑ k, a k * b k) ∧
      (∀ x : 𝔼, v (x, 0) ∈ L) ∧ (∀ u ∈ L, ∃ x : 𝔼, v (x, 0) = u) := by
  subst hL
  obtain ⟨e, heL, hee, hspan⟩ := exists_orthonormal_sub hH hs L
  set f : Fin (finrank ℝ L) → EuclideanSpace ℝ ι := fun i => JvM J (e i) with hf
  have hOmH : ∀ u w, bilW Om u w = bilW H (JvM J u) w := fun u w => by
    rw [hOm, bilW_JvM_left]
  have hneg : ∀ u w : EuclideanSpace ℝ ι, bilW H (-u) w = -bilW H u w := fun u w => by
    rw [← bfW_apply, map_neg, LinearMap.neg_apply, bfW_apply]
  have hneg' : ∀ u w : EuclideanSpace ℝ ι, bilW H u (-w) = -bilW H u w := fun u w => by
    rw [← bfW_apply, map_neg, bfW_apply]
  have hHff : ∀ i j, bilW H (f i) (f j) = if i = j then 1 else 0 := fun i j => by
    rw [hf]
    simp only
    rw [bilW_JvM_left, bilW_JvM_right, hhJ, hee]
  have hHef : ∀ i j, bilW H (e i) (f j) = 0 := fun i j => by
    rw [hf]
    simp only
    rw [bilW_symm_of hs, bilW_JvM_left, ← hOm]
    exact hlag _ (heL j) _ (heL i)
  have hHfe : ∀ i j, bilW H (f i) (e j) = 0 := fun i j => by
    rw [bilW_symm_of hs]; exact hHef j i
  have hOee : ∀ i j, bilW Om (e i) (e j) = 0 := fun i j => hlag _ (heL i) _ (heL j)
  have hOef : ∀ i j, bilW Om (e i) (f j) = if i = j then 1 else 0 := fun i j => by
    rw [hOmH]; exact hHff i j
  have hOfe : ∀ i j, bilW Om (f i) (e j) = -(if i = j then 1 else 0) := fun i j => by
    rw [hOmH, hf]
    simp only
    rw [JvM_JvM hJJ, hneg, hee]
  have hOff : ∀ i j, bilW Om (f i) (f j) = 0 := fun i j => by
    rw [hOmH, hf]
    simp only
    rw [JvM_JvM hJJ, hneg]
    have h0 := hHef i j
    simp only [hf] at h0
    rw [h0]
    simp
  refine ⟨lagMap e f, ?_, ?_, ?_, ?_⟩
  · intro a b
    have := lagMap_bf (bfW Om) e f a b
    simp only [bfW_apply, hOee, hOef, hOfe, hOff, mul_zero, Finset.sum_const_zero, mul_neg, Finset.sum_neg_distrib,
      sum_delta] at this
    rw [this, omegaCanVal, clm_apply_expand a.2 b.1, clm_apply_expand b.2 a.1]
    simp only [mul_comm]
    ring
  · intro a b
    have := lagMap_bf (bfW H) e f (fromW a) (fromW b)
    simp only [bfW_apply, hee, hHef, hHfe, hHff, mul_zero, Finset.sum_const_zero, sum_delta] at this
    rw [this, Fintype.sum_sum_type]
    simp [fromW, ContinuousLinearMap.sum_apply]
  · intro x
    have : lagMap e f (x, 0) = ∑ i, x i • e i := by simp [lagMap_apply]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => L.smul_mem _ (heL i)
  · intro u hu
    obtain ⟨c, hc⟩ := hspan u hu
    refine ⟨WithLp.toLp 2 c, ?_⟩
    simp [lagMap_apply, hc]

end LagFrame

end CWFlow.AK

/-- info: 'CWFlow.AK.exists_lagFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.exists_lagFrame
