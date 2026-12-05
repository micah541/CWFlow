import CWFlow.Tier3.GraphBridgeH
import CWFlow.Tier3.GraphBridgeHAlg
import CWFlow.Extension.ImmDiv

/-!
# The potential of a graph is `potSymH` (P14c2, part 2)

For an immersion `X` into almost Kähler data (`IsAK d O`, `IsLagH d X Ω`), the potential
`potH d X = div_g(g⁻¹ μ)` equals `−g^{cd} g^{ab} (∇C)(d, a, b, c)`, with `∇C = SXH d X 1`.  The proof mirrors
tier 1 (`ImmDiv.potX_eq_div`): the induced Christoffel symbols `gamH` are compatible with the induced metric
(`pb_gH_deriv'`, from `∂h = chr h + h chr`), hence `∂ g⁻¹`, `∂ √det g` (`pb_ginv_deriv`, `pb_vol_deriv`), hence
`potH` is the divergence `g^{ac}(∂_a μ_c − Γ^e_{ac} μ_e)` (`pb_potH_div`), which is `−g^{ab} g^{pq} ∇_a C_{pqb}`.
For a graph this is `potSymH` (`potH_graphH_eq_potSymH`).
-/

open scoped ContDiff Matrix Topology
open CWFlow.Interp

namespace CWFlow.AK

open CWFlow.Extension

section pot

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
variable {d : AKData ι} {O : Set (EuclideanSpace ℝ ι)}
  {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {x : EuclideanSpace ℝ (Fin n)}

/-! ### Symmetries of `h` and `chr` -/

theorem pb_h_symm (hd : IsAK d O) {y : EuclideanSpace ℝ ι} (hy : y ∈ O) (i j : ι) :
    d.h y i j = d.h y j i := by
  have h := congrFun (congrFun (hd.h_pos y hy).isHermitian i) j
  simpa [Matrix.conjTranspose_apply] using h.symm

theorem pb_hinv_symm (hd : IsAK d O) {y : EuclideanSpace ℝ ι} (hy : y ∈ O) (k l : ι) :
    (d.h y)⁻¹ k l = (d.h y)⁻¹ l k := by
  have hH := (hd.h_pos y hy).isHermitian
  have h2 := congrFun (congrFun hH.inv k) l
  simpa [Matrix.conjTranspose_apply] using h2.symm

theorem pb_chr_lower (hd : IsAK d O) {y : EuclideanSpace ℝ ι} (hy : y ∈ O) (i j l : ι) :
    ∑ k, chr d y i j k * d.h y k l =
      (pd (fun y' => d.h y' j l) y i + pd (fun y' => d.h y' i l) y j -
        pd (fun y' => d.h y' i j) y l) / 2 := by
  have hu : IsUnit (d.h y).det := (Matrix.isUnit_iff_isUnit_det _).1 (hd.h_pos y hy).isUnit
  have hI : (d.h y)⁻¹ * d.h y = 1 := Matrix.nonsing_inv_mul _ hu
  have key : ∀ m, ∑ k, (d.h y)⁻¹ k m * d.h y k l = if m = l then 1 else 0 := by
    intro m
    have := congrFun (congrFun hI m) l
    simp only [Matrix.mul_apply, Matrix.one_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => by rw [pb_hinv_symm hd hy k m]
  set C : ι → ℝ := fun m => (pd (fun y' => d.h y' j m) y i + pd (fun y' => d.h y' i m) y j -
    pd (fun y' => d.h y' i j) y m) / 2 with hC
  show ∑ k, (∑ m, (d.h y)⁻¹ k m * C m) * d.h y k l = C l
  have e : ∀ k, (∑ m, (d.h y)⁻¹ k m * C m) * d.h y k l =
      ∑ m, C m * ((d.h y)⁻¹ k m * d.h y k l) := by
    intro k
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => by ring
  simp only [e]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, key]
  simp

theorem pb_pd_symm (hd : IsAK d O) {y : EuclideanSpace ℝ ι} (hy : y ∈ O) (a i j : ι) :
    pd (fun y' => d.h y' i j) y a = pd (fun y' => d.h y' j i) y a := by
  unfold pd
  have : (fun y' => d.h y' i j) =ᶠ[nhds y] fun y' => d.h y' j i := by
    filter_upwards [hd.isOpen.mem_nhds hy] with y' hy' using pb_h_symm hd hy' i j
  rw [this.fderiv_eq]

theorem pb_chr_symm (hd : IsAK d O) {y : EuclideanSpace ℝ ι} (hy : y ∈ O) (i j k : ι) :
    chr d y i j k = chr d y j i k := by
  unfold chr
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pb_pd_symm hd hy l i j]
  ring

theorem pb_B_symm (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω)
    (a b : Fin n) (k : ι) : BH d X x a b k = BH d X x b a k := by
  unfold BH
  congr 1
  · exact iv_d2_symm hX.isOpen hX.smooth hx a b k
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [pb_chr_symm hd (hXO x hx) j i k]
    ring

theorem pb_gam_symm (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω)
    (a b c : Fin n) : gamH d X x ![a, b, c] = gamH d X x ![b, a, c] := by
  rw [gamH_apply, gamH_apply]
  simp only [pb_B_symm hd hX hXO hx a b]

/-! ### Derivative of the induced metric -/

theorem pb_fderiv_hX (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω)
    (i j : ι) (a : Fin n) :
    fderiv ℝ (fun y => d.h (X y) i j) x (ebn a) =
      ∑ k, pd (fun y' => d.h y' i j) (X x) k * dXi X x a k := by
  have hf : DifferentiableAt ℝ (fun y' => d.h y' i j) (X x) :=
    iv_diff hd.isOpen (hd.smooth_h i j) (hXO x hx)
  have hXd : DifferentiableAt ℝ X x := iv_diff hX.isOpen hX.smooth hx
  have h1 : fderiv ℝ (fun y => d.h (X y) i j) x =
      (fderiv ℝ (fun y' => d.h y' i j) (X x)).comp (fderiv ℝ X x) := fderiv_comp x hf hXd
  rw [h1, ContinuousLinearMap.comp_apply,
    iv_lin_expand (fderiv ℝ (fun y' => d.h y' i j) (X x)) (fderiv ℝ X x (ebn a))]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [pd, dXi, mul_comm]

theorem pb_fderiv_dXi (hX : IsLagH d X Ω) (hx : x ∈ Ω) (e p : Fin n) (i : ι) :
    fderiv ℝ (fun y => dXi X y p i) x (ebn e) = ddXi X x e p i :=
  (iv_pd_jac hX.isOpen hX.smooth hx e p i).2

theorem pb_gH_deriv (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω)
    (p q e : Fin n) :
    fderiv ℝ (fun y => gH d X y p q) x (ebn e) =
      ∑ i, ∑ j, ((∑ k, pd (fun y' => d.h y' i j) (X x) k * dXi X x e k) * dXi X x p i * dXi X x q j +
        d.h (X x) i j * ddXi X x e p i * dXi X x q j +
        d.h (X x) i j * dXi X x p i * ddXi X x e q j) := by
  have hh : ∀ i j, HasFDerivAt (fun y => d.h (X y) i j)
      (fderiv ℝ (fun y => d.h (X y) i j) x) x :=
    fun i j => (iv_hX_diff hd hX hXO hx i j).hasFDerivAt
  have hp : ∀ (p : Fin n) (i : ι), HasFDerivAt (fun y => dXi X y p i)
      (fderiv ℝ (fun y => dXi X y p i) x) x :=
    fun p i => (iv_dXi_diff hX hx p i).hasFDerivAt
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      ((hh i j).fun_mul (hp p i)).fun_mul (hp q j)
  have hfun : (fun y => gH d X y p q) =
      fun y => ∑ i, ∑ j, d.h (X y) i j * dXi X y p i * dXi X y q j := rfl
  rw [hfun, hs.fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pb_fderiv_hX hd hX hXO hx i j e, pb_fderiv_dXi hX hx e p i, pb_fderiv_dXi hX hx e q j]
  ring

theorem pb_gH_symm (hd : IsAK d O) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω) (p q : Fin n) :
    gH d X x p q = gH d X x q p := by
  simp only [gH]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pb_h_symm hd (hXO x hx) i j]
  ring

theorem pb_gi_symm (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω)
    (a b : Fin n) : (gH d X x)⁻¹ a b = (gH d X x)⁻¹ b a := by
  have hH := (iv_gH_posdef hd hX hXO hx).isHermitian
  have h2 := congrFun (congrFun hH.inv a) b
  simpa [Matrix.conjTranspose_apply] using h2.symm

theorem pb_gam_contract (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O)
    (hx : x ∈ Ω) (a b q : Fin n) :
    ∑ e, gamH d X x ![a, b, e] * gH d X x e q =
      ∑ i, ∑ j, d.h (X x) i j * BH d X x a b i * dXi X x q j := by
  have hGiG : (gH d X x)⁻¹ * gH d X x = 1 :=
    Matrix.nonsing_inv_mul _ (iv_gH_unit hd hX hXO hx)
  simp only [gamH_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h : ∀ f, ∑ e, (gH d X x)⁻¹ e f *
      (∑ i, ∑ j, d.h (X x) i j * BH d X x a b i * dXi X x f j) * gH d X x e q =
      (∑ i, ∑ j, d.h (X x) i j * BH d X x a b i * dXi X x f j) * (if f = q then 1 else 0) := by
    intro f
    have hf : ∑ e, (gH d X x)⁻¹ f e * gH d X x e q = if f = q then 1 else 0 := by
      have := congrFun (congrFun hGiG f) q
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    rw [← hf, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by rw [pb_gi_symm hd hX hXO hx e f]; ring
  simp only [h]
  simp

theorem pb_gH_deriv' (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω)
    (p q e : Fin n) :
    fderiv ℝ (fun y => gH d X y p q) x (ebn e) =
      ∑ f, (gamH d X x ![e, p, f] * gH d X x f q + gamH d X x ![e, q, f] * gH d X x p f) := by
  have h2 : ∑ f, gamH d X x ![e, q, f] * gH d X x p f =
      ∑ f, gamH d X x ![e, q, f] * gH d X x f p :=
    Finset.sum_congr rfl fun f _ => by rw [pb_gH_symm hd hXO hx p f]
  rw [pb_gH_deriv hd hX hXO hx p q e, Finset.sum_add_distrib, pb_gam_contract hd hX hXO hx e p q,
    h2, pb_gam_contract hd hX hXO hx e q p]
  exact (pb_alg_F1 (d.h (X x)) (pb_h_symm hd (hXO x hx))
    (fun a b c => pd (fun y' => d.h y' b c) (X x) a)
    (fun a b c => pb_pd_symm hd (hXO x hx) a b c) (fun k l i => chr d (X x) k l i)
    (fun k l j => pb_chr_lower hd (hXO x hx) k l j) (fun k => dXi X x e k) (dXi X x p) (dXi X x q)
    (ddXi X x e p) (ddXi X x e q)).symm

/-! ### Derivative of the inverse metric and of the volume -/

theorem pb_K_eq (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω)
    (e : Fin n) :
    (Matrix.of fun p q => fderiv ℝ (fun y => gH d X y p q) x (ebn e)) =
      (Matrix.of fun p f => gamH d X x ![e, p, f]) * gH d X x +
        ((Matrix.of fun p f => gamH d X x ![e, p, f]) * gH d X x)ᵀ := by
  ext p q
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.mul_apply]
  rw [pb_gH_deriv' hd hX hXO hx p q e, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun f _ => by rw [pb_gH_symm hd hXO hx f p]

theorem pb_ginv_deriv (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω)
    (a b e : Fin n) :
    fderiv ℝ (fun y => (gH d X y)⁻¹ a b) x (ebn e) =
      -∑ f, ((gH d X x)⁻¹ a f * gamH d X x ![e, f, b] +
        (gH d X x)⁻¹ b f * gamH d X x ![e, f, a]) := by
  have hf : ∀ k l, HasFDerivAt (fun y => gH d X y k l) (fderiv ℝ (fun y => gH d X y k l) x) x :=
    fun k l => (iv_gH_diff hd hX hXO hx k l).hasFDerivAt
  have hunit := iv_gH_unit hd hX hXO hx
  rw [iv_inv_fderiv (f := fun y => gH d X y) hf hunit (ebn e) a b]
  have hGGi : gH d X x * (gH d X x)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
  have hGiG : (gH d X x)⁻¹ * gH d X x = 1 := Matrix.nonsing_inv_mul _ hunit
  have hGs : (gH d X x)ᵀ = gH d X x := by
    ext p q; exact pb_gH_symm hd hXO hx q p
  set K : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun p q => fderiv ℝ (fun y => gH d X y p q) x (ebn e)
    with hK
  set Γm : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun p f => gamH d X x ![e, p, f] with hΓ
  have h2 : K = Γm * gH d X x + (Γm * gH d X x)ᵀ := pb_K_eq hd hX hXO hx e
  have h1 : (-((gH d X x)⁻¹ * K * (gH d X x)⁻¹)) * gH d X x + (gH d X x)⁻¹ * K = 0 := by
    rw [Matrix.neg_mul, Matrix.mul_assoc _ (gH d X x)⁻¹ (gH d X x), hGiG, Matrix.mul_one]
    exact neg_add_cancel _
  have hmat := ip_mat_alg (gH d X x) (gH d X x)⁻¹ (-((gH d X x)⁻¹ * K * (gH d X x)⁻¹)) K Γm hGs
    hGGi hGiG h1 h2
  have h3 := congrFun (congrFun hmat a) b
  simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    hΓ, Matrix.of_apply, hK] at h3
  rw [neg_inj] at h3 ⊢
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_mul] at h3
  rw [Finset.sum_comm] at h3
  rw [h3]
  congr 1
  exact Finset.sum_congr rfl fun f _ => by rw [pb_gi_symm hd hX hXO hx f b]; ring

theorem pb_vol_deriv (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω)
    (e : Fin n) :
    fderiv ℝ (fun y => volH d X y) x (ebn e) = volH d X x * ∑ p, gamH d X x ![e, p, p] := by
  have hf : ∀ k l, HasFDerivAt (fun y => gH d X y k l) (fderiv ℝ (fun y => gH d X y k l) x) x :=
    fun k l => (iv_gH_diff hd hX hXO hx k l).hasFDerivAt
  have hunit := iv_gH_unit hd hX hXO hx
  have hpos := (iv_gH_posdef hd hX hXO hx).det_pos
  have hdet := iv_hasFDerivAt_det (f := fun y => gH d X y) hf
  have hvol := hdet.sqrt hpos.ne'
  have hD := iv_det_fderiv (f := fun y => gH d X y) hf hunit (ebn e)
  have hGGi : gH d X x * (gH d X x)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
  have hGs : (gH d X x)ᵀ = gH d X x := by
    ext p q; exact pb_gH_symm hd hXO hx q p
  have hGis : ((gH d X x)⁻¹)ᵀ = (gH d X x)⁻¹ := by
    ext p q; exact pb_gi_symm hd hX hXO hx q p
  have h2 := pb_K_eq hd hX hXO hx e
  set K : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun p q => fderiv ℝ (fun y => gH d X y p q) x (ebn e)
    with hK
  set Γm : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun p f => gamH d X x ![e, p, f] with hΓ
  have hS : ∑ i, ∑ j, (gH d X x)⁻¹ i j * fderiv ℝ (fun y => gH d X y j i) x (ebn e) =
      2 * ∑ p, gamH d X x ![e, p, p] := by
    have h0 : ∑ i, ∑ j, (gH d X x)⁻¹ i j * fderiv ℝ (fun y => gH d X y j i) x (ebn e) =
        Matrix.trace ((gH d X x)⁻¹ * K) := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, hK]
    have t1 : Matrix.trace ((gH d X x)⁻¹ * (Γm * gH d X x)) = Matrix.trace Γm := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hGGi, Matrix.mul_one]
    have t2 : Matrix.trace ((gH d X x)⁻¹ * (Γm * gH d X x)ᵀ) = Matrix.trace Γm := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, hGis,
        Matrix.mul_assoc, hGGi, Matrix.mul_one]
    rw [h0, h2, Matrix.mul_add, Matrix.trace_add, t1, t2]
    simp [Matrix.trace, Matrix.diag, hΓ]
    ring
  have hD' : ∀ L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ, L = fderiv ℝ (fun w => (gH d X w).det) x →
      L (ebn e) = (gH d X x).det * (2 * ∑ p, gamH d X x ![e, p, p]) := by
    intro L hL
    rw [hL, hD, ← hS]
  have hfun : (fun y => volH d X y) = fun y => Real.sqrt (gH d X y).det := rfl
  rw [hfun, hvol.fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [hD' _ hdet.fderiv.symm]
  have hs0 : Real.sqrt (gH d X x).det ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hsq : Real.sqrt (gH d X x).det * Real.sqrt (gH d X x).det = (gH d X x).det :=
    Real.mul_self_sqrt hpos.le
  show _ = Real.sqrt (gH d X x).det * _
  rw [one_div, inv_mul_eq_iff_eq_mul₀ (mul_ne_zero two_ne_zero hs0)]
  calc (gH d X x).det * (2 * ∑ p, gamH d X x ![e, p, p])
      = (Real.sqrt (gH d X x).det * Real.sqrt (gH d X x).det) * (2 * ∑ p, gamH d X x ![e, p, p]) := by
        rw [hsq]
    _ = _ := by ring

/-! ### `potH` as a divergence, and as `−g^{cd} g^{ab} ∇_d C_{abc}` -/

theorem pb_potH_div (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω) :
    potH d X x = ∑ a, ∑ c, (gH d X x)⁻¹ a c *
      (fderiv ℝ (fun y => muH d X y c) x (ebn a) - ∑ e, gamH d X x ![a, c, e] * muH d X x e) := by
  have hv := (iv_vol_diff hd hX hXO hx).hasFDerivAt
  have hgi : ∀ a b, HasFDerivAt (fun y => (gH d X y)⁻¹ a b)
      (fderiv ℝ (fun y => (gH d X y)⁻¹ a b) x) x :=
    fun a b => (iv_ginv_diff hd hX hXO hx a b).hasFDerivAt
  have hmu : ∀ b, HasFDerivAt (fun y => muH d X y b) (fderiv ℝ (fun y => muH d X y b) x) x :=
    fun b => (iv_mu_diff hd hX hXO hx b).hasFDerivAt
  have hflux : ∀ a, fderiv ℝ (fun y => volH d X y * ∑ b, (gH d X y)⁻¹ a b * muH d X y b) x (ebn a) =
      volH d X x * ∑ b, ((gH d X x)⁻¹ a b * fderiv ℝ (fun y => muH d X y b) x (ebn a) +
        muH d X x b * fderiv ℝ (fun y => (gH d X y)⁻¹ a b) x (ebn a)) +
      (∑ b, (gH d X x)⁻¹ a b * muH d X x b) * fderiv ℝ (fun y => volH d X y) x (ebn a) := by
    intro a
    have hs := hv.fun_mul (HasFDerivAt.fun_sum (u := Finset.univ) fun b _ =>
      (hgi a b).fun_mul (hmu b))
    rw [hs.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sum_apply, smul_eq_mul]
  have hvne : volH d X x ≠ 0 := (Real.sqrt_pos.2 (iv_gH_posdef hd hX hXO hx).det_pos).ne'
  unfold potH
  simp only [hflux, pb_vol_deriv hd hX hXO hx, pb_ginv_deriv hd hX hXO hx]
  exact pb_alg_div (fun a b => (gH d X x)⁻¹ a b) (pb_gi_symm hd hX hXO hx)
    (fun a b c => gamH d X x ![a, b, c]) (pb_gam_symm hd hX hXO hx) (volH d X x) hvne
    (fun b => muH d X x b) (fun a b => fderiv ℝ (fun y => muH d X y b) x (ebn a))

theorem pb_SXH_one (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω)
    (a b c e : Fin n) :
    SXH d X 1 x ![e, a, b, c] =
      fderiv ℝ (fun y => CH d X y a b c) x (ebn e) -
        ∑ f, (gamH d X x ![e, a, f] * CH d X x f b c + gamH d X x ![e, b, f] * CH d X x a f c +
          gamH d X x ![e, c, f] * CH d X x a b f) := by
  have hcd : DifferentiableAt ℝ (cHZ d X) x :=
    (differentiableAt_piLp 2).2 fun I => iv_CH_diff hd hX hXO hx (I 0) (I 1) (I 2)
  have h : SXH d X 1 x = curryZ (fderiv ℝ (SXH d X 0) x) - actG (gamH d X x) (SXH d X 0 x) :=
    SXH_succ d X 0 x
  have e1 : curryZ (fderiv ℝ (cHZ d X) x) ![e, a, b, c] =
      fderiv ℝ (fun y => CH d X y a b c) x (ebn e) := by
    rw [curryZ_apply, ip_tail4]
    exact CWFlow.Interp.fderiv_piLp_apply hcd (ebn e) ![a, b, c]
  have e2 : actG (gamH d X x) (cHZ d X x) ![e, a, b, c] =
      ∑ f, (gamH d X x ![e, a, f] * CH d X x f b c + gamH d X x ![e, b, f] * CH d X x a f c +
        gamH d X x ![e, c, f] * CH d X x a b f) := by
    rw [actG_apply, Fin.sum_univ_three]
    simp only [ip_tail4, ip_upd0, ip_upd1, ip_upd2, Finset.sum_add_distrib]
    rfl
  rw [h, SXH_zero, PiLp.sub_apply, e1, e2]

omit [DecidableEq ι] in
theorem pb_ginvZH_apply (c e : Fin n) : ginvZH d X x ![c, e] = (gH d X x)⁻¹ c e := rfl

/-- `potH d X = −g^{cd} g^{ab} (∇_d C)_{abc}`. -/
theorem potH_eq_SXH (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω) :
    potH d X x = -∑ a, ∑ b, ∑ c, ∑ e, ginvZH d X x ![c, e] * ginvZH d X x ![a, b] *
      SXH d X 1 x ![e, a, b, c] := by
  have hmu : ∀ c e, fderiv ℝ (fun y => muH d X y c) x (ebn e) =
      -∑ a, ∑ b, (fderiv ℝ (fun y => (gH d X y)⁻¹ a b) x (ebn e) * CH d X x a b c +
        (gH d X x)⁻¹ a b * fderiv ℝ (fun y => CH d X y a b c) x (ebn e)) := by
    intro c e
    have hdd : HasFDerivAt (fun y => muH d X y c)
        (-∑ a, ∑ b, ((gH d X x)⁻¹ a b • fderiv ℝ (fun y => CH d X y a b c) x +
          CH d X x a b c • fderiv ℝ (fun y => (gH d X y)⁻¹ a b) x)) x :=
      (HasFDerivAt.fun_sum fun a _ => HasFDerivAt.fun_sum fun b _ =>
        ((iv_ginv_diff hd hX hXO hx a b).hasFDerivAt).fun_mul
          (iv_CH_diff hd hX hXO hx a b c).hasFDerivAt).fun_neg
    rw [hdd.fderiv]
    simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [neg_inj]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hmuX : ∀ e, muH d X x e = -∑ a, ∑ b, (gH d X x)⁻¹ a b * CH d X x a b e := fun e => rfl
  rw [pb_potH_div hd hX hXO hx]
  symm
  rw [ip_sum4, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d' _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [hmu c d', hmuX, pb_ginvZH_apply, pb_SXH_one hd hX hXO hx]
  rw [pb_gi_symm hd hX hXO hx d' c]
  exact (ip_alg_dc (fun a b => (gH d X x)⁻¹ a b) (fun a b => pb_gi_symm hd hX hXO hx a b)
    (fun e b => gamH d X x ![d', e, b]) (fun e => gamH d X x ![d', c, e])
    (fun a b e => CH d X x a b e)
    (fun a b => fderiv ℝ (fun y => CH d X y a b c) x (ebn d'))
    (fun a b => fderiv ℝ (fun y => (gH d X y)⁻¹ a b) x (ebn d')) c
    (fun a b => pb_ginv_deriv hd hX hXO hx a b d') ((gH d X x)⁻¹ c d')).symm

end pot

/-! ### The graph -/

/-- **The potential of a graph is the jet symbol `potSymH`.**  For Darboux data `d` on `O`, a smooth `φ`, `N ≥ 4`
and a point `x` where the graph lies in `O`. -/
theorem potH_graphH_eq_potSymH {n : ℕ} {d : AKData (Fin n ⊕ Fin n)}
    {O : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hd : IsDarboux d O)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ) {N : ℕ} (hN : 4 ≤ N)
    {x : EuclideanSpace ℝ (Fin n)} (hx : graphH φ x ∈ O) :
    potH d (graphH φ) x = potSymH d (jp N φ x) := by
  have hV := isOpen_graphH_preimage hd.isOpen hφ
  have hL : IsLagH d (graphH φ) {y | graphH φ y ∈ O} :=
    isLagH_graphH hd hV hφ.contDiffOn (fun y hy => hy)
  rw [potH_eq_SXH hd.toIsAK hL (fun y hy => hy) hx]
  unfold potSymH
  rw [SXH_graphH hd.toIsAK hφ 1 (by omega) hx]
  simp only [ginvZH_graphH (N := N) (by omega) hφ]

/-- info: 'CWFlow.AK.potH_eq_SXH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms potH_eq_SXH

/-- info: 'CWFlow.AK.potH_graphH_eq_potSymH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms potH_graphH_eq_potSymH

end CWFlow.AK
