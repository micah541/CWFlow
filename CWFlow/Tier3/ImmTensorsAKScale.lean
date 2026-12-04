import CWFlow.Tier3.ImmTensorsAK
import CWFlow.Tier3.ScaleData

/-!
# Coordinate tensors of an immersion under scaling of the metric (P14a, part 3)

For `scaleAK c d = (c h, J, c ω)` (`c > 0`) and an immersion `X`:

* `chr`, `BH`, `gamH` are unchanged; `gH`, `CH`, `cHZ`, `SXH k` are multiplied by `c`; `ginvZH` by `c⁻¹`;
  `volH` by `√c ^ n`;
* `eDensH_scaleAK`: `eDensH (scaleAK c d) X k = (c⁻¹ ^ (k + 3) * c ^ 2 * √c ^ n) * eDensH d X k`
  (that is `c ^ (n/2 - k - 1)`), `aNormSqH_scaleAK`: `aNormSqH (scaleAK c d) X = c⁻¹ * aNormSqH d X`;
* `potH_scaleAK`: `potH (scaleAK c d) X = c⁻¹ * potH d X`, `velH_scaleAK`: `velH (scaleAK c d) X = (c⁻¹)² • velH d X`
  (with `c = λ²`: `λ⁻²` and `λ⁻⁴`).
-/

open scoped ContDiff Matrix Topology

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

open CWFlow.Extension

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
variable {d : AKData ι} {O : Set (EuclideanSpace ℝ ι)}
  {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {x : EuclideanSpace ℝ (Fin n)} {c : ℝ}

theorem ginv_scale {κ : Type*} [Fintype κ] [DecidableEq κ] {g : Matrix κ κ ℝ} (hc : 0 < c) (hu : IsUnit g.det) :
    (c • g)⁻¹ = c⁻¹ • g⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
    Matrix.mul_nonsing_inv _ hu]

theorem hinv_scale (hc : 0 < c) (hd : IsAK d O) {y : EuclideanSpace ℝ ι} (hy : y ∈ O) :
    ((scaleAK c d).h y)⁻¹ = c⁻¹ • (d.h y)⁻¹ := by
  have hu : IsUnit (d.h y).det := (Matrix.isUnit_iff_isUnit_det _).1 (hd.h_pos y hy).isUnit
  have h := ginv_scale hc hu
  exact h

theorem chr_scale (hc : 0 < c) (hd : IsAK d O) {y : EuclideanSpace ℝ ι} (hy : y ∈ O) (i j k : ι) :
    chr (scaleAK c d) y i j k = chr d y i j k := by
  have hpd : ∀ j l i, pd (fun y' => (scaleAK c d).h y' j l) y i =
      c * pd (fun y' => d.h y' j l) y i := by
    intro j l i
    have hdf : DifferentiableAt ℝ (fun y' => d.h y' j l) y :=
      iv_diff hd.isOpen (hd.smooth_h j l) hy
    show fderiv ℝ (fun y' => c * d.h y' j l) y (ebW i) =
      c * fderiv ℝ (fun y' => d.h y' j l) y (ebW i)
    rw [fderiv_const_mul hdf]
    rfl
  unfold chr
  simp only [hpd, hinv_scale hc hd hy, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  have := hc.ne'
  field_simp

theorem gH_scale (c : ℝ) (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin n)) : gH (scaleAK c d) X x = c • gH d X x := by
  ext a b
  simp only [gH, scaleAK, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem BH_scale (hc : 0 < c) (hd : IsAK d O) (hXO : X x ∈ O) (a b : Fin n) (k : ι) :
    BH (scaleAK c d) X x a b k = BH d X x a b k := by
  unfold BH
  simp only [chr_scale hc hd hXO]

theorem CH_scale (hc : 0 < c) (hd : IsAK d O) (hXO : X x ∈ O) (a b e : Fin n) :
    CH (scaleAK c d) X x a b e = c * CH d X x a b e := by
  unfold CH
  simp only [BH_scale hc hd hXO]
  simp only [scaleAK, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem cHZ_scale (hc : 0 < c) (hd : IsAK d O) (hXO : X x ∈ O) :
    cHZ (scaleAK c d) X x = c • cHZ d X x := by
  ext I
  simp only [cHZ, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul]
  exact CH_scale hc hd hXO _ _ _

theorem gamH_scale (hc : 0 < c) (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O)
    (hx : x ∈ Ω) : gamH (scaleAK c d) X x = gamH d X x := by
  ext I
  simp only [gamH, PiLp.toLp_apply]
  rw [gH_scale, ginv_scale hc (iv_gH_unit hd hX hXO hx)]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hs : ∀ (i j : ι) (B v : ℝ), (scaleAK c d).h (X x) i j * B * v =
      c * (d.h (X x) i j * B * v) := fun i j B v => by
    simp only [scaleAK, Matrix.smul_apply, smul_eq_mul]; ring
  simp only [BH_scale hc hd (hXO x hx), hs, ← Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
  have := hc.ne'
  field_simp

theorem SXH_scale (hc : 0 < c) (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O)
    (k : ℕ) : ∀ x ∈ Ω, SXH (scaleAK c d) X k x = c • SXH d X k x := by
  induction k with
  | zero => exact fun x hx => cHZ_scale hc hd (hXO x hx)
  | succ k ih =>
    intro x hx
    have hev : SXH (scaleAK c d) X k =ᶠ[𝓝 x] c • SXH d X k := by
      filter_upwards [hX.isOpen.mem_nhds hx] with y hy using ih y hy
    have hf : fderiv ℝ (SXH (scaleAK c d) X k) x = c • fderiv ℝ (SXH d X k) x := by
      rw [hev.fderiv_eq]
      exact congrFun (fderiv_const_smul_field c) x
    rw [SXH_succ, SXH_succ, hf, ih x hx, gamH_scale hc hd hX hXO hx, map_smul, map_smul,
      smul_sub]

theorem ginvZH_scale (hc : 0 < c) (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O)
    (hx : x ∈ Ω) : ginvZH (scaleAK c d) X x = c⁻¹ • ginvZH d X x := by
  ext I
  simp only [ginvZH, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul]
  rw [gH_scale, ginv_scale hc (iv_gH_unit hd hX hXO hx)]
  rfl

theorem gNormSq_smul {m : ℕ} (s r : ℝ) (h : Z n 2) (T : Z n m) :
    gNormSq (s • h) (r • T) = s ^ m * r ^ 2 * gNormSq h T := by
  unfold gNormSq
  simp only [PiLp.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  ring

theorem volH_scale (hc : 0 < c) (d : AKData ι)
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ (Fin n)) :
    volH (scaleAK c d) X x = Real.sqrt c ^ n * volH d X x := by
  unfold volH
  rw [gH_scale, Matrix.det_smul, Fintype.card_fin, Real.sqrt_mul (pow_nonneg hc.le n)]
  congr 1
  have : c ^ n = (Real.sqrt c ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hc.le]
  rw [this, Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg c) n)]

/-- `eDensH (c h) X k = c ^ (n/2 - k - 1) eDensH h X k`, written with natural powers. -/
theorem eDensH_scaleAK (hc : 0 < c) (hd : IsAK d O) (hX : IsLagH d X Ω)
    (hXO : ∀ x ∈ Ω, X x ∈ O) (k : ℕ) (hx : x ∈ Ω) :
    eDensH (scaleAK c d) X k x =
      (c⁻¹ ^ (k + 3) * c ^ 2 * Real.sqrt c ^ n) * eDensH d X k x := by
  unfold eDensH
  rw [ginvZH_scale hc hd hX hXO hx, SXH_scale hc hd hX hXO k x hx, gNormSq_smul,
    volH_scale hc]
  ring

/-- `|C|²` scales like `c⁻¹`. -/
theorem aNormSqH_scaleAK (hc : 0 < c) (hd : IsAK d O) (hX : IsLagH d X Ω)
    (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω) :
    aNormSqH (scaleAK c d) X x = c⁻¹ * aNormSqH d X x := by
  unfold aNormSqH
  rw [ginvZH_scale hc hd hX hXO hx, cHZ_scale hc hd (hXO x hx), gNormSq_smul]
  have := hc.ne'
  field_simp

theorem muH_scale (hc : 0 < c) (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O)
    (hx : x ∈ Ω) (e : Fin n) : muH (scaleAK c d) X x e = muH d X x e := by
  unfold muH
  rw [gH_scale, ginv_scale hc (iv_gH_unit hd hX hXO hx)]
  simp only [CH_scale hc hd (hXO x hx), Matrix.smul_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have := hc.ne'
  field_simp

theorem potH_scaleAK (hc : 0 < c) (hd : IsAK d O) (hX : IsLagH d X Ω)
    (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω) :
    potH (scaleAK c d) X x = c⁻¹ * potH d X x := by
  have hs : Real.sqrt c ^ n ≠ 0 := pow_ne_zero _ (Real.sqrt_pos.2 hc).ne'
  have hflux : ∀ a : Fin n, (fun x' => volH (scaleAK c d) X x' *
      ∑ b, (gH (scaleAK c d) X x')⁻¹ a b * muH (scaleAK c d) X x' b) =ᶠ[𝓝 x]
      (Real.sqrt c ^ n * c⁻¹) • (fun x' => volH d X x' * ∑ b, (gH d X x')⁻¹ a b * muH d X x' b) := by
    intro a
    filter_upwards [hX.isOpen.mem_nhds hx] with y hy
    simp only [Pi.smul_apply, smul_eq_mul, volH_scale hc, gH_scale,
      ginv_scale hc (iv_gH_unit hd hX hXO hy), muH_scale hc hd hX hXO hy, Matrix.smul_apply]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have h1 : ∀ a : Fin n, fderiv ℝ (fun x' => volH (scaleAK c d) X x' *
      ∑ b, (gH (scaleAK c d) X x')⁻¹ a b * muH (scaleAK c d) X x' b) x =
      (Real.sqrt c ^ n * c⁻¹) • fderiv ℝ
        (fun x' => volH d X x' * ∑ b, (gH d X x')⁻¹ a b * muH d X x' b) x := by
    intro a
    rw [(hflux a).fderiv_eq]
    exact congrFun (fderiv_const_smul_field (Real.sqrt c ^ n * c⁻¹)) x
  unfold potH
  rw [volH_scale hc]
  simp only [h1, ContinuousLinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  have := hc.ne'
  rw [mul_inv]
  field_simp

theorem velH_scaleAK (hc : 0 < c) (hd : IsAK d O) (hX : IsLagH d X Ω)
    (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω) :
    velH (scaleAK c d) X x = (c⁻¹ ^ 2) • velH d X x := by
  have hev : potH (scaleAK c d) X =ᶠ[𝓝 x] c⁻¹ • potH d X := by
    filter_upwards [hX.isOpen.mem_nhds hx] with y hy using potH_scaleAK hc hd hX hXO hy
  have hf : fderiv ℝ (potH (scaleAK c d) X) x = c⁻¹ • fderiv ℝ (potH d X) x := by
    rw [hev.fderiv_eq]
    exact congrFun (fderiv_const_smul_field c⁻¹) x
  ext i
  simp only [velH, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, hf, gH_scale,
    ginv_scale hc (iv_gH_unit hd hX hXO hx)]
  simp only [scaleAK, Matrix.smul_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  ring

/-- info: 'CWFlow.AK.eDensH_scaleAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eDensH_scaleAK

/-- info: 'CWFlow.AK.aNormSqH_scaleAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms aNormSqH_scaleAK

/-- info: 'CWFlow.AK.potH_scaleAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms potH_scaleAK

/-- info: 'CWFlow.AK.velH_scaleAK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms velH_scaleAK

end CWFlow.AK
