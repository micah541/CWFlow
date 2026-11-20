import CWFlow.AK.InvarianceDiv

/-!
# The potential as a function of the 3-jet (tier 2, blueprint §2)

`potH d X x` (`AK/Defs.lean`) is `div_g(g⁻¹ μ)` and involves the derivatives of `X` up to order three. This file
writes it as a function `PotH d (X x, DX x, D²X x) (D³X x)` of the jets, the tier-2 analogue of tier 1's
`PotMP`/`PotOf`.

* `Jet2 n ι`: jets `(y, L, Q)` of order `≤ 2`, all derivatives as `ContinuousMultilinearMap`s.
* `gJ, BJ, CJ, muJ, volJ, fluxJ`: the literal analogues of `gH, BH, CH, muH, volH, fluxH` on `Jet2`
  (`dXi X x a i ↦ L ![e_a] i`, `ddXi X x a b i ↦ Q ![e_a, e_b] i`, `X x ↦ y`).
* `shiftJ p R a`: the derivative in the direction `e_a` of the jet map `x ↦ (X x, D X x, D²X x)`, whose value at
  `x` is `p` and whose third derivative is `R`.
* `PotH d p R = (volJ p)⁻¹ ∑ₐ D fluxJ(p)(shiftJ p R a)`.

Main results:
* `potH_eq_PotH` (locality): `potH d X x = PotH d (jet₂ X x) (D³X x)`.
* `contDiffAt_PotH`: `PotH` is `C^∞` near `(p, R)` when `p.1 ∈ O` and the first-order part of `p` is injective.
* `PotH_add_top`: `PotH` is affine in `R` with principal coefficient `−g^{ab} g^{ce} ω(L e_b, S(e_a, e_c, e_e))`.

The curry convention: `iteratedFDeriv ℝ (k+1) X x ![v, …] = fderiv ℝ (iteratedFDeriv ℝ k X) x v …`, so the derivative
of the jet map in the direction `v` has slots `curryLeft v` (the differentiated variable is the first argument).
-/

open scoped ContDiff Matrix Topology

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- Jets of order `≤ 2` at a point: `(y, L, Q) = (X x, D X x, D²X x)`. -/
abbrev Jet2 (n : ℕ) (ι : Type*) [Fintype ι] :=
  EuclideanSpace ℝ ι × (EuclideanSpace ℝ (Fin n) [×1]→L[ℝ] EuclideanSpace ℝ ι) ×
    (EuclideanSpace ℝ (Fin n) [×2]→L[ℝ] EuclideanSpace ℝ ι)

/-- The induced metric of a 2-jet. -/
noncomputable def gJ (d : AKData ι) (p : Jet2 n ι) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b => ∑ i, ∑ j, d.h p.1 i j * p.2.1 ![ebn a] i * p.2.1 ![ebn b] j

/-- The Hessian of the map of a 2-jet. -/
noncomputable def BJ (d : AKData ι) (p : Jet2 n ι) (a b : Fin n) (k : ι) : ℝ :=
  p.2.2 ![ebn a, ebn b] k + ∑ i, ∑ j, chr d p.1 i j k * p.2.1 ![ebn a] i * p.2.1 ![ebn b] j

/-- The Lagrangian second fundamental form of a 2-jet. -/
noncomputable def CJ (d : AKData ι) (p : Jet2 n ι) (a b c : Fin n) : ℝ :=
  ∑ k, ∑ l, d.om p.1 k l * p.2.1 ![ebn c] k * BJ d p a b l

/-- The mean curvature form of a 2-jet. -/
noncomputable def muJ (d : AKData ι) (p : Jet2 n ι) (c : Fin n) : ℝ :=
  -∑ a, ∑ b, (gJ d p)⁻¹ a b * CJ d p a b c

/-- `√det g` of a 2-jet. -/
noncomputable def volJ (d : AKData ι) (p : Jet2 n ι) : ℝ :=
  Real.sqrt (gJ d p).det

/-- The flux `vol · g^{ab} μ_b` of a 2-jet. -/
noncomputable def fluxJ (d : AKData ι) (p : Jet2 n ι) (a : Fin n) : ℝ :=
  volJ d p * ∑ b, (gJ d p)⁻¹ a b * muJ d p b

/-- The derivative, in the direction `e_a`, of the jet map `x ↦ (X x, D¹X x, D²X x)`, given the jet `p` and
`R = D³X x`. -/
noncomputable def shiftJ (p : Jet2 n ι)
    (R : EuclideanSpace ℝ (Fin n) [×3]→L[ℝ] EuclideanSpace ℝ ι) (a : Fin n) : Jet2 n ι :=
  (p.2.1 ![ebn a], p.2.2.curryLeft (ebn a), R.curryLeft (ebn a))

/-- The potential as a function of the 3-jet. -/
noncomputable def PotH (d : AKData ι) (p : Jet2 n ι)
    (R : EuclideanSpace ℝ (Fin n) [×3]→L[ℝ] EuclideanSpace ℝ ι) : ℝ :=
  (volJ d p)⁻¹ * ∑ a, fderiv ℝ (fun p' => fluxJ d p' a) p (shiftJ p R a)

/-- The jet map `x ↦ (X x, D¹X x, D²X x)`. -/
noncomputable def jet2 (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin n)) : Jet2 n ι :=
  (X x, iteratedFDeriv ℝ 1 X x, iteratedFDeriv ℝ 2 X x)

/-! ### Smoothness of the pieces on jet space -/

section smooth

variable {d : AKData ι} {O : Set (EuclideanSpace ℝ ι)}

theorem pj_contDiff_eval {k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin n)) (i : ι) :
    ContDiff ℝ ∞ (fun Q : EuclideanSpace ℝ (Fin n) [×k]→L[ℝ] EuclideanSpace ℝ ι => Q v i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ ι) v).contDiff

theorem pj_cdL (a : Fin n) (i : ι) :
    ContDiff ℝ ∞ (fun q : Jet2 n ι => q.2.1 ![ebn a] i) :=
  (pj_contDiff_eval _ i).comp (contDiff_fst.comp contDiff_snd)

theorem pj_cdQ (a b : Fin n) (i : ι) :
    ContDiff ℝ ∞ (fun q : Jet2 n ι => q.2.2 ![ebn a, ebn b] i) :=
  (pj_contDiff_eval _ i).comp (contDiff_snd.comp contDiff_snd)

theorem pj_contDiff_curryLeft {k : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ ∞ (fun f : EuclideanSpace ℝ (Fin n) [×(k + 1)]→L[ℝ] EuclideanSpace ℝ ι =>
      f.curryLeft v) := by
  have h := ContDiff.clm_apply (𝕜 := ℝ) (n := ∞)
    (f := fun f : EuclideanSpace ℝ (Fin n) [×(k + 1)]→L[ℝ] EuclideanSpace ℝ ι =>
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ ι)) f)
    (g := fun _ => v)
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ ι)).contDiff contDiff_const
  exact h

theorem pj_cd_h (hd : IsAK d O) {y : EuclideanSpace ℝ ι} (hy : y ∈ O) (i j : ι) :
    ContDiffAt ℝ ∞ (fun y => d.h y i j) y :=
  (hd.smooth_h i j).contDiffAt (hd.isOpen.mem_nhds hy)

theorem pj_cd_om (hd : IsAK d O) {y : EuclideanSpace ℝ ι} (hy : y ∈ O) (i j : ι) :
    ContDiffAt ℝ ∞ (fun y => d.om y i j) y :=
  (hd.smooth_om i j).contDiffAt (hd.isOpen.mem_nhds hy)

theorem pj_cd_pdh (hd : IsAK d O) {y : EuclideanSpace ℝ ι} (hy : y ∈ O) (j l i : ι) :
    ContDiffAt ℝ ∞ (fun y => pd (fun y => d.h y j l) y i) y := by
  have h1 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (fun y => d.h y j l) y) O :=
    (hd.smooth_h j l).fderiv_of_isOpen hd.isOpen (m := ∞) (by simp)
  exact (h1.contDiffAt (hd.isOpen.mem_nhds hy)).clm_apply contDiffAt_const

theorem pj_cd_hinv (hd : IsAK d O) {y : EuclideanSpace ℝ ι} (hy : y ∈ O) (k l : ι) :
    ContDiffAt ℝ ∞ (fun y => (d.h y)⁻¹ k l) y :=
  iv_cd_inv (f := d.h) (fun p q => pj_cd_h hd hy p q)
    ((Matrix.isUnit_iff_isUnit_det _).1 (hd.h_pos _ hy).isUnit) k l

theorem pj_cd_chr (hd : IsAK d O) {y : EuclideanSpace ℝ ι} (hy : y ∈ O) (i j k : ι) :
    ContDiffAt ℝ ∞ (fun y => chr d y i j k) y := by
  unfold chr
  refine ContDiffAt.sum fun l _ => (pj_cd_hinv hd hy k l).mul ?_
  have hq : ContDiffAt ℝ ∞ (fun y => pd (fun y => d.h y j l) y i +
      pd (fun y => d.h y i l) y j - pd (fun y => d.h y i j) y l) y :=
    ((pj_cd_pdh hd hy j l i).add (pj_cd_pdh hd hy i l j)).sub (pj_cd_pdh hd hy i j l)
  exact hq.div_const (2 : ℝ)

variable {p : Jet2 n ι}

theorem pj_cd_fst {F : EuclideanSpace ℝ ι → ℝ} (h : ContDiffAt ℝ ∞ F p.1) :
    ContDiffAt ℝ ∞ (fun q : Jet2 n ι => F q.1) p :=
  ContDiffAt.comp p h contDiffAt_fst

theorem pj_cd_gJ (hd : IsAK d O) (hp : p.1 ∈ O) (a b : Fin n) :
    ContDiffAt ℝ ∞ (fun q : Jet2 n ι => gJ d q a b) p := by
  unfold gJ
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((pj_cd_fst (pj_cd_h hd hp i j)).mul (pj_cdL a i).contDiffAt).mul (pj_cdL b j).contDiffAt

/-- `ℓ v = L ![v]` as a continuous linear map. -/
noncomputable def lin1 (L : EuclideanSpace ℝ (Fin n) [×1]→L[ℝ] EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ ι :=
  (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ ι)) L

theorem lin1_apply (L : EuclideanSpace ℝ (Fin n) [×1]→L[ℝ] EuclideanSpace ℝ ι)
    (v : EuclideanSpace ℝ (Fin n)) : lin1 L v = L ![v] := by
  simp only [lin1, continuousMultilinearCurryFin1_apply]
  congr 1
  ext i
  fin_cases i
  simp

theorem pj_gJ_posdef (hd : IsAK d O) (hp : p.1 ∈ O)
    (hinj : Function.Injective (fun v => p.2.1 ![v])) : (gJ d p).PosDef := by
  set B : Matrix ι (Fin n) ℝ := Matrix.of fun i a => p.2.1 ![ebn a] i with hB
  have hg : gJ d p = Bᴴ * d.h p.1 * B := by
    ext a b
    simp only [gJ, Matrix.mul_apply, Matrix.conjTranspose_apply, hB, Matrix.of_apply, star_trivial,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hinj' : Function.Injective B.mulVec := by
    have key : ∀ v : Fin n → ℝ, lin1 p.2.1 (WithLp.toLp 2 v) = WithLp.toLp 2 (B.mulVec v) := by
      intro v
      ext i
      rw [iv_lin_expand (lin1 p.2.1) (WithLp.toLp 2 v)]
      simp [Matrix.mulVec, dotProduct, hB, lin1_apply, mul_comm]
    intro v w hvw
    have := hinj (a₁ := WithLp.toLp 2 v) (a₂ := WithLp.toLp 2 w) (by
      show p.2.1 ![WithLp.toLp 2 v] = p.2.1 ![WithLp.toLp 2 w]
      rw [← lin1_apply, ← lin1_apply, key, key, hvw])
    simpa using congrArg (fun u => u.ofLp) this
  rw [hg]
  exact (hd.h_pos _ hp).conjTranspose_mul_mul_same hinj'

theorem pj_gJ_unit (hd : IsAK d O) (hp : p.1 ∈ O)
    (hinj : Function.Injective (fun v => p.2.1 ![v])) : IsUnit (gJ d p).det :=
  (Matrix.isUnit_iff_isUnit_det _).1 (pj_gJ_posdef hd hp hinj).isUnit

theorem pj_volJ_pos (hd : IsAK d O) (hp : p.1 ∈ O)
    (hinj : Function.Injective (fun v => p.2.1 ![v])) : 0 < volJ d p :=
  Real.sqrt_pos.2 (pj_gJ_posdef hd hp hinj).det_pos

theorem pj_cd_ginv (hd : IsAK d O) (hp : p.1 ∈ O)
    (hinj : Function.Injective (fun v => p.2.1 ![v])) (a b : Fin n) :
    ContDiffAt ℝ ∞ (fun q : Jet2 n ι => (gJ d q)⁻¹ a b) p :=
  iv_cd_inv (f := fun q : Jet2 n ι => gJ d q) (fun k l => pj_cd_gJ hd hp k l)
    (pj_gJ_unit hd hp hinj) a b

theorem pj_cd_vol (hd : IsAK d O) (hp : p.1 ∈ O)
    (hinj : Function.Injective (fun v => p.2.1 ![v])) :
    ContDiffAt ℝ ∞ (fun q : Jet2 n ι => volJ d q) p :=
  (iv_cd_det (f := fun q : Jet2 n ι => gJ d q) (fun k l => pj_cd_gJ hd hp k l)).sqrt
    (pj_gJ_posdef hd hp hinj).det_pos.ne'

theorem pj_cd_BJ (hd : IsAK d O) (hp : p.1 ∈ O) (a b : Fin n) (k : ι) :
    ContDiffAt ℝ ∞ (fun q : Jet2 n ι => BJ d q a b k) p := by
  unfold BJ
  exact (pj_cdQ a b k).contDiffAt.add (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((pj_cd_fst (pj_cd_chr hd hp i j k)).mul (pj_cdL a i).contDiffAt).mul (pj_cdL b j).contDiffAt)

theorem pj_cd_CJ (hd : IsAK d O) (hp : p.1 ∈ O) (a b c : Fin n) :
    ContDiffAt ℝ ∞ (fun q : Jet2 n ι => CJ d q a b c) p := by
  unfold CJ
  refine ContDiffAt.sum fun k _ => ContDiffAt.sum fun l _ => ?_
  exact ((pj_cd_fst (pj_cd_om hd hp k l)).mul (pj_cdL c k).contDiffAt).mul (pj_cd_BJ hd hp a b l)

theorem pj_cd_mu (hd : IsAK d O) (hp : p.1 ∈ O)
    (hinj : Function.Injective (fun v => p.2.1 ![v])) (c : Fin n) :
    ContDiffAt ℝ ∞ (fun q : Jet2 n ι => muJ d q c) p := by
  unfold muJ
  exact (ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
    (pj_cd_ginv hd hp hinj a b).mul (pj_cd_CJ hd hp a b c)).neg

theorem pj_cd_flux (hd : IsAK d O) (hp : p.1 ∈ O)
    (hinj : Function.Injective (fun v => p.2.1 ![v])) (a : Fin n) :
    ContDiffAt ℝ ∞ (fun q : Jet2 n ι => fluxJ d q a) p := by
  unfold fluxJ
  exact (pj_cd_vol hd hp hinj).mul (ContDiffAt.sum fun b _ =>
    (pj_cd_ginv hd hp hinj a b).mul (pj_cd_mu hd hp hinj b))

theorem contDiffAt_PotH (hd : IsAK d O) (hp : p.1 ∈ O)
    (hinj : Function.Injective (fun v => p.2.1 ![v]))
    (R : EuclideanSpace ℝ (Fin n) [×3]→L[ℝ] EuclideanSpace ℝ ι) :
    ContDiffAt ℝ ∞ (fun q : Jet2 n ι × (EuclideanSpace ℝ (Fin n) [×3]→L[ℝ] EuclideanSpace ℝ ι) =>
      PotH d q.1 q.2) (p, R) := by
  have hfst : ContDiffAt ℝ ∞ (fun q : Jet2 n ι × (EuclideanSpace ℝ (Fin n) [×3]→L[ℝ]
      EuclideanSpace ℝ ι) => q.1) (p, R) := contDiffAt_fst
  have hvol : ContDiffAt ℝ ∞ (fun q : Jet2 n ι × (EuclideanSpace ℝ (Fin n) [×3]→L[ℝ]
      EuclideanSpace ℝ ι) => (volJ d q.1)⁻¹) (p, R) := by
    have h0 : volJ d p ≠ 0 := (pj_volJ_pos hd hp hinj).ne'
    have hv0 := (pj_cd_vol hd hp hinj).comp (p, R) hfst
    exact hv0.inv h0
  have hshift : ∀ a, ContDiffAt ℝ ∞ (fun q : Jet2 n ι × (EuclideanSpace ℝ (Fin n) [×3]→L[ℝ]
      EuclideanSpace ℝ ι) => shiftJ q.1 q.2 a) (p, R) := by
    intro a
    unfold shiftJ
    refine ContDiffAt.prodMk ?_ (ContDiffAt.prodMk ?_ ?_)
    · exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ ι) ![ebn a]).contDiff.comp
        (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).contDiffAt
    · exact ((pj_contDiff_curryLeft (n := n) (ι := ι) (k := 1) (ebn a)).comp
        (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).contDiffAt
    · exact ((pj_contDiff_curryLeft (n := n) (ι := ι) (k := 2) (ebn a)).comp contDiff_snd).contDiffAt
  unfold PotH
  refine hvol.mul (ContDiffAt.sum fun a _ => ?_)
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ (fun p' : Jet2 n ι => fluxJ d p' a)) p :=
    (pj_cd_flux hd hp hinj a).fderiv_right (m := ∞) (by simp)
  exact (hD.comp (p, R) hfst).clm_apply (hshift a)

end smooth

/-! ### Locality: `potH` is `PotH` of the 3-jet -/

section locality

variable {d : AKData ι} {O : Set (EuclideanSpace ℝ ι)}
  {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {x : EuclideanSpace ℝ (Fin n)}

theorem pj_dXi_eq (x : EuclideanSpace ℝ (Fin n)) (a : Fin n) (i : ι) :
    dXi X x a i = iteratedFDeriv ℝ 1 X x ![ebn a] i := by
  simp [dXi]

theorem pj_ddXi_eq (x : EuclideanSpace ℝ (Fin n)) (a b : Fin n) (i : ι) :
    ddXi X x a b i = iteratedFDeriv ℝ 2 X x ![ebn a, ebn b] i := by
  simp [ddXi, iteratedFDeriv_two_apply]

theorem pj_gH_eq (x : EuclideanSpace ℝ (Fin n)) : gH d X x = gJ d (jet2 X x) := by
  ext a b
  simp only [gH, gJ, pj_dXi_eq]
  rfl

theorem pj_BH_eq (x : EuclideanSpace ℝ (Fin n)) (a b : Fin n) (k : ι) :
    BH d X x a b k = BJ d (jet2 X x) a b k := by
  simp only [BH, BJ, pj_dXi_eq, pj_ddXi_eq]
  rfl

theorem pj_CH_eq (x : EuclideanSpace ℝ (Fin n)) (a b c : Fin n) :
    CH d X x a b c = CJ d (jet2 X x) a b c := by
  simp only [CH, CJ, pj_dXi_eq, pj_BH_eq]
  rfl

theorem pj_vol_eq (x : EuclideanSpace ℝ (Fin n)) : volH d X x = volJ d (jet2 X x) := by
  simp only [volH, volJ, pj_gH_eq]

theorem pj_flux_eq (x : EuclideanSpace ℝ (Fin n)) (a : Fin n) :
    fluxH d X a x = fluxJ d (jet2 X x) a := by
  simp only [fluxH, fluxJ, volH, volJ, muH, muJ, pj_gH_eq, pj_CH_eq]

theorem pj_jet2_diff (hX : IsLagH d X Ω) (hx : x ∈ Ω) : DifferentiableAt ℝ (jet2 X) x := by
  have hc := iv_cd_X hX hx
  have h1 : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 X) x :=
    (hc.iteratedFDeriv_right (i := 1) (m := 1) (by norm_cast)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 X) x :=
    (hc.iteratedFDeriv_right (i := 2) (m := 1) (by norm_cast)).differentiableAt (by simp)
  exact (iv_cd_X hX hx).differentiableAt (by simp) |>.prodMk (h1.prodMk h2)

theorem pj_fderiv_jet2 (hX : IsLagH d X Ω) (hx : x ∈ Ω) (a : Fin n) :
    fderiv ℝ (jet2 X) x (ebn a) = shiftJ (jet2 X x) (iteratedFDeriv ℝ 3 X x) a := by
  have hc := iv_cd_X hX hx
  have h0 : HasFDerivAt X (fderiv ℝ X x) x := (hc.differentiableAt (by simp)).hasFDerivAt
  have h1 : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 X) x :=
    (hc.iteratedFDeriv_right (i := 1) (m := 1) (by norm_cast)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 X) x :=
    (hc.iteratedFDeriv_right (i := 2) (m := 1) (by norm_cast)).differentiableAt (by simp)
  have h := h0.prodMk (h1.hasFDerivAt.prodMk h2.hasFDerivAt)
  have hj : jet2 X = fun x => (X x, iteratedFDeriv ℝ 1 X x, iteratedFDeriv ℝ 2 X x) := rfl
  rw [hj, h.fderiv]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [shiftJ, jet2]
  · rfl
  · rfl

/-- Locality: the potential is `PotH` of the 3-jet. -/
theorem potH_eq_PotH (hd : IsAK d O) (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω) :
    potH d X x = PotH d (X x, iteratedFDeriv ℝ 1 X x, iteratedFDeriv ℝ 2 X x)
      (iteratedFDeriv ℝ 3 X x) := by
  show potH d X x = PotH d (jet2 X x) (iteratedFDeriv ℝ 3 X x)
  have hinj : Function.Injective (fun v => (jet2 X x).2.1 ![v]) := by
    intro v w h
    apply hX.inj x hx
    simpa [jet2] using h
  have hO : (jet2 X x).1 ∈ O := hXO x hx
  have hfl : ∀ a, fluxH d X a = fun x' => fluxJ d (jet2 X x') a := fun a =>
    funext fun x' => pj_flux_eq x' a
  have hdiffJ : ∀ a, DifferentiableAt ℝ (fun p' => fluxJ d p' a) (jet2 X x) := fun a =>
    (pj_cd_flux hd hO hinj a).differentiableAt (by simp)
  have hchain : ∀ a, fderiv ℝ (fluxH d X a) x (ebn a) =
      fderiv ℝ (fun p' => fluxJ d p' a) (jet2 X x) (shiftJ (jet2 X x) (iteratedFDeriv ℝ 3 X x) a) := by
    intro a
    rw [hfl a]
    show fderiv ℝ ((fun p' => fluxJ d p' a) ∘ jet2 X) x (ebn a) = _
    rw [fderiv_comp x (hdiffJ a) (pj_jet2_diff hX hx)]
    exact congrArg _ (pj_fderiv_jet2 hX hx a)
  have hpot : potH d X x = (volH d X x)⁻¹ * ∑ a, fderiv ℝ (fluxH d X a) x (ebn a) := rfl
  rw [hpot, pj_vol_eq]
  unfold PotH
  simp only [hchain]

end locality

/-! ### Affine dependence on the third-order jet -/

section top

variable {d : AKData ι} {O : Set (EuclideanSpace ℝ ι)} {p : Jet2 n ι}

/-- The `Q`-slope of the flux. -/
noncomputable def fluxTop (d : AKData ι) (p : Jet2 n ι)
    (T : EuclideanSpace ℝ (Fin n) [×2]→L[ℝ] EuclideanSpace ℝ ι) (a : Fin n) : ℝ :=
  volJ d p * ∑ b, (gJ d p)⁻¹ a b * (-∑ c, ∑ e, (gJ d p)⁻¹ c e *
    ∑ k, ∑ l, d.om p.1 k l * p.2.1 ![ebn b] k * T ![ebn c, ebn e] l)

theorem pj_aux (v : ℝ) (g m W : Fin n → ℝ) (t : ℝ) :
    v * ∑ b, g b * (m b + t * W b) = v * ∑ b, g b * m b + t * (v * ∑ b, g b * W b) := by
  have : ∑ b, g b * (m b + t * W b) = ∑ b, g b * m b + t * ∑ b, g b * W b := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [this]; ring

theorem pj_flux_line (p : Jet2 n ι) (T : EuclideanSpace ℝ (Fin n) [×2]→L[ℝ] EuclideanSpace ℝ ι)
    (a : Fin n) (t : ℝ) :
    fluxJ d (p.1, p.2.1, p.2.2 + t • T) a = fluxJ d p a + t * fluxTop d p T a := by
  have hg : gJ d (p.1, p.2.1, p.2.2 + t • T) = gJ d p := rfl
  have hv : volJ d (p.1, p.2.1, p.2.2 + t • T) = volJ d p := rfl
  have hB : ∀ a b l, BJ d (p.1, p.2.1, p.2.2 + t • T) a b l = BJ d p a b l + t * T ![ebn a, ebn b] l := by
    intro a b l
    simp only [BJ]
    simp
    ring
  have hC : ∀ a b c, CJ d (p.1, p.2.1, p.2.2 + t • T) a b c =
      CJ d p a b c + t * ∑ k, ∑ l, d.om p.1 k l * p.2.1 ![ebn c] k * T ![ebn a, ebn b] l := by
    intro a b c
    simp only [CJ, hB, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hm : ∀ b, muJ d (p.1, p.2.1, p.2.2 + t • T) b = muJ d p b + t * (-∑ c, ∑ e, (gJ d p)⁻¹ c e *
      ∑ k, ∑ l, d.om p.1 k l * p.2.1 ![ebn b] k * T ![ebn c, ebn e] l) := by
    intro b
    unfold muJ
    simp only [hC, hg]
    have h1 : ∀ a c, (gJ d p)⁻¹ a c * (CJ d p a c b + t * ∑ k, ∑ l, d.om p.1 k l * p.2.1 ![ebn b] k *
        T ![ebn a, ebn c] l) = (gJ d p)⁻¹ a c * CJ d p a c b + t * ((gJ d p)⁻¹ a c *
        ∑ k, ∑ l, d.om p.1 k l * p.2.1 ![ebn b] k * T ![ebn a, ebn c] l) := fun a c => by ring
    simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  unfold fluxJ
  simp only [hv, hg, hm, fluxTop]
  exact pj_aux _ _ _ _ _

theorem pj_fderiv_top (hd : IsAK d O) (hp : p.1 ∈ O)
    (hinj : Function.Injective (fun v => p.2.1 ![v]))
    (T : EuclideanSpace ℝ (Fin n) [×2]→L[ℝ] EuclideanSpace ℝ ι) (a : Fin n) :
    fderiv ℝ (fun p' => fluxJ d p' a) p (0, 0, T) = fluxTop d p T a := by
  have hdiff : DifferentiableAt ℝ (fun p' => fluxJ d p' a) p :=
    (pj_cd_flux hd hp hinj a).differentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ => ((p.1, p.2.1, p.2.2 + t • T) : Jet2 n ι))
      ((0, 0, T) : Jet2 n ι) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => p.2.2 + t • T) T 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const T).const_add p.2.2
    exact (hasDerivAt_const (0 : ℝ) p.1).prodMk ((hasDerivAt_const (0 : ℝ) p.2.1).prodMk h1)
  have hp0 : ((p.1, p.2.1, p.2.2 + (0 : ℝ) • T) : Jet2 n ι) = p := by
    exact Prod.ext rfl (Prod.ext rfl
      ((congrArg (fun z => p.2.2 + z) (zero_smul ℝ T)).trans (add_zero _)))
  have hdiff0 : HasFDerivAt (fun p' => fluxJ d p' a) (fderiv ℝ (fun p' => fluxJ d p' a) p)
      ((fun t : ℝ => ((p.1, p.2.1, p.2.2 + t • T) : Jet2 n ι)) 0) := by
    show HasFDerivAt _ _ (p.1, p.2.1, p.2.2 + (0 : ℝ) • T)
    rw [hp0]
    exact hdiff.hasFDerivAt
  have hcomp := hdiff0.comp_hasDerivAt (0 : ℝ) hline
  have hform : HasDerivAt (fun t : ℝ => fluxJ d p a + t * fluxTop d p T a) (fluxTop d p T a) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (fluxTop d p T a)).const_add (fluxJ d p a)
  have hcomp' : HasDerivAt (fun t : ℝ => fluxJ d p a + t * fluxTop d p T a)
      (fderiv ℝ (fun p' => fluxJ d p' a) p (0, 0, T)) 0 := by
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [Function.comp_apply]
    exact (pj_flux_line p T a t).symm
  exact hcomp'.unique hform

theorem pj_curryLeft_apply (S : EuclideanSpace ℝ (Fin n) [×3]→L[ℝ] EuclideanSpace ℝ ι)
    (v x y : EuclideanSpace ℝ (Fin n)) : S.curryLeft v ![x, y] = S ![v, x, y] := rfl

theorem pj_shift_add (p : Jet2 n ι) (R S : EuclideanSpace ℝ (Fin n) [×3]→L[ℝ] EuclideanSpace ℝ ι)
    (a : Fin n) :
    shiftJ p (R + S) a = shiftJ p R a + (0, 0, S.curryLeft (ebn a)) := by
  refine Prod.ext (by simp [shiftJ]) (Prod.ext (by simp [shiftJ]) ?_)
  ext m
  simp [shiftJ]

/-- Affine in the third-order jet, with the principal coefficient `−g^{ab} g^{ce} ω(L e_b, S(e_a, e_c, e_e))`. -/
theorem PotH_add_top (hd : IsAK d O) (hp : p.1 ∈ O)
    (hinj : Function.Injective (fun v => p.2.1 ![v]))
    (R S : EuclideanSpace ℝ (Fin n) [×3]→L[ℝ] EuclideanSpace ℝ ι) :
    PotH d p (R + S) = PotH d p R -
      ∑ a, ∑ b, ∑ c, ∑ e, (gJ d p)⁻¹ a b * (gJ d p)⁻¹ c e *
        ∑ k, ∑ l, d.om p.1 k l * p.2.1 ![ebn b] k * S ![ebn a, ebn c, ebn e] l := by
  have hv : volJ d p ≠ 0 := (pj_volJ_pos hd hp hinj).ne'
  have hT : ∀ a, fderiv ℝ (fun p' => fluxJ d p' a) p (shiftJ p (R + S) a) =
      fderiv ℝ (fun p' => fluxJ d p' a) p (shiftJ p R a) +
        volJ d p * -∑ b, ∑ c, ∑ e, (gJ d p)⁻¹ a b * (gJ d p)⁻¹ c e *
          ∑ k, ∑ l, d.om p.1 k l * p.2.1 ![ebn b] k * S ![ebn a, ebn c, ebn e] l := by
    intro a
    rw [pj_shift_add, map_add, pj_fderiv_top hd hp hinj]
    congr 1
    simp only [fluxTop, pj_curryLeft_apply, mul_neg, Finset.mul_sum, Finset.sum_neg_distrib, mul_assoc]
  unfold PotH
  simp only [hT, Finset.sum_add_distrib, mul_add]
  rw [← Finset.mul_sum, ← mul_assoc (volJ d p)⁻¹, inv_mul_cancel₀ hv, one_mul, Finset.sum_neg_distrib]
  ring

end top

/-- info: 'CWFlow.AK.potH_eq_PotH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms potH_eq_PotH

/-- info: 'CWFlow.AK.contDiffAt_PotH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contDiffAt_PotH

/-- info: 'CWFlow.AK.PotH_add_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PotH_add_top

end CWFlow.AK
