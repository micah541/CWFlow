import CWFlow.Tier3.VolChartAK
import CWFlow.Tier3.IntAKh

/-!
# Natural densities for the first variation of volume on `M` (P14i, part 3)

The two densities that appear in the derivative of `volAK` (analogues of tier 1's `potSqVol`, `divDens` in
`Extension/VolM.lean`):

* `potSqH d X y = pot² · vol` (an `h`-independent natural density: `isNatDensAK_potSqH`);
* `pairD d X h y = Σ_e pot · fluxH_e · ∂_e h` (`isNatDensAKh_pairD`), the pairing of the vector density
  `pot · vol · g⁻¹ μ` with `dh`. Taking `h = (y ↦ y_e)` recovers the components `pot · fluxH_e`
  (`pairD_proj`), so the chart independence of the vector density follows from that of `pairD`.

`fluxH_target`: `fluxH` is invariant under a change of target chart.
-/

open Set Filter MeasureTheory
open scoped ContDiff Matrix Topology Manifold

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CWFlow.AK

open CWFlow.Extension

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `pot² · vol`. -/
noncomputable def potSqH (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  potH d X y ^ 2 * volH d X y

/-- `Σ_e pot · fluxH_e · ∂_e h`. -/
noncomputable def pairD (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ e, potH d X y * fluxH d X e y * fderiv ℝ h y (ebn e)

section dens

variable {d d' : AKData ι} {O : Set (EuclideanSpace ℝ ι)} {O' : Set (EuclideanSpace ℝ ι)}
  {X X' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {x : EuclideanSpace ℝ (Fin n)}

theorem fluxH_congr (hX : X =ᶠ[𝓝 x] X') (e : Fin n) : fluxH d X e x = fluxH d X' e x := by
  unfold fluxH
  rw [volH_congr hX, gH_congr hX]
  simp only [muH_congr hX]

theorem fluxH_target {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hd : IsAK d O) (hd' : IsAK d' O') (hT : ContDiffOn ℝ ∞ T O)
    (hTO : ∀ y ∈ O, T y ∈ O') (hpb : IsPullback d d' T O)
    (hinv : ∀ y ∈ O, ∃ B : Matrix ι ι ℝ, B * jacW T y = 1 ∧ jacW T y * B = 1)
    (hX : IsLagH d X Ω) (hXO : ∀ x ∈ Ω, X x ∈ O) (hx : x ∈ Ω) (e : Fin n) :
    fluxH d' (T ∘ X) e x = fluxH d X e x := by
  unfold fluxH volH
  simp only [gH_target hd.isOpen hT hpb hX.isOpen hX.smooth hXO hx,
    muH_target hd hd' hT hTO hpb hinv hX.isOpen hX.smooth hXO hx]

theorem isNatDensAK_potSqH : IsNatDensAK (n := n) (ι := ι) (fun d X y => potSqH d X y) where
  loc d X X' x h := by
    unfold potSqH
    rw [potH_congr h, volH_congr h]
  nat d O X Ω U τ z hd hX hXO hU hτ hmaps hdet hz := by
    have hdet' : ∀ y ∈ U, (fderiv ℝ τ y).det ≠ 0 := fun y hy => by
      rw [im_det_eq_jacM]; exact hdet y hy
    unfold potSqH
    rw [potH_comp hd hX hXO hU hτ hmaps hdet' hz, volH_comp hX hU hτ hmaps hz]
    show _ = _ * |(jacW τ z).det|
    ring
  target d d' O O' T X Ω x hd hd' hT hTO hpb hinv hX hXO hx := by
    unfold potSqH
    rw [potH_target hd hd' hT hTO hpb hinv hX hXO hx]
    unfold volH
    rw [gH_target hd.isOpen hT hpb hX.isOpen hX.smooth hXO hx]
  cont d O X Ω hd hX hXO :=
    (((ve_contDiffOn_potH hd hX hXO).continuousOn.pow 2).mul
      (contDiffOn_volH hd hX hXO).continuousOn)

theorem pd_alg (J Jinv : Matrix (Fin n) (Fin n) ℝ) (hJ : J * Jinv = 1) (F H : Fin n → ℝ) (p s : ℝ) :
    ∑ a, p * (s * ∑ c, Jinv a c * F c) * (∑ j, J j a * H j) = (∑ e, p * F e * H e) * s := by
  have e1 : ∀ a, p * (s * ∑ c, Jinv a c * F c) * (∑ j, J j a * H j) =
      (p * s) * ∑ c, ∑ j, (J j a * Jinv a c) * (F c * H j) := by
    intro a
    calc p * (s * ∑ c, Jinv a c * F c) * (∑ j, J j a * H j)
        = (p * s) * ((∑ c, Jinv a c * F c) * (∑ j, J j a * H j)) := by ring
      _ = (p * s) * ∑ c, ∑ j, (Jinv a c * F c) * (J j a * H j) := by rw [Finset.sum_mul_sum]
      _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
        ring
  simp only [e1, ← Finset.mul_sum]
  have e2 : ∑ a, ∑ c, ∑ j, (J j a * Jinv a c) * (F c * H j) =
      ∑ c, ∑ j, (∑ a, J j a * Jinv a c) * (F c * H j) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
  rw [e2]
  have e3 : ∀ c j, (∑ a, J j a * Jinv a c) = if j = c then 1 else 0 := by
    intro c j
    have := congrFun (congrFun hJ j) c
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  simp only [e3, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

theorem isNatDensAKh_pairD : IsNatDensAKh (n := n) (ι := ι) (fun d X h y => pairD d X h y) where
  loc d X X' h h' x hX hh := by
    unfold pairD
    rw [potH_congr hX, hh.fderiv_eq]
    exact Finset.sum_congr rfl fun e _ => by rw [fluxH_congr hX]
  vanish d X h x hh := by
    unfold pairD
    rw [hh.fderiv_eq]
    simp
  nat d O X h Ω U τ z hd hX hXO hh hU hτ hmaps hdet hz := by
    have hdet' : ∀ y ∈ U, (fderiv ℝ τ y).det ≠ 0 := fun y hy => by
      rw [im_det_eq_jacM]; exact hdet y hy
    have hA : IsUnit (jacW τ z).det := by
      rw [iv_det_jac]; exact isUnit_iff_ne_zero.2 (hdet' z hz)
    have hpd : DifferentiableAt ℝ h (τ z) :=
      (hh.contDiffAt (hX.isOpen.mem_nhds (hmaps z hz))).differentiableAt (by simp)
    have hfd : ∀ a, fderiv ℝ (h ∘ τ) z (ebn a) = ∑ j, jacW τ z j a * fderiv ℝ h (τ z) (ebn j) := by
      intro a
      rw [fderiv_comp z hpd (ir_dτ hU hτ hz)]
      show fderiv ℝ h (τ z) (fderiv ℝ τ z (eb a)) = _
      rw [ir_fderiv_tau]
      simp only [map_sum, map_smul, smul_eq_mul]
      rfl
    unfold pairD
    simp only [hfd, iv_flux_comp hd hX hU hτ hmaps hdet' hz, potH_comp hd hX hXO hU hτ hmaps hdet' hz]
    have := pd_alg (jacW τ z) (jacW τ z)⁻¹ (Matrix.mul_nonsing_inv _ hA)
      (fun c => fluxH d X c (τ z)) (fun j => fderiv ℝ h (τ z) (ebn j)) (potH d X (τ z))
      |(jacW τ z).det|
    exact this
  target d d' O O' T X h Ω x hd hd' hT hTO hpb hinv hX hXO hx := by
    unfold pairD
    rw [potH_target hd hd' hT hTO hpb hinv hX hXO hx]
    exact Finset.sum_congr rfl fun e _ => by
      rw [fluxH_target hd hd' hT hTO hpb hinv hX hXO hx]
  cont d O X h Ω hd hX hXO hh := by
    have hp := (ve_contDiffOn_potH hd hX hXO).continuousOn
    have hfh : ContDiffOn ℝ ∞ (fderiv ℝ h) Ω := hh.fderiv_of_isOpen hX.isOpen (m := ∞) (by simp)
    unfold pairD
    exact continuousOn_finsetSum _ fun e _ =>
      (hp.mul (ve_contDiffOn_fluxH hd hX hXO e).continuousOn).mul
        (hfh.continuousOn.clm_apply continuousOn_const)

/-- Taking `h` to be a coordinate function recovers a component of the vector density. -/
theorem pairD_proj (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ (Fin n)) (e : Fin n) :
    pairD d X (fun y' => y' e) y = potH d X y * fluxH d X e y := by
  have hf : fderiv ℝ (fun y' : EuclideanSpace ℝ (Fin n) => y' e) y = EuclideanSpace.proj e :=
    (EuclideanSpace.proj (𝕜 := ℝ) e).fderiv
  unfold pairD
  rw [hf]
  simp only [EuclideanSpace.coe_proj, PiLp.single_apply]
  simp [mul_ite]

/-- `pairD` of a constant vanishes. -/
theorem pairD_const (d : AKData ι) (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : pairD d X (fun _ => c) y = 0 := by
  unfold pairD
  simp

/-- `pairD` is additive in `h`. -/
theorem pairD_sum {α : Type*} (s : Finset α) (d : AKData ι)
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι) (φ : α → EuclideanSpace ℝ (Fin n) → ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hφ : ∀ a ∈ s, DifferentiableAt ℝ (φ a) y) :
    pairD d X (fun y' => ∑ a ∈ s, φ a y') y = ∑ a ∈ s, pairD d X (φ a) y := by
  unfold pairD
  rw [fderiv_fun_sum hφ]
  simp only [ContinuousLinearMap.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- info: 'CWFlow.AK.isNatDensAK_potSqH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isNatDensAK_potSqH

/-- info: 'CWFlow.AK.isNatDensAKh_pairD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isNatDensAKh_pairD

end dens

end CWFlow.AK
