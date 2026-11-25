import CWFlow.Hairclip.GraphOpFrenet

/-!
# WP-16: geometry of a normal graph over `S₁` (proof of `graphGeom_statement`)

For `g(y) = S₁(y) + u(y)ν(y)` with `u` `C⁴` near `x` and `al_g(x) ≠ 0`:
`g′ = (al_g + iu′)T`, `|g′| = J`, `ν_g = (al_g ν − u′T)/J`, `κ[g] = (k J² + al_g u″ − u′al_g′)/J³` (`graph_eq.py`), and
`κ_ss[g] = −(al_g/J) F_curv(u)` with `F_curv` the polynomial of `graph_struct.pkl` (`GraphOpDefs.lean`).
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip

namespace GraphOp

open CWFlow.Curve

/-- `z₁ = al_g + iu′`, so that `g′ = z₁ T`. -/
def z1 (S : Shrinker) (u : ℝ → ℝ) (y : ℝ) : ℂ := ((gA S u y : ℝ) : ℂ) + Complex.I * ((deriv u y : ℝ) : ℂ)

/-- `z₂ = (al_g′ − ku′) + i(u″ + k al_g)`, so that `g″ = z₂ T`. -/
def z2 (S : Shrinker) (u : ℝ → ℝ) (y : ℝ) : ℂ :=
  ((-(S.m y * u y) - S.k y * deriv u y - S.k y * deriv u y : ℝ) : ℂ)
    + Complex.I * ((iteratedDeriv 2 u y + S.k y * gA S u y : ℝ) : ℂ)

theorem hasDerivAt_graph (S : Shrinker) {u : ℝ → ℝ} {y : ℝ} (hu : HasDerivAt u (deriv u y) y) :
    HasDerivAt (graphCurve S u) (z1 S u y * S.T y) y := by
  have h := (Fr.hasDerivAt_Γ S y).add (hu.ofReal_comp.mul (Fr.hasDerivAt_nu S y))
  refine h.congr_deriv ?_
  simp only [z1, gA, alG, Shrinker.nu]
  push_cast
  ring

theorem hasDerivAt_z1T (S : Shrinker) {u : ℝ → ℝ} {y : ℝ} (hu : HasDerivAt u (deriv u y) y)
    (hu1 : HasDerivAt (deriv u) (iteratedDeriv 2 u y) y) :
    HasDerivAt (fun y => z1 S u y * S.T y) (z2 S u y * S.T y) y := by
  have h := ((hasDerivAt_gA S hu).ofReal_comp.add (hu1.ofReal_comp.const_mul Complex.I)).mul (Fr.hasDerivAt_T S y)
  refine h.congr_deriv ?_
  simp only [z2, Shrinker.nu, Pi.add_apply]
  push_cast
  linear_combination ((S.k y : ℂ) * ((deriv u y : ℝ) : ℂ) * S.T y) * Complex.I_sq

theorem norm_z1T (S : Shrinker) (u : ℝ → ℝ) (y : ℝ) :
    ‖z1 S u y * S.T y‖ = Real.sqrt (gA S u y ^ 2 + deriv u y ^ 2) := by
  rw [norm_mul, S.norm_T, mul_one, z1, show ((gA S u y : ℝ) : ℂ) + Complex.I * ((deriv u y : ℝ) : ℂ) =
    ((gA S u y : ℝ) : ℂ) + ((deriv u y : ℝ) : ℂ) * Complex.I by ring, Complex.norm_add_mul_I]

theorem inner_z2_z1 (S : Shrinker) (u : ℝ → ℝ) (y : ℝ) :
    ⟪z2 S u y * S.T y, Complex.I * (z1 S u y * S.T y)⟫ =
      S.k y * (gA S u y ^ 2 + deriv u y ^ 2) + gA S u y * iteratedDeriv 2 u y
        - deriv u y * (-(S.m y * u y) - S.k y * deriv u y) := by
  have h : (S.T y).re * (S.T y).re + (S.T y).im * (S.T y).im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, S.norm_T, one_pow]
  simp only [z1, z2, Complex.inner, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  linear_combination (S.k y * (gA S u y ^ 2 + deriv u y ^ 2) + gA S u y * iteratedDeriv 2 u y
        - deriv u y * (-(S.m y * u y) - S.k y * deriv u y)) * h

/-- **Proof of `graphGeom_statement`.** -/
theorem graphGeom : graphGeom_statement := by
  intro S u O x hO hx hu hal
  -- shrink `O` to where `al_g ≠ 0`
  have hcA : ContinuousOn (gA S u) O := by
    show ContinuousOn (fun y => 1 - S.k y * u y) O
    exact continuousOn_const.sub ((Fr.contDiff_k S).continuous.continuousOn.mul hu.continuousOn)
  set O' := O ∩ gA S u ⁻¹' {0}ᶜ with hO'def
  have hO' : IsOpen O' := hcA.isOpen_inter_preimage hO isOpen_compl_singleton
  have hxO' : x ∈ O' := ⟨hx, hal⟩
  have hu' : ContDiffOn ℝ 4 u O' := hu.mono inter_subset_left
  have hU0 : ∀ y ∈ O', HasDerivAt u (deriv u y) y := fun y hy => hasDerivAt_u0 hO' hu' hy
  have hU1 : ∀ y ∈ O', HasDerivAt (deriv u) (iteratedDeriv 2 u y) y := fun y hy => hasDerivAt_u1 hO' hu' hy
  have hU2 : ∀ y ∈ O', HasDerivAt (iteratedDeriv 2 u) (iteratedDeriv 3 u y) y :=
    fun y hy => hasDerivAt_iteratedDeriv hO' hu' hy (j := 2) (by norm_num)
  have hU3 : ∀ y ∈ O', HasDerivAt (iteratedDeriv 3 u) (iteratedDeriv 4 u y) y :=
    fun y hy => hasDerivAt_iteratedDeriv hO' hu' hy (j := 3) (by norm_num)
  have hAy : ∀ y ∈ O', gA S u y ≠ 0 := fun y hy => hy.2
  have hpos : ∀ y ∈ O', 0 < gA S u y ^ 2 + deriv u y ^ 2 := fun y hy => gA_sq_add_pos S u (hAy y hy)
  set c := graphCurve S u with hc
  -- first and second derivatives
  have hd1 : ∀ y ∈ O', deriv c y = z1 S u y * S.T y := fun y hy => (hasDerivAt_graph S (hU0 y hy)).deriv
  have hdd : ∀ y ∈ O', deriv (deriv c) y = z2 S u y * S.T y := by
    intro y hy
    have he : deriv c =ᶠ[𝓝 y] fun y => z1 S u y * S.T y :=
      Filter.eventuallyEq_of_mem (hO'.mem_nhds hy) hd1
    rw [he.deriv_eq]
    exact (hasDerivAt_z1T S (hU0 y hy) (hU1 y hy)).deriv
  have hnorm : ∀ y ∈ O', ‖deriv c y‖ = Real.sqrt (gA S u y ^ 2 + deriv u y ^ 2) := by
    intro y hy; rw [hd1 y hy, norm_z1T]
  have hsq : ∀ y ∈ O', Real.sqrt (gA S u y ^ 2 + deriv u y ^ 2) ≠ 0 :=
    fun y hy => (Real.sqrt_pos.2 (hpos y hy)).ne'
  -- curvature
  have hcurv : ∀ y ∈ O', curv c y = kap0 S u y := by
    intro y hy
    simp only [curv]
    rw [hdd y hy, hd1 y hy, ← hd1 y hy, hnorm y hy, hd1 y hy, inner_z2_z1, kap0_eq, gJi_eq]
    field_simp
  -- arclength derivative of the curvature
  have hstage0 : ∀ y ∈ O', HasDerivAt (kap0 S u) (k1fun S u y) y := fun y hy =>
    stage0 S u y (Fr.hasDerivAt_k S y) (Fr.hasDerivAt_m S y) (Fr.hasDerivAt_p S y) (Fr.hasDerivAt_q S y)
      (hU0 y hy) (hU1 y hy) (hU2 y hy) (hU3 y hy) (hasDerivAt_gA S (hU0 y hy))
      (hasDerivAt_gJi S (hU0 y hy) (hU1 y hy) (hAy y hy))
  have hdS : ∀ y ∈ O', dS c (curv c) y = kap1s S u y := by
    intro y hy
    have he : curv c =ᶠ[𝓝 y] kap0 S u := Filter.eventuallyEq_of_mem (hO'.mem_nhds hy) hcurv
    simp only [dS]
    rw [he.deriv_eq, (hstage0 y hy).deriv, hnorm y hy, kap1s_eq, gJi_eq, div_eq_mul_inv]
  have hstage1 : HasDerivAt (kap1s S u) (k2fun S u x) x :=
    stage1 S u x (Fr.hasDerivAt_k S x) (Fr.hasDerivAt_m S x) (Fr.hasDerivAt_p S x) (Fr.hasDerivAt_q S x)
      (hU0 x hxO') (hU1 x hxO') (hU2 x hxO') (hU3 x hxO') (hasDerivAt_gA S (hU0 x hxO'))
      (hasDerivAt_gJi S (hU0 x hxO') (hU1 x hxO') (hAy x hxO'))
  have hkss : kss c x = k2fun S u x * gJi S u x := by
    have he : dS c (curv c) =ᶠ[𝓝 x] kap1s S u := Filter.eventuallyEq_of_mem (hO'.mem_nhds hxO') hdS
    show deriv (dS c (curv c)) x / ‖deriv c x‖ = _
    rw [he.deriv_eq, hstage1.deriv, hnorm x hxO', gJi_eq, div_eq_mul_inv]
  have hJg : Jg (S.k x) (u x) (deriv u x) = Real.sqrt (gA S u x ^ 2 + deriv u x ^ 2) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hnorm x hxO', hJg]
  · simp only [unitNormal]
    rw [hd1 x hxO', norm_z1T, hJg]
    have hI : Complex.I * z1 S u x = ((gA S u x : ℝ) : ℂ) * Complex.I - ((deriv u x : ℝ) : ℂ) := by
      simp only [z1]; linear_combination ((deriv u x : ℝ) : ℂ) * Complex.I_sq
    have hs : ((Real.sqrt (gA S u x ^ 2 + deriv u x ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsq x hxO'
    rw [show Complex.I * (z1 S u x * S.T x / ((Real.sqrt (gA S u x ^ 2 + deriv u x ^ 2) : ℝ) : ℂ)) =
      (Complex.I * z1 S u x) * S.T x / ((Real.sqrt (gA S u x ^ 2 + deriv u x ^ 2) : ℝ) : ℂ) by ring, hI]
    simp only [Shrinker.nu, gA]
    ring
  · rw [hkss, hJg]
    have hJi : gJi S u x ≠ 0 := by rw [gJi_eq]; exact inv_ne_zero (hsq x hxO')
    have hJg' : Real.sqrt (gA S u x ^ 2 + deriv u x ^ 2) = (gJi S u x)⁻¹ := by rw [gJi_eq, inv_inv]
    rw [hJg']
    have hA : gA S u x ≠ 0 := hal
    simp only [FcurvAt, Fcurv, show Jinv (S.k x) (u x) (deriv u x) = gJi S u x from rfl,
      show alG (S.k x) (u x) = gA S u x from rfl]
    unfold k2fun Fcore c000 c100 c010 c001 c110 c200 c300
    field_simp
    ring

/-- info: 'CWFlow.Hairclip.GraphOp.graphGeom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms graphGeom

end GraphOp

end CWFlow.Hairclip
