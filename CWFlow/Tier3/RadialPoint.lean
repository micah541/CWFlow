import CWFlow.Moser.Chart
import CWFlow.Moser.Forms
import ShortTime.Analysis.ParamIntegral

/-!
# The radial homotopy primitive for the full dilation `q ↦ s • q`

Tier 3 (blueprint P13b).  `Weinstein/Radial.lean` treats the fibrewise dilation of cotangent coordinates.  Here `W`
is a normed space and the dilation is `q ↦ s • q`.  For a field of 2-forms `σ` on a set `O` that is star-shaped
about `0` put

  `radialPrimP σ q w = ∫₀¹ σ(s • q)(q, s • w) ds`.

* `dOne_radialPrimP`: if `σ` is smooth and closed on `O`, then `d(radialPrimP σ) = σ` (convention
  `dOne β q a b = Dβ[a] b − Dβ[b] a`).  No vanishing condition on `σ` is needed (`dil 0 = 0` kills the endpoint).
* `radialPrimP_zero`: `radialPrimP σ 0 = 0`; `fderiv_radialPrimP_zero`: `D(radialPrimP σ)(0) = 0` if `σ 0 = 0`.
* `contDiffOn_radialPrimP_param`: joint smoothness of `(x, q) ↦ radialPrimP (σ x) q` on an open set that is
  star-shaped in the second variable.
-/

open ContinuousAlternatingMap Filter Set Function

open scoped Topology ContDiff

noncomputable section

set_option linter.unusedSectionVars false

namespace CWFlow

universe u

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The integrand `w ↦ σ(s • q)(q, s • w)`, as a continuous linear map. -/
def radIntP (σ : W → W [⋀^Fin 2]→L[ℝ] ℝ) (q : W) (s : ℝ) : W →L[ℝ] ℝ :=
  ((ofSubsingletonLIE (𝕜 := ℝ) (E := W) (F := ℝ) (0 : Fin 1)).symm ((σ (s • q)).curryLeft q)).comp
    (s • ContinuousLinearMap.id ℝ W)

/-- The radial primitive `radialPrimP σ q w = ∫₀¹ σ(s • q)(q, s • w) ds`. -/
def radialPrimP (σ : W → W [⋀^Fin 2]→L[ℝ] ℝ) (q : W) : W →L[ℝ] ℝ :=
  ∫ s in (0 : ℝ)..1, radIntP σ q s

variable {σ : W → W [⋀^Fin 2]→L[ℝ] ℝ} {O : Set W}

theorem radIntP_apply (σ : W → W [⋀^Fin 2]→L[ℝ] ℝ) (q : W) (s : ℝ) (w : W) :
    radIntP σ q s w = σ (s • q) ![q, s • w] := by
  simp only [radIntP, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply]
  have e : (Matrix.vecCons q (fun _ : Fin 1 => s • w) : Fin 2 → W) = ![q, s • w] := by
    funext i
    fin_cases i <;> rfl
  rw [← e]
  rfl

theorem radIntP_zero (s : ℝ) : radIntP σ 0 s = 0 := by
  refine ContinuousLinearMap.ext fun w => ?_
  rw [radIntP_apply]
  exact (σ (s • (0 : W))).map_coord_zero (0 : Fin 2) rfl

theorem radialPrimP_zero : radialPrimP σ 0 = 0 := by
  simp [radialPrimP, radIntP_zero]

theorem intervalIntegrable_Icc' {G : Type*} [NormedAddCommGroup G] {f : ℝ → G}
    (hf : ContinuousOn f (Icc 0 1)) : IntervalIntegrable f MeasureTheory.volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rwa [uIcc_of_le zero_le_one]

/-- Joint smoothness of the integrand where `σ` is smooth. -/
theorem contDiffOn_radIntP (hσ : ContDiffOn ℝ ∞ σ O) :
    ContDiffOn ℝ ∞ (fun z : W × ℝ => radIntP σ z.1 z.2) {z | z.2 • z.1 ∈ O} := by
  have hd : ContDiff ℝ ∞ (fun z : W × ℝ => z.2 • z.1) := contDiff_snd.smul contDiff_fst
  have h1 := hσ.comp hd.contDiffOn (fun z hz => hz)
  have h2 := ((curryLeftLI (𝕜 := ℝ) (E := W) (F := ℝ) (n := 1)).toContinuousLinearMap
    |>.contDiff.comp_contDiffOn h1).clm_apply (contDiff_fst (E := W) (F := ℝ)).contDiffOn
  have h3 := ((ofSubsingletonLIE (𝕜 := ℝ) (E := W) (F := ℝ) (0 : Fin 1)).symm
    |>.toContinuousLinearEquiv.contDiff.comp_contDiffOn h2).clm_comp
      (contDiff_snd.smul (contDiff_const (c := ContinuousLinearMap.id ℝ W)) :
        ContDiff ℝ ∞ (fun z : W × ℝ => z.2 • ContinuousLinearMap.id ℝ W)).contDiffOn
  exact h3

/-- Joint smoothness of the integrand in parameters and point. -/
theorem contDiffOn_radIntP_param {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {σ : X → W → W [⋀^Fin 2]→L[ℝ] ℝ} {U : Set (X × W)}
    (hσ : ContDiffOn ℝ ∞ (fun z : X × W => σ z.1 z.2) U) :
    ContDiffOn ℝ ∞ (fun z : (X × W) × ℝ => radIntP (σ z.1.1) z.1.2 z.2)
      {z | (z.1.1, z.2 • z.1.2) ∈ U} := by
  have hd : ContDiff ℝ ∞ (fun z : (X × W) × ℝ => (z.1.1, z.2 • z.1.2)) :=
    (contDiff_fst.comp contDiff_fst).prodMk (contDiff_snd.smul (contDiff_snd.comp contDiff_fst))
  have h1 := hσ.comp hd.contDiffOn (fun z hz => hz)
  have h2 := ((curryLeftLI (𝕜 := ℝ) (E := W) (F := ℝ) (n := 1)).toContinuousLinearMap
    |>.contDiff.comp_contDiffOn h1).clm_apply
      (contDiff_snd.comp contDiff_fst : ContDiff ℝ ∞ (fun z : (X × W) × ℝ => z.1.2)).contDiffOn
  have h3 := ((ofSubsingletonLIE (𝕜 := ℝ) (E := W) (F := ℝ) (0 : Fin 1)).symm
    |>.toContinuousLinearEquiv.contDiff.comp_contDiffOn h2).clm_comp
      (contDiff_snd.smul (contDiff_const (c := ContinuousLinearMap.id ℝ W)) :
        ContDiff ℝ ∞ (fun z : (X × W) × ℝ => z.2 • ContinuousLinearMap.id ℝ W)).contDiffOn
  exact h3

/-- Continuity of the integrand in `s`, along a segment where `σ` is continuous. -/
theorem continuousOn_radIntP (hσ : ContinuousOn σ O) {q : W}
    (hq : ∀ s ∈ Icc (0 : ℝ) 1, s • q ∈ O) : ContinuousOn (radIntP σ q) (Icc 0 1) := by
  have h1 : ContinuousOn (fun s : ℝ => σ (s • q)) (Icc 0 1) :=
    hσ.comp (continuous_id.smul continuous_const).continuousOn hq
  have h2 := ((curryLeftLI (𝕜 := ℝ) (E := W) (F := ℝ) (n := 1)).toContinuousLinearMap
    |>.continuous.comp_continuousOn h1).clm_apply (continuousOn_const (c := q))
  have h3 := ((ofSubsingletonLIE (𝕜 := ℝ) (E := W) (F := ℝ) (0 : Fin 1)).symm
    |>.toContinuousLinearEquiv.continuous.comp_continuousOn h2).clm_comp
      (continuous_id.smul continuous_const : Continuous fun s : ℝ =>
        s • ContinuousLinearMap.id ℝ W).continuousOn
  exact h3

/-! ### Pointwise identities along the segment -/

section Pointwise

variable {q : W} {s : ℝ}

theorem hasDerivAt_smul_vec (q : W) (s : ℝ) : HasDerivAt (fun r : ℝ => r • q) q s := by
  simpa using (hasDerivAt_id s).smul_const q

theorem fderiv_radIntP_apply (hσ : ContDiffAt ℝ ∞ σ (s • q))
    (hG : DifferentiableAt ℝ (fun q' => radIntP σ q' s) q) (a b : W) :
    fderiv ℝ (fun q' => radIntP σ q' s) q a b =
      fderiv ℝ σ (s • q) (s • a) ![q, s • b] + σ (s • q) ![a, s • b] := by
  have hσd := hσ.differentiableAt (by simp)
  have h1 : fderiv ℝ (fun q' => radIntP σ q' s) q a b =
      fderiv ℝ (fun q' => radIntP σ q' s b) q a := by
    rw [(hG.hasFDerivAt.clm_apply (hasFDerivAt_const b q)).fderiv]
    simp
  have hX : HasFDerivAt (fun q' : W => q') (ContinuousLinearMap.id ℝ W) q := hasFDerivAt_id q
  have hs : HasFDerivAt (fun q' : W => s • q') (s • ContinuousLinearMap.id ℝ W) q :=
    (hasFDerivAt_id q).const_smul s
  have hΩ := hσd.hasFDerivAt.comp q hs
  have e : (fun q' => radIntP σ q' s b) = fun q' => (σ ∘ fun x => s • x) q' ![(fun q'' : W => q'') q', s • b] := by
    funext q'
    rw [radIntP_apply]
    rfl
  rw [h1, e, fderiv_iota_alt hΩ.differentiableAt hX.differentiableAt, hΩ.fderiv, hX.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
  rfl

theorem hasDerivAt_pullbackP (hσ : ContDiffAt ℝ ∞ σ (s • q)) (a b : W) :
    HasDerivAt (fun r : ℝ => σ (r • q) ![r • a, r • b])
      (fderiv ℝ σ (s • q) q ![s • a, s • b] + σ (s • q) ![a, s • b] + σ (s • q) ![s • a, b]) s := by
  have hσd := hσ.differentiableAt (by simp)
  have hcurve := hσd.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_smul_vec q s)
  have hg : ∀ i : Fin 2, HasFDerivAt (fun r : ℝ => (![r • a, r • b] : Fin 2 → W) i)
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((![a, b] : Fin 2 → W) i)) s := by
    intro i
    fin_cases i
    · exact (hasDerivAt_smul_vec a s).hasFDerivAt
    · exact (hasDerivAt_smul_vec b s).hasFDerivAt
  have h := (hcurve.hasFDerivAt.continuousAlternatingMap_apply hg).hasDerivAt
  have e : (fun r : ℝ => σ (r • q) ![r • a, r • b]) =
      fun r : ℝ => σ (r • q) (fun i => (![r • a, r • b] : Fin 2 → W) i) := rfl
  rw [e]
  refine h.congr_deriv ?_
  have u0 : Function.update ![s • a, s • b] 0 a = ![a, s • b] := by
    funext i; fin_cases i <;> rfl
  have u1 : Function.update ![s • a, s • b] 1 b = ![s • a, b] := by
    funext i; fin_cases i <;> rfl
  simp [Fin.sum_univ_two, u0, u1]
  ring

/-- **The key identity.** With `dσ = 0` at `s • q`, the integrand of `dβ(a, b)` is `d/ds [σ(s • q)(s • a, s • b)]`. -/
theorem radial_integrand_eqP (hσ : ContDiffAt ℝ ∞ σ (s • q)) (hcl : extDeriv σ (s • q) = 0)
    (hG : DifferentiableAt ℝ (fun q' => radIntP σ q' s) q) (a b : W) :
    fderiv ℝ (fun q' => radIntP σ q' s) q a b - fderiv ℝ (fun q' => radIntP σ q' s) q b a =
      fderiv ℝ σ (s • q) q ![s • a, s • b] + σ (s • q) ![a, s • b] + σ (s • q) ![s • a, b] := by
  have hσd := hσ.differentiableAt (by simp)
  have hc : extDeriv σ (s • q) ![q, s • a, s • b] = 0 := by rw [hcl]; rfl
  rw [extDeriv_two_apply hσd] at hc
  rw [fderiv_radIntP_apply hσ hG, fderiv_radIntP_apply hσ hG, alt2_swap (σ (s • q)) (s • a) b]
  linarith

end Pointwise

/-! ### The main theorems -/

section Main

variable (hO : IsOpen O) (hstar : ∀ q ∈ O, ∀ s ∈ Icc (0 : ℝ) 1, s • q ∈ O)
  (hσ : ContDiffOn ℝ ∞ σ O)
include hO hstar hσ

theorem exists_ball_radIntP {q : W} (hq : q ∈ O) :
    ∃ r > 0, Metric.ball q r ⊆ O ∧
      ContDiffOn ℝ ∞ (fun z : W × ℝ => radIntP σ z.1 z.2) (Metric.ball q r ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO q hq
  exact ⟨r, hr, hball, (contDiffOn_radIntP hσ).mono fun z hz => hstar z.1 (hball hz.1) z.2 hz.2⟩

/-- The radial primitive is smooth on `O`. -/
theorem contDiffOn_radialPrimP : ContDiffOn ℝ ∞ (radialPrimP σ) O := by
  intro q hq
  obtain ⟨r, hr, -, hG⟩ := exists_ball_radIntP hO hstar hσ hq
  have h := ShortTime.contDiffOn_integral_Icc (convex_ball q r) Metric.isOpen_ball.uniqueDiffOn hG
  exact ((h q (Metric.mem_ball_self hr)).contDiffAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).contDiffWithinAt

/-- The derivative of the radial primitive, as the integral of the derivatives of the integrand. -/
theorem hasFDerivAt_radialPrimP {q : W} (hq : q ∈ O) :
    ∃ P : ℝ → W →L[ℝ] (W →L[ℝ] ℝ), ContinuousOn P (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasFDerivAt (fun q' => radIntP σ q' s) (P s) q) ∧
      HasFDerivAt (radialPrimP σ) (∫ s in (0 : ℝ)..1, P s) q := by
  obtain ⟨r, hr, -, hG⟩ := exists_ball_radIntP hO hstar hσ hq
  have hqB : q ∈ Metric.ball q r := Metric.mem_ball_self hr
  have hUD : UniqueDiffOn ℝ (Metric.ball q r) := Metric.isOpen_ball.uniqueDiffOn
  refine ⟨fun s => ShortTime.partialFst (Metric.ball q r) (radIntP σ) q s, ?_, ?_, ?_⟩
  · exact (ShortTime.contDiffOn_partialFst hUD hG).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn fun s hs => ⟨hqB, hs⟩
  · intro s hs
    exact (ShortTime.hasFDerivWithinAt_partialFst hG hqB hs).hasFDerivAt
      (Metric.isOpen_ball.mem_nhds hqB)
  · exact (ShortTime.hasFDerivWithinAt_integral_Icc (convex_ball q r)
      (fun q' hq' s hs => ShortTime.hasFDerivWithinAt_partialFst hG hq' hs) hG.continuousOn
      (ShortTime.contDiffOn_partialFst hUD hG).continuousOn hqB).hasFDerivAt
      (Metric.isOpen_ball.mem_nhds hqB)

/-- `d(radialPrimP σ) = σ` on `O`, for `σ` smooth and closed. -/
theorem dOne_radialPrimP (hcl : ∀ q ∈ O, extDeriv σ q = 0) {q : W} (hq : q ∈ O) (a b : W) :
    dOne (radialPrimP σ) q a b = σ q ![a, b] := by
  obtain ⟨P, hPc, hPs, hderiv⟩ := hasFDerivAt_radialPrimP hO hstar hσ hq
  have hσs : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ σ (s • q) := fun s hs =>
    hσ.contDiffAt (hO.mem_nhds (hstar q hq s hs))
  have hint : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun r : ℝ => σ (r • q) ![r • a, r • b])
      (P s a b - P s b a) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have h := hasDerivAt_pullbackP (hσs s hs) a b
    rw [← radial_integrand_eqP (hσs s hs) (hcl _ (hstar q hq s hs)) (hPs s hs).differentiableAt,
      (hPs s hs).fderiv] at h
    exact h
  have hPa : ∀ c, ContinuousOn (fun s => P s c) (Icc 0 1) := fun c =>
    hPc.clm_apply continuousOn_const
  have hPab : ∀ c d, ContinuousOn (fun s => P s c d) (Icc 0 1) := fun c d =>
    (hPa c).clm_apply continuousOn_const
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hint
    (intervalIntegrable_Icc' ((hPab a b).sub (hPab b a)))
  have happ : ∀ c d, fderiv ℝ (radialPrimP σ) q c d = ∫ s in (0 : ℝ)..1, P s c d := fun c d => by
    rw [hderiv.fderiv, ContinuousLinearMap.intervalIntegral_apply
      (intervalIntegrable_Icc' hPc),
      ContinuousLinearMap.intervalIntegral_apply (intervalIntegrable_Icc' (hPa c))]
  have h0 : σ ((0 : ℝ) • q) ![(0 : ℝ) • a, (0 : ℝ) • b] = 0 :=
    (σ ((0 : ℝ) • q)).map_coord_zero (0 : Fin 2) (by simp)
  rw [dOne, happ, happ, ← intervalIntegral.integral_sub
    (intervalIntegrable_Icc' (hPab a b)) (intervalIntegrable_Icc' (hPab b a)), hFTC, h0]
  simp

/-- `D(radialPrimP σ)(0) = 0` if `σ 0 = 0`. -/
theorem fderiv_radialPrimP_zero (h0 : (0 : W) ∈ O) (hσ0 : σ 0 = 0) :
    fderiv ℝ (radialPrimP σ) 0 = 0 := by
  obtain ⟨P, hPc, hPs, hderiv⟩ := hasFDerivAt_radialPrimP hO hstar hσ h0
  have hP0 : ∀ s ∈ Icc (0 : ℝ) 1, P s = 0 := by
    intro s hs
    refine ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_
    have h := fderiv_radIntP_apply (σ := σ) (q := (0 : W)) (s := s)
      (hσ.contDiffAt (hO.mem_nhds (hstar 0 h0 s hs))) (hPs s hs).differentiableAt a b
    rw [(hPs s hs).fderiv] at h
    rw [h]
    simp only [smul_zero, hσ0]
    have h1 : (fderiv ℝ σ 0 (s • a)) ![0, s • b] = 0 :=
      (fderiv ℝ σ 0 (s • a)).map_coord_zero (0 : Fin 2) rfl
    have h2 : (0 : W [⋀^Fin 2]→L[ℝ] ℝ) ![a, s • b] = 0 := rfl
    rw [h1, h2]
    simp
  have hint : (∫ s in (0 : ℝ)..1, P s) = 0 := by
    have : (∫ s in (0 : ℝ)..1, P s) = ∫ s in (0 : ℝ)..1, (0 : W →L[ℝ] (W →L[ℝ] ℝ)) :=
      intervalIntegral.integral_congr fun s hs => by
        rw [uIcc_of_le zero_le_one] at hs
        exact hP0 s hs
    rw [this]
    simp
  rw [hderiv.fderiv, hint]

end Main

/-- Joint smoothness of the radial primitive of a family of forms, on an open set star-shaped in `q`. -/
theorem contDiffOn_radialPrimP_param {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {σ : X → W → W [⋀^Fin 2]→L[ℝ] ℝ} {U : Set (X × W)} (hU : IsOpen U)
    (hstar : ∀ z ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, (z.1, s • z.2) ∈ U)
    (hσ : ContDiffOn ℝ ∞ (fun z : X × W => σ z.1 z.2) U) :
    ContDiffOn ℝ ∞ (fun z : X × W => radialPrimP (σ z.1) z.2) U := by
  intro z₀ hz₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  have hG : ContDiffOn ℝ ∞ (fun p : (X × W) × ℝ => radIntP (σ p.1.1) p.1.2 p.2)
      (Metric.ball z₀ r ×ˢ Icc (0 : ℝ) 1) :=
    (contDiffOn_radIntP_param hσ).mono fun p hp => hstar p.1 (hball hp.1) p.2 hp.2
  have h := ShortTime.contDiffOn_integral_Icc (convex_ball z₀ r) Metric.isOpen_ball.uniqueDiffOn
    (f := fun (z : X × W) (s : ℝ) => radIntP (σ z.1) z.2 s) hG
  exact ((h z₀ (Metric.mem_ball_self hr)).contDiffAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).contDiffWithinAt

/-- info: 'CWFlow.dOne_radialPrimP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dOne_radialPrimP

/-- info: 'CWFlow.contDiffOn_radialPrimP_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contDiffOn_radialPrimP_param

end CWFlow
