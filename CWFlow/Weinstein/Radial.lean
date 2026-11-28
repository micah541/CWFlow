import CWFlow.Weinstein.Glue
import ShortTime.Analysis.ParamIntegral

/-!
# The radial homotopy primitive on cotangent coordinates

On `W = E × F` let `dil s (x, ξ) = (x, s ξ)` be the fibrewise dilation. For a field of 2-forms `σ` define

  `radialPrim σ q (w) = ∫₀¹ σ(dil s q)((0, q₂), (w₁, s w₂)) ds`

(`radialPrim`, `radialPrim_apply`). This is the homotopy operator of the dilation family:
`d/ds (dil s)*σ = d((1/s)(dil s)*ι_X σ)`, `X(q) = (0, q₂)` the Euler field, and `(1/s)(dil s)*ι_X σ` is the
integrand above.

The fibre `F` is an arbitrary normed space; the case of interest is cotangent coordinates, `F = E* = E →L[ℝ] ℝ`.
(Working with an abstract `F` also avoids instance-unification failures for spaces such as
`(E × (E →L[ℝ] ℝ)) →L[ℝ] (E × (E →L[ℝ] ℝ))`; the results apply to `F = E →L[ℝ] ℝ` by instantiation.)

* `starPart O`: the points whose whole fibre segment `{dil s q | s ∈ [0, 1]}` lies in `O`. It is open if `O`
  is (tube lemma), contained in `O`, fibrewise star-shaped, and contains the zero section of `O`.
* `radialPrim_spec`: if `O` is open and fibrewise star-shaped, and `σ` is smooth, closed on `O` and vanishes on
  the zero section, then `β = radialPrim σ` is smooth on `O`, vanishes on the zero section, and `dβ = σ`
  (`dOne β q a b = σ q ![a, b]`, the convention `dβ(a, b) = Dβ[a] b − Dβ[b] a`). No sign change is needed.
* `radialPrim_natural`: if `T` commutes with every dilation (`T` fibrewise linear, e.g. a cotangent lift,
  `cotLift_dil`) and `σ₁ = T*σ₂`, then `radialPrim σ₁ = T*(radialPrim σ₂)` (`pb1form`).
  `radialPrim_natural_cotLift` is the case `T = cotLift τ`.
* `isLocalWeinstein_weinsteinMap_radial`: the Weinstein step `isLocalWeinstein_weinsteinMap` with
  `β = radialPrim σ`, `σ = Φ₀*Ω − ω_can`.

The proof of `dβ = σ` differentiates under the integral sign (`ShortTime.hasFDerivWithinAt_integral_Icc`) and
identifies the integrand of `dβ(a, b)` with `d/ds [σ(dil s q)(dil s a, dil s b)]`, using `dσ = 0` at `dil s q`
(`radial_integrand_eq`). Then the fundamental theorem of calculus gives `σ q (a, b) − (dil 0)*σ(a, b) = σ q (a, b)`.
-/

open ContinuousAlternatingMap Filter Set Function

open scoped Topology ContDiff

noncomputable section

set_option linter.unusedSectionVars false

namespace CWFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### The dilation -/

/-- The fibrewise dilation `(x, ξ) ↦ (x, s ξ)`. -/
def dil (s : ℝ) (q : E × F) : E × F := (q.1, s • q.2)

@[simp] theorem dil_fst (s : ℝ) (q : E × F) : (dil s q).1 = q.1 := rfl

@[simp] theorem dil_snd (s : ℝ) (q : E × F) : (dil s q).2 = s • q.2 := rfl

theorem dil_one (q : E × F) : dil 1 q = q := by simp [dil]

theorem dil_zero (q : E × F) : dil 0 q = (q.1, 0) := by simp [dil]

theorem dil_dil (s t : ℝ) (q : E × F) : dil t (dil s q) = dil (t * s) q := by
  simp [dil, mul_smul]

/-- The dilation as a continuous linear map. -/
def dilL (s : ℝ) : (E × F) →L[ℝ] (E × F) :=
  (ContinuousLinearMap.inl ℝ E F).comp (ContinuousLinearMap.fst ℝ E F) +
    s • (ContinuousLinearMap.inr ℝ E F).comp (ContinuousLinearMap.snd ℝ E F)

theorem dilL_apply (s : ℝ) (w : E × F) : dilL s w = dil s w :=
  Prod.ext (by simp [dilL, dil]) (by simp [dilL, dil])

theorem dil_eq_dilL (s : ℝ) : (dil s : E × F → E × F) = dilL s :=
  funext fun w => (dilL_apply s w).symm

theorem contDiff_dilL : ContDiff ℝ ∞ (dilL (E := E) (F := F)) := by
  have h : ContDiff ℝ ∞ fun s : ℝ =>
      (ContinuousLinearMap.inl ℝ E F).comp (ContinuousLinearMap.fst ℝ E F) +
        s • (ContinuousLinearMap.inr ℝ E F).comp (ContinuousLinearMap.snd ℝ E F) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  exact h

/-- Joint smoothness of `(q, s) ↦ dil s q`. -/
theorem contDiff_dil : ContDiff ℝ ∞ (fun z : (E × F) × ℝ => dil z.2 z.1) :=
  (contDiff_fst.comp contDiff_fst).prodMk (contDiff_snd.smul (contDiff_snd.comp contDiff_fst))

theorem hasDerivAt_dil (q : E × F) (s : ℝ) :
    HasDerivAt (fun r => dil r q) ((0 : E), q.2) s := by
  have h := (hasDerivAt_const s q.1).prodMk ((hasDerivAt_id s).smul_const q.2)
  simpa [dil] using h

/-! ### The star-shaped part of an open set -/

/-- The points whose fibre segment `{dil s q | s ∈ [0, 1]}` lies in `O`. -/
def starPart (O : Set (E × F)) : Set (E × F) :=
  {q | ∀ s ∈ Icc (0 : ℝ) 1, dil s q ∈ O}

variable {O : Set (E × F)}

theorem starPart_subset : starPart O ⊆ O := fun q hq => by
  simpa [dil_one] using hq 1 ⟨zero_le_one, le_rfl⟩

theorem isOpen_starPart (hO : IsOpen O) : IsOpen (starPart O) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  exact isCompact_Icc.eventually_forall_of_forall_eventually fun s hs =>
    (contDiff_dil.continuous.continuousAt (x := (q, s))).preimage_mem_nhds (hO.mem_nhds (hq s hs))

theorem zero_mem_starPart {x : E} (hx : (x, (0 : F)) ∈ O) :
    (x, (0 : F)) ∈ starPart O := fun s _ => by simpa [dil] using hx

theorem dil_mem_starPart {q : E × F} (hq : q ∈ starPart O) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : dil s q ∈ starPart O := fun t ht => by
  rw [dil_dil]
  exact hq _ ⟨mul_nonneg ht.1 hs.1, mul_le_one₀ ht.2 hs.1 hs.2⟩

/-- A fibrewise linear map `(x, ξ) ↦ (τ x, A x ξ)` commutes with every dilation. -/
theorem dil_comm_of_fibrewise {T : E × F → E × F} {τ : E → E} {A : E → F →L[ℝ] F}
    (hT : ∀ q, T q = (τ q.1, A q.1 q.2)) (s : ℝ) (q : E × F) :
    T (dil s q) = dil s (T q) := by
  rw [hT, hT]
  simp [dil]

/-! ### The integrand and the primitive -/

/-- The integrand `w ↦ σ(dil s q)((0, q₂), dil s w)`, as a continuous linear map. -/
def radInt (σ : E × F → (E × F) [⋀^Fin 2]→L[ℝ] ℝ) (q : E × F) (s : ℝ) :
    (E × F) →L[ℝ] ℝ :=
  ((ofSubsingletonLIE (𝕜 := ℝ) (E := E × F) (F := ℝ) (0 : Fin 1)).symm
    ((σ (dil s q)).curryLeft ((0 : E), q.2))).comp (dilL s)

variable {σ : E × F → (E × F) [⋀^Fin 2]→L[ℝ] ℝ}

theorem radInt_apply (σ : E × F → (E × F) [⋀^Fin 2]→L[ℝ] ℝ)
    (q : E × F) (s : ℝ) (w : E × F) :
    radInt σ q s w = σ (dil s q) ![((0 : E), q.2), (w.1, s • w.2)] := by
  simp only [radInt, ContinuousLinearMap.comp_apply, dilL_apply]
  have e : (Matrix.vecCons ((0 : E), q.2) (fun _ : Fin 1 => dil s w) : Fin 2 → E × F) =
      ![((0 : E), q.2), (w.1, s • w.2)] := by
    funext i
    fin_cases i <;> rfl
  rw [← e]
  rfl

theorem radInt_zero (x : E) (s : ℝ) : radInt σ (x, 0) s = 0 := by
  refine ContinuousLinearMap.ext fun w => ?_
  rw [radInt_apply]
  exact (σ (dil s (x, 0))).map_coord_zero (0 : Fin 2) rfl

/-- The radial primitive `radialPrim σ q (w) = ∫₀¹ σ(dil s q)((0, q₂), (w₁, s w₂)) ds`. -/
def radialPrim (σ : E × F → (E × F) [⋀^Fin 2]→L[ℝ] ℝ) (q : E × F) :
    (E × F) →L[ℝ] ℝ :=
  ∫ s in (0 : ℝ)..1, radInt σ q s

theorem radialPrim_zero (x : E) : radialPrim σ (x, 0) = 0 := by
  simp [radialPrim, radInt_zero]

/-- Joint smoothness of the integrand where `σ` is smooth. -/
theorem contDiffOn_radInt (hσ : ContDiffOn ℝ ∞ σ O) :
    ContDiffOn ℝ ∞ (fun z : (E × F) × ℝ => radInt σ z.1 z.2) {z | dil z.2 z.1 ∈ O} := by
  have h1 := hσ.comp contDiff_dil.contDiffOn (fun z hz => hz)
  have h2 := ((curryLeftLI (𝕜 := ℝ) (E := E × F) (F := ℝ) (n := 1)).toContinuousLinearMap
    |>.contDiff.comp_contDiffOn h1).clm_apply
      ((contDiff_const (c := (0 : E))).prodMk (contDiff_snd.comp contDiff_fst)).contDiffOn
  have h3 := ((ofSubsingletonLIE (𝕜 := ℝ) (E := E × F) (F := ℝ) (0 : Fin 1)).symm
    |>.toContinuousLinearEquiv.contDiff.comp_contDiffOn h2).clm_comp
      ((contDiff_dilL (E := E) (F := F)).comp contDiff_snd).contDiffOn
  exact h3

/-- Continuity of the integrand in `s`, along a fibre segment where `σ` is continuous. -/
theorem continuousOn_radInt (hσ : ContinuousOn σ O) {q : E × F}
    (hq : ∀ s ∈ Icc (0 : ℝ) 1, dil s q ∈ O) : ContinuousOn (radInt σ q) (Icc 0 1) := by
  have h1 : ContinuousOn (fun s => σ (dil s q)) (Icc 0 1) :=
    hσ.comp (contDiff_dil.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn hq
  have h2 := ((curryLeftLI (𝕜 := ℝ) (E := E × F) (F := ℝ) (n := 1)).toContinuousLinearMap
    |>.continuous.comp_continuousOn h1).clm_apply (continuousOn_const (c := ((0 : E), q.2)))
  have h3 := ((ofSubsingletonLIE (𝕜 := ℝ) (E := E × F) (F := ℝ) (0 : Fin 1)).symm
    |>.toContinuousLinearEquiv.continuous.comp_continuousOn h2).clm_comp
      (contDiff_dilL (E := E) (F := F)).continuous.continuousOn
  exact h3

theorem intervalIntegrable_of_continuousOn_Icc {G : Type*} [NormedAddCommGroup G] {f : ℝ → G}
    (hf : ContinuousOn f (Icc 0 1)) : IntervalIntegrable f MeasureTheory.volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rwa [uIcc_of_le zero_le_one]

theorem radialPrim_apply (hσ : ContinuousOn σ O) {q : E × F}
    (hq : ∀ s ∈ Icc (0 : ℝ) 1, dil s q ∈ O) (w : E × F) :
    radialPrim σ q w = ∫ s in (0 : ℝ)..1, σ (dil s q) ![((0 : E), q.2), (w.1, s • w.2)] := by
  rw [radialPrim, ContinuousLinearMap.intervalIntegral_apply
    (intervalIntegrable_of_continuousOn_Icc (continuousOn_radInt hσ hq)) w]
  simp only [radInt_apply]

theorem hasFDerivAt_dil (s : ℝ) (q : E × F) : HasFDerivAt (dil s) (dilL s) q := by
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).const_smul s)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  rw [dilL_apply]
  rfl

/-! ### Pointwise identities along the fibre segment -/

section Pointwise

variable {q : E × F} {s : ℝ}

/-- `D_q[σ(dil s q)((0, q₂), dil s b)][a] = Dσ[dil s a]((0, q₂), dil s b) + σ(dil s q)((0, a₂), dil s b)`. -/
theorem fderiv_radInt_apply (hσ : ContDiffAt ℝ ∞ σ (dil s q))
    (hG : DifferentiableAt ℝ (fun q' => radInt σ q' s) q) (a b : E × F) :
    fderiv ℝ (fun q' => radInt σ q' s) q a b =
      fderiv ℝ σ (dil s q) (dil s a) ![((0 : E), q.2), dil s b] +
        σ (dil s q) ![((0 : E), a.2), dil s b] := by
  have hσd := hσ.differentiableAt (by simp)
  have h1 : fderiv ℝ (fun q' => radInt σ q' s) q a b =
      fderiv ℝ (fun q' => radInt σ q' s b) q a := by
    rw [(hG.hasFDerivAt.clm_apply (hasFDerivAt_const b q)).fderiv]
    simp
  have hX : HasFDerivAt (fun q' : E × F => ((0 : E), q'.2))
      ((ContinuousLinearMap.inr ℝ E F).comp (ContinuousLinearMap.snd ℝ E F)) q :=
    ((ContinuousLinearMap.inr ℝ E F).comp
      (ContinuousLinearMap.snd ℝ E F)).hasFDerivAt
  have hΩ := hσd.hasFDerivAt.comp q (hasFDerivAt_dil s q)
  have e : (fun q' => radInt σ q' s b) =
      fun q' => (σ ∘ dil s) q' ![((0 : E), q'.2), dil s b] := by
    funext q'
    rw [radInt_apply]
    rfl
  rw [h1, e, fderiv_iota_alt hΩ.differentiableAt hX.differentiableAt, hΩ.fderiv, hX.fderiv]
  simp only [ContinuousLinearMap.comp_apply, dilL_apply, Function.comp_apply]
  rfl

/-- `d/ds [σ(dil s q)(dil s a, dil s b)]`. -/
theorem hasDerivAt_dil_pullback (hσ : ContDiffAt ℝ ∞ σ (dil s q)) (a b : E × F) :
    HasDerivAt (fun r => σ (dil r q) ![dil r a, dil r b])
      (fderiv ℝ σ (dil s q) ((0 : E), q.2) ![dil s a, dil s b] +
        σ (dil s q) ![((0 : E), a.2), dil s b] + σ (dil s q) ![dil s a, ((0 : E), b.2)]) s := by
  have hσd := hσ.differentiableAt (by simp)
  have hcurve := hσd.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_dil q s)
  have hg : ∀ i : Fin 2, HasFDerivAt (fun r => (![dil r a, dil r b] : Fin 2 → E × F) i)
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        ((![((0 : E), a.2), ((0 : E), b.2)] : Fin 2 → E × F) i)) s := by
    intro i
    fin_cases i
    · exact (hasDerivAt_dil a s).hasFDerivAt
    · exact (hasDerivAt_dil b s).hasFDerivAt
  have h := (hcurve.hasFDerivAt.continuousAlternatingMap_apply hg).hasDerivAt
  have e : (fun r => σ (dil r q) ![dil r a, dil r b]) =
      fun r => σ (dil r q) (fun i => (![dil r a, dil r b] : Fin 2 → E × F) i) := rfl
  rw [e]
  refine h.congr_deriv ?_
  have u0 : Function.update ![dil s a, dil s b] 0 ((0 : E), a.2) = ![((0 : E), a.2), dil s b] := by
    funext i; fin_cases i <;> rfl
  have u1 : Function.update ![dil s a, dil s b] 1 ((0 : E), b.2) = ![dil s a, ((0 : E), b.2)] := by
    funext i; fin_cases i <;> rfl
  simp [Fin.sum_univ_two, u0, u1]
  ring

/-- **The key identity.** With `dσ = 0` at `dil s q`, the integrand of `dβ(a, b)` is
`d/ds [σ(dil s q)(dil s a, dil s b)]`. -/
theorem radial_integrand_eq (hσ : ContDiffAt ℝ ∞ σ (dil s q)) (hcl : extDeriv σ (dil s q) = 0)
    (hG : DifferentiableAt ℝ (fun q' => radInt σ q' s) q) (a b : E × F) :
    fderiv ℝ (fun q' => radInt σ q' s) q a b - fderiv ℝ (fun q' => radInt σ q' s) q b a =
      fderiv ℝ σ (dil s q) ((0 : E), q.2) ![dil s a, dil s b] +
        σ (dil s q) ![((0 : E), a.2), dil s b] + σ (dil s q) ![dil s a, ((0 : E), b.2)] := by
  have hσd := hσ.differentiableAt (by simp)
  have hc : extDeriv σ (dil s q) ![((0 : E), q.2), dil s a, dil s b] = 0 := by rw [hcl]; rfl
  rw [extDeriv_two_apply hσd] at hc
  rw [fderiv_radInt_apply hσ hG, fderiv_radInt_apply hσ hG,
    alt2_swap (σ (dil s q)) (dil s a) ((0 : E), b.2)]
  linarith

end Pointwise

/-! ### The main theorem -/

section Main

variable (hO : IsOpen O) (hstar : ∀ q ∈ O, ∀ s ∈ Icc (0 : ℝ) 1, dil s q ∈ O)
  (hσ : ContDiffOn ℝ ∞ σ O)
include hO hstar hσ

theorem exists_ball_radInt {q : E × F} (hq : q ∈ O) :
    ∃ r > 0, Metric.ball q r ⊆ O ∧
      ContDiffOn ℝ ∞ (fun z : (E × F) × ℝ => radInt σ z.1 z.2)
        (Metric.ball q r ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO q hq
  exact ⟨r, hr, hball, (contDiffOn_radInt hσ).mono fun z hz => hstar z.1 (hball hz.1) z.2 hz.2⟩

/-- The radial primitive is smooth on `O`. -/
theorem contDiffOn_radialPrim : ContDiffOn ℝ ∞ (radialPrim σ) O := by
  intro q hq
  obtain ⟨r, hr, -, hG⟩ := exists_ball_radInt hO hstar hσ hq
  have h := ShortTime.contDiffOn_integral_Icc (convex_ball q r) Metric.isOpen_ball.uniqueDiffOn hG
  exact ((h q (Metric.mem_ball_self hr)).contDiffAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).contDiffWithinAt

/-- `d(radialPrim σ) = σ` on `O`. -/
theorem dOne_radialPrim (hcl : ∀ q ∈ O, extDeriv σ q = 0)
    (hσ0 : ∀ x, (x, (0 : F)) ∈ O → σ (x, 0) = 0) {q : E × F} (hq : q ∈ O)
    (a b : E × F) : dOne (radialPrim σ) q a b = σ q ![a, b] := by
  obtain ⟨r, hr, -, hG⟩ := exists_ball_radInt hO hstar hσ hq
  have hqB : q ∈ Metric.ball q r := Metric.mem_ball_self hr
  have hUD : UniqueDiffOn ℝ (Metric.ball q r) := Metric.isOpen_ball.uniqueDiffOn
  set P := fun s => ShortTime.partialFst (Metric.ball q r) (radInt σ) q s with hP
  have hPc : ContinuousOn P (Icc 0 1) :=
    (ShortTime.contDiffOn_partialFst hUD hG).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn fun s hs => ⟨hqB, hs⟩
  have hderiv : HasFDerivAt (radialPrim σ) (∫ s in (0 : ℝ)..1, P s) q :=
    (ShortTime.hasFDerivWithinAt_integral_Icc (convex_ball q r)
      (fun q' hq' s hs => ShortTime.hasFDerivWithinAt_partialFst hG hq' hs) hG.continuousOn
      (ShortTime.contDiffOn_partialFst hUD hG).continuousOn hqB).hasFDerivAt
      (Metric.isOpen_ball.mem_nhds hqB)
  have hPs : ∀ s ∈ Icc (0 : ℝ) 1, HasFDerivAt (fun q' => radInt σ q' s) (P s) q := fun s hs =>
    (ShortTime.hasFDerivWithinAt_partialFst hG hqB hs).hasFDerivAt (Metric.isOpen_ball.mem_nhds hqB)
  have hσs : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ σ (dil s q) := fun s hs =>
    hσ.contDiffAt (hO.mem_nhds (hstar q hq s hs))
  have hint : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun r => σ (dil r q) ![dil r a, dil r b])
      (P s a b - P s b a) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have h := hasDerivAt_dil_pullback (hσs s hs) a b
    rw [← radial_integrand_eq (hσs s hs) (hcl _ (hstar q hq s hs)) (hPs s hs).differentiableAt,
      (hPs s hs).fderiv] at h
    exact h
  have hPa : ∀ c, ContinuousOn (fun s => P s c) (Icc 0 1) := fun c =>
    hPc.clm_apply continuousOn_const
  have hPab : ∀ c d, ContinuousOn (fun s => P s c d) (Icc 0 1) := fun c d =>
    (hPa c).clm_apply continuousOn_const
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hint
    (intervalIntegrable_of_continuousOn_Icc ((hPab a b).sub (hPab b a)))
  have happ : ∀ c d, fderiv ℝ (radialPrim σ) q c d = ∫ s in (0 : ℝ)..1, P s c d := fun c d => by
    rw [hderiv.fderiv, ContinuousLinearMap.intervalIntegral_apply
      (intervalIntegrable_of_continuousOn_Icc hPc),
      ContinuousLinearMap.intervalIntegral_apply (intervalIntegrable_of_continuousOn_Icc (hPa c))]
  have h0 : dil 0 q ∈ O := hstar q hq 0 ⟨le_rfl, zero_le_one⟩
  rw [dil_zero] at h0
  rw [dOne, happ, happ, ← intervalIntegral.integral_sub
    (intervalIntegrable_of_continuousOn_Icc (hPab a b))
    (intervalIntegrable_of_continuousOn_Icc (hPab b a)), hFTC]
  simp only [dil_one, dil_zero, hσ0 q.1 h0]
  exact sub_eq_self.mpr rfl

/-- **The radial homotopy primitive.** Let `O` be open and fibrewise star-shaped, and let `σ` be a smooth closed
2-form on `O` vanishing on the zero section. Then `β = radialPrim σ` is smooth on `O`, vanishes on the zero
section, and `dβ = σ` on `O`. -/
theorem radialPrim_spec (hcl : ∀ q ∈ O, extDeriv σ q = 0)
    (hσ0 : ∀ x, (x, (0 : F)) ∈ O → σ (x, 0) = 0) :
    ContDiffOn ℝ ∞ (radialPrim σ) O ∧ (∀ x : E, radialPrim σ (x, 0) = 0) ∧
      ∀ q ∈ O, ∀ a b, dOne (radialPrim σ) q a b = σ q ![a, b] :=
  ⟨contDiffOn_radialPrim hO hstar hσ, radialPrim_zero,
    fun _ hq a b => dOne_radialPrim hO hstar hσ hcl hσ0 hq a b⟩

end Main

/-! ### Naturality under fibrewise linear maps -/

section Natural

variable {T : E × F → E × F}

/-- If `T` commutes with the dilations, then `DT(dil s q) ∘ dil s = dil s ∘ DT(q)`. -/
theorem fderiv_dil_comm (hTdil : ∀ s q, T (dil s q) = dil s (T q)) {q : E × F} {s : ℝ}
    (hTq : DifferentiableAt ℝ T q) (hTs : DifferentiableAt ℝ T (dil s q)) (w : E × F) :
    fderiv ℝ T (dil s q) (dil s w) = dil s (fderiv ℝ T q w) := by
  have e : T ∘ dil s = dil s ∘ T := funext fun q => hTdil s q
  have h1 := hTs.hasFDerivAt.comp q (hasFDerivAt_dil s q)
  have h2 := (hasFDerivAt_dil s (T q)).comp q hTq.hasFDerivAt
  rw [e] at h1
  have h := congrArg (fun L => L w) (h1.unique h2)
  simpa [dilL_apply] using h

/-- If `T` commutes with the dilations, then `DT` preserves the Euler field. -/
theorem fderiv_euler (hTdil : ∀ s q, T (dil s q) = dil s (T q)) {q : E × F} {s : ℝ}
    (hTs : DifferentiableAt ℝ T (dil s q)) :
    fderiv ℝ T (dil s q) ((0 : E), q.2) = ((0 : E), (T q).2) := by
  have h1 := hTs.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_dil q s)
  have e : (T ∘ fun r => dil r q) = fun r => dil r (T q) := funext fun r => hTdil r q
  rw [e] at h1
  exact h1.unique (hasDerivAt_dil (T q) s)

variable {σ₁ σ₂ : E × F → (E × F) [⋀^Fin 2]→L[ℝ] ℝ}
  {O₁ O₂ : Set (E × F)}

theorem radInt_natural (hTdil : ∀ s q, T (dil s q) = dil s (T q))
    (hTd : ∀ q ∈ O₁, DifferentiableAt ℝ T q)
    (hstar₁ : ∀ q ∈ O₁, ∀ s ∈ Icc (0 : ℝ) 1, dil s q ∈ O₁)
    (hσT : ∀ q ∈ O₁, ∀ a b, σ₁ q ![a, b] = σ₂ (T q) ![fderiv ℝ T q a, fderiv ℝ T q b])
    {q : E × F} (hq : q ∈ O₁) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    radInt σ₁ q s = (radInt σ₂ (T q) s).comp (fderiv ℝ T q) := by
  have hsq := hstar₁ q hq s hs
  refine ContinuousLinearMap.ext fun w => ?_
  rw [ContinuousLinearMap.comp_apply, radInt_apply, radInt_apply, hσT _ hsq, hTdil]
  have e1 : (w.1, s • w.2) = dil s w := rfl
  have e2 : ((fderiv ℝ T q w).1, s • (fderiv ℝ T q w).2) = dil s (fderiv ℝ T q w) := rfl
  rw [e1, e2, fderiv_euler hTdil (hTd _ hsq), fderiv_dil_comm hTdil (hTd q hq) (hTd _ hsq)]

/-- **Naturality of the radial primitive.** Let `T` commute with the dilations (e.g. `T` fibrewise linear,
`dil_comm_of_fibrewise`), be differentiable on the fibrewise star-shaped set `O₁`, and map it into the fibrewise
star-shaped set `O₂`, on which `σ₂` is continuous. If `σ₁ = T*σ₂` on `O₁`, then
`radialPrim σ₁ = T*(radialPrim σ₂)` on `O₁`. -/
theorem radialPrim_natural (hTdil : ∀ s q, T (dil s q) = dil s (T q))
    (hTd : ∀ q ∈ O₁, DifferentiableAt ℝ T q)
    (hstar₁ : ∀ q ∈ O₁, ∀ s ∈ Icc (0 : ℝ) 1, dil s q ∈ O₁)
    (hstar₂ : ∀ q ∈ O₂, ∀ s ∈ Icc (0 : ℝ) 1, dil s q ∈ O₂) (hσ₂ : ContinuousOn σ₂ O₂)
    (hTO : MapsTo T O₁ O₂)
    (hσT : ∀ q ∈ O₁, ∀ a b, σ₁ q ![a, b] = σ₂ (T q) ![fderiv ℝ T q a, fderiv ℝ T q b])
    {q : E × F} (hq : q ∈ O₁) :
    radialPrim σ₁ q = pb1form T (radialPrim σ₂) q := by
  have hint := intervalIntegrable_of_continuousOn_Icc (G := (E × F) →L[ℝ] ℝ)
    (continuousOn_radInt hσ₂ (hstar₂ (T q) (hTO hq)))
  have h := ((ContinuousLinearMap.compL ℝ (E × F) (E × F) ℝ).flip
    (fderiv ℝ T q)).intervalIntegral_comp_comm hint
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply] at h
  rw [pb1form, radialPrim, radialPrim, ← h]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  exact radInt_natural hTdil hTd hstar₁ hσT hq hs

end Natural

/-! ### Cotangent lifts -/

section CotLift

variable [FiniteDimensional ℝ E]
variable {σ₁ σ₂ : E × (E →L[ℝ] ℝ) → (E × (E →L[ℝ] ℝ)) [⋀^Fin 2]→L[ℝ] ℝ}
  {O₁ O₂ : Set (E × (E →L[ℝ] ℝ))}

omit [FiniteDimensional ℝ E] in
/-- The cotangent lift commutes with the dilations. -/
theorem cotLift_dil (τ : E → E) (s : ℝ) (q : E × (E →L[ℝ] ℝ)) :
    cotLift τ (dil s q) = dil s (cotLift τ q) := by
  simp [cotLift, dil, ContinuousLinearMap.smul_comp]

/-- **Naturality of the radial primitive under a change of chart.** Here `τ` is smooth with invertible
derivative over the base points of `O₁`. -/
theorem radialPrim_natural_cotLift {τ : E → E} {S : Set E} (hτ : ∀ y ∈ S, ContDiffAt ℝ ∞ τ y)
    (hτinv : ∀ y ∈ S, ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = fderiv ℝ τ y)
    (hO₁S : ∀ q ∈ O₁, q.1 ∈ S)
    (hstar₁ : ∀ q ∈ O₁, ∀ s ∈ Icc (0 : ℝ) 1, dil s q ∈ O₁)
    (hstar₂ : ∀ q ∈ O₂, ∀ s ∈ Icc (0 : ℝ) 1, dil s q ∈ O₂) (hσ₂ : ContinuousOn σ₂ O₂)
    (hTO : MapsTo (cotLift τ) O₁ O₂)
    (hσT : ∀ q ∈ O₁, ∀ a b,
      σ₁ q ![a, b] = σ₂ (cotLift τ q) ![fderiv ℝ (cotLift τ) q a, fderiv ℝ (cotLift τ) q b])
    {q : E × (E →L[ℝ] ℝ)} (hq : q ∈ O₁) :
    radialPrim σ₁ q = pb1form (cotLift τ) (radialPrim σ₂) q :=
  radialPrim_natural (cotLift_dil τ) (fun p hp => by
      obtain ⟨e, he⟩ := hτinv p.1 (hO₁S p hp)
      exact (contDiffAt_cotLift (hτ p.1 (hO₁S p hp)) he).differentiableAt (by simp))
    hstar₁ hstar₂ hσ₂ hTO hσT hq

end CotLift

/-! ### The Weinstein step with the radial primitive -/

section Weinstein

variable [FiniteDimensional ℝ E] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The Weinstein step with the radial primitive.** On an open fibrewise star-shaped `O`, let `σ` be a smooth
closed 2-form with `σ = Φ₀*Ω − ω_can`, and let `Φ₀*Ω = ω_can` on the zero section. Then `β = radialPrim σ`
satisfies the hypotheses of `isLocalWeinstein_weinsteinMap`. -/
theorem isLocalWeinstein_weinsteinMap_radial {Ω : V → V [⋀^Fin 2]→L[ℝ] ℝ} {F₀ : E → V}
    {Φ₀ : E × (E →L[ℝ] ℝ) → V} {σ : E × (E →L[ℝ] ℝ) → (E × (E →L[ℝ] ℝ)) [⋀^Fin 2]→L[ℝ] ℝ}
    {O : Set (E × (E →L[ℝ] ℝ))} (hO : IsOpen O)
    (hstar : ∀ q ∈ O, ∀ s ∈ Icc (0 : ℝ) 1, dil s q ∈ O) (hΦ₀ : ContDiffOn ℝ ∞ Φ₀ O)
    (hΦF : ∀ x, (x, 0) ∈ O → Φ₀ (x, 0) = F₀ x)
    (hσ : ContDiffOn ℝ ∞ σ O) (hcl : ∀ q ∈ O, extDeriv σ q = 0)
    (hσdef : ∀ q ∈ O, ∀ a b, σ q ![a, b] = pullback2 Ω Φ₀ q ![a, b] - omegaCanVal a b)
    (hsymp : ∀ x, (x, 0) ∈ O → ∀ a b, pullback2 Ω Φ₀ (x, 0) ![a, b] = omegaCanVal a b) :
    IsLocalWeinstein Ω F₀ (moserDom lamCan (radialPrim σ) O) (weinsteinMap Φ₀ (radialPrim σ) O) ∧
      ∀ x, (x, 0) ∈ O → (x, (0 : E →L[ℝ] ℝ)) ∈ moserDom lamCan (radialPrim σ) O := by
  have hσ0 : ∀ x, (x, (0 : E →L[ℝ] ℝ)) ∈ O → σ (x, 0) = 0 := by
    intro x hx
    ext v
    have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
    rw [hv, hσdef _ hx, hsymp x hx, sub_self]
    rfl
  obtain ⟨hβ, hβ0, hd⟩ := radialPrim_spec hO hstar hσ hcl hσ0
  refine isLocalWeinstein_weinsteinMap hO hΦ₀ hβ hΦF (fun x _ => hβ0 x) (fun q hq a b => ?_) hsymp
  rw [hd q hq a b, hσdef q hq a b]
  ring

end Weinstein

/-- info: 'CWFlow.radialPrim_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms radialPrim_spec

/-- info: 'CWFlow.radialPrim_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms radialPrim_natural

/-- info: 'CWFlow.radialPrim_natural_cotLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms radialPrim_natural_cotLift

/-- info: 'CWFlow.isLocalWeinstein_weinsteinMap_radial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isLocalWeinstein_weinsteinMap_radial

end CWFlow
