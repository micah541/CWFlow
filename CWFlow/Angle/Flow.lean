import CWFlow.Angle.Lagr
import CWFlow.Angle.Lap

/-!
# Tier 4(b), part (b2): `∂ₜ θ = −Δ²_{g_t} θ` along the flow, in a chart

Conventions and sign checks: see the design note in `CWFlow.Angle.Defs`. The statement is made in the
chart picture of `IsFlowM`: `Y : ℝ × ℝⁿ → ℂⁿ`, smooth on an open set `O` of space-time, each slice
`Y_t = Y(t, ·)` a Lagrangian immersion with `∂ₜ Y = velX J Y_t` (`= J ∇ div(JH)`), and `θ` a smooth
function on `O` which is an angle of every slice (`IsAngle`). Then
`∂ₜ θ = −Δ_{g_t} (Δ_{g_t} θ_t)` (`angle_evolution`).
-/

open scoped ContDiff Matrix Topology RealInnerProductSpace ComplexConjugate

open CWFlow CWFlow.Extension

namespace CWFlow.Angle

variable {n : ℕ} {X : EuclideanSpace ℝ (Fin n) → Vn n} {x : EuclideanSpace ℝ (Fin n)}
  {Ω : Set (EuclideanSpace ℝ (Fin n))}

theorem lapX_neg (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lapX X (fun y => -φ y) x = -lapX X φ x := by
  have h1 : fderiv ℝ (fun y => -φ y) = fun y => -fderiv ℝ φ y := funext fun y => fderiv_neg
  have h2 : fderiv ℝ (fun y => -fderiv ℝ φ y) x = -fderiv ℝ (fderiv ℝ φ) x := fderiv_neg
  unfold lapX
  rw [h1, h2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [neg_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  ring

theorem lapX_congr {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ} (h : φ =ᶠ[𝓝 x] ψ) :
    lapX X φ x = lapX X ψ x := by
  have h1 : fderiv ℝ φ x = fderiv ℝ ψ x := h.fderiv_eq
  have h2 : fderiv ℝ (fderiv ℝ φ) x = fderiv ℝ (fderiv ℝ ψ) x := h.fderiv.fderiv_eq
  unfold lapX
  rw [h1, h2]

/-- On a Lagrangian immersion with angle `θ`: `div(JH) = −Δθ`. -/
theorem potX_eq_neg_lapX {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsOpen Ω)
    (hX : ContDiffOn ℝ ∞ X Ω) (hinj : ∀ x ∈ Ω, Function.Injective (fderiv ℝ X x))
    (hlag : ∀ x ∈ Ω, ∀ u w, ⟪Jn n (fderiv ℝ X x u), fderiv ℝ X x w⟫ = 0)
    (hθ : IsAngle X θ Ω) (hθs : ContDiffOn ℝ ∞ θ Ω) (hx : x ∈ Ω) :
    potX (Jn n) X x = -lapX X θ x := by
  have hθa : ContDiffAt ℝ ∞ θ x := hθs.contDiffAt (hΩ.mem_nhds hx)
  have hmu : ∀ y ∈ Ω, ∀ c, muC (Jn n) X y c = -fderiv ℝ θ y (eb c) := fun y hy c => by
    have h := angle_fderiv_eq hΩ hX hinj hlag hθ hy
      ((hθs.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)) c
    rw [h, neg_neg]
    exact (muX_eq (fun u v => Jn_isom u v) (fun v => Jn_JJ v) hΩ hX hinj hlag hy c).symm
  have hev : ∀ c, (fun y => muC (Jn n) X y c) =ᶠ[𝓝 x] fun y => -fderiv ℝ θ y (eb c) := fun c => by
    filter_upwards [hΩ.mem_nhds hx] with y hy using hmu y hy c
  have hfd : ∀ a c, fderiv ℝ (fun y => muC (Jn n) X y c) x (eb a) =
      -fderiv ℝ (fderiv ℝ θ) x (eb a) (eb c) := fun a c => by
    rw [(hev c).fderiv_eq]
    have := fderiv_fderiv_apply hθa a c
    rw [fderiv_fun_neg, neg_apply, this]
  rw [potX_eq_div hΩ hX hinj hx]
  unfold lapX
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [hfd, hmu x hx]
  simp only [mul_neg, Finset.sum_neg_distrib]
  ring

/-- The time derivative of `dX` of the slices: `∂ₜ ∂_p Y = ∂_p (∂ₜ Y)`. -/
theorem hasDerivAt_dX_slice {Y : ℝ × EuclideanSpace ℝ (Fin n) → Vn n}
    {O : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hO : IsOpen O) (hY : ContDiffOn ℝ ∞ Y O)
    {t : ℝ} {y : EuclideanSpace ℝ (Fin n)} (hq : (t, y) ∈ O) (p : Fin n) :
    HasDerivAt (fun s => dX (fun y' => Y (s, y')) y p)
      (fderiv ℝ (fun y' => deriv (fun s => Y (s, y')) t) y (eb p)) t := by
  have hCA : ∀ q ∈ O, ContDiffAt ℝ ∞ Y q := fun q hq' => hY.contDiffAt (hO.mem_nhds hq')
  have hDY : ∀ q ∈ O, DifferentiableAt ℝ Y q := fun q hq' => (hCA q hq').differentiableAt (by simp)
  have hYa := hCA _ hq
  have hdX : ∀ s, (s, y) ∈ O → ∀ p : Fin n,
      dX (fun y' => Y (s, y')) y p = fderiv ℝ Y (s, y) (0, eb p) := by
    intro s hs p
    unfold dX
    rw [(vv_hasFDerivAt_slice_y (hDY _ hs)).fderiv]
    simp
  have hdt : ∀ y', (t, y') ∈ O → deriv (fun s => Y (s, y')) t = fderiv ℝ Y (t, y') (1, 0) :=
    fun y' hy' => (vv_hasDerivAt_slice_t (hDY _ hy')).deriv
  have hnhd : {y' | (t, y') ∈ O} ∈ 𝓝 y :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hO.mem_nhds hq)
  have hev : (fun y' => deriv (fun s => Y (s, y')) t) =ᶠ[𝓝 y]
      fun y' => fderiv ℝ Y (t, y') (1, 0) := by
    filter_upwards [hnhd] with y' hy' using hdt y' hy'
  have hVv : ∀ p : Fin n, fderiv ℝ (fun y' => deriv (fun s => Y (s, y')) t) y (eb p) =
      fderiv ℝ (fderiv ℝ Y) (t, y) (0, eb p) (1, 0) := by
    intro p
    rw [hev.fderiv_eq]
    have h : HasFDerivAt (fun y' => fderiv ℝ Y (t, y') (1, 0)) _ y :=
      (vv_hasFDerivAt_apply hYa ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))).comp y
        (hasFDerivAt_prodMk_right t y)
    rw [h.fderiv]
    simp
  have hsymm : IsSymmSndFDerivAt ℝ Y (t, y) :=
    hYa.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  have hnhd2 : {s | (s, y) ∈ O} ∈ 𝓝 t :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hO.mem_nhds hq)
  have h : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  have h2 := (vv_hasFDerivAt_apply hYa ((0 : ℝ), eb p)).comp_hasDerivAt t h
  have h3 : HasDerivAt (fun s => fderiv ℝ Y (s, y) (0, eb p))
      (fderiv ℝ (fderiv ℝ Y) (t, y) (1, 0) (0, eb p)) t := by
    exact h2
  rw [hVv p]
  rw [hsymm (1, 0) (0, eb p)] at h3
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [hnhd2] with s hs using hdX s hs p

/-- **(b2)** Along the flow `∂ₜ Y = velX J Y_t` (`= J∇ div(JH)`), in a chart, any smooth angle `θ`
of the slices evolves by `∂ₜ θ = −Δ_{g_t} Δ_{g_t} θ`. -/
theorem angle_evolution {Y : ℝ × EuclideanSpace ℝ (Fin n) → Vn n}
    {O : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hO : IsOpen O) (hY : ContDiffOn ℝ ∞ Y O)
    (hinj : ∀ q ∈ O, Function.Injective (fderiv ℝ (fun y => Y (q.1, y)) q.2))
    (hlag : ∀ q ∈ O, ∀ u w, ⟪Jn n (fderiv ℝ (fun y => Y (q.1, y)) q.2 u),
      fderiv ℝ (fun y => Y (q.1, y)) q.2 w⟫ = 0)
    (hvel : ∀ q ∈ O, deriv (fun s => Y (s, q.2)) q.1 = velX (Jn n) (fun y => Y (q.1, y)) q.2)
    {θ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hθs : ContDiffOn ℝ ∞ θ O)
    (hθ : ∀ q ∈ O, detD (fun y => Y (q.1, y)) q.2 = Complex.exp ((θ q : ℂ) * Complex.I) *
      (volX (fun y => Y (q.1, y)) q.2 : ℂ))
    {t : ℝ} {y : EuclideanSpace ℝ (Fin n)} (hq : (t, y) ∈ O) :
    HasDerivAt (fun s => θ (s, y))
      (-lapX (fun y' => Y (t, y')) (lapX (fun y' => Y (t, y')) (fun y' => θ (t, y'))) y) t := by
  set Xt : EuclideanSpace ℝ (Fin n) → Vn n := fun y' => Y (t, y') with hXt
  set Ωt : Set (EuclideanSpace ℝ (Fin n)) := {y' | (t, y') ∈ O} with hΩt
  have hΩo : IsOpen Ωt := hO.preimage (continuous_const.prodMk continuous_id)
  have hline : ContDiff ℝ ∞ (fun y' : EuclideanSpace ℝ (Fin n) => ((t, y') : ℝ × _)) :=
    contDiff_const.prodMk contDiff_id
  have hXs : ContDiffOn ℝ ∞ Xt Ωt := hY.comp hline.contDiffOn (fun y' hy' => hy')
  have hθt : ContDiffOn ℝ ∞ (fun y' => θ (t, y')) Ωt :=
    hθs.comp hline.contDiffOn (fun y' hy' => hy')
  have hinjt : ∀ y' ∈ Ωt, Function.Injective (fderiv ℝ Xt y') := fun y' hy' => hinj (t, y') hy'
  have hlagt : ∀ y' ∈ Ωt, ∀ u w, ⟪Jn n (fderiv ℝ Xt y' u), fderiv ℝ Xt y' w⟫ = 0 :=
    fun y' hy' => hlag (t, y') hy'
  have hang : IsAngle Xt (fun y' => θ (t, y')) Ωt := fun y' hy' => hθ (t, y') hy'
  set Vf : EuclideanSpace ℝ (Fin n) → Vn n := fun y' => deriv (fun s => Y (s, y')) t with hVf
  have hA : ∀ i a : Fin n, HasDerivAt (fun r : ℝ => Dmat (fun y' => Y (r, y')) y i a)
      (Matrix.of (fun i a => (fderiv ℝ Vf y (eb a)) i) i a) t := fun i a =>
    ((EuclideanSpace.proj i : Vn n →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_dX_slice hO hY hq a)
  have hu : IsUnit (Dmat (fun y' => Y (t, y')) y).det :=
    Dmat_isUnit (hinj (t, y) hq) (hlag (t, y) hq)
  have hnhd2 : {s | (s, y) ∈ O} ∈ 𝓝 t :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hO.mem_nhds hq)
  have hdet : (fun r : ℝ => (Dmat (fun y' => Y (r, y')) y).det) =ᶠ[𝓝 t]
      fun r => Complex.exp ((θ (r, y) : ℂ) * Complex.I) * (volX (fun y' => Y (r, y')) y : ℂ) := by
    filter_upwards [hnhd2] with s hs using hθ (s, y) hs
  have hDθ : DifferentiableAt ℝ θ (t, y) :=
    (hθs.contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp)
  have hθl := vv_hasDerivAt_slice_t hDθ
  have hvl := hasDerivAt_volX_slice hO hY hinj hq
  have hv0 : volX (fun y' => Y (t, y')) y ≠ 0 := (volX_pos (hinj (t, y) hq)).ne'
  have key := angle_deriv_core (A := fun r : ℝ => Dmat (fun y' => Y (r, y')) y)
    (A' := fun _ => Matrix.of (fun i a => (fderiv ℝ Vf y (eb a)) i))
    (θ := fun r => θ (r, y)) (v := fun r => volX (fun y' => Y (r, y')) y) (s := t)
    hA hu hdet hθl hvl hv0
  rw [im_trace (hinj (t, y) hq) (hlag (t, y) hq) (fun a => fderiv ℝ Vf y (eb a))] at key
  have hVev : Vf =ᶠ[𝓝 y] velX (Jn n) Xt := by
    have hnhd : {y' | (t, y') ∈ O} ∈ 𝓝 y :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hO.mem_nhds hq)
    filter_upwards [hnhd] with y' hy' using hvel (t, y') hy'
  have hfd : fderiv ℝ Vf y = fderiv ℝ (velX (Jn n) Xt) y := hVev.fderiv_eq
  simp only [hfd] at key
  rw [sum_inner_fderiv_velX_eq_lapX (fun u v => Jn_isom u v) hΩo hXs hinjt hq] at key
  have hpot : potX (Jn n) Xt =ᶠ[𝓝 y] fun y' => -lapX Xt (fun y'' => θ (t, y'')) y' := by
    filter_upwards [hΩo.mem_nhds hq] with y' hy'
    exact potX_eq_neg_lapX hΩo hXs hinjt hlagt hang hθt hy'
  rw [lapX_congr hpot, lapX_neg] at key
  rw [key] at hθl
  exact hθl

/-- info: 'CWFlow.Angle.angle_evolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms angle_evolution

end CWFlow.Angle
