import CWFlow.Hairclip.Gauge.Reparam

/-!
# The graph equation near one point (WP-6)

Lemma O1's computation (`author_items.tex` l.132), near one point, in the standard frame (`ξ = Re`, `η = Im`):
let `γ` be a curve diffusion flow and `Ψ` a local inverse of `Re γ(t, ·)`, `C^∞` at `p = (τ, x)`, with
`∂_u Re γ > 0` at `(τ, Ψ p)`. Then `H(t, y) = Im γ(t, Ψ(t, y))` satisfies, at `p`,

* `∂_t H = −∂_x G(H)`, `G(k) = a(k′)k‴ + b(k′)k″²` (`hasDerivAt_graph_time`);
* `∂_x H = Im γ_u / Re γ_u` at `(τ, Ψ p)` (`deriv_graph_slope`).

Route: the slice `y ↦ γ(τ, Ψ(τ, y)) = y + i H(τ, y)` is an orientation-preserving reparametrisation of
`γ(τ, ·)`, so its `κ_ss` is that of `γ` (`Reparam.lean`); for a graph `∂_s κ = G` and `∂_s = (1+k′²)^{-1/2} ∂_y`;
and `∂_t H = V |γ_u| / Re γ_u = V √(1 + H_x²)` with `V = −κ_ss`.
-/

open Set Filter Topology Real CWFlow.Curve
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace CWFlow.Hairclip.Gauge

theorem hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun y => (f y).re) f'.re x := by
  have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
  exact this

theorem hasDerivAt_im {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun y => (f y).im) f'.im x := by
  have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h
  exact this

variable {I : Set ℝ} {γ : ℝ × ℝ → ℂ} (hγ : IsCDF I γ) {Ψ : ℝ × ℝ → ℝ} {τ x : ℝ}

/-- The graph function `H(t, y) = Im γ(t, Ψ(t, y))` of a local inverse `Ψ`. -/
def locGraph (γ : ℝ × ℝ → ℂ) (Ψ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun q => (γ (q.1, Ψ q)).im

include hγ

theorem contDiffAt_gamma {q : ℝ × ℝ} (hq : q.1 ∈ I) : ContDiffAt ℝ ∞ γ q :=
  hγ.smooth.contDiffAt ((isOpen_U hγ.isOpen).mem_nhds ⟨hq, trivial⟩)

theorem contDiffAt_locGraph (hτ : τ ∈ I) (hΨ : ContDiffAt ℝ ∞ Ψ (τ, x)) :
    ContDiffAt ℝ ∞ (locGraph γ Ψ) (τ, x) := by
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (q.1, Ψ q)) (τ, x) := contDiffAt_fst.prodMk hΨ
  have h2 : ContDiffAt ℝ ∞ γ ((τ, x).1, Ψ (τ, x)) := contDiffAt_gamma hγ hτ
  exact Complex.imCLM.contDiff.contDiffAt.comp _ (ContDiffAt.comp (τ, x) (f := fun q : ℝ × ℝ => (q.1, Ψ q)) h2 h1)

/-- The data near `x` in the slice at time `τ`: an open `O ∋ x` on which `ψ = Ψ(τ, ·)` is `C⁵`, inverts `Re c`,
and `Re c′(ψ) > 0`, `c = γ(τ, ·)`. -/
theorem exists_slice_nbhd (hτ : τ ∈ I) (hΨ : ContDiffAt ℝ ∞ Ψ (τ, x))
    (hF : ∀ᶠ q in 𝓝 (τ, x), (γ (q.1, Ψ q)).re = q.2) (hpos : 0 < (pθ γ (τ, Ψ (τ, x))).re) :
    ∃ O : Set ℝ, IsOpen O ∧ x ∈ O ∧ ContDiffOn ℝ 5 (fun y => Ψ (τ, y)) O ∧
      (∀ y ∈ O, (γ (τ, Ψ (τ, y))).re = y) ∧ (∀ y ∈ O, 0 < (deriv (fun θ => γ (τ, θ)) (Ψ (τ, y))).re) := by
  have h5 : ∀ᶠ q in 𝓝 (τ, x), ContDiffAt ℝ 5 Ψ q := (hΨ.of_le (WithTop.coe_le_coe.2 le_top)).eventually (by simp)
  have hcont : ContinuousAt (fun q : ℝ × ℝ => (pθ γ (q.1, Ψ q)).re) (τ, x) := by
    have hG1 : ContinuousAt (pθ γ) ((τ, x).1, Ψ (τ, x)) :=
      ((contDiffOn_G1 hγ.isOpen hγ.smooth).continuousOn).continuousAt
        ((isOpen_U hγ.isOpen).mem_nhds ⟨hτ, trivial⟩)
    exact Complex.continuous_re.continuousAt.comp
      (ContinuousAt.comp (f := fun q : ℝ × ℝ => (q.1, Ψ q)) hG1
        (continuous_fst.continuousAt.prodMk hΨ.continuousAt))
  have hposev : ∀ᶠ q in 𝓝 (τ, x), 0 < (pθ γ (q.1, Ψ q)).re := hcont.eventually (Ioi_mem_nhds hpos)
  obtain ⟨W, hWsub, hWo, hxW⟩ := mem_nhds_iff.1 (h5.and (hF.and hposev))
  have hsl : Continuous fun y : ℝ => ((τ, y) : ℝ × ℝ) := by fun_prop
  refine ⟨(fun y : ℝ => ((τ, y) : ℝ × ℝ)) ⁻¹' W, hWo.preimage hsl, hxW, ?_, ?_, ?_⟩
  · intro y hy
    have := (hWsub hy).1
    exact (this.comp y (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  · intro y hy
    exact (hWsub hy).2.1
  · intro y hy
    exact (hWsub hy).2.2

/-- Slope and time derivative of the local graph function at `p = (τ, x)`. -/
theorem graph_local (hτ : τ ∈ I) (hΨ : ContDiffAt ℝ ∞ Ψ (τ, x))
    (hF : ∀ᶠ q in 𝓝 (τ, x), (γ (q.1, Ψ q)).re = q.2) (hpos : 0 < (pθ γ (τ, Ψ (τ, x))).re) :
    deriv (fun y => locGraph γ Ψ (τ, y)) x =
        (pθ γ (τ, Ψ (τ, x))).im / (pθ γ (τ, Ψ (τ, x))).re ∧
      HasDerivAt (fun s => locGraph γ Ψ (s, x)) (-deriv (gOp fun y => locGraph γ Ψ (τ, y)) x) τ := by
  obtain ⟨O, hO, hxO, hψ5, hre, hposO⟩ := exists_slice_nbhd hγ hτ hΨ hF hpos
  set c : ℝ → ℂ := fun θ => γ (τ, θ) with hcdef
  set ψ : ℝ → ℝ := fun y => Ψ (τ, y) with hψdef
  set k : ℝ → ℝ := fun y => locGraph γ Ψ (τ, y) with hkdef
  have hc : ContDiff ℝ ∞ c := hγ.slice_contDiff hτ
  have hreg : ∀ θ, deriv c θ ≠ 0 := hγ.reg τ hτ
  have hcd : Differentiable ℝ c := hc.differentiable (by simp)
  have hψd : ∀ y ∈ O, DifferentiableAt ℝ ψ y := fun y hy =>
    (hψ5.differentiableOn (by simp) y hy).differentiableAt (hO.mem_nhds hy)
  -- `ψ′ · Re c′(ψ) = 1` and `k′ = Im c′(ψ) ψ′` on `O`
  have hcψ : ∀ y ∈ O, HasDerivAt (fun z => c (ψ z)) (deriv ψ y • deriv c (ψ y)) y := fun y hy =>
    (hcd (ψ y)).hasDerivAt.scomp y (hψd y hy).hasDerivAt
  have hψ' : ∀ y ∈ O, deriv ψ y * (deriv c (ψ y)).re = 1 := by
    intro y hy
    have h1 := hasDerivAt_re (hcψ y hy)
    have hev : (fun z => (c (ψ z)).re) =ᶠ[𝓝 y] fun z => z :=
      Filter.eventually_of_mem (hO.mem_nhds hy) fun z hz => hre z hz
    have h2 := h1.congr_of_eventuallyEq hev.symm
    have := h2.unique (hasDerivAt_id' y)
    simpa [Complex.smul_re] using this
  have hψpos : ∀ y ∈ O, 0 < deriv ψ y := by
    intro y hy
    have h := hψ' y hy
    have hp := hposO y hy
    by_contra hneg
    push Not at hneg
    nlinarith
  have hk' : ∀ y ∈ O, HasDerivAt k (deriv ψ y * (deriv c (ψ y)).im) y := by
    intro y hy
    have := hasDerivAt_im (hcψ y hy)
    simpa [Complex.smul_im, hkdef, locGraph] using this
  -- `k` is `C⁵` on `O`, and the slice is the graph curve of `k`
  have hk5 : ContDiffOn ℝ 5 k O := by
    intro y hy
    have h1 : ContDiffAt ℝ 5 ψ y := (hψ5 y hy).contDiffAt (hO.mem_nhds hy)
    have h2 : ContDiffAt ℝ 5 c (ψ y) := (hc.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
    exact (Complex.imCLM.contDiff.contDiffAt.comp y (h2.comp y h1)).contDiffWithinAt
  have hgraph : ∀ y ∈ O, graphCurve k y = c (ψ y) := by
    intro y hy
    apply Complex.ext
    · rw [show (c (ψ y)).re = y from hre y hy]; simp [graphCurve]
    · rw [show (graphCurve k y).im = k y by simp [graphCurve]]; rfl
  -- reparametrisation: `κ_ss` of the graph curve is that of `c` at `ψ`
  have hψ2 : ContDiffOn ℝ 2 ψ O := hψ5.of_le (by norm_num)
  have hcurv := contDiff_curv hc hreg
  have hdScurv := contDiff_dS hc hreg hcurv
  have r1 : ∀ y ∈ O, curv (graphCurve k) y = curv c (ψ y) := fun y hy =>
    curv_reparam hc hO hψ2 hψpos hgraph hy
  have r2 : ∀ y ∈ O, dS (graphCurve k) (curv (graphCurve k)) y = dS c (curv c) (ψ y) := fun y hy =>
    dS_reparam hc hO hψd hψpos hgraph (hcurv.differentiable (by simp)) r1 hy
  have r3 : dS (graphCurve k) (dS (graphCurve k) (curv (graphCurve k))) x =
      dS c (dS c (curv c)) (ψ x) :=
    dS_reparam hc hO hψd hψpos hgraph (hdScurv.differentiable (by simp)) r2 hxO
  -- the graph formulas
  have hk3 : ContDiffOn ℝ 3 k O := hk5.of_le (by norm_num)
  have hkd : DifferentiableAt ℝ k x := (hk' x hxO).differentiableAt
  have g1 : dS (graphCurve k) (dS (graphCurve k) (curv (graphCurve k))) x =
      deriv (gOp k) x / √(1 + deriv k x ^ 2) := by
    rw [dS_graph hkd]
    congr 1
    exact (show dS (graphCurve k) (curv (graphCurve k)) =ᶠ[𝓝 x] gOp k from
      Filter.eventually_of_mem (hO.mem_nhds hxO) fun z hz => dS_curv_graph hO hk3 hz).deriv_eq
  -- the slope
  set α := (deriv c (ψ x)).re with hα
  set β := (deriv c (ψ x)).im with hβ
  have hαpos : 0 < α := hposO x hxO
  have hψx : deriv ψ x = 1 / α := by rw [eq_div_iff hαpos.ne']; exact hψ' x hxO
  have hslope : deriv k x = β / α := by
    rw [(hk' x hxO).deriv, hψx]; ring
  have hpθ : pθ γ (τ, Ψ (τ, x)) = deriv c (ψ x) := rfl
  refine ⟨by rw [hslope, hpθ], ?_⟩
  -- the time derivative
  set K := dS c (dS c (curv c)) (ψ x) with hK
  set ρ := ‖deriv c (ψ x)‖ with hρ
  have hρ2 : ρ ^ 2 = α ^ 2 + β ^ 2 := by
    rw [hρ, Complex.sq_norm, Complex.normSq_apply]; ring
  have hρpos : 0 < ρ := norm_pos_iff.2 (hreg _)
  have hsqrt : √(1 + deriv k x ^ 2) = ρ / α := by
    rw [hslope]
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    field_simp
    nlinarith [hρ2]
  have hG : deriv (gOp k) x = K * (ρ / α) := by
    have := g1.symm.trans (r3.trans rfl)
    rw [hsqrt] at this
    field_simp at this ⊢
    linarith
  -- chain rule in `(t, u)`
  have hΨd : DifferentiableAt ℝ Ψ (τ, x) := hΨ.differentiableAt (by simp)
  set a := deriv (fun s => Ψ (s, x)) τ with ha
  have hΨs : HasDerivAt (fun s => Ψ (s, x)) a τ :=
    (hΨd.comp τ ((differentiableAt_id).prodMk (differentiableAt_const x))).hasDerivAt
  have hpath : HasDerivAt (fun s => ((s, Ψ (s, x)) : ℝ × ℝ)) ((1 : ℝ), a) τ :=
    (hasDerivAt_id' τ).prodMk hΨs
  set q₀ : ℝ × ℝ := (τ, Ψ (τ, x))
  have hγd : DifferentiableAt ℝ γ q₀ := (contDiffAt_gamma hγ (q := q₀) hτ).differentiableAt (by simp)
  have hD := hγd.hasFDerivAt.comp_hasDerivAt τ hpath
  have hlin : fderiv ℝ γ q₀ ((1 : ℝ), a) = pt γ q₀ + a • pθ γ q₀ := by
    rw [pt_eq_fderiv hγd, pθ_eq_fderiv hγd, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [hlin] at hD
  have hvel : pt γ q₀ = -(K : ℂ) * (Complex.I * (deriv c (ψ x) / (ρ : ℂ))) :=
    (hγ.vel τ hτ (Ψ (τ, x))).deriv
  -- the real part vanishes: `Re γ(s, Ψ(s, x)) = x`
  have hre0 : (pt γ q₀ + a • pθ γ q₀).re = 0 := by
    have h1 := hasDerivAt_re hD
    have hev : (fun s => ((γ ∘ fun s => ((s, Ψ (s, x)) : ℝ × ℝ)) s).re) =ᶠ[𝓝 τ] fun _ => x := by
      have hc2 : Tendsto (fun s : ℝ => ((s, x) : ℝ × ℝ)) (𝓝 τ) (𝓝 (τ, x)) :=
        (continuous_id.prodMk continuous_const).tendsto τ
      filter_upwards [hc2.eventually hF] with s hs
      exact hs
    exact (h1.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const τ x)
  have hH := hasDerivAt_im hD
  have hfun : (fun s => ((γ ∘ fun s => ((s, Ψ (s, x)) : ℝ × ℝ)) s).im) = fun s => locGraph γ Ψ (s, x) := rfl
  rw [hfun] at hH
  have hc' : deriv c (ψ x) = (α : ℂ) + (β : ℂ) * Complex.I := (Complex.re_add_im _).symm
  have hvre : (pt γ q₀).re = K * β / ρ := by
    rw [hvel, hc']
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
      Complex.add_re, Complex.add_im, mul_zero, zero_mul, mul_one, one_mul, sub_zero, zero_sub, add_zero,
      zero_add, neg_zero]
    ring
  have hvim : (pt γ q₀).im = -(K * α / ρ) := by
    rw [hvel, hc']
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
      Complex.add_re, Complex.add_im, mul_zero, zero_mul, mul_one, one_mul, sub_zero, zero_sub, add_zero,
      zero_add, neg_zero]
    ring
  have hpre : (pθ γ q₀).re = α := by rw [hpθ]
  have hpim : (pθ γ q₀).im = β := by rw [hpθ]
  rw [Complex.add_re, Complex.smul_re, smul_eq_mul, hvre, hpre] at hre0
  have ha' : a = -(K * β / ρ) / α := eq_div_of_mul_eq hαpos.ne' (by linarith)
  rw [Complex.add_im, Complex.smul_im, smul_eq_mul, hvim, hpim] at hH
  have key : -(K * (ρ / α)) = -(K * α / ρ) + a * β := by
    rw [ha']
    calc -(K * (ρ / α)) = -(K * ρ ^ 2 / (ρ * α)) := by field_simp
      _ = -(K * (α ^ 2 + β ^ 2) / (ρ * α)) := by rw [hρ2]
      _ = -(K * α / ρ) + -(K * β / ρ) / α * β := by field_simp; ring
  rw [hG, key]
  exact hH

end CWFlow.Hairclip.Gauge
