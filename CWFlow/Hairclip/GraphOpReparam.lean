import CWFlow.Hairclip.GraphOpStatement

/-!
# WP-16: `κ_ss ν` is invariant under a change of parameter (proof of `kssNu_reparam_statement`)

If `g = c ∘ φ` near `x` with `c` smooth and regular and `φ′(x) ≠ 0`, let `σ = sign φ′(x)`. Near `x`:
`curv g = σ (curv c ∘ φ)`, `∂_s^g (F) = σ (∂_s^c f) ∘ φ` for `F = f ∘ φ`, hence `κ_ss[g] = σ κ_ss[c] ∘ φ` and
`ν_g = σ ν_c ∘ φ`; the product is invariant since `σ² = 1`.

`rp_deriv`, `rp_deriv2` repeat WP-6's `Gauge/Reparam.lean` `deriv_reparam`, `deriv2_reparam` (sign-free chain rule),
copied here so that this file does not depend on a package still in progress; WP-6's `curv_reparam`, `dS_reparam`
assume `φ′ > 0`, the versions below allow either sign.
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace CWFlow.Hairclip

namespace GraphOp

open CWFlow.Curve

section Reparam

variable {c g : ℝ → ℂ} {φ : ℝ → ℝ} {O : Set ℝ}

theorem rp_deriv (hc : ContDiff ℝ ∞ c) (hO : IsOpen O) (hφd : ∀ y ∈ O, DifferentiableAt ℝ φ y)
    (hcc : ∀ y ∈ O, g y = c (φ y)) {y : ℝ} (hy : y ∈ O) :
    deriv g y = ((deriv φ y : ℝ) : ℂ) * deriv c (φ y) := by
  have hev : g =ᶠ[𝓝 y] c ∘ φ := Filter.eventually_of_mem (hO.mem_nhds hy) fun z hz => hcc z hz
  rw [hev.deriv_eq, deriv.scomp y ((hc.differentiable (by simp)) _) (hφd y hy), Complex.real_smul]

theorem rp_deriv2 (hc : ContDiff ℝ ∞ c) (hO : IsOpen O) (hφ : ContDiffOn ℝ 2 φ O)
    (hcc : ∀ y ∈ O, g y = c (φ y)) {y : ℝ} (hy : y ∈ O) :
    deriv (deriv g) y = ((deriv (deriv φ) y : ℝ) : ℂ) * deriv c (φ y) +
      ((deriv φ y : ℝ) : ℂ) ^ 2 * deriv (deriv c) (φ y) := by
  have hφd : ∀ z ∈ O, DifferentiableAt ℝ φ z := fun z hz =>
    (hφ.differentiableOn (by simp) z hz).differentiableAt (hO.mem_nhds hz)
  have hφ1 : ContDiffOn ℝ 1 (deriv φ) O := hφ.deriv_of_isOpen hO (by norm_num)
  have hφ1d : DifferentiableAt ℝ (deriv φ) y :=
    (hφ1.differentiableOn (by simp) y hy).differentiableAt (hO.mem_nhds hy)
  have hev : deriv g =ᶠ[𝓝 y] fun z => ((deriv φ z : ℝ) : ℂ) * deriv c (φ z) :=
    Filter.eventually_of_mem (hO.mem_nhds hy) fun z hz => rp_deriv hc hO hφd hcc hz
  have hc1 : ContDiff ℝ ∞ (deriv c) := (contDiff_infty_iff_deriv.mp hc).2
  have h1 : HasDerivAt (fun z => ((deriv φ z : ℝ) : ℂ)) ((deriv (deriv φ) y : ℝ) : ℂ) y :=
    hφ1d.hasDerivAt.ofReal_comp
  have h2 : HasDerivAt (fun z => deriv c (φ z)) (deriv φ y • deriv (deriv c) (φ y)) y :=
    ((hc1.differentiable (by simp)) _).hasDerivAt.scomp y (hφd y hy).hasDerivAt
  have e : deriv (fun z => ((deriv φ z : ℝ) : ℂ) * deriv c (φ z)) y = _ := (h1.mul h2).deriv
  rw [hev.deriv_eq, e, Complex.real_smul]
  ring

/-- `curv g = σ · curv c ∘ φ` where `|φ′| = σ φ′`. -/
theorem rp_curv (hc : ContDiff ℝ ∞ c) (hO : IsOpen O) (hφ : ContDiffOn ℝ 2 φ O)
    (hcc : ∀ y ∈ O, g y = c (φ y)) {σ : ℝ} (hσ2 : σ * σ = 1) {y : ℝ} (hy : y ∈ O)
    (hσ : |deriv φ y| = σ * deriv φ y) (hφ0 : deriv φ y ≠ 0) :
    curv g y = σ * curv c (φ y) := by
  have hφd : ∀ z ∈ O, DifferentiableAt ℝ φ z := fun z hz =>
    (hφ.differentiableOn (by simp) z hz).differentiableAt (hO.mem_nhds hz)
  unfold curv
  rw [rp_deriv hc hO hφd hcc hy, rp_deriv2 hc hO hφ hcc hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, hσ]
  set a := deriv φ y
  set b := deriv (deriv φ) y
  set v := deriv c (φ y)
  set w := deriv (deriv c) (φ y)
  have key : ⟪(b : ℂ) * v + (a : ℂ) ^ 2 * w, Complex.I * ((a : ℂ) * v)⟫ = a ^ 3 * ⟪w, Complex.I * v⟫ := by
    simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, sq]
    ring
  rw [key]
  by_cases hv : ‖v‖ = 0
  · simp [hv]
  · have hσ0 : σ ≠ 0 := by rintro rfl; simp at hσ2
    field_simp
    have h4 : σ ^ 4 = 1 := by linear_combination (σ * σ + 1) * hσ2
    linear_combination (-⟪w, Complex.I * v⟫) * h4

/-- `∂_s^g F = κ σ (∂_s^c f) ∘ φ` when `F = κ · f ∘ φ` near `y` and `|φ′| = σ φ′`. -/
theorem rp_dS (hc : ContDiff ℝ ∞ c) (hO : IsOpen O) (hφd : ∀ y ∈ O, DifferentiableAt ℝ φ y)
    (hcc : ∀ y ∈ O, g y = c (φ y)) {σ κ : ℝ} (hσ2 : σ * σ = 1) {f F : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hF : ∀ y ∈ O, F y = κ * f (φ y)) {y : ℝ} (hy : y ∈ O) (hσ : |deriv φ y| = σ * deriv φ y)
    (hφ0 : deriv φ y ≠ 0) :
    dS g F y = κ * σ * dS c f (φ y) := by
  have hev : F =ᶠ[𝓝 y] fun z => κ * f (φ z) := Filter.eventually_of_mem (hO.mem_nhds hy) fun z hz => hF z hz
  have hd : HasDerivAt (fun z => κ * f (φ z)) (κ * (deriv f (φ y) * deriv φ y)) y := by
    have := ((hf (φ y)).hasDerivAt.comp y (hφd y hy).hasDerivAt).const_mul κ
    simpa [Function.comp_def] using this
  unfold dS
  rw [hev.deriv_eq, hd.deriv, rp_deriv hc hO hφd hcc hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, hσ]
  have hσ0 : σ ≠ 0 := by rintro rfl; simp at hσ2
  by_cases hv : ‖deriv c (φ y)‖ = 0
  · simp [hv]
  · field_simp
    linear_combination (-(κ * deriv f (φ y))) * hσ2

theorem contDiff_curv (hc : ContDiff ℝ ∞ c) (hreg : ∀ θ, deriv c θ ≠ 0) : ContDiff ℝ ∞ (curv c) := by
  have h1 : ContDiff ℝ ∞ (deriv c) := (contDiff_infty_iff_deriv.mp hc).2
  have h2 : ContDiff ℝ ∞ (deriv (deriv c)) := (contDiff_infty_iff_deriv.mp h1).2
  have hn : ContDiff ℝ ∞ fun θ => ‖deriv c θ‖ := by
    exact h1.norm ℝ hreg
  have hi : ContDiff ℝ ∞ fun θ => ⟪deriv (deriv c) θ, Complex.I * deriv c θ⟫ :=
    h2.inner ℝ (contDiff_const.mul h1)
  exact hi.div (hn.pow 3) fun θ => pow_ne_zero 3 (norm_ne_zero_iff.2 (hreg θ))

theorem contDiff_dS (hc : ContDiff ℝ ∞ c) (hreg : ∀ θ, deriv c θ ≠ 0) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (dS c f) := by
  have h1 : ContDiff ℝ ∞ (deriv c) := (contDiff_infty_iff_deriv.mp hc).2
  have hn : ContDiff ℝ ∞ fun θ => ‖deriv c θ‖ := by
    exact h1.norm ℝ hreg
  exact ((contDiff_infty_iff_deriv.mp hf).2).div hn fun θ => norm_ne_zero_iff.2 (hreg θ)

end Reparam

/-- **Proof of `kssNu_reparam_statement`.** -/
theorem kssNu_reparam : kssNu_reparam_statement := by
  intro c φ g O x hc hreg hO hx hφ hφx hcc
  have hφ2 : ContDiffOn ℝ 2 φ O := hφ.of_le (by norm_num)
  have hφd : ∀ y ∈ O, DifferentiableAt ℝ φ y := fun z hz =>
    (hφ2.differentiableOn (by simp) z hz).differentiableAt (hO.mem_nhds hz)
  have hφc : ContinuousOn (deriv φ) O := hφ.continuousOn_deriv_of_isOpen hO (by norm_num)
  -- a neighbourhood where `φ′` has the sign `σ` of `φ′(x)`
  obtain ⟨σ, V, hVo, hxV, hVO, hσ2, hσV⟩ : ∃ σ : ℝ, ∃ V : Set ℝ, IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧ σ * σ = 1 ∧
      ∀ y ∈ V, |deriv φ y| = σ * deriv φ y ∧ deriv φ y ≠ 0 := by
    rcases lt_or_gt_of_ne hφx with hneg | hpos
    · refine ⟨-1, O ∩ deriv φ ⁻¹' Iio 0, hφc.isOpen_inter_preimage hO isOpen_Iio, ⟨hx, hneg⟩,
        inter_subset_left, by norm_num, fun y hy => ⟨?_, hy.2.ne⟩⟩
      rw [abs_of_neg hy.2]; ring
    · refine ⟨1, O ∩ deriv φ ⁻¹' Ioi 0, hφc.isOpen_inter_preimage hO isOpen_Ioi, ⟨hx, hpos⟩,
        inter_subset_left, by norm_num, fun y hy => ⟨?_, hy.2.ne'⟩⟩
      rw [abs_of_pos hy.2]; ring
  have hccV : ∀ y ∈ V, g y = c (φ y) := fun y hy => hcc y (hVO hy)
  have hφ2V : ContDiffOn ℝ 2 φ V := hφ2.mono hVO
  have hφdV : ∀ y ∈ V, DifferentiableAt ℝ φ y := fun y hy => hφd y (hVO hy)
  have hκ := contDiff_curv hc hreg
  have hκ1 := contDiff_dS hc hreg hκ
  -- curvature, then the two arclength derivatives
  have h0 : ∀ y ∈ V, curv g y = σ * curv c (φ y) := fun y hy =>
    rp_curv hc hVo hφ2V hccV hσ2 hy (hσV y hy).1 (hσV y hy).2
  have h1 : ∀ y ∈ V, dS g (curv g) y = 1 * dS c (curv c) (φ y) := by
    intro y hy
    rw [rp_dS hc hVo hφdV hccV hσ2 (hκ.differentiable (by simp)) h0 hy (hσV y hy).1 (hσV y hy).2]
    rw [hσ2]
  have h2 : kss g x = 1 * σ * kss c (φ x) :=
    rp_dS hc hVo hφdV hccV hσ2 (hκ1.differentiable (by simp)) h1 hxV (hσV x hxV).1 (hσV x hxV).2
  have hN : unitNormal g x = (σ : ℂ) * unitNormal c (φ x) := by
    simp only [unitNormal]
    rw [rp_deriv hc hVo hφdV hccV hxV, norm_mul, Complex.norm_real, Real.norm_eq_abs, (hσV x hxV).1]
    have ha : ((deriv φ x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hσV x hxV).2
    have hv : ((‖deriv c (φ x)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (hreg (φ x))
    have hσ0 : (σ : ℂ) ≠ 0 := by
      have : σ ≠ 0 := by rintro rfl; simp at hσ2
      exact_mod_cast this
    have hσ2' : (σ : ℂ) * σ = 1 := by exact_mod_cast hσ2
    push_cast
    field_simp
    linear_combination (-(deriv c (φ x))) * hσ2'
  rw [h2, hN]
  push_cast
  have hσ2' : (σ : ℂ) * σ = 1 := by exact_mod_cast hσ2
  linear_combination ((kss c (φ x) : ℂ) * unitNormal c (φ x)) * hσ2'

/-- info: 'CWFlow.Hairclip.GraphOp.kssNu_reparam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kssNu_reparam

end GraphOp

end CWFlow.Hairclip
