import CWFlow.Hairclip.Prelude

/-!
# Reparametrisation invariance and the graph formulas (WP-6)

One-dimensional calculus behind Lemma O1 (`author_items.tex` l.132: "the normal velocity of a moving curve does not
depend on the parametrisation, and it is `−κ_ss` computed on this arc. For a graph that is (G)"):

* `curv_reparam`, `dS_reparam`: on an open set `O` where `c̃ = c ∘ φ` with `φ′ > 0`, the curvature and the
  arclength derivative of `c̃` are those of `c` at `φ`;
* `curv_graph`, `dS_graph`, `dS_curv_graph`: for the graph curve `c̃(y) = y + i k(y)`,
  `κ = k″ (1+k′²)^{-3/2}`, `∂_s f = f′ (1+k′²)^{-1/2}`, and `∂_s κ = a(k′) k‴ + b(k′) k″²`
  (`lemmaO.tex` l.20; the coefficients `a, b` are written out, matching `LemmaO.coefA`, `LemmaO.coefB`).
-/

open Set Filter Topology Real CWFlow.Curve
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace CWFlow.Hairclip.Gauge

/-! ### Reparametrisation -/

section Reparam

variable {c c' : ℝ → ℂ} {φ : ℝ → ℝ} {O : Set ℝ}

theorem deriv_reparam (hc : ContDiff ℝ ∞ c) (hO : IsOpen O) (hφd : ∀ y ∈ O, DifferentiableAt ℝ φ y)
    (hcc : ∀ y ∈ O, c' y = c (φ y)) {y : ℝ} (hy : y ∈ O) :
    deriv c' y = ((deriv φ y : ℝ) : ℂ) * deriv c (φ y) := by
  have hev : c' =ᶠ[𝓝 y] c ∘ φ := Filter.eventually_of_mem (hO.mem_nhds hy) fun z hz => hcc z hz
  rw [hev.deriv_eq, deriv.scomp y ((hc.differentiable (by simp)) _) (hφd y hy), Complex.real_smul]

theorem deriv2_reparam (hc : ContDiff ℝ ∞ c) (hO : IsOpen O) (hφ : ContDiffOn ℝ 2 φ O)
    (hcc : ∀ y ∈ O, c' y = c (φ y)) {y : ℝ} (hy : y ∈ O) :
    deriv (deriv c') y = ((deriv (deriv φ) y : ℝ) : ℂ) * deriv c (φ y) +
      ((deriv φ y : ℝ) : ℂ) ^ 2 * deriv (deriv c) (φ y) := by
  have hφd : ∀ z ∈ O, DifferentiableAt ℝ φ z := fun z hz =>
    (hφ.differentiableOn (by simp) z hz).differentiableAt (hO.mem_nhds hz)
  have hφ1 : ContDiffOn ℝ 1 (deriv φ) O := hφ.deriv_of_isOpen hO (by norm_num)
  have hφ1d : DifferentiableAt ℝ (deriv φ) y :=
    (hφ1.differentiableOn (by simp) y hy).differentiableAt (hO.mem_nhds hy)
  have hev : deriv c' =ᶠ[𝓝 y] fun z => ((deriv φ z : ℝ) : ℂ) * deriv c (φ z) :=
    Filter.eventually_of_mem (hO.mem_nhds hy) fun z hz => deriv_reparam hc hO hφd hcc hz
  have hc1 : ContDiff ℝ ∞ (deriv c) := (contDiff_infty_iff_deriv.mp hc).2
  have h1 : HasDerivAt (fun z => ((deriv φ z : ℝ) : ℂ)) ((deriv (deriv φ) y : ℝ) : ℂ) y :=
    hφ1d.hasDerivAt.ofReal_comp
  have h2 : HasDerivAt (fun z => deriv c (φ z)) (deriv φ y • deriv (deriv c) (φ y)) y :=
    ((hc1.differentiable (by simp)) _).hasDerivAt.scomp y (hφd y hy).hasDerivAt
  have e : deriv (fun z => ((deriv φ z : ℝ) : ℂ) * deriv c (φ z)) y = _ := (h1.mul h2).deriv
  rw [hev.deriv_eq, e, Complex.real_smul]
  ring

theorem dS_reparam (hc : ContDiff ℝ ∞ c) (hO : IsOpen O) (hφd : ∀ y ∈ O, DifferentiableAt ℝ φ y)
    (hφp : ∀ y ∈ O, 0 < deriv φ y) (hcc : ∀ y ∈ O, c' y = c (φ y)) {f f' : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hff : ∀ y ∈ O, f' y = f (φ y)) {y : ℝ} (hy : y ∈ O) :
    dS c' f' y = dS c f (φ y) := by
  have hev : f' =ᶠ[𝓝 y] f ∘ φ := Filter.eventually_of_mem (hO.mem_nhds hy) fun z hz => hff z hz
  unfold dS
  rw [hev.deriv_eq, deriv.scomp y (hf _) (hφd y hy), deriv_reparam hc hO hφd hcc hy, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (hφp y hy).le, smul_eq_mul]
  exact mul_div_mul_left _ _ (hφp y hy).ne'

theorem curv_reparam (hc : ContDiff ℝ ∞ c) (hO : IsOpen O) (hφ : ContDiffOn ℝ 2 φ O)
    (hφp : ∀ y ∈ O, 0 < deriv φ y) (hcc : ∀ y ∈ O, c' y = c (φ y)) {y : ℝ} (hy : y ∈ O) :
    curv c' y = curv c (φ y) := by
  have hφd : ∀ z ∈ O, DifferentiableAt ℝ φ z := fun z hz =>
    (hφ.differentiableOn (by simp) z hz).differentiableAt (hO.mem_nhds hz)
  unfold curv
  rw [deriv_reparam hc hO hφd hcc hy, deriv2_reparam hc hO hφ hcc hy, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (hφp y hy).le]
  set a := deriv φ y
  set b := deriv (deriv φ) y
  set v := deriv c (φ y)
  set w := deriv (deriv c) (φ y)
  have key : ⟪(b : ℂ) * v + (a : ℂ) ^ 2 * w, Complex.I * ((a : ℂ) * v)⟫ = a ^ 3 * ⟪w, Complex.I * v⟫ := by
    simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, sq]
    ring
  rw [key, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 3 (hφp y hy).ne')

end Reparam

/-! ### The graph curve `y ↦ y + i k(y)` -/

section Graph

variable {k : ℝ → ℝ} {O : Set ℝ}

/-- The graph curve of `k`. -/
def graphCurve (k : ℝ → ℝ) : ℝ → ℂ := fun y => (y : ℂ) + Complex.I * (k y : ℂ)

theorem hasDerivAt_graphCurve {y : ℝ} (hk : DifferentiableAt ℝ k y) :
    HasDerivAt (graphCurve k) (1 + Complex.I * ((deriv k y : ℝ) : ℂ)) y := by
  have h1 : HasDerivAt (fun z : ℝ => (z : ℂ)) ((1 : ℝ) : ℂ) y := (hasDerivAt_id' y).ofReal_comp
  have h3 := h1.add (hk.hasDerivAt.ofReal_comp.const_mul Complex.I)
  rw [Complex.ofReal_one] at h3
  exact h3

theorem norm_one_add_I_mul (b : ℝ) : ‖(1 : ℂ) + Complex.I * (b : ℂ)‖ = √(1 + b ^ 2) := by
  have h := Complex.norm_add_mul_I 1 b
  rw [show ((1 : ℝ) : ℂ) + (b : ℂ) * Complex.I = 1 + Complex.I * (b : ℂ) by push_cast; ring] at h
  rw [h, one_pow]

theorem sqrt_one_add_sq_pos (b : ℝ) : 0 < √(1 + b ^ 2) := Real.sqrt_pos.2 (by positivity)

theorem dS_graph {y : ℝ} (hk : DifferentiableAt ℝ k y) (f : ℝ → ℝ) :
    dS (graphCurve k) f y = deriv f y / √(1 + deriv k y ^ 2) := by
  unfold dS
  rw [(hasDerivAt_graphCurve hk).deriv, norm_one_add_I_mul]

theorem curv_graph (hO : IsOpen O) (hk : ContDiffOn ℝ 2 k O) {y : ℝ} (hy : y ∈ O) :
    curv (graphCurve k) y = deriv (deriv k) y / √(1 + deriv k y ^ 2) ^ 3 := by
  have hkd : ∀ z ∈ O, DifferentiableAt ℝ k z := fun z hz =>
    (hk.differentiableOn (by simp) z hz).differentiableAt (hO.mem_nhds hz)
  have hk1 : ContDiffOn ℝ 1 (deriv k) O := hk.deriv_of_isOpen hO (by norm_num)
  have hk1d : DifferentiableAt ℝ (deriv k) y :=
    (hk1.differentiableOn (by simp) y hy).differentiableAt (hO.mem_nhds hy)
  have hev : deriv (graphCurve k) =ᶠ[𝓝 y] fun z => 1 + Complex.I * ((deriv k z : ℝ) : ℂ) :=
    Filter.eventually_of_mem (hO.mem_nhds hy) fun z hz => (hasDerivAt_graphCurve (hkd z hz)).deriv
  have h2 : deriv (deriv (graphCurve k)) y = Complex.I * ((deriv (deriv k) y : ℝ) : ℂ) := by
    rw [hev.deriv_eq]
    exact ((hk1d.hasDerivAt.ofReal_comp.const_mul Complex.I).const_add 1).deriv
  unfold curv
  rw [h2, (hasDerivAt_graphCurve (hkd y hy)).deriv, norm_one_add_I_mul]
  congr 1
  simp [Complex.inner, Complex.mul_re, Complex.mul_im]

/-- `a(p) = (1+p²)⁻²`, `b(p) = −3p(1+p²)⁻³` (`lemmaO.tex` l.18; `= LemmaO.coefA, LemmaO.coefB`). -/
def gA (p : ℝ) : ℝ := ((1 + p ^ 2) ^ 2)⁻¹
def gB (p : ℝ) : ℝ := -3 * p * ((1 + p ^ 2) ^ 3)⁻¹

/-- The graph operator `G(k) = a(k′)k‴ + b(k′)k″²`, with iterated derivatives written as `deriv`s. -/
def gOp (k : ℝ → ℝ) (y : ℝ) : ℝ :=
  gA (deriv k y) * deriv (deriv (deriv k)) y + gB (deriv k y) * deriv (deriv k) y ^ 2

/-- `∂_s κ = G(k)` for the graph curve (`lemmaO.tex` l.20). -/
theorem dS_curv_graph (hO : IsOpen O) (hk : ContDiffOn ℝ 3 k O) {y : ℝ} (hy : y ∈ O) :
    dS (graphCurve k) (curv (graphCurve k)) y = gOp k y := by
  have hk2 : ContDiffOn ℝ 2 k O := hk.of_le (by norm_num)
  have hkd : ∀ z ∈ O, DifferentiableAt ℝ k z := fun z hz =>
    (hk.differentiableOn (by simp) z hz).differentiableAt (hO.mem_nhds hz)
  have hk1 : ContDiffOn ℝ 2 (deriv k) O := hk.deriv_of_isOpen hO (by norm_num)
  have hk1d : DifferentiableAt ℝ (deriv k) y :=
    (hk1.differentiableOn (by simp) y hy).differentiableAt (hO.mem_nhds hy)
  have hk2' : ContDiffOn ℝ 1 (deriv (deriv k)) O := hk1.deriv_of_isOpen hO (by norm_num)
  have hk2d : DifferentiableAt ℝ (deriv (deriv k)) y :=
    (hk2'.differentiableOn (by simp) y hy).differentiableAt (hO.mem_nhds hy)
  have hev : curv (graphCurve k) =ᶠ[𝓝 y] fun z => deriv (deriv k) z / √(1 + deriv k z ^ 2) ^ 3 :=
    Filter.eventually_of_mem (hO.mem_nhds hy) fun z hz => curv_graph hO hk2 hz
  rw [dS_graph (hkd y hy), hev.deriv_eq]
  have hne0 : 1 + deriv k y ^ 2 ≠ 0 := by have := sq_nonneg (deriv k y); exact ne_of_gt (by linarith)
  have hrpos : 0 < √(1 + deriv k y ^ 2) := sqrt_one_add_sq_pos _
  have hs := (hk1d.hasDerivAt.pow 2).const_add 1
  have hsq := hs.sqrt hne0
  have hne : √(1 + deriv k y ^ 2) ^ 3 ≠ 0 := pow_ne_zero 3 hrpos.ne'
  have hd' : deriv (fun z => deriv (deriv k) z / √(1 + deriv k z ^ 2) ^ 3) y = _ :=
    (hk2d.hasDerivAt.div (hsq.pow 3) hne).deriv
  rw [hd']
  unfold gOp gA gB
  simp only [Pi.pow_apply, Nat.cast_ofNat, show (3 : ℕ) - 1 = 2 from rfl, show (2 : ℕ) - 1 = 1 from rfl,
    pow_one]
  set p := deriv k y
  set r := √(1 + p ^ 2) with hr
  have hr0 : r ≠ 0 := hrpos.ne'
  have hrr : r ^ 2 = 1 + p ^ 2 := Real.sq_sqrt (by positivity)
  rw [← hrr]
  field_simp
  ring

end Graph

end CWFlow.Hairclip.Gauge
