import CWFlow.Hairclip.GraphOpAlgebra
import CWFlow.Hairclip.GraphOpStatement
import CWFlow.Hairclip.RescaledFrame

/-!
# WP-16, assembly: the graph equation and the `w`-equation from the geometric statements

* `graphEquation_of`: `graphGeom_statement` and `kssNu_reparam_statement`, with WP-14's `rescaledFrame` (proved),
  imply `graphEquation_statement`.
* `wEquation_of`: `graphEquation_statement` implies `wEquation_statement` (via `GraphOpAlgebra.wEq_of_graphEq`).

The normal-graph chart enters as the hypothesis `NormalGraphChartAt` inside the statements (WP-15).
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace CWFlow.Hairclip

namespace GraphOp

open CWFlow.Curve

theorem inner_nu_T (S : Shrinker) (x : ℝ) : ⟪S.nu x, S.T x⟫ = 0 := by
  simp only [Shrinker.nu, Complex.inner, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.conj_re, Complex.conj_im]
  ring

theorem inner_T_nu (S : Shrinker) (x : ℝ) : ⟪S.T x, S.nu x⟫ = 0 := by
  rw [real_inner_comm]; exact inner_nu_T S x

theorem inner_one_T (S : Shrinker) (x : ℝ) : ⟪(1 : ℂ), S.T x⟫ = cosTh S x := by
  simp [Complex.inner, cosTh]

theorem inner_one_nu (S : Shrinker) (x : ℝ) : ⟪(1 : ℂ), S.nu x⟫ = -sinTh S x := by
  simp [Complex.inner, sinTh, Shrinker.nu]

/-- The graph equation from the two geometric statements and WP-14. -/
theorem graphEquation_of (hgeom : graphGeom_statement) (hrep : kssNu_reparam_statement) :
    graphEquation_statement := by
  intro S I γ hcdf t lam xi a b u ϑ τ x ht hlam hdt hdlam hdxi hal hchart
  obtain ⟨O, hO, hx, hu, hϑ, hϑ', hrel, hvel⟩ := hchart
  set U : ℝ → ℝ := fun y => u (τ, y) with hU
  set c : ℝ → ℂ := fun θ => frameCurve γ t lam xi (τ, θ) with hc
  set θ0 := ϑ (τ, x)
  set g := graphCurve S U with hg
  -- WP-14
  have hF := rescaledFrame I γ hcdf t lam xi a b τ ht hlam hdt hdlam hdxi θ0
  dsimp only at hF
  obtain ⟨hV, -⟩ := hF
  -- the slice is smooth and regular
  have hcs : ContDiff ℝ ∞ c := by
    show ContDiff ℝ ∞ (fun θ => (γ (t τ, θ) - (xi τ : ℂ)) / (lam τ : ℂ))
    exact ((hcdf.slice_contDiff ht).sub contDiff_const).div_const _
  have hcr : ∀ θ, deriv c θ ≠ 0 := by
    intro θ
    have e : deriv c θ = deriv (fun θ' => γ (t τ, θ')) θ / (lam τ : ℂ) := by
      show deriv (fun θ => ((fun θ' => γ (t τ, θ')) θ - (xi τ : ℂ)) / (lam τ : ℂ)) θ = _
      rw [deriv_rescale]
    rw [e]
    exact div_ne_zero (hcdf.reg (t τ) ht θ) (by exact_mod_cast hlam.ne')
  -- reparametrisation and geometry
  have hR := hrep c (fun y => ϑ (τ, y)) g O x hcs hcr hO hx hϑ hϑ' (fun y hy => (hrel y hy).symm)
  obtain ⟨-, hN, hk⟩ := hgeom S U O x hO hx hu hal
  set al := alG (S.k x) (U x)
  set J := Jg (S.k x) (U x) (deriv U x)
  have hJ2 : J ^ 2 = al ^ 2 + deriv U x ^ 2 := by
    simp only [J, al, Jg]; exact Real.sq_sqrt (by positivity)
  have hJ : J ≠ 0 := by
    intro h0; rw [h0] at hJ2
    have : al ^ 2 = 0 := by nlinarith [sq_nonneg (deriv U x)]
    exact hal (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)
  have hNs : unitNormal g x = (al / J) • S.nu x - (deriv U x / J) • S.T x := by
    rw [hN]; simp only [Complex.real_smul]; push_cast; field_simp
  -- the velocity at the chart point
  have hVd : deriv (fun σ => frameCurve γ t lam xi (σ, θ0)) τ =
      (-kss g x) • unitNormal g x + (1 / 4 - a τ) • S.Psi x (U x) + (b τ) • (1 : ℂ) := by
    rw [hV.deriv]
    have hc0 : c θ0 = S.Psi x (U x) := hrel x hx
    have : -(kss c θ0 : ℂ) * unitNormal c θ0 = -((kss g x : ℂ) * unitNormal g x) := by
      rw [hR]; ring
    simp only [Complex.real_smul]
    rw [this]
    show _ + ((1 / 4 - a τ : ℝ) : ℂ) * c θ0 + _ = _
    rw [hc0]; push_cast; ring
  refine hvel.congr_deriv ?_
  rw [hVd, hk, hNs]
  have hnu := S.norm_nu x
  have hT := S.norm_T x
  simp only [inner_add_left, inner_sub_right, inner_sub_left, real_inner_smul_left, real_inner_smul_right,
    Shrinker.Psi, inner_add_left]
  have e1 : ⟪((U x : ℝ) : ℂ) * S.nu x, S.nu x⟫ = U x := by
    rw [← Complex.real_smul, real_inner_smul_left, real_inner_self_eq_norm_sq, hnu]; ring
  have e2 : ⟪((U x : ℝ) : ℂ) * S.nu x, S.T x⟫ = 0 := by
    rw [← Complex.real_smul, real_inner_smul_left, inner_nu_T]; ring
  rw [e1, e2, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnu, hT, inner_nu_T, inner_T_nu,
    inner_one_T, inner_one_nu]
  have hp : ⟪S.Γ x, S.nu x⟫ = S.p x := rfl
  have hq : ⟪S.Γ x, S.T x⟫ = S.q x := rfl
  rw [hp, hq]
  simp only [graphRHS, FAt, FcurvAt, Fgr, Fquar, Gmod]
  simp only [show alG (S.k x) (U x) = al from rfl]
  field_simp
  rw [hJ2]
  ring

/-- The `w`-equation from the graph equation. -/
theorem wEquation_of (h : graphEquation_statement) : wEquation_statement := by
  intro S D I γ hcdf t lam xi a b α β u ϑ τ x ht hlam hdt hdlam hdxi hα hal hchart
  have hu := h S I γ hcdf t lam xi a b u ϑ τ x ht hlam hdt hdlam hdxi hal hchart
  obtain ⟨O, hO, hx, hC, -⟩ := hchart
  exact wEq_of_graphEq S D u α β (a τ) (-b τ) τ x hu hα (hC.contDiffAt (hO.mem_nhds hx))

end GraphOp

end CWFlow.Hairclip
