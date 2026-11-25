import CWFlow.Hairclip.Gauge.Gauge
import CWFlow.Hairclip.Chart.ArcStep

/-!
# Lemma O2: persistence of graph arcs (WP-6)

`arcUnique : arcUnique_statement`, `arcExtend : arcExtend_statement`, `arcPersist : arcPersist_statement`
(`author_items.tex` l.134–136), from the generic `Chart.MonoArc.{unique, extend, persist}` applied to
`F = ξ ∘ γ`. For persistence the uniform lower bound `∂_u(ξ∘γ) ≥ c` on the arcs comes from the slope bound
`|∂_x h| ≤ 1/4` (`dx_one_graphFn`: `∂_x h = η_u/ξ_u`) and the minimum speed `|γ_u| ≥ m₀ > 0` on `[ta, tb] × ℝ`:
`ξ_u² ≥ (16/17)|γ_u|²`, so `ξ_u ≥ m₀/2` (the text's `(1 + 1/16)^{-1/2}|F_u|`).
-/

open Set Filter Topology Real CWFlow.Curve CWFlow.Hairclip.Chart
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Gauge

variable {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {C : Cyl}

theorem contDiffOn_xiOf (hγ : IsCDF I γ) : ContDiffOn ℝ ∞ (xiOf C γ) (I ×ˢ univ) := by
  have := (hγ.smooth.sub (contDiffOn_const (c := C.z0))).mul (contDiffOn_const (c := (starRingEnd ℂ) C.e))
  exact Complex.reCLM.contDiff.comp_contDiffOn this

theorem xiOf_periodic (hγ : IsCDF I γ) (t u : ℝ) : xiOf C γ (t, u + 2 * π) = xiOf C γ (t, u) := by
  simp only [xiOf, Cyl.xi, hγ.periodic]

theorem sub_prod {ta tb : ℝ} (hsub : Icc ta tb ⊆ I) : Icc ta tb ×ˢ (univ : Set ℝ) ⊆ I ×ˢ univ :=
  prod_mono hsub subset_rfl

/-- `∂_u(ξ∘γ) = Re(γ_u ē)`. -/
theorem pθ_xiOf (hγ : IsCDF I γ) {t : ℝ} (ht : t ∈ I) (u : ℝ) :
    pθ (xiOf C γ) (t, u) = (pθ γ (t, u) * (starRingEnd ℂ) C.e).re := by
  have hd : Differentiable ℝ (fun θ => γ (t, θ)) := (hγ.slice_contDiff ht).differentiable (by simp)
  have h := hasDerivAt_re ((((hd u).hasDerivAt).sub_const C.z0).mul_const ((starRingEnd ℂ) C.e))
  exact h.deriv

/-- `∂_u γ̂ = γ_u ē / L` at `t = ta + L⁴τ`. -/
theorem pθ_stdCurve (hγ : IsCDF I γ) {ta τ : ℝ} (ht : ta + C.L ^ 4 * τ ∈ I) (u : ℝ) :
    pθ (stdCurve γ C ta) (τ, u) = pθ γ (ta + C.L ^ 4 * τ, u) * ((starRingEnd ℂ) C.e / (C.L : ℂ)) := by
  show deriv (fun θ => stdCurve γ C ta (τ, θ)) u = _
  rw [stdCurve_slice, deriv_affine C.z0 _ ((hγ.slice_contDiff ht).differentiable (by simp))]
  rfl

/-- **Lemma O2, uniqueness.** -/
theorem arcUnique : arcUnique_statement := by
  intro I γ C ta tb um up um' up' hγ hsub hJ hJ' hm hp
  exact MonoArc.unique (isOpen_U hγ.isOpen) (contDiffOn_xiOf hγ) hJ hJ'
    (fun t ht _ _ => ⟨hsub ht, trivial⟩) hm hp

/-- **Lemma O2, extension.** -/
theorem arcExtend : arcExtend_statement := by
  intro I γ C ta s tb um up hγ hsub hts hstb hJ
  exact MonoArc.extend (isOpen_U hγ.isOpen) hts hstb (sub_prod hsub) (contDiffOn_xiOf hγ)
    (xiOf_periodic hγ) hJ

/-- The minimum speed on `[ta, tb] × ℝ`. -/
theorem exists_min_speed (hγ : IsCDF I γ) {ta tb : ℝ} (hsub : Icc ta tb ⊆ I) (htab : ta ≤ tb) :
    ∃ m₀ > 0, ∀ t ∈ Icc ta tb, ∀ u, m₀ ≤ ‖pθ γ (t, u)‖ := by
  have hcont : ContinuousOn (fun q => ‖pθ γ q‖) (Icc ta tb ×ˢ Icc 0 (2 * π)) :=
    ((contDiffOn_G1 hγ.isOpen hγ.smooth).continuousOn.norm).mono
      (prod_mono hsub (subset_univ _))
  obtain ⟨q₀, hq₀, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    ((nonempty_Icc.2 htab).prod (nonempty_Icc.2 (by positivity))) hcont
  refine ⟨‖pθ γ q₀‖, norm_pos_iff.2 (hγ.reg' q₀ ⟨hsub hq₀.1, trivial⟩), fun t ht u => ?_⟩
  have hper : Function.Periodic (fun u => pθ γ (t, u)) (2 * π) := fun u => by
    show deriv (fun θ => γ (t, θ)) (u + 2 * π) = deriv (fun θ => γ (t, θ)) u
    rw [← deriv_comp_add_const]
    congr 1
    funext θ
    exact hγ.periodic t θ
  obtain ⟨v, hv, hfv⟩ := hper.exists_mem_Ico₀ two_pi_pos u
  have : pθ γ (t, u) = pθ γ (t, v) := hfv
  rw [this]
  exact isMinOn_iff.1 hmin (t, v) ⟨ht, Ico_subset_Icc_self hv⟩

/-- **Lemma O2, persistence.** -/
theorem arcPersist : arcPersist_statement := by
  intro I γ C ta tb a b hγ hsub htab h0 hsl
  set F := xiOf C γ with hFdef
  have hV : IsOpen (I ×ˢ (univ : Set ℝ)) := isOpen_U hγ.isOpen
  have hF : ContDiffOn ℝ ∞ F (I ×ˢ univ) := contDiffOn_xiOf hγ
  have hL : 0 < C.L := C.L_pos
  have hL4 : 0 < C.L ^ 4 := pow_pos hL 4
  -- `c₀`: the minimum of `∂_u F` on `J(ta)`
  have htaI : ta ∈ Icc ta ta := ⟨le_rfl, le_rfl⟩
  have hcont0 : ContinuousOn (fun u => pθ F (ta, u)) (Icc a b) :=
    (contDiffOn_pθ hV hF).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun u _ => ⟨hsub ⟨le_rfl, htab⟩, trivial⟩
  obtain ⟨u₀, hu₀, hmin0⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (h0.le ta htaI)) hcont0
  have hc0 : 0 < pθ F (ta, u₀) := h0.pos ta htaI u₀ hu₀
  obtain ⟨m₀, hm₀, hspeed⟩ := exists_min_speed hγ hsub htab
  set c := min (m₀ / 2) (pθ F (ta, u₀)) with hc
  have hcpos : 0 < c := lt_min (by linarith) hc0
  refine MonoArc.persist hV htab (sub_prod hsub) hF (xiOf_periodic hγ) hcpos h0 ?_
  intro s hs um up hJ hma hpa u hu
  rcases eq_or_lt_of_le hs.1 with hse | hslt
  · -- `s = ta`: `J(ta) = [a, b]`
    subst hse
    rw [hma, hpa] at hu
    exact (min_le_right _ _).trans (isMinOn_iff.1 hmin0 u hu)
  · -- `s > ta`: the slope bound at `(s, u)`
    have hsubs : Icc ta s ⊆ I := fun t ht => hsub ⟨ht.1, ht.2.trans hs.2⟩
    have hsI : s ∈ Icc ta s := ⟨hs.1, le_rfl⟩
    set τ := (s - ta) / C.L ^ 4 with hτdef
    have hτs : ta + C.L ^ 4 * τ = s := by rw [hτdef]; field_simp; ring
    have hτ : τ ∈ Icc 0 ((s - ta) / C.L ^ 4) := ⟨div_nonneg (by linarith) hL4.le, le_rfl⟩
    set x := C.xi (γ (s, u)) / C.L with hxdef
    have hFu : F (s, u) ∈ Icc (-(C.X * C.L)) (C.X * C.L) := by
      rw [← MonoArc.image_eq hJ hsI]
      exact ⟨u, hu, rfl⟩
    have hx : x ∈ Icc (-C.X) C.X := by
      obtain ⟨h1, h2⟩ := hFu
      constructor
      · have h1' : -(C.X * C.L) ≤ C.xi (γ (s, u)) := h1
        rw [hxdef, le_div_iff₀ hL]; linarith
      · have h2' : C.xi (γ (s, u)) ≤ C.X * C.L := h2
        rw [hxdef, div_le_iff₀ hL]; linarith
    have hM := monoArc_std C hJ
    have hpar : stdParam γ C ta um up (τ, x) = u := by
      symm
      apply hM.eq_invCoord hτ hx
      · show u ∈ Icc (um (ta + C.L ^ 4 * τ)) (up (ta + C.L ^ 4 * τ))
        rw [hτs]; exact hu
      · rw [congrFun (stdXi_slice C τ) u, hτs]
        rfl
    have hslope := hsl s hs um up hJ hma hpa τ hτ x hx
    rw [dx_one_graphFn hγ hsubs hslt hJ hτ hx, hpar, pθ_stdCurve hγ (by rw [hτs]; exact hsubs hsI), hτs]
      at hslope
    set w := pθ γ (s, u) * (starRingEnd ℂ) C.e with hw
    have hwF : w.re = pθ F (s, u) := (pθ_xiOf hγ (hsubs hsI) u).symm
    have hwpos : 0 < w.re := by rw [hwF]; exact hJ.pos s hsI u hu
    have hratio : (pθ γ (s, u) * ((starRingEnd ℂ) C.e / (C.L : ℂ))).im /
        (pθ γ (s, u) * ((starRingEnd ℂ) C.e / (C.L : ℂ))).re = w.im / w.re := by
      rw [← mul_div_assoc, Complex.div_ofReal_im, Complex.div_ofReal_re, ← hw]
      field_simp
    rw [hratio, abs_div, abs_of_pos hwpos, div_le_iff₀ hwpos] at hslope
    have hnorm : ‖w‖ = ‖pθ γ (s, u)‖ := by rw [hw, norm_mul, Complex.norm_conj, C.norm_e, mul_one]
    have hsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hm : m₀ ≤ ‖w‖ := hnorm ▸ hspeed s ⟨hs.1, hs.2⟩ u
    have him : w.im ^ 2 ≤ (w.re / 4) ^ 2 := by
      have := abs_le.1 hslope
      nlinarith [abs_nonneg w.im, sq_abs w.im]
    have hge : m₀ / 2 ≤ w.re := by
      by_contra hcon
      push Not at hcon
      have h1 : m₀ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ hm₀.le hm 2
      nlinarith
    rw [← hwF]
    exact (min_le_left _ _).trans hge

end CWFlow.Hairclip.Gauge
