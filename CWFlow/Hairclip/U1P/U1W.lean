import CWFlow.Hairclip.U1P.U1A

/-!
# WP-19: Theorem U-1 (a): evenness of the chart, the `w`-equation and its `x`-derivative

Records `writeup/lean_wp/WP19/`.

* `reflect_tipChart`: for a flow symmetric about `θtip` (WP-19-S `SymAbout`), the mirror image
  `(u(−·), 2θtip − θ(−·))` of a tip chart of `Γ_P` is a tip chart of `Γ_P` (`ξ, λ` real, `S₁` even,
  `Ψ(−x, n) = conj Ψ(x, n)`). With WP-8 `tipChart_unique` this gives `f_u_even` (U1:167, "`u` is even in `x`";
  `Lemma U:lem:graph`, "evenness: Lemma U:lem:sym, `ξe₁` on the axis, and `S₁` even").
* `f_w_eq`: the `w`-equation on the rectangle, from WP-16 `wEquation` along the extended path (the chart is WP-16's
  `NormalGraphChartAt` by WP-15b `chartAt_of_graph`), transported to the given path and to `uC` (`K5.wRHS_eq_of_local`).
* `f_w_eq_x`: its `x`-derivative on `(−60, 60)`.
-/

open Set Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.U1P

open CWFlow.Curve CWFlow.Hairclip Step3 U1 GraphOp

/-- **The mirror image of a tip chart is a tip chart** (symmetry of the flow about `θtip`). -/
theorem reflect_tipChart {S : Shrinker} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} (hsym : SymAbout I γ θtip)
    {P : FramePt} (hP : P.t ∈ I) {X : ℝ} (hX : 0 < X) {u θ : ℝ → ℝ} (hc : IsTipChart S (P.curve γ) X u θ) :
    IsTipChart S (P.curve γ) X (fun x => u (-x)) (fun x => 2 * θtip - θ (-x)) := by
  have hmap : MapsTo (fun x : ℝ => -x) (Icc (-X) X) (Icc (-X) X) := fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hθd : DifferentiableOn ℝ θ (Icc (-X) X) := hc.θ_contDiffOn.differentiableOn one_ne_zero
  refine ⟨hc.u_contDiffOn.comp contDiff_neg.contDiffOn hmap,
    contDiffOn_const.sub (hc.θ_contDiffOn.comp contDiff_neg.contDiffOn hmap), ?_, ?_, ?_⟩
  · intro a ha b hb hab
    have h1 : θ (-a) = θ (-b) := by simp only at hab; linarith
    exact neg_injective (hc.θ_injOn (hmap ha) (hmap hb) h1)
  · intro x hx
    have h1 : HasDerivWithinAt θ (derivWithin θ (Icc (-X) X) (-x)) (Icc (-X) X) (-x) :=
      (hθd (-x) (hmap hx)).hasDerivWithinAt
    have h2 : HasDerivWithinAt (fun y : ℝ => -y) (-1) (Icc (-X) X) x := (hasDerivAt_neg x).hasDerivWithinAt
    have h3 : HasDerivWithinAt (fun x => 2 * θtip - θ (-x)) (-(derivWithin θ (Icc (-X) X) (-x) * -1))
        (Icc (-X) X) x := (h1.comp x h2 hmap).const_sub (2 * θtip)
    have h4 : derivWithin (fun x => 2 * θtip - θ (-x)) (Icc (-X) X) x = derivWithin θ (Icc (-X) X) (-x) := by
      rw [h3.derivWithin (uniqueDiffOn_Icc (by linarith) x hx)]; ring
    rw [h4]
    exact hc.θ_deriv_ne (-x) (hmap hx)
  · intro x hx
    have h1 : γ (P.t, 2 * θtip - θ (-x)) = conj (γ (P.t, θ (-x))) := by
      have := hsym P.t hP (θ (-x) - θtip)
      rwa [show θtip - (θ (-x) - θtip) = 2 * θtip - θ (-x) by ring,
        show θtip + (θ (-x) - θtip) = θ (-x) by ring] at this
    have h2 := hc.graph (-x) (hmap hx)
    simp only [FramePt.curve] at h2 ⊢
    rw [h1]
    have h3 : (conj (γ (P.t, θ (-x))) - (P.xi : ℂ)) / (P.lam : ℂ)
        = conj ((γ (P.t, θ (-x)) - (P.xi : ℂ)) / (P.lam : ℂ)) := by
      simp [map_div₀, Complex.conj_ofReal]
    rw [h3, h2, S.Psi_neg, Complex.conj_conj]

namespace PathChart

variable {S : Shrinker} {D : SlowData5} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} {𝒪 : Set P4}
  {Aa Ab Aβ : P4 → ℝ} {t lam xi α : ℝ → ℝ} {τ₁ τ' : ℝ}
  (C : PathChart S D.toSlowData I γ θtip 𝒪 Aa Ab Aβ t lam xi α τ₁ τ')
  (H : U1Hyp S D I γ θtip 𝒪 Aa Ab Aβ t lam xi α τ₁ τ')
include C H

/-- **`u` is even** (U1:167). -/
theorem f_u_even : ∀ p ∈ rect τ₁ τ', C.uC (p.1, -p.2) = C.uC p := by
  rintro ⟨τ, x⟩ ⟨hτ, hx⟩
  have hxn : -x ∈ Icc (-XS) XS := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨θ, hθ, hθ0, -, -⟩ := gsU_spec (H.gs τ hτ)
  have hr := reflect_tipChart H.sym (H.path τ hτ).2.1 (by norm_num [XS] : (0 : ℝ) < XS) hθ
  have h0 : (fun x => 2 * θtip - θ (-x)) 0 = θtip := by simp only [neg_zero, hθ0]; ring
  have he : gsU S γ θtip ⟨t τ, lam τ, xi τ, α τ⟩ (-x) = gsU S γ θtip ⟨t τ, lam τ, xi τ, α τ⟩ x :=
    eq_gsU (H.gs τ hτ) hr h0 x hx
  show C.uC (τ, -x) = C.uC (τ, x)
  rw [← C.f_u_gsU H τ hτ (-x) hxn, ← C.f_u_gsU H τ hτ x hx, he]

omit H in
/-- The extended path `P̃`. -/
def Pt (σ : ℝ) : P4 := (C.t' σ, C.lam' σ, C.xi' σ, C.α' σ)

omit H in
theorem framePt4_eq {σ : ℝ} (hσ : σ ∈ Icc τ₁ τ') : K5.framePt4 t lam xi α σ = C.Pt σ := by
  obtain ⟨e1, e2, e3, e4⟩ := C.eq σ hσ
  simp [K5.framePt4, Pt, e1, e2, e3, e4]

/-- **The `w`-equation** `w_τ = Lw + Φ_F + N(w) + M` on the rectangle (U1:167). -/
theorem f_w_eq : ∀ τ ∈ Icc τ₁ τ', ∀ x ∈ Icc (-XS) XS,
    HasDerivWithinAt (fun σ => wFun D.toSlowData α C.uC (σ, x))
      (K5.wRHS S D.toSlowData α (fun σ => Aa (K5.framePt4 t lam xi α σ))
        (fun σ => -Ab (K5.framePt4 t lam xi α σ)) (fun σ => Aβ (K5.framePt4 t lam xi α σ)) C.uC τ x)
      (Icc τ₁ τ') τ := by
  intro τ hτ x hx
  have hτJ : τ ∈ Ioo (τ₁ - C.ε) (τ' + C.ε) := ⟨by linarith [hτ.1, C.ε_pos], by linarith [hτ.2, C.ε_pos]⟩
  obtain ⟨-, hT, hL, hXi, hA⟩ := C.ode τ hτJ
  obtain ⟨-, hlam, htI⟩ := C.V_sub τ (C.Icc_V hτ)
  have hpW : (τ, x) ∈ C.W0 := C.rect_W0 ⟨hτ, hx⟩
  have hal : alG (S.k x) (C.𝒰 (τ, x)) ≠ 0 := (C.W0_prop _ hpW).2.2.2
  have hch : NormalGraphChartAt S (frameCurve γ C.t' C.lam' C.xi') C.𝒰 C.Θ τ x :=
    K5.chartAt_of_graph (C.V_open.prod isOpen_univ) C.Γ_sm C.W0_open C.Θ_sm C.𝒰_sm
      (fun p hp => (C.W0_prop p hp).1) (fun p hp => (C.W0_prop p hp).2.1)
      (fun p hp => (C.W0_prop p hp).2.2.1) hpW hal
  have hw : HasDerivAt (fun σ => K5.wPath D.toSlowData C.α' C.𝒰 σ x)
      (K5.wRHS S D.toSlowData C.α' (fun σ => Aa (C.Pt σ)) (fun σ => -Ab (C.Pt σ)) (fun σ => Aβ (C.Pt σ))
        C.𝒰 τ x) τ :=
    wEquation S D.toSlowData I γ H.cdf C.t' C.lam' C.xi' (fun σ => Aa (C.Pt σ)) (fun σ => Ab (C.Pt σ)) C.α'
      (fun σ => Aβ (C.Pt σ)) C.𝒰 C.Θ τ x htI hlam hT hL hXi hA hal hch
  have hO : x ∈ Ioo (-XS - C.δ / 3) (XS + C.δ / 3) := ⟨by linarith [hx.1, C.δ_pos], by linarith [hx.2, C.δ_pos]⟩
  have hR : K5.wRHS S D.toSlowData α (fun σ => Aa (K5.framePt4 t lam xi α σ))
        (fun σ => -Ab (K5.framePt4 t lam xi α σ)) (fun σ => Aβ (K5.framePt4 t lam xi α σ)) C.uC τ x
      = K5.wRHS S D.toSlowData C.α' (fun σ => Aa (C.Pt σ)) (fun σ => -Ab (C.Pt σ)) (fun σ => Aβ (C.Pt σ))
        C.𝒰 τ x :=
    K5.wRHS_eq_of_local isOpen_Ioo (C.eq τ hτ).2.2.2.symm (by simp only [C.framePt4_eq hτ])
      (by simp only [C.framePt4_eq hτ]) (by simp only [C.framePt4_eq hτ])
      (fun y hy => C.uC_eq_on_near ⟨C.Icc_T hτ, hy⟩) hO
  rw [hR]
  have heq : ∀ σ ∈ Icc τ₁ τ', wFun D.toSlowData α C.uC (σ, x) = K5.wPath D.toSlowData C.α' C.𝒰 σ x := by
    intro σ hσ
    have hu : C.uC (σ, x) = C.𝒰 (σ, x) := C.uC_eq_on_near (C.rect_sub_near ⟨hσ, hx⟩)
    simp only [wFun, K5.wPath, wOf, hu, (C.eq σ hσ).2.2.2]
  exact hw.hasDerivWithinAt.congr (fun σ hσ => heq σ hσ) (heq τ hτ)

/-- **The `x`-derivative of the `w`-equation** on `(−60, 60)` (U1:167). -/
theorem f_w_eq_x : ∀ τ ∈ Icc τ₁ τ', ∀ x ∈ Ioo (-XS) XS,
    HasDerivAt
      (K5.wRHS S D.toSlowData α (fun σ => Aa (K5.framePt4 t lam xi α σ))
        (fun σ => -Ab (K5.framePt4 t lam xi α σ)) (fun σ => Aβ (K5.framePt4 t lam xi α σ)) C.uC τ)
      (dxk 1 (tauD τ₁ τ' (wFun D.toSlowData α C.uC)) (τ, x)) x := by
  intro τ hτ x hx
  set g : ℝ → ℝ := fun y => pt C.uC (τ, y) - U1Hyp.adot D Aβ t lam xi α τ * D.psi3 y
    - 2 * α τ * U1Hyp.adot D Aβ t lam xi α τ * D.h2 y with hg
  have hRg : ∀ y ∈ Icc (-XS) XS, K5.wRHS S D.toSlowData α (fun σ => Aa (K5.framePt4 t lam xi α σ))
      (fun σ => -Ab (K5.framePt4 t lam xi α σ)) (fun σ => Aβ (K5.framePt4 t lam xi α σ)) C.uC τ y = g y := by
    intro y hy
    exact (H.uniq τ hτ).eq_deriv _ (C.f_w_eq H τ hτ y hy) (C.hasDerivWithinAt_w H hτ y)
  have hev : K5.wRHS S D.toSlowData α (fun σ => Aa (K5.framePt4 t lam xi α σ))
      (fun σ => -Ab (K5.framePt4 t lam xi α σ)) (fun σ => Aβ (K5.framePt4 t lam xi α σ)) C.uC τ =ᶠ[𝓝 x] g :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy => hRg y (Ioo_subset_Icc_self hy)
  have hgd : DifferentiableAt ℝ g x := by
    have h1 : DifferentiableAt ℝ (fun y => pt C.uC (τ, y)) x :=
      ((contDiffAt_slice C.Om_open (pt_smooth C.Om_open C.uC_sm) (C.mem_Om (y := x) hτ)).differentiableAt
        (by simp))
    have h2 : DifferentiableAt ℝ D.psi3 x := (D.psi3_contDiff.differentiable (by norm_num)) x
    have h3 : DifferentiableAt ℝ D.h2 x := (D.h2_contDiff.differentiable (by norm_num)) x
    exact (h1.sub (h2.const_mul _)).sub (h3.const_mul _)
  have hd : dxk 1 (tauD τ₁ τ' (wFun D.toSlowData α C.uC)) (τ, x) = deriv g x := by
    show iteratedDeriv 1 (fun y => tauD τ₁ τ' C.w (τ, y)) x = _
    rw [iteratedDeriv_one, C.tauD_slice H hτ]
  rw [hd]
  exact hgd.hasDerivAt.congr_of_eventuallyEq hev

end PathChart

end CWFlow.Hairclip.U1P
