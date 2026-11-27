import CWFlow.Hairclip.K5JoinCalc
import CWFlow.Hairclip.NormalChartMain
import CWFlow.Hairclip.GraphOpMain
import CWFlow.Hairclip.EnergyV0

/-!
# WP-15b: the K5 join over an arbitrary open chart domain

`writeup/lean_wp/K5_VERDICT/K5_VERDICT.md`, condition C1; records `writeup/lean_wp/WP15b/`.

The proof of `k5_join` (`K5Join.lean`, K5 records) uses the WP-15 chart only through two facts on the open rectangle
`(ta, tb) × (A, B)`: the chart function `u` is `C^∞` there, and WP-16's hypothesis `NormalGraphChartAt` holds at its
points. This file restates the join with the rectangle replaced by an arbitrary open set `R ⊇ [τa, τb] × [10.25, 60]`
and with those two facts as hypotheses (`k5_join_open`), and proves `NormalGraphChartAt` from a chart `(ϑ, u)` given
directly by the graph relation `Γ(τ, ϑ) = Ψ(x, u)` on an open set (`chartAt_of_graph`, a variant of WP-15's
`chartAt_of_local` that needs no normal coordinates `(X, N)` of `Γ`). The proof bodies are those of `k5_join` and
`chartAt_of_local` with the domain bookkeeping changed; no new mathematics.
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace CWFlow.Hairclip

namespace K5

open CWFlow.Curve Chart GraphOp NormalChart

/-- **`NormalGraphChartAt` from a graph chart** (WP-15 `chartAt_of_local` without normal coordinates). If on an open
`P` of `(τ, y)` the functions `ϑ, u` are `C^∞`, `(τ, ϑ) ∈ U` where `Γ` is `C^∞`, `Γ(τ, ϑ(τ, y)) = Ψ(y, u(τ, y))` and
`∂_y ϑ ≠ 0`, then `NormalGraphChartAt` holds at every `(τ, x) ∈ P` with `1 − k u ≠ 0`. -/
theorem chartAt_of_graph {S : Shrinker} {Γ : ℝ × ℝ → ℂ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hΓU : ContDiffOn ℝ ∞ Γ U) {ϑ u : ℝ × ℝ → ℝ} {P : Set (ℝ × ℝ)} (hP : IsOpen P)
    (hθs : ContDiffOn ℝ ∞ ϑ P) (hus : ContDiffOn ℝ ∞ u P) (hUP : ∀ p ∈ P, (p.1, ϑ p) ∈ U)
    (hgr : ∀ p ∈ P, Γ (p.1, ϑ p) = S.Psi p.2 (u p)) (hne : ∀ p ∈ P, pθ ϑ p ≠ 0) {τ x : ℝ}
    (hp : (τ, x) ∈ P) (hal : alG (S.k x) (u (τ, x)) ≠ 0) : NormalGraphChartAt S Γ u ϑ τ x := by
  have hθP : ∀ p ∈ P, ContDiffAt ℝ ∞ ϑ p := fun p hp => hθs.contDiffAt (hP.mem_nhds hp)
  have huP : ∀ p ∈ P, ContDiffAt ℝ ∞ u p := fun p hp => hus.contDiffAt (hP.mem_nhds hp)
  set O : Set ℝ := {y | (τ, y) ∈ P} with hOdef
  have hO : IsOpen O := hP.preimage (continuous_const.prodMk continuous_id)
  have hxO : x ∈ O := hp
  have hsl : ∀ {f : ℝ × ℝ → ℝ}, (∀ p ∈ P, ContDiffAt ℝ ∞ f p) → ∀ y ∈ O,
      ContDiffAt ℝ ∞ (fun y => f (τ, y)) y := fun hf y hy =>
    (hf _ hy).comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hgraph : ∀ y ∈ O, Γ (τ, ϑ (τ, y)) = S.Psi y (u (τ, y)) := fun y hy => hgr _ hy
  -- derivatives at `(τ, x)` and at `q = (τ, ϑ(τ, x))`
  set q : ℝ × ℝ := (τ, ϑ (τ, x)) with hqdef
  have hqU : q ∈ U := hUP _ hp
  have hΓd : DifferentiableAt ℝ Γ q := (hΓU.contDiffAt (hU.mem_nhds hqU)).differentiableAt (by simp)
  have hθd : DifferentiableAt ℝ ϑ (τ, x) := (hθP _ hp).differentiableAt (by simp)
  have hud : DifferentiableAt ℝ u (τ, x) := (huP _ hp).differentiableAt (by simp)
  have hθτ : HasDerivAt (fun s => ϑ (s, x)) (pt ϑ (τ, x)) τ := hasDerivAt_pt hθd
  have hθy : HasDerivAt (fun y => ϑ (τ, y)) (pθ ϑ (τ, x)) x := hasDerivAt_pθ hθd
  have huτ : HasDerivAt (fun s => u (s, x)) (pt u (τ, x)) τ := hasDerivAt_pt hud
  have huy : HasDerivAt (fun y => u (τ, y)) (pθ u (τ, x)) x := hasDerivAt_pθ hud
  have hcy : HasDerivAt (fun y => ((τ, ϑ (τ, y)) : ℝ × ℝ)) ((0, pθ ϑ (τ, x)) : ℝ × ℝ) x :=
    (hasDerivAt_const x τ).prodMk hθy
  have hsm : ∀ (f : ℝ × ℝ → ℂ) (c : ℝ), DifferentiableAt ℝ f q →
      fderiv ℝ f q ((0, c) : ℝ × ℝ) = c • pθ f q := by
    intro f c hf
    rw [show ((0, c) : ℝ × ℝ) = c • ((0, 1) : ℝ × ℝ) by simp, map_smul, ← pθ_eq_fderiv hf]
  have hθy0 : pθ ϑ (τ, x) ≠ 0 := hne _ hp
  -- (b) `ϑ_y Γ_θ = g′(x) = al T + u′ ν`
  set al := alG (S.k x) (u (τ, x)) with hal_def
  set u1 := pθ u (τ, x) with hu1
  set Gd : ℂ := (al : ℂ) * S.T x + (u1 : ℂ) * S.nu x with hGd
  have hG : HasDerivAt (graphCurve S fun y => u (τ, y)) Gd x := Geom.hasDerivAt_graph S huy
  have hΓy : HasDerivAt (fun y => Γ (τ, ϑ (τ, y))) (fderiv ℝ Γ q (0, pθ ϑ (τ, x))) x :=
    hΓd.hasFDerivAt.comp_hasDerivAt x hcy
  have hΓy' : HasDerivAt (fun y => Γ (τ, ϑ (τ, y))) Gd x :=
    hG.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hO.mem_nhds hxO) fun y hy => by simpa [graphCurve] using hgraph y hy)
  have hθΓ : pθ ϑ (τ, x) • pθ Γ q = Gd := by rw [← hsm Γ _ hΓd]; exact hΓy.unique hΓy'
  -- (c) `Γ_t + ϑ_τ Γ_θ = u_τ ν`
  have hcs : HasDerivAt (fun s => ((s, ϑ (s, x)) : ℝ × ℝ)) ((1, pt ϑ (τ, x)) : ℝ × ℝ) τ :=
    (hasDerivAt_id τ).prodMk hθτ
  have hΓs : HasDerivAt (fun s => Γ (s, ϑ (s, x))) (fderiv ℝ Γ q (1, pt ϑ (τ, x))) τ :=
    hΓd.hasFDerivAt.comp_hasDerivAt τ hcs
  have hOs : IsOpen {s | (s, x) ∈ P} := hP.preimage (continuous_id.prodMk continuous_const)
  have hPsi : HasDerivAt (fun s => S.Psi x (u (s, x))) (pt u (τ, x) • S.nu x) τ := by
    have h := HasDerivAt.scomp (g₁ := fun m => S.Psi x m) τ (Geom.hasDerivAt_Psi_n S x (u (τ, x))) huτ
    simpa [Function.comp_def] using h
  have hΓs' : HasDerivAt (fun s => Γ (s, ϑ (s, x))) (pt u (τ, x) • S.nu x) τ :=
    hPsi.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hOs.mem_nhds hp) fun s hs => by
        show Γ (s, ϑ (s, x)) = S.Psi x (u (s, x))
        exact hgr _ hs)
  have hval : fderiv ℝ Γ q ((1, pt ϑ (τ, x)) : ℝ × ℝ) = pt Γ q + pt ϑ (τ, x) • pθ Γ q := by
    rw [show ((1, pt ϑ (τ, x)) : ℝ × ℝ) = ((1, 0) : ℝ × ℝ) + pt ϑ (τ, x) • ((0, 1) : ℝ × ℝ) by simp,
      map_add, map_smul, ← pt_eq_fderiv hΓd, ← pθ_eq_fderiv hΓd]
  have htime : pt Γ q + pt ϑ (τ, x) • pθ Γ q = pt u (τ, x) • S.nu x := by
    rw [← hval]; exact hΓs.unique hΓs'
  -- (d) inner product with the graph normal
  have hJ : ‖Gd‖ = Jg (S.k x) (u (τ, x)) u1 := Geom.norm_graphDeriv S x _ _
  have hJpos : 0 < ‖Gd‖ := by
    rw [hJ, Jg]
    apply Real.sqrt_pos.2
    have := pow_pos (abs_pos.2 hal) 2
    rw [sq_abs] at this
    positivity
  set Nrm : ℂ := Complex.I * (Gd / (‖Gd‖ : ℂ)) with hNrm
  have hnu : ⟪S.nu x, Nrm⟫ = al / ‖Gd‖ := Geom.inner_nu_normal S x al u1
  have hGN : ⟪Gd, Nrm⟫ = 0 := Geom.inner_self_normal Gd
  have hΓθN : ⟪pθ Γ q, Nrm⟫ = 0 := by
    have h1 : ⟪pθ ϑ (τ, x) • pθ Γ q, Nrm⟫ = 0 := by rw [hθΓ]; exact hGN
    rw [real_inner_smul_left] at h1
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h hθy0
    · exact h
  have hptN : ⟪pt Γ q, Nrm⟫ = pt u (τ, x) * (al / ‖Gd‖) := by
    have h2 : pt Γ q = pt u (τ, x) • S.nu x - pt ϑ (τ, x) • pθ Γ q := by rw [← htime]; abel
    rw [h2, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hnu, hΓθN]; ring
  -- assemble
  refine ⟨O, hO, hxO, fun y hy => ((hsl huP y hy).of_le four_le_infty).contDiffWithinAt,
    fun y hy => ((hsl hθP y hy).of_le four_le_infty).contDiffWithinAt, ?_, hgraph, ?_⟩
  · rw [show deriv (fun y => ϑ (τ, y)) x = pθ ϑ (τ, x) from hθy.deriv]; exact hθy0
  · have hdu : deriv (fun y => u (τ, y)) x = u1 := huy.deriv
    have hdG : deriv (graphCurve S fun y => u (τ, y)) x = Gd := hG.deriv
    have hun : unitNormal (graphCurve S fun y => u (τ, y)) x = Nrm := by
      simp only [unitNormal, hdG, hNrm]
    have hdt : deriv (fun σ => Γ (σ, ϑ (τ, x))) τ = pt Γ q := rfl
    rw [hdu, hun, hdt, hptN, ← hJ]
    refine huτ.congr_deriv ?_
    simp only [← hal_def]
    field_simp

/-- **K5 join over an open chart domain.** `k5_join` with the WP-15 chart replaced by any `u` that is `C^∞` on an open
`R ⊇ [τa, τb] × [10.25, 60]` and satisfies `1 − k u ≠ 0` and WP-16's `NormalGraphChartAt` (with some `ϑ`) at the
points of `R` with `τ ∈ [τa, τb]`. -/
theorem k5_join_open (S : Shrinker) (D : Step3.SlowData) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (hγ : IsCDF I γ)
    (t lam xi a b α β : ℝ → ℝ) (u ϑ : ℝ × ℝ → ℝ) (R : Set (ℝ × ℝ)) (τa τb : ℝ)
    (hpath : ∀ τ ∈ Icc τa τb, t τ ∈ I ∧ 0 < lam τ ∧ HasDerivAt t (lam τ ^ 4) τ ∧
      HasDerivAt lam (-(1 / 4 - a τ) * lam τ) τ ∧ HasDerivAt xi (-(lam τ * b τ)) τ ∧
      HasDerivAt α (D.lamt * α τ + β τ) τ)
    (hβ : ContinuousOn β (Icc τa τb)) (hR : IsOpen R) (hUR : ContDiffOn ℝ ∞ u R)
    (hKR : Icc τa τb ×ˢ Icc Step3.xIR0 Step3.xOR1 ⊆ R)
    (hchart : ∀ τ ∈ Icc τa τb, ∀ x, (τ, x) ∈ R → alG (S.k x) (u (τ, x)) ≠ 0 ∧
      NormalGraphChartAt S (frameCurve γ t lam xi) u ϑ τ x) :
    (∀ τ ∈ Icc τa τb,
        HasDerivWithinAt (fun σ => Step3.VSq (wPath D α u σ) 0)
          (2 * pairRHS S D α a (fun σ => -b σ) β u τ) (Icc τa τb) τ) ∧
      ContinuousOn (pairRHS S D α a (fun σ => -b σ) β u) (Icc τa τb) := by
  -- domains
  -- the amplitude
  set α' : ℝ → ℝ := fun τ => D.lamt * α τ + β τ with hα'_def
  have hαd : ∀ τ ∈ Icc τa τb, HasDerivAt α (α' τ) τ := fun τ hτ => (hpath τ hτ).2.2.2.2.2
  have hαc : ContinuousOn α (Icc τa τb) := fun τ hτ => (hαd τ hτ).continuousAt.continuousWithinAt
  have hα'c : ContinuousOn α' (Icc τa τb) := (continuousOn_const.mul hαc).add hβ
  have hψd : Differentiable ℝ D.psi3 := D.psi3_contDiff.differentiable (by norm_num)
  have hhd : Differentiable ℝ D.h2 := D.h2_contDiff.differentiable (by norm_num)
  have hψc : Continuous (deriv D.psi3) := D.psi3_contDiff.continuous_deriv (by norm_num)
  have hhc : Continuous (deriv D.h2) := D.h2_contDiff.continuous_deriv (by norm_num)
  -- `g = ∂ₓ w` and its time derivative `g_τ`
  set g : ℝ × ℝ → ℝ := fun q => deriv (wPath D α u q.1) q.2 with hg_def
  set gτ : ℝ × ℝ → ℝ := fun q => fderiv ℝ (fderiv ℝ u) q (1, 0) (0, 1)
    - α' q.1 * deriv D.psi3 q.2 - 2 * α q.1 * α' q.1 * deriv D.h2 q.2 with hgτ_def
  -- `∂ₓ w` on `R`
  have hwx : ∀ τ x, (τ, x) ∈ R → HasDerivAt (wPath D α u τ)
      (fderiv ℝ u (τ, x) (0, 1) - α τ * deriv D.psi3 x - α τ ^ 2 * deriv D.h2 x) x := by
    intro τ x hq
    have h1 := hasDerivAt_x hUR hR hq
    have h2 := ((hψd x).hasDerivAt).const_mul (α τ)
    have h3 := ((hhd x).hasDerivAt).const_mul (α τ ^ 2)
    exact (h1.sub h2).sub h3
  have hg_eq : ∀ τ x, (τ, x) ∈ R →
      g (τ, x) = fderiv ℝ u (τ, x) (0, 1) - α τ * deriv D.psi3 x - α τ ^ 2 * deriv D.h2 x :=
    fun τ x hq => (hwx τ x hq).deriv
  -- `∂_τ w` on `R` (as a derivative in `τ`), for `τ ∈ [τa, τb]`
  have hwt : ∀ τ ∈ Icc τa τb, ∀ y, (τ, y) ∈ R → HasDerivAt (fun σ => wPath D α u σ y)
      (fderiv ℝ u (τ, y) (1, 0) - α' τ * D.psi3 y - 2 * α τ * α' τ * D.h2 y) τ := by
    intro τ hτ y hy
    have h1 := hasDerivAt_t hUR hR hy
    have h2 := (hαd τ hτ).mul_const (D.psi3 y)
    have h3 := ((hαd τ hτ).pow 2).mul_const (D.h2 y)
    have h : HasDerivAt (fun σ => u (σ, y) - α σ * D.psi3 y - α σ ^ 2 * D.h2 y)
        (fderiv ℝ u (τ, y) (1, 0) - α' τ * D.psi3 y - ((2 : ℕ) : ℝ) * α τ ^ (2 - 1) * α' τ * D.h2 y) τ :=
      (h1.sub h2).sub h3
    refine h.congr_deriv ?_
    rw [show (2 : ℕ) - 1 = 1 from rfl]
    push_cast
    ring
  -- the `w`-equation (WP-16 with WP-15's chart)
  have hweq : ∀ τ ∈ Icc τa τb, ∀ y, (τ, y) ∈ R → HasDerivAt (fun σ => wPath D α u σ y)
      (wRHS S D α a (fun σ => -b σ) β u τ y) τ := by
    intro τ hτ y hy
    obtain ⟨htI, hlam, hT, hL, hXi, hα⟩ := hpath τ hτ
    obtain ⟨hal, hc⟩ := hchart τ hτ y hy
    exact wEquation S D I γ hγ t lam xi a b α β u ϑ τ y htI hlam hT hL hXi hα hal hc
  -- identification `g_τ = ∂ₓ(Lw + Φ_F + N(w) + M)` on `[τa, τb] × [10.25, 60]`
  have hkey : ∀ τ ∈ Icc τa τb, ∀ x ∈ Icc Step3.xIR0 Step3.xOR1,
      deriv (wRHS S D α a (fun σ => -b σ) β u τ) x = gτ (τ, x) := by
    intro τ hτ x hx
    have hq : (τ, x) ∈ R := hKR ⟨hτ, hx⟩
    have heq : wRHS S D α a (fun σ => -b σ) β u τ =ᶠ[𝓝 x]
        fun y => fderiv ℝ u (τ, y) (1, 0) - α' τ * D.psi3 y - 2 * α τ * α' τ * D.h2 y := by
      filter_upwards [(hR.preimage (continuous_const.prodMk continuous_id)).mem_nhds hq] with y hy
      exact (hweq τ hτ y hy).unique (hwt τ hτ y hy)
    rw [heq.deriv_eq]
    have h1 := hasDerivAt_x_fderiv hUR hR hq ((1, 0) : ℝ × ℝ)
    have h2 := ((hψd x).hasDerivAt).const_mul (α' τ)
    have h3 := ((hhd x).hasDerivAt).const_mul (2 * α τ * α' τ)
    have hD : HasDerivAt
        (fun y => fderiv ℝ u (τ, y) (1, 0) - α' τ * D.psi3 y - 2 * α τ * α' τ * D.h2 y)
        (fderiv ℝ (fderiv ℝ u) (τ, x) (0, 1) (1, 0) - α' τ * deriv D.psi3 x
          - 2 * α τ * α' τ * deriv D.h2 x) x := (h1.sub h2).sub h3
    rw [hD.deriv, fderiv2_symm hUR hR hq ((0, 1) : ℝ × ℝ) ((1, 0) : ℝ × ℝ)]
  -- hypotheses of WP-17
  have hW : ContinuousOn Step3.wW (Icc (41 / 4) 60) := continuous_wW.continuousOn
  have hζ : ContinuousOn Step3.zeta (Icc (41 / 4) 60) := continuous_zeta.continuousOn
  have hK' : Icc τa τb ×ˢ Icc (41 / 4 : ℝ) 60 = Icc τa τb ×ˢ Icc Step3.xIR0 Step3.xOR1 := by
    simp [Step3.xIR0, Step3.xOR1]
  have hgc : ContinuousOn g (Icc τa τb ×ˢ Icc (41 / 4) 60) := by
    rw [hK']
    have hf : ContinuousOn (fun q : ℝ × ℝ =>
        fderiv ℝ u q (0, 1) - α q.1 * deriv D.psi3 q.2 - α q.1 ^ 2 * deriv D.h2 q.2)
        (Icc τa τb ×ˢ Icc Step3.xIR0 Step3.xOR1) := by
      have hα1 : ContinuousOn (fun q : ℝ × ℝ => α q.1) (Icc τa τb ×ˢ Icc Step3.xIR0 Step3.xOR1) :=
        hαc.comp continuousOn_fst fun q hq => hq.1
      exact (((continuousOn_fderiv_apply hUR hR _).mono hKR).sub
        (hα1.mul (hψc.comp continuous_snd).continuousOn)).sub
        ((hα1.pow 2).mul (hhc.comp continuous_snd).continuousOn)
    exact hf.congr fun q hq => hg_eq q.1 q.2 (hKR hq)
  have hgτc : ContinuousOn gτ (Icc τa τb ×ˢ Icc (41 / 4) 60) := by
    rw [hK']
    have hα1 : ContinuousOn (fun q : ℝ × ℝ => α q.1) (Icc τa τb ×ˢ Icc Step3.xIR0 Step3.xOR1) :=
      hαc.comp continuousOn_fst fun q hq => hq.1
    have hα2 : ContinuousOn (fun q : ℝ × ℝ => α' q.1) (Icc τa τb ×ˢ Icc Step3.xIR0 Step3.xOR1) :=
      hα'c.comp continuousOn_fst fun q hq => hq.1
    exact (((continuousOn_fderiv2_apply hUR hR _ _).mono hKR).sub
      (hα2.mul (hψc.comp continuous_snd).continuousOn)).sub
      (((continuousOn_const.mul hα1).mul hα2).mul (hhc.comp continuous_snd).continuousOn)
  have hd : ∀ x ∈ Icc (41 / 4 : ℝ) 60, ∀ τ ∈ Ioo τa τb,
      HasDerivAt (fun s => g (s, x)) (gτ (τ, x)) τ := by
    intro x hx τ hτ
    have hx' : x ∈ Icc Step3.xIR0 Step3.xOR1 := by simpa [Step3.xIR0, Step3.xOR1] using hx
    have hτ' : τ ∈ Icc τa τb := Ioo_subset_Icc_self hτ
    have hq : (τ, x) ∈ R := hKR ⟨hτ', hx'⟩
    have h1 := hasDerivAt_t_fderiv hUR hR hq ((0, 1) : ℝ × ℝ)
    have h2 := (hαd τ hτ').mul_const (deriv D.psi3 x)
    have h3 := ((hαd τ hτ').pow 2).mul_const (deriv D.h2 x)
    have h : HasDerivAt (fun s => fderiv ℝ u (s, x) (0, 1) - α s * deriv D.psi3 x - α s ^ 2 * deriv D.h2 x)
        (fderiv ℝ (fderiv ℝ u) (τ, x) (1, 0) (0, 1) - α' τ * deriv D.psi3 x
          - ((2 : ℕ) : ℝ) * α τ ^ (2 - 1) * α' τ * deriv D.h2 x) τ := (h1.sub h2).sub h3
    have hev : (fun s => g (s, x)) =ᶠ[𝓝 τ]
        fun s => fderiv ℝ u (s, x) (0, 1) - α s * deriv D.psi3 x - α s ^ 2 * deriv D.h2 x := by
      filter_upwards [(hR.preimage (continuous_id.prodMk continuous_const)).mem_nhds hq] with s hs
      exact hg_eq s x hs
    refine HasDerivAt.congr_of_eventuallyEq (h.congr_deriv ?_) hev
    rw [hgτ_def, show (2 : ℕ) - 1 = 1 from rfl]
    beta_reduce
    push_cast
    ring
  obtain ⟨hE, hEc⟩ := energyV0_identity_K5 Step3.wW Step3.zeta g gτ τa τb hW hζ hgc hgτc hd
  -- translate to `VSq` and `pairRHS`
  have hV : (fun σ => Step3.VSq (wPath D α u σ) 0) = V0sq Step3.wW Step3.zeta g (41 / 4) 60 := by
    funext σ
    simp only [Step3.VSq, V0sq, Step3.vOf, iteratedDeriv_zero, Step3.xIR0, Step3.xOR1, hg_def]
  have hP : ∀ τ ∈ Icc τa τb, pairRHS S D α a (fun σ => -b σ) β u τ =
      V0pair Step3.wW Step3.zeta g gτ (41 / 4) 60 τ := by
    intro τ hτ
    unfold pairRHS V0pair
    rw [show Step3.xIR0 = 41 / 4 from rfl, show Step3.xOR1 = 60 from rfl]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num)] at hx
    have hx' : x ∈ Icc Step3.xIR0 Step3.xOR1 := by simpa [Step3.xIR0, Step3.xOR1] using hx
    simp only [Step3.vOf, hg_def, hkey τ hτ x hx']
  refine ⟨fun τ hτ => ?_, ?_⟩
  · rw [hV, hP τ hτ]
    exact hE τ hτ
  · exact hEc.congr fun τ hτ => hP τ hτ

/-- info: 'CWFlow.Hairclip.K5.chartAt_of_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chartAt_of_graph

/-- info: 'CWFlow.Hairclip.K5.k5_join_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms k5_join_open

end K5

end CWFlow.Hairclip
