import CWFlow.Hairclip.NormalChartGeom

/-!
# WP-15: proof of the headline `normalGraphChart_statement`

`U1_regularity_v44.tex:133`: "Under (GS), `θ ↦ X(P, θ)` is a `C¹` bijection … `∂_θ X ≠ 0`. The implicit function
theorem applied to `X(P, θ) − x = 0` gives `θ = Θ(P, x)` smooth near each point, hence `𝒰 = N(P, Θ(P, x))` smooth;
the local solutions agree on overlaps by uniqueness of `θ(x)`." The implicit-function and gluing step is WP-6's
`Chart.invCoord_contDiffOn` / `invCoord_local`. The identity `u_τ = (J/al_g)⟨Γ_τ, N_g⟩` is proved by differentiating
`Γ(σ, ϑ(σ, x)) = Ψ(x, u(σ, x))` in `σ` and `Γ(τ, ϑ(τ, y)) = Ψ(y, u(τ, y))` in `y` and taking the inner product with
the graph normal `N_g`, which kills the tangential term `ϑ_τ Γ_θ`.
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace CWFlow.Hairclip

namespace NormalChart

open CWFlow.Curve Chart GraphOp

variable {S : Shrinker} {Γ : ℝ × ℝ → ℂ} {X N : ℝ × ℝ → ℝ} {V : Set (ℝ × ℝ)}

/-- In normal coordinates `Γ = Ψ(X, N)` is itself `C^∞` on `V`. -/
theorem NormalCoords.smoothΓ (hC : NormalCoords S Γ X N V) : ContDiffOn ℝ ∞ Γ V := by
  have h : ContDiffOn ℝ ∞ (fun q => Geom.PsiP S (X q, N q)) V :=
    (Geom.contDiff_PsiP S).comp_contDiffOn (hC.smoothX.prodMk hC.smoothN)
  exact h.congr fun q hq => hC.eq q hq

theorem four_le_infty : (4 : WithTop ℕ∞) ≤ ∞ := by
  first
  | exact_mod_cast (le_top : (4 : ℕ∞) ≤ ⊤)
  | simp
  | decide

/-- **The chart at an interior point.** If on an open set `P` of `(τ, y)` the functions `ϑ`, `u` are `C^∞`,
`(τ, ϑ(τ, y)) ∈ V`, `X(τ, ϑ(τ, y)) = y` and `u(τ, y) = N(τ, ϑ(τ, y))`, then `NormalGraphChartAt` holds at every
`(τ, x) ∈ P` with `al_g = 1 − k u ≠ 0`. -/
theorem chartAt_of_local (hC : NormalCoords S Γ X N V) {ϑ u : ℝ × ℝ → ℝ} {P : Set (ℝ × ℝ)} (hP : IsOpen P)
    (hθP : ∀ p ∈ P, ContDiffAt ℝ ∞ ϑ p) (huP : ∀ p ∈ P, ContDiffAt ℝ ∞ u p)
    (hVP : ∀ p ∈ P, (p.1, ϑ p) ∈ V) (hXP : ∀ p ∈ P, X (p.1, ϑ p) = p.2)
    (huN : ∀ p ∈ P, u p = N (p.1, ϑ p)) {τ x : ℝ} (hp : (τ, x) ∈ P)
    (hal : alG (S.k x) (u (τ, x)) ≠ 0) : NormalGraphChartAt S Γ u ϑ τ x := by
  have hΓ := hC.smoothΓ
  set O : Set ℝ := {y | (τ, y) ∈ P} with hOdef
  have hO : IsOpen O := hP.preimage (continuous_const.prodMk continuous_id)
  have hxO : x ∈ O := hp
  have hsl : ∀ {f : ℝ × ℝ → ℝ}, (∀ p ∈ P, ContDiffAt ℝ ∞ f p) → ∀ y ∈ O,
      ContDiffAt ℝ ∞ (fun y => f (τ, y)) y := fun hf y hy =>
    (hf _ hy).comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hgraph : ∀ y ∈ O, Γ (τ, ϑ (τ, y)) = S.Psi y (u (τ, y)) := by
    intro y hy
    rw [hC.eq _ (hVP _ hy), hXP _ hy, huN _ hy]
  -- derivatives at `(τ, x)` and at `q = (τ, ϑ(τ, x))`
  set q : ℝ × ℝ := (τ, ϑ (τ, x)) with hqdef
  have hqV : q ∈ V := hVP _ hp
  have hΓd : DifferentiableAt ℝ Γ q := hΓ.differentiableAt' hC.isOpen hqV
  have hXd : DifferentiableAt ℝ X q := hC.smoothX.differentiableAt' hC.isOpen hqV
  have hθd : DifferentiableAt ℝ ϑ (τ, x) := (hθP _ hp).differentiableAt (by simp)
  have hud : DifferentiableAt ℝ u (τ, x) := (huP _ hp).differentiableAt (by simp)
  have hθτ : HasDerivAt (fun s => ϑ (s, x)) (pt ϑ (τ, x)) τ := hasDerivAt_pt hθd
  have hθy : HasDerivAt (fun y => ϑ (τ, y)) (pθ ϑ (τ, x)) x := hasDerivAt_pθ hθd
  have huτ : HasDerivAt (fun s => u (s, x)) (pt u (τ, x)) τ := hasDerivAt_pt hud
  have huy : HasDerivAt (fun y => u (τ, y)) (pθ u (τ, x)) x := hasDerivAt_pθ hud
  -- (a) `pθ X q · ϑ_y = 1`, so `ϑ_y ≠ 0`
  have hcy : HasDerivAt (fun y => ((τ, ϑ (τ, y)) : ℝ × ℝ)) ((0, pθ ϑ (τ, x)) : ℝ × ℝ) x :=
    (hasDerivAt_const x τ).prodMk hθy
  have hXc : HasDerivAt (fun y => X (τ, ϑ (τ, y))) (fderiv ℝ X q (0, pθ ϑ (τ, x))) x :=
    hXd.hasFDerivAt.comp_hasDerivAt x hcy
  have hXid : HasDerivAt (fun y => X (τ, ϑ (τ, y))) 1 x :=
    (hasDerivAt_id x).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hO.mem_nhds hxO) fun y hy => hXP _ hy)
  have hsm : ∀ (f : ℝ × ℝ → ℂ) (c : ℝ), DifferentiableAt ℝ f q →
      fderiv ℝ f q ((0, c) : ℝ × ℝ) = c • pθ f q := by
    intro f c hf
    rw [show ((0, c) : ℝ × ℝ) = c • ((0, 1) : ℝ × ℝ) by simp, map_smul, ← pθ_eq_fderiv hf]
  have hXval : fderiv ℝ X q ((0, pθ ϑ (τ, x)) : ℝ × ℝ) = pθ ϑ (τ, x) * pθ X q := by
    rw [show ((0, pθ ϑ (τ, x)) : ℝ × ℝ) = pθ ϑ (τ, x) • ((0, 1) : ℝ × ℝ) by simp, map_smul,
      ← pθ_eq_fderiv hXd, smul_eq_mul]
  have hθy1 : pθ ϑ (τ, x) * pθ X q = 1 := by rw [← hXval]; exact hXc.unique hXid
  have hθy0 : pθ ϑ (τ, x) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hθy1; exact zero_ne_one hθy1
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
        rw [hC.eq _ (hVP _ hs), hXP _ hs, huN _ hs])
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

/-- **WP-15: the normal-graph chart, joint in time** (`U1_regularity_v44.tex:130–134`). -/
theorem normalGraphChart : normalGraphChart_statement := by
  intro S Γ X N V A B ta tb um up hC hJ hJV
  set U : Set (ℝ × ℝ) := {q | q ∈ V ∧ 0 < pθ X q} with hUdef
  have hU : IsOpen U := isOpen_posSet hC.isOpen hC.smoothX
  have hFU : ∀ q ∈ U, 0 < pθ X q := fun q hq => hq.2
  have hF : ContDiffOn ℝ ∞ X U := hC.smoothX.mono fun q hq => hq.1
  have hJU : ∀ t ∈ Icc ta tb, ∀ θ ∈ Icc (um t) (up t), (t, θ) ∈ U :=
    fun t ht θ hθ => ⟨hJV t ht θ hθ, hJ.pos t ht θ hθ⟩
  set R : Set (ℝ × ℝ) := Icc ta tb ×ˢ Icc A B with hRdef
  have hθ : ContDiffOn ℝ ∞ (chartTheta X um up) R := invCoord_contDiffOn hU hF hFU hJ hJU
  have hmapsV : ∀ q ∈ R, (q.1, chartTheta X um up q) ∈ V :=
    fun q hq => hJV q.1 hq.1 _ (hJ.invCoord_mem hq.1 hq.2)
  have hu : ContDiffOn ℝ ∞ (chartU X N um up) R :=
    hC.smoothN.comp (contDiffOn_fst.prodMk hθ) hmapsV
  have hXR : ∀ q ∈ R, X (q.1, chartTheta X um up q) = q.2 := fun q hq => hJ.invCoord_eq hq.1 hq.2
  have hgraph : ∀ τ ∈ Icc ta tb, ∀ y ∈ Icc A B, chartTheta X um up (τ, y) ∈ Icc (um τ) (up τ) ∧
      Γ (τ, chartTheta X um up (τ, y)) = S.Psi y (chartU X N um up (τ, y)) := by
    intro τ hτ y hy
    refine ⟨hJ.invCoord_mem hτ hy, ?_⟩
    rw [hC.eq _ (hmapsV (τ, y) ⟨hτ, hy⟩), hXR (τ, y) ⟨hτ, hy⟩]
    rfl
  refine ⟨hθ, hu, hgraph, ?_⟩
  intro τ hτ x hx hal
  set P : Set (ℝ × ℝ) := Ioo ta tb ×ˢ Ioo A B with hPdef
  have hP : IsOpen P := isOpen_Ioo.prod isOpen_Ioo
  have hPR : P ⊆ R := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hPn : ∀ p ∈ P, R ∈ 𝓝 p := fun p hp => mem_of_superset (hP.mem_nhds hp) hPR
  exact chartAt_of_local hC hP (fun p hp => hθ.contDiffAt (hPn p hp)) (fun p hp => hu.contDiffAt (hPn p hp))
    (fun p hp => hmapsV p (hPR hp)) (fun p hp => hXR p (hPR hp)) (fun p _ => rfl) ⟨hτ, hx⟩ hal

end NormalChart

end CWFlow.Hairclip
