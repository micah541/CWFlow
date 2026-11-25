import CWFlow.Hairclip.Gauge.GaugeStatement
import CWFlow.Hairclip.Gauge.Scale
import CWFlow.Hairclip.Gauge.LocalPDE

/-!
# Lemma O1: the graph gauge (WP-6)

`graphGauge : graphGauge_statement` (`author_items.tex` l.131–132). Route:

1. pass to cylinder units (`Scale.lean`: `stdCurve` is again a curve diffusion flow, the arc becomes a `MonoArc` of
   `Re γ̂` from `−X` to `X` on `[0, (tb − ta)/L⁴]`);
2. near each point of the closed cylinder, `Chart.invCoord_local` gives a local inverse `Ψ`, `C^∞` at that point,
   agreeing with the global inverse within the cylinder;
3. `LocalPDE.graph_local` gives the graph equation for `Im γ̂(t, Ψ)` at that point; the within-derivatives `dt`,
   `dx` of `LemmaO.GraphCDF` are identified with the ordinary derivatives of the local function.

Also `graphFn_spec` (the graph function is the one of Def. `arc`) and `dx_one_graphFn` (the slope
`∂_x h = η_u/ξ_u`, used for persistence).
-/

open Set Filter Topology Real CWFlow.Curve CWFlow.Hairclip.Chart
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Gauge

/-! ### Helpers -/

theorem pθ_re {γ : ℝ × ℝ → ℂ} {q : ℝ × ℝ} (hd : DifferentiableAt ℝ (fun θ => γ (q.1, θ)) q.2) :
    pθ (fun q => (γ q).re) q = (pθ γ q).re :=
  (hasDerivAt_re hd.hasDerivAt).deriv

theorem differentiableAt_gOp {k : ℝ → ℝ} {x : ℝ} (hk : ContDiffAt ℝ 4 k x) :
    DifferentiableAt ℝ (gOp k) x := by
  obtain ⟨u, hu, hku⟩ := hk.contDiffOn (m := 4) le_rfl (by simp)
  obtain ⟨v, hvu, hvo, hxv⟩ := mem_nhds_iff.1 hu
  have hkv : ContDiffOn ℝ 4 k v := hku.mono hvu
  have h1 : ContDiffOn ℝ 3 (deriv k) v := hkv.deriv_of_isOpen hvo (by norm_num)
  have h2 : ContDiffOn ℝ 2 (deriv (deriv k)) v := h1.deriv_of_isOpen hvo (by norm_num)
  have h3 : ContDiffOn ℝ 1 (deriv (deriv (deriv k))) v := h2.deriv_of_isOpen hvo (by norm_num)
  have d1 : DifferentiableAt ℝ (deriv k) x :=
    (h1.differentiableOn (by simp) x hxv).differentiableAt (hvo.mem_nhds hxv)
  have d2 : DifferentiableAt ℝ (deriv (deriv k)) x :=
    (h2.differentiableOn (by simp) x hxv).differentiableAt (hvo.mem_nhds hxv)
  have d3 : DifferentiableAt ℝ (deriv (deriv (deriv k))) x :=
    (h3.differentiableOn (by simp) x hxv).differentiableAt (hvo.mem_nhds hxv)
  have hs : DifferentiableAt ℝ (fun y => 1 + deriv k y ^ 2) x := (differentiableAt_const 1).add (d1.pow 2)
  have hA : DifferentiableAt ℝ (fun y => gA (deriv k y)) x :=
    (hs.pow 2).inv (pow_ne_zero _ (by positivity))
  have hB : DifferentiableAt ℝ (fun y => gB (deriv k y)) x :=
    ((differentiableAt_const (-3)).mul d1).mul ((hs.pow 3).inv (pow_ne_zero _ (by positivity)))
  exact (hA.mul d3).add (hB.mul (d2.pow 2))

/-! ### The standard frame -/

section Std

variable {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {X t₁ : ℝ} {um up : ℝ → ℝ}

/-- The inverse of `Re γ(t, ·)` on `J(t)`. -/
def stdInv (γ : ℝ × ℝ → ℂ) (um up : ℝ → ℝ) : ℝ × ℝ → ℝ := fun q => invCoord (fun q => (γ q).re) um up q.1 q.2

/-- The graph function in the standard frame. -/
def stdGraph (γ : ℝ × ℝ → ℂ) (um up : ℝ → ℝ) : ℝ × ℝ → ℝ := fun q => (γ (q.1, stdInv γ um up q)).im

/-- The local analysis at one point of the closed cylinder. -/
theorem std_local (hγ : IsCDF I γ) (hsub : Icc 0 t₁ ⊆ I) (ht₁ : 0 < t₁) (hX : 0 < X)
    (hJ : MonoArc (fun q => (γ q).re) (-X) X 0 t₁ um up) {τ x : ℝ} (hτ : τ ∈ Icc 0 t₁)
    (hx : x ∈ Icc (-X) X) :
    ContDiffWithinAt ℝ ∞ (stdGraph γ um up) (Icc 0 t₁ ×ˢ Icc (-X) X) (τ, x) ∧
      LemmaO.dt t₁ (stdGraph γ um up) τ x =
        -derivWithin (fun y => LemmaO.Gop X (stdGraph γ um up) τ y) (Icc (-X) X) x ∧
      LemmaO.dx X (stdGraph γ um up) 1 τ x =
        (pθ γ (τ, stdInv γ um up (τ, x))).im / (pθ γ (τ, stdInv γ um up (τ, x))).re := by
  set F : ℝ × ℝ → ℝ := fun q => (γ q).re with hFdef
  set R := Icc 0 t₁ ×ˢ Icc (-X) X with hR
  have hV : IsOpen (I ×ˢ (univ : Set ℝ)) := isOpen_U hγ.isOpen
  have hFV : ContDiffOn ℝ ∞ F (I ×ˢ univ) := Complex.reCLM.contDiff.comp_contDiffOn hγ.smooth
  set U := {q | q ∈ I ×ˢ (univ : Set ℝ) ∧ 0 < pθ F q} with hUdef
  have hU : IsOpen U := isOpen_posSet hV hFV
  have hFU : ContDiffOn ℝ ∞ F U := hFV.mono fun q hq => hq.1
  have hposU : ∀ q ∈ U, 0 < pθ F q := fun q hq => hq.2
  have hJU : ∀ t ∈ Icc 0 t₁, ∀ u ∈ Icc (um t) (up t), (t, u) ∈ U := fun t ht u hu =>
    ⟨⟨hsub ht, trivial⟩, hJ.pos t ht u hu⟩
  obtain ⟨Ψ, hΨ, hev, heq⟩ := invCoord_local hU hFU hposU hJ hJU (p := (τ, x)) ⟨hτ, hx⟩
  have hτI : τ ∈ I := hsub hτ
  have hUp : ((τ, x).1, Ψ (τ, x)) ∈ U := hev.self_of_nhds.2
  have hpos : 0 < (pθ γ (τ, Ψ (τ, x))).re := by
    have := hUp.2
    rwa [pθ_re ((hγ.slice_contDiff hτI).differentiable (by simp) _)] at this
  have hF : ∀ᶠ q in 𝓝 (τ, x), (γ (q.1, Ψ q)).re = q.2 := hev.mono fun q hq => hq.1
  obtain ⟨hslope, hdt⟩ := graph_local hγ hτI hΨ hF hpos
  set H := locGraph γ Ψ with hHdef
  have hHeq : stdGraph γ um up =ᶠ[𝓝[R] (τ, x)] H := heq.mono fun q hq => by
    show (γ (q.1, invCoord F um up q.1 q.2)).im = (γ (q.1, Ψ q)).im
    rw [hq]
  have hval : Ψ (τ, x) = stdInv γ um up (τ, x) := heq.self_of_nhdsWithin ⟨hτ, hx⟩
  have hHC := contDiffAt_locGraph hγ hτI hΨ
  refine ⟨hHC.contDiffWithinAt.congr_of_eventuallyEq hHeq (hHeq.self_of_nhdsWithin ⟨hτ, hx⟩), ?_, ?_⟩
  all_goals
    have hc : Tendsto (fun y : ℝ => ((τ, y) : ℝ × ℝ)) (𝓝 x) (𝓝 (τ, x)) :=
      (continuous_const.prodMk continuous_id).tendsto x
    have h0 : ∀ᶠ q in 𝓝 (τ, x), q ∈ R → stdGraph γ um up q = H q := eventually_nhdsWithin_iff.1 hHeq
    have hnest : ∀ᶠ y in 𝓝 x, ∀ᶠ y' in 𝓝 y, (τ, y') ∈ R → stdGraph γ um up (τ, y') = H (τ, y') := by
      filter_upwards [hc.eventually h0.eventually_nhds] with y hy
      exact ((continuous_const.prodMk continuous_id).tendsto y).eventually hy
    have hH5 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 5 (fun y => H (τ, y)) y := by
      have h5 : ∀ᶠ q in 𝓝 (τ, x), ContDiffAt ℝ 5 H q :=
        (hHC.of_le (WithTop.coe_le_coe.2 le_top)).eventually (by simp)
      filter_upwards [hc.eventually h5] with y hy
      exact ContDiffAt.comp y (f := fun y : ℝ => ((τ, y) : ℝ × ℝ)) hy (contDiffAt_const.prodMk contDiffAt_id)
    have hdx : ∀ᶠ y in 𝓝 x, y ∈ Icc (-X) X → ∀ j : ℕ, j ≤ 5 →
        LemmaO.dx X (stdGraph γ um up) j τ y = iteratedDeriv j (fun y => H (τ, y)) y := by
      filter_upwards [hnest, hH5] with y hy hy5 hyI j hj
      unfold LemmaO.dx
      have hEq : (fun y' => stdGraph γ um up (τ, y')) =ᶠ[𝓝[Icc (-X) X] y] fun y' => H (τ, y') := by
        rw [eventuallyEq_nhdsWithin_iff]
        filter_upwards [hy] with y' hy' hy's
        exact hy' ⟨hτ, hy's⟩
      rw [hEq.iteratedDerivWithin_eq (hEq.self_of_nhdsWithin hyI)]
      exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
        (hy5.of_le (by exact_mod_cast hj)) hyI
  · -- the equation
    have hdtEq : (fun s => stdGraph γ um up (s, x)) =ᶠ[𝓝[Icc 0 t₁] τ] fun s => H (s, x) := by
      rw [eventuallyEq_nhdsWithin_iff]
      have hc' : Tendsto (fun s : ℝ => ((s, x) : ℝ × ℝ)) (𝓝 τ) (𝓝 (τ, x)) :=
        (continuous_id.prodMk continuous_const).tendsto τ
      filter_upwards [hc'.eventually h0] with s hs hsI
      exact hs ⟨hsI, hx⟩
    have hGeq : (fun y => LemmaO.Gop X (stdGraph γ um up) τ y) =ᶠ[𝓝[Icc (-X) X] x]
        gOp (fun y => H (τ, y)) := by
      rw [eventuallyEq_nhdsWithin_iff]
      filter_upwards [hdx] with y hy hyI
      unfold LemmaO.Gop gOp LemmaO.coefA LemmaO.coefB gA gB
      rw [hy hyI 1 (by norm_num), hy hyI 2 (by norm_num), hy hyI 3 (by norm_num)]
      simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    unfold LemmaO.dt
    rw [hdtEq.derivWithin_eq (hdtEq.self_of_nhdsWithin hτ),
      hdt.differentiableAt.derivWithin (uniqueDiffOn_Icc ht₁ τ hτ), hdt.deriv,
      hGeq.derivWithin_eq (hGeq.self_of_nhdsWithin hx),
      (differentiableAt_gOp (hH5.self_of_nhds.of_le (by exact_mod_cast (by norm_num : (4 : ℕ) ≤ 5)))).derivWithin
        (uniqueDiffOn_Icc (by linarith) x hx)]
  · -- the slope
    rw [hdx.self_of_nhds hx 1 (by norm_num), iteratedDeriv_one, hslope, hval]

/-- **Lemma O1 in the standard frame.** -/
theorem graphCDF_std (hγ : IsCDF I γ) (hsub : Icc 0 t₁ ⊆ I) (ht₁ : 0 < t₁) (hX : 0 < X)
    (hJ : MonoArc (fun q => (γ q).re) (-X) X 0 t₁ um up) :
    LemmaO.GraphCDF X t₁ (stdGraph γ um up) :=
  ⟨fun _p hp => (std_local hγ hsub ht₁ hX hJ hp.1 hp.2).1,
    fun _ ht _ hx => (std_local hγ hsub ht₁ hX hJ ht hx).2.1⟩

end Std

/-! ### Cylinder units -/

section Cyl

variable {γ : ℝ × ℝ → ℂ} (C : Cyl) {ta tb : ℝ} {um up : ℝ → ℝ}

theorem stdXi_slice (τ : ℝ) :
    (fun θ => stdXi γ C ta (τ, θ)) = fun θ => xiOf C γ (ta + C.L ^ 4 * τ, θ) / C.L := by
  funext θ
  simp only [stdXi, stdCurve, xiOf, Cyl.xi, Complex.div_ofReal_re]

theorem stdEta (q : ℝ × ℝ) : (stdCurve γ C ta q).im = C.eta (γ (ta + C.L ^ 4 * q.1, q.2)) / C.L := by
  simp only [stdCurve, Cyl.eta, Complex.div_ofReal_im]

theorem pθ_stdXi (τ u : ℝ) : pθ (stdXi γ C ta) (τ, u) = pθ (xiOf C γ) (ta + C.L ^ 4 * τ, u) / C.L := by
  show deriv (fun θ => stdXi γ C ta (τ, θ)) u = _
  rw [stdXi_slice, deriv_div_const]
  rfl

theorem mem_time {τ : ℝ} (hτ : τ ∈ Icc 0 ((tb - ta) / C.L ^ 4)) : ta + C.L ^ 4 * τ ∈ Icc ta tb := by
  have hL4 : 0 < C.L ^ 4 := pow_pos C.L_pos 4
  obtain ⟨h0, h1⟩ := hτ
  rw [le_div_iff₀ hL4] at h1
  constructor <;> nlinarith

/-- A graph arc in cylinder units is a `MonoArc` of `Re γ̂` from `−X` to `X`. -/
theorem monoArc_std (hJ : GraphArc γ C ta tb um up) :
    MonoArc (stdXi γ C ta) (-C.X) C.X 0 ((tb - ta) / C.L ^ 4) (stdEnd C ta um) (stdEnd C ta up) := by
  have hL : 0 < C.L := C.L_pos
  have hmaps : MapsTo (fun τ : ℝ => ta + C.L ^ 4 * τ) (Icc 0 ((tb - ta) / C.L ^ 4)) (Icc ta tb) :=
    fun τ hτ => mem_time C hτ
  have hcont : Continuous fun τ : ℝ => ta + C.L ^ 4 * τ := by fun_prop
  refine ⟨hJ.cont_m.comp hcont.continuousOn hmaps, hJ.cont_p.comp hcont.continuousOn hmaps,
    fun τ hτ => hJ.le _ (mem_time C hτ), fun τ hτ u hu => ?_, fun τ hτ => ?_, fun τ hτ => ?_⟩
  · rw [pθ_stdXi]
    exact div_pos (hJ.pos _ (mem_time C hτ) u hu) hL
  · have := hJ.left _ (mem_time C hτ)
    show (stdCurve γ C ta (τ, um (ta + C.L ^ 4 * τ))).re = -C.X
    have e := congrFun (stdXi_slice C (γ := γ) (ta := ta) τ) (um (ta + C.L ^ 4 * τ))
    rw [show (stdCurve γ C ta (τ, um (ta + C.L ^ 4 * τ))).re = stdXi γ C ta (τ, um (ta + C.L ^ 4 * τ)) from rfl,
      e, this]
    field_simp
  · have := hJ.right _ (mem_time C hτ)
    show (stdCurve γ C ta (τ, up (ta + C.L ^ 4 * τ))).re = C.X
    have e := congrFun (stdXi_slice C (γ := γ) (ta := ta) τ) (up (ta + C.L ^ 4 * τ))
    rw [show (stdCurve γ C ta (τ, up (ta + C.L ^ 4 * τ))).re = stdXi γ C ta (τ, up (ta + C.L ^ 4 * τ)) from rfl,
      e, this]
    field_simp

theorem time_sub {I : Set ℝ} (hsub : Icc ta tb ⊆ I) :
    Icc 0 ((tb - ta) / C.L ^ 4) ⊆ {τ | ta + C.L ^ 4 * τ ∈ I} := fun _ hτ => hsub (mem_time C hτ)

end Cyl

/-- **Lemma O1** (`author_items.tex` l.131–132). -/
theorem graphGauge : graphGauge_statement := by
  intro I γ C ta tb um up hγ hsub hab hJ
  have ht₁ : 0 < (tb - ta) / C.L ^ 4 := div_pos (by linarith) (pow_pos C.L_pos 4)
  exact graphCDF_std (isCDF_stdCurve C ta hγ) (time_sub C hsub) ht₁ C.X_pos (monoArc_std C hJ)

/-- The graph function is the graph function of Def. `arc`: at `(τ, x)` in the closed cylinder,
`t = ta + L⁴τ`, it is `η(γ(t, u))/L` for the unique `u ∈ J(t)` with `ξ(γ(t, u)) = L x`. -/
theorem graphFn_spec {γ : ℝ × ℝ → ℂ} {C : Cyl} {ta tb : ℝ} {um up : ℝ → ℝ} (hJ : GraphArc γ C ta tb um up)
    {τ x : ℝ} (hτ : τ ∈ Icc 0 ((tb - ta) / C.L ^ 4)) (hx : x ∈ Icc (-C.X) C.X) :
    ∃ u ∈ Icc (um (ta + C.L ^ 4 * τ)) (up (ta + C.L ^ 4 * τ)),
      C.xi (γ (ta + C.L ^ 4 * τ, u)) = C.L * x ∧
      graphFn γ C ta um up (τ, x) = C.eta (γ (ta + C.L ^ 4 * τ, u)) / C.L ∧
      ∀ u' ∈ Icc (um (ta + C.L ^ 4 * τ)) (up (ta + C.L ^ 4 * τ)),
        C.xi (γ (ta + C.L ^ 4 * τ, u')) = C.L * x → u' = u := by
  have hM := monoArc_std C hJ
  have hL : 0 < C.L := C.L_pos
  set u := invCoord (stdXi γ C ta) (stdEnd C ta um) (stdEnd C ta up) τ x with hu
  have hmem := hM.invCoord_mem hτ hx
  have heq := hM.invCoord_eq hτ hx
  have hxi : ∀ v, stdXi γ C ta (τ, v) = C.xi (γ (ta + C.L ^ 4 * τ, v)) / C.L := fun v =>
    congrFun (stdXi_slice C τ) v
  refine ⟨u, hmem, ?_, ?_, ?_⟩
  · have := heq
    rw [hxi] at this
    show C.xi (γ (ta + C.L ^ 4 * τ, u)) = C.L * x
    rw [div_eq_iff hL.ne'] at this
    linarith
  · exact stdEta C (τ, u)
  · intro u' hu' hxu'
    apply hM.eq_invCoord hτ hx hu'
    rw [hxi, hxu']
    field_simp

/-- The slope of the graph function: `∂_x h(τ, x) = η_u / ξ_u` at `(t, u)`, `u ∈ J(t)` the parameter over `x`. -/
theorem dx_one_graphFn {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {C : Cyl} {ta tb : ℝ} {um up : ℝ → ℝ}
    (hγ : IsCDF I γ) (hsub : Icc ta tb ⊆ I) (hab : ta < tb) (hJ : GraphArc γ C ta tb um up)
    {τ x : ℝ} (hτ : τ ∈ Icc 0 ((tb - ta) / C.L ^ 4)) (hx : x ∈ Icc (-C.X) C.X) :
    LemmaO.dx C.X (graphFn γ C ta um up) 1 τ x =
      (pθ (stdCurve γ C ta) (τ, stdParam γ C ta um up (τ, x))).im /
        (pθ (stdCurve γ C ta) (τ, stdParam γ C ta um up (τ, x))).re := by
  have ht₁ : 0 < (tb - ta) / C.L ^ 4 := div_pos (by linarith) (pow_pos C.L_pos 4)
  exact (std_local (isCDF_stdCurve C ta hγ) (time_sub C hsub) ht₁ C.X_pos (monoArc_std C hJ) hτ hx).2.2

end CWFlow.Hairclip.Gauge
