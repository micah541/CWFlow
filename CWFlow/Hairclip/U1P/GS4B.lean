import CWFlow.Hairclip.U1P.GS4A

/-!
# WP-19: GS-4, the window construction (`chart_near`)

Records `writeup/lean_wp/WP19/`. Given a (GS) chart `(uₙ, θₙ)` of a curve `cₙ` that is `ε`-close to `c` in `C¹`,
a tip chart `(u, θ)` of `c` with `θ(0) = θtip`, `|ku| < 1`, `|θ − θₙ| ≤ 40ε/c₀`, `|u − uₙ| ≤ C₁·40ε/c₀ + ε`
(see `GS4A.lean` for the route and the constants).
-/

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.U1P

open CWFlow.Curve CWFlow.Hairclip Step3 U1 GraphOp Lift

theorem footF_tip (S : Shrinker) {c : ℝ → ℂ} {θtip : ℝ} (htip : (c θtip).im = 0) : footF S c 0 θtip = 0 := by
  simp [footF, Complex.inner, htip, S.Γ_zero_im]

/-- **The window construction.** -/
theorem chart_near (S : Shrinker) {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) {θtip : ℝ} (htip : (c θtip).im = 0)
    {c0 Kb C1 ρ ε : ℝ} (hc0 : 0 < c0) (hlow : ∀ θ, c0 ≤ ‖deriv c θ‖)
    (hKb : ∀ x ∈ Icc (-XS) XS, |S.k x| ≤ Kb) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hC1 : ∀ θ ∈ Icc (θtip - (300 / c0 + 1)) (θtip + (300 / c0 + 1)), ‖deriv c θ‖ ≤ C1)
    (huc : ∀ a ∈ Icc (θtip - (300 / c0 + 1)) (θtip + (300 / c0 + 1)),
      ∀ b ∈ Icc (θtip - (300 / c0 + 1)) (θtip + (300 / c0 + 1)), |a - b| ≤ ρ → ‖deriv c a - deriv c b‖ ≤ c0 / 40)
    (hε : 0 < ε) (hε1 : ε ≤ c0 / 40) (hε2 : 40 * ε / c0 ≤ ρ / 4) (hε3 : Kb * (C1 * (40 * ε / c0) + ε) ≤ 1 / 4)
    {cn : ℝ → ℂ} (hcn : Differentiable ℝ cn) (hcl : ∀ θ, ‖cn θ - c θ‖ ≤ ε ∧ ‖deriv cn θ - deriv c θ‖ ≤ ε)
    {un θn : ℝ → ℝ} (hch : IsTipChart S cn XS un θn) (h0 : θn 0 = θtip)
    (hk : ∀ x ∈ Icc (-XS) XS, |S.k x * un x| ≤ 1 / 2)
    (hd : ∀ x ∈ Icc (-XS) XS, |derivWithin un (Icc (-XS) XS) x| ≤ 1) :
    ∃ u θ : ℝ → ℝ, IsTipChart S c XS u θ ∧ θ 0 = θtip ∧ (∀ x ∈ Icc (-XS) XS, |S.k x * u x| < 1) ∧
      ∀ x ∈ Icc (-XS) XS, |θ x - θn x| ≤ 40 * ε / c0 ∧ |u x - un x| ≤ C1 * (40 * ε / c0) + ε := by
  set Ic : Set ℝ := Icc (-XS) XS with hIc
  set R : ℝ := 300 / c0 + 1 with hR
  set J : Set ℝ := Icc (θtip - R) (θtip + R) with hJ
  set δ : ℝ := 40 * ε / c0 with hδ
  have hL : (0 : ℝ) < XS := by norm_num [XS]
  have hcd : Differentiable ℝ c := hc.differentiable (by simp)
  have hδ0 : 0 < δ := by positivity
  have hθnd : DifferentiableOn ℝ θn Ic := hch.θ_contDiffOn.differentiableOn one_ne_zero
  have hund : DifferentiableOn ℝ un Ic := hch.u_contDiffOn.differentiableOn one_ne_zero
  -- (1)–(2): bounds along the chart of `cₙ`
  have hcnl : ∀ θ, c0 / 2 ≤ ‖deriv cn θ‖ := fun θ => by
    have h1 := hlow θ
    have h2 := (hcl θ).2
    have h3 := norm_sub_norm_le (deriv c θ) (deriv c θ - deriv cn θ)
    rw [sub_sub_cancel, norm_sub_rev] at h3
    linarith
  have hal : ∀ x ∈ Ic, 1 / 2 ≤ alG (S.k x) (un x) ∧ alG (S.k x) (un x) ≤ 3 / 2 := fun x hx => by
    have := abs_le.1 (hk x hx); unfold alG; constructor <;> linarith
  have hchT := fun x (hx : x ∈ Ic) => chart_T S hL hund hθnd (fun y hy => hch.graph y hy) hx
    (hcn (θn x)).hasDerivAt
  have hθ' : ∀ x ∈ Ic, |derivWithin θn Ic x| ≤ 5 / c0 := by
    intro x hx
    obtain ⟨-, -, h3⟩ := hchT x hx
    have h4 := hcnl (θn x)
    have hal' := hal x hx
    have h5 : |derivWithin θn Ic x| * (c0 / 2) ≤ 5 / 2 := by
      calc |derivWithin θn Ic x| * (c0 / 2) ≤ |derivWithin θn Ic x| * ‖deriv cn (θn x)‖ :=
            mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
        _ ≤ _ := h3
        _ ≤ 5 / 2 := by rw [abs_of_pos (by linarith)]; linarith [hd x hx]
    rw [le_div_iff₀ hc0]
    linarith [show |derivWithin θn Ic x| * c0 = 2 * (|derivWithin θn Ic x| * (c0 / 2)) by ring]
  have hX0 : ∀ x ∈ Ic, c0 / 10 ≤ |⟪deriv cn (θn x), S.T x⟫| := by
    intro x hx
    obtain ⟨h1, -, -⟩ := hchT x hx
    have h2 := hθ' x hx
    have h3 := (hal x hx).1
    have h4 : 1 / 2 ≤ |derivWithin θn Ic x| * |⟪deriv cn (θn x), S.T x⟫| := by
      rw [← abs_mul, h1, abs_of_pos (by linarith)]; exact h3
    by_contra hneg
    push_neg at hneg
    have h5 : |derivWithin θn Ic x| * |⟪deriv cn (θn x), S.T x⟫| < 5 / c0 * (c0 / 10) := by
      calc |derivWithin θn Ic x| * |⟪deriv cn (θn x), S.T x⟫| ≤ 5 / c0 * |⟪deriv cn (θn x), S.T x⟫| :=
            mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
        _ < 5 / c0 * (c0 / 10) := mul_lt_mul_of_pos_left hneg (by positivity)
    have : 5 / c0 * (c0 / 10) = 1 / 2 := by field_simp; norm_num
    linarith
  -- (3): the range of `θₙ`
  have hrange : ∀ x ∈ Ic, |θn x - θtip| ≤ 300 / c0 := by
    intro x hx
    have h0I : (0 : ℝ) ∈ Ic := ⟨by norm_num [XS], by norm_num [XS]⟩
    have h := (convex_Icc (-XS) XS).norm_image_sub_le_of_norm_derivWithin_le hθnd
      (fun y hy => by rw [Real.norm_eq_abs]; exact hθ' y hy) h0I hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, h0, sub_zero] at h
    have hx60 : |x| ≤ 60 := abs_le.2 ⟨by have := hx.1; unfold XS at this; linarith,
      by have := hx.2; unfold XS at this; linarith⟩
    calc |θn x - θtip| ≤ 5 / c0 * |x| := h
      _ ≤ 5 / c0 * 60 := mul_le_mul_of_nonneg_left hx60 (by positivity)
      _ = 300 / c0 := by ring
  have hwinJ : ∀ x ∈ Ic, ∀ θ, |θ - θn x| ≤ ρ → θ ∈ J := by
    intro x hx θ hθ
    have h1 := abs_le.1 (hrange x hx); have h2 := abs_le.1 hθ
    exact ⟨by linarith, by linarith⟩
  have hnJ : ∀ x ∈ Ic, θn x ∈ J := fun x hx => hwinJ x hx (θn x) (by simp [hρ.le])
  -- (4): the slope of `F(x, ·)` in the window
  have hslope : ∀ x ∈ Ic, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ θ, |θ - θn x| ≤ ρ →
      c0 / 40 ≤ s * ⟪deriv c θ, S.T x⟫ := by
    intro x hx
    set X0 := ⟪deriv cn (θn x), S.T x⟫
    have hX := hX0 x hx
    have hclose : ∀ θ, |θ - θn x| ≤ ρ → |⟪deriv c θ, S.T x⟫ - X0| ≤ c0 / 40 + ε := by
      intro θ hθ
      have e : ⟪deriv c θ, S.T x⟫ - X0 = ⟪(deriv c θ - deriv c (θn x)) + (deriv c (θn x) - deriv cn (θn x)),
          S.T x⟫ := by rw [← inner_sub_left]; congr 1; ring
      rw [e]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [S.norm_T, mul_one]
      refine (norm_add_le _ _).trans (add_le_add (huc θ (hwinJ x hx θ hθ) (θn x) (hnJ x hx) hθ) ?_)
      rw [norm_sub_rev]; exact (hcl _).2
    rcases lt_or_ge 0 X0 with hpos | hneg
    · refine ⟨1, Or.inl rfl, fun θ hθ => ?_⟩
      have h1 := abs_le.1 (hclose θ hθ); rw [abs_of_pos hpos] at hX
      linarith
    · refine ⟨-1, Or.inr rfl, fun θ hθ => ?_⟩
      have h1 := abs_le.1 (hclose θ hθ); rw [abs_of_nonpos hneg] at hX
      linarith
  -- (5): existence and uniqueness of the window root
  have hFd : ∀ x θ, HasDerivAt (footF S c x) ⟪deriv c θ, S.T x⟫ θ := hasDerivAt_footF S hcd
  have hFc : ∀ x, Continuous (footF S c x) := fun x => continuous_iff_continuousAt.2 fun θ => (hFd x θ).continuousAt
  have hroot : ∀ x ∈ Ic, (∃ θ ∈ Icc (θn x - δ) (θn x + δ), footF S c x θ = 0) ∧
      ∀ θ₁ θ₂, |θ₁ - θn x| ≤ ρ → |θ₂ - θn x| ≤ ρ → footF S c x θ₁ = 0 → footF S c x θ₂ = 0 → θ₁ = θ₂ := by
    intro x hx
    obtain ⟨s, hs, hsl⟩ := hslope x hx
    have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    set W := Icc (θn x - ρ) (θn x + ρ)
    have hmono : ∀ a ∈ W, ∀ b ∈ W, a ≤ b → c0 / 40 * (b - a) ≤ s * footF S c x b - s * footF S c x a := by
      refine (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv ((continuous_const.mul (hFc x)).continuousOn)
        (fun θ _ => ((hFd x θ).const_mul s).differentiableAt.differentiableWithinAt) fun θ hθ => ?_
      rw [show deriv ((fun _ => s) * footF S c x) θ = s * ⟪deriv c θ, S.T x⟫ from ((hFd x θ).const_mul s).deriv]
      have hθW := interior_subset hθ
      exact hsl θ (abs_le.2 ⟨by linarith [hθW.1], by linarith [hθW.2]⟩)
    have hFa : |footF S c x (θn x)| ≤ ε := by
      have hg : ⟪cn (θn x) - S.Γ x, S.T x⟫ = 0 := by rw [hch.graph x hx, S.inner_Psi_sub_T]
      have e : footF S c x (θn x) = ⟪c (θn x) - cn (θn x), S.T x⟫ := by
        simp only [footF]; rw [← sub_add_sub_cancel (c (θn x)) (cn (θn x)) (S.Γ x), inner_add_left, hg, add_zero]
      rw [e]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [S.norm_T, mul_one, norm_sub_rev]; exact (hcl _).1
    have hδρ : δ ≤ ρ := by linarith
    have hW1 : θn x - δ ∈ W := ⟨by linarith, by linarith⟩
    have hW2 : θn x + δ ∈ W := ⟨by linarith, by linarith⟩
    have hWc : θn x ∈ W := ⟨by linarith, by linarith⟩
    have hup := hmono _ hWc _ hW2 (by linarith)
    have hdn := hmono _ hW1 _ hWc (by linarith)
    have hcδ : c0 / 40 * δ = ε := by rw [hδ]; field_simp
    have hsF : |s * footF S c x (θn x)| ≤ ε := by
      rw [abs_mul]; rcases hs with rfl | rfl <;> simp [hFa]
    refine ⟨?_, fun θ₁ θ₂ h1 h2 hz1 hz2 => ?_⟩
    · have hcont : Continuous fun y => s * footF S c x y := continuous_const.mul (hFc x)
      have hiv := intermediate_value_Icc (f := fun y => s * footF S c x y)
        (show θn x - δ ≤ θn x + δ by linarith) hcont.continuousOn
      have h0m : (0 : ℝ) ∈ Icc (s * footF S c x (θn x - δ)) (s * footF S c x (θn x + δ)) := by
        have := abs_le.1 hsF
        constructor <;> nlinarith
      obtain ⟨θ, hθ, hθ0⟩ := hiv h0m
      exact ⟨θ, hθ, by simpa [hs0] using hθ0⟩
    · have hm1 : θ₁ ∈ W := ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩
      have hm2 : θ₂ ∈ W := ⟨by linarith [(abs_le.1 h2).1], by linarith [(abs_le.1 h2).2]⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := hmono θ₁ hm1 θ₂ hm2 hlt.le
        rw [hz1, hz2] at this; simp at this; nlinarith
      · have := hmono θ₂ hm2 θ₁ hm1 hlt.le
        rw [hz1, hz2] at this; simp at this; nlinarith
  -- (6): the root function
  set θs : ℝ → ℝ := rootIn (footF S c) θn ρ with hθs
  have hθs : ∀ x ∈ Ic, footF S c x (θs x) = 0 ∧ |θs x - θn x| ≤ δ ∧
      ∀ θ, |θ - θn x| ≤ ρ → footF S c x θ = 0 → θ = θs x := by
    intro x hx
    obtain ⟨⟨θ0, hθ0, hz0⟩, huniq⟩ := hroot x hx
    have hex : ∃ θ ∈ Icc (θn x - ρ) (θn x + ρ), footF S c x θ = 0 :=
      ⟨θ0, ⟨by linarith [hθ0.1], by linarith [hθ0.2]⟩, hz0⟩
    obtain ⟨hmem, hz⟩ := rootIn_spec hex
    have hmem' : |θs x - θn x| ≤ ρ := abs_le.2 ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have h0' : |θ0 - θn x| ≤ ρ := abs_le.2 ⟨by linarith [hθ0.1], by linarith [hθ0.2]⟩
    have he := huniq θ0 (θs x) h0' hmem' hz0 hz
    refine ⟨hz, ?_, fun θ hθ hzθ => huniq θ (θs x) hθ hmem' hzθ hz⟩
    rw [← he]; exact abs_le.2 ⟨by linarith [hθ0.1], by linarith [hθ0.2]⟩
  have hnear : ∀ x ∈ Ic, |θs x - θn x| ≤ ρ := fun x hx => (hθs x hx).2.1.trans (by linarith)
  have hslopes : ∀ x ∈ Ic, ⟪deriv c (θs x), S.T x⟫ ≠ 0 := by
    intro x hx h
    obtain ⟨s, -, hsl⟩ := hslope x hx
    have := hsl (θs x) (hnear x hx)
    rw [h, mul_zero] at this; linarith
  -- (7): regularity of the root function
  have hG : ContDiff ℝ ∞ (fun p : ℝ × ℝ => footF S c p.1 p.2) := by
    unfold footF
    exact ((hc.comp contDiff_snd).sub (S.smooth.comp contDiff_fst)).inner ℝ (S.contDiff_T.comp contDiff_fst)
  have hθnc : ContinuousOn θn Ic := hch.θ_contDiffOn.continuousOn
  have hθsC : ContDiffOn ℝ ∞ θs Ic := by
    intro x0 hx0
    have hpz : pz (fun p : ℝ × ℝ => footF S c p.1 p.2) (x0, θs x0) ≠ 0 := by
      have h1 := hasDerivAt_slice (G := fun p : ℝ × ℝ => footF S c p.1 p.2) (p := x0) (θ := θs x0)
        ((hG.contDiffAt).differentiableAt (by simp))
      rw [h1.unique (hFd x0 (θs x0))]; exact hslopes x0 hx0
    obtain ⟨φ, hφ, hφ0, hφe⟩ := exists_implicit_E (E := ℝ) isOpen_univ hG.contDiffOn (mem_univ _) hpz
    have hφc : ContinuousAt φ x0 := hφ.continuousAt
    have e1 : ∀ᶠ x in 𝓝[Ic] x0, |φ x - φ x0| < ρ / 4 := by
      have := hφc.tendsto.eventually (Metric.ball_mem_nhds (φ x0) (show 0 < ρ / 4 by linarith))
      exact eventually_nhdsWithin_of_eventually_nhds (this.mono fun x hx => by
        rw [Real.dist_eq] at hx; exact hx)
    have e2 : ∀ᶠ x in 𝓝[Ic] x0, |θn x - θn x0| < ρ / 4 := by
      have := (hθnc x0 hx0).tendsto.eventually (Metric.ball_mem_nhds (θn x0) (show 0 < ρ / 4 by linarith))
      exact this.mono fun x hx => by rw [Real.dist_eq] at hx; exact hx
    have e3 : ∀ᶠ x in 𝓝[Ic] x0, footF S c x (φ x) = 0 := by
      have := eventually_nhdsWithin_of_eventually_nhds hφe (s := Ic)
      refine this.mono fun x hx => ?_
      simp only at hx; rw [hx]; exact (hθs x0 hx0).1
    have hev : θs =ᶠ[𝓝[Ic] x0] φ := by
      filter_upwards [e1, e2, e3, self_mem_nhdsWithin] with x h1 h2 h3 hx
      have h4 := (hθs x0 hx0).2.1
      have : |φ x - θn x| ≤ ρ := by
        rw [hφ0] at h1
        have := abs_sub_le (φ x) (θs x0) (θn x)
        have := abs_sub_le (θs x0) (θn x0) (θn x)
        rw [abs_sub_comm (θn x0) (θn x)] at this
        linarith
      exact ((hθs x hx).2.2 (φ x) this h3).symm
    exact (hφ.contDiffWithinAt).congr_of_eventuallyEq hev (by rw [hφ0])
  -- (8): the graph function
  set us : ℝ → ℝ := fun x => ⟪c (θs x) - S.Γ x, S.nu x⟫ with hus
  have husC : ContDiffOn ℝ ∞ us Ic :=
    ((hc.comp_contDiffOn hθsC).sub S.smooth.contDiffOn).inner ℝ (NormalChart.Geom.contDiff_nu S).contDiffOn
  have hgraph : ∀ x ∈ Ic, c (θs x) = S.Psi x (us x) := fun x hx => eq_Psi_of_inner_T (hθs x hx).1
  -- (9)–(10): closeness and `|k u| < 1`
  have hclu : ∀ x ∈ Ic, |us x - un x| ≤ C1 * δ + ε := by
    intro x hx
    have hun : un x = ⟪cn (θn x) - S.Γ x, S.nu x⟫ := by rw [hch.graph x hx, S.inner_Psi_sub_nu]
    have e : us x - un x = ⟪(c (θs x) - c (θn x)) + (c (θn x) - cn (θn x)), S.nu x⟫ := by
      rw [hun, hus]; simp only; rw [← inner_sub_left]; congr 1; ring
    rw [e]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [S.norm_nu, mul_one]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · have h := (convex_Icc (θtip - R) (θtip + R)).norm_image_sub_le_of_norm_deriv_le
        (fun θ _ => hcd θ) hC1 (hnJ x hx) (hwinJ x hx (θs x) (hnear x hx))
      rw [Real.norm_eq_abs] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hθs x hx).2.1 ((norm_nonneg _).trans (hC1 _ (hnJ x hx))))
    · rw [norm_sub_rev]; exact (hcl _).1
  have hku : ∀ x ∈ Ic, |S.k x * us x| < 1 := by
    intro x hx
    have h1 := hk x hx
    have h2 := hclu x hx
    have hKb0 : 0 ≤ Kb := (abs_nonneg _).trans (hKb x hx)
    have e : S.k x * us x = S.k x * un x + S.k x * (us x - un x) := by ring
    rw [e]
    calc |S.k x * un x + S.k x * (us x - un x)| ≤ |S.k x * un x| + |S.k x| * |us x - un x| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 / 2 + Kb * (C1 * δ + ε) := add_le_add h1 (mul_le_mul (hKb x hx) h2 (abs_nonneg _) hKb0)
      _ < 1 := by linarith
  -- (11)–(12): the tip chart
  have hθsd : DifferentiableOn ℝ θs Ic := hθsC.differentiableOn (by simp)
  have husd : DifferentiableOn ℝ us Ic := husC.differentiableOn (by simp)
  have hderne : ∀ x ∈ Ic, derivWithin θs Ic x ≠ 0 := by
    intro x hx h
    obtain ⟨h1, -, -⟩ := chart_T S hL husd hθsd hgraph hx (hcd (θs x)).hasDerivAt
    rw [h, zero_mul] at h1
    have : 0 < alG (S.k x) (us x) := alG_pos (hku x hx)
    linarith
  have hinj : InjOn θs Ic := by
    intro a ha b hb hab
    by_contra hne
    have key : ∀ a ∈ Ic, ∀ b ∈ Ic, a < b → θs a = θs b → False := by
      intro a ha b hb hlt heq
      obtain ⟨ξ, hξ, hξ0⟩ := exists_hasDerivAt_eq_zero hlt (hθsd.continuousOn.mono (Icc_subset_Icc ha.1 hb.2))
        heq (f' := fun ξ => derivWithin θs Ic ξ) fun ξ hξ => by
          have hξI : ξ ∈ Ioo (-XS) XS := ⟨lt_of_le_of_lt ha.1 hξ.1, lt_of_lt_of_le hξ.2 hb.2⟩
          exact (hθsd ξ (Ioo_subset_Icc_self hξI)).hasDerivWithinAt.hasDerivAt
            (Icc_mem_nhds hξI.1 hξI.2)
      exact hderne ξ ⟨ha.1.trans hξ.1.le, hξ.2.le.trans hb.2⟩ hξ0
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key a ha b hb hlt hab
    · exact key b hb a ha hlt hab.symm
  have h0I : (0 : ℝ) ∈ Ic := ⟨by norm_num [XS], by norm_num [XS]⟩
  have htip0 : θs 0 = θtip :=
    ((hθs 0 h0I).2.2 θtip (by rw [h0, sub_self, abs_zero]; exact hρ.le) (footF_tip S htip)).symm
  refine ⟨us, θs, ⟨husC.of_le (by simp), hθsC.of_le (by simp), hinj, hderne, hgraph⟩, htip0, hku,
    fun x hx => ⟨(hθs x hx).2.1, hclu x hx⟩⟩

/-- info: 'CWFlow.Hairclip.U1P.chart_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chart_near

end CWFlow.Hairclip.U1P
