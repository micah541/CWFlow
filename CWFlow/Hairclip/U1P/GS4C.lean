import CWFlow.Hairclip.U1P.GS4B

/-!
# WP-19: GS-4 for one limit curve (`gs_limit_curve`)

Records `writeup/lean_wp/WP19/`. All charts of `c` given by `chart_near` (for every admissible `n` and `ε`) coincide
by WP-8 `tipChart_unique`; this replaces Arzelà–Ascoli and gives `uₙ → u`, `θₙ → θ` pointwise, and, through the
formula `u′ = (1 − ku)⟨c′(θ), ν⟩/⟨c′(θ), T⟩` (`uprime_eq`, the `C¹` closeness), `uₙ′ → u′`; the non-strict (GS)
bounds `|ku| ≤ ½`, `|u′| ≤ 1` pass to the limit.
-/

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.U1P

open CWFlow.Curve CWFlow.Hairclip Step3 U1 GraphOp Lift

/-- `u′ = (1 − ku)⟨c′(θ), ν⟩/⟨c′(θ), T⟩` along a tip chart with `|ku| < 1`. -/
theorem uprime_eq (S : Shrinker) {c : ℝ → ℂ} {u θ : ℝ → ℝ} (hch : IsTipChart S c XS u θ) {x : ℝ}
    (hx : x ∈ Icc (-XS) XS) (hku : |S.k x * u x| < 1) {c' : ℂ} (hc : HasDerivAt c c' (θ x)) :
    ⟪c', S.T x⟫ ≠ 0 ∧ derivWithin u (Icc (-XS) XS) x = alG (S.k x) (u x) * ⟪c', S.nu x⟫ / ⟪c', S.T x⟫ := by
  have hL : (0 : ℝ) < XS := by norm_num [XS]
  obtain ⟨h1, h2, -⟩ := chart_T S hL (hch.u_contDiffOn.differentiableOn one_ne_zero)
    (hch.θ_contDiffOn.differentiableOn one_ne_zero) (fun y hy => hch.graph y hy) hx hc
  have hal : 0 < alG (S.k x) (u x) := alG_pos hku
  have hT : ⟪c', S.T x⟫ ≠ 0 := fun h => by rw [h, mul_zero] at h1; linarith
  refine ⟨hT, ?_⟩
  rw [← h2, ← h1]; field_simp

/-- **GS-4 for one limit curve.** -/
theorem gs_limit_curve (S : Shrinker) {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c)
    (hper : ∀ θ, c (θ + 2 * Real.pi) = c θ) (hreg : ∀ θ, deriv c θ ≠ 0) {θtip : ℝ} (htip : (c θtip).im = 0)
    {cs : ℕ → ℝ → ℂ}
    (hconv : ∀ ε > 0, ∀ᶠ n in atTop, Differentiable ℝ (cs n) ∧
      ∀ θ, ‖cs n θ - c θ‖ ≤ ε ∧ ‖deriv (cs n) θ - deriv c θ‖ ≤ ε)
    (hGS : ∀ n, GS S (cs n) θtip) : GS S c θtip := by
  set Ic : Set ℝ := Icc (-XS) XS with hIc
  have hcd : Differentiable ℝ c := hc.differentiable (by simp)
  have hdc : Continuous (deriv c) := hc.continuous_deriv (by simp)
  obtain ⟨c0, hc0, hlow⟩ := exists_lower_bound_deriv hc hper hreg
  obtain ⟨Kb, hKb⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((NormalChart.contDiff_k S).continuous.continuousOn (s := Ic))
  have hKb' : ∀ x ∈ Ic, |S.k x| ≤ Kb := fun x hx => by simpa [Real.norm_eq_abs] using hKb x hx
  set R : ℝ := 300 / c0 + 1 with hR
  set J : Set ℝ := Icc (θtip - R) (θtip + R) with hJ
  have hR0 : 0 < R := by positivity
  have hθJ : θtip ∈ J := ⟨by linarith, by linarith⟩
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn ((continuous_norm.comp hdc).continuousOn (s := J))
  have hC1' : ∀ θ ∈ J, ‖deriv c θ‖ ≤ C1 := fun θ hθ => by simpa using hC1 θ hθ
  have hC10 : 0 ≤ C1 := (norm_nonneg _).trans (hC1' θtip hθJ)
  have hKb0 : 0 ≤ Kb := (abs_nonneg _).trans (hKb' 0 ⟨by norm_num [XS], by norm_num [XS]⟩)
  obtain ⟨δ0, hδ0, huc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hdc.continuousOn (s := J)) (c0 / 40) (by positivity)
  set ρ : ℝ := min (δ0 / 2) 1 with hρ
  have hρ0 : 0 < ρ := lt_min (by linarith) one_pos
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  have huc' : ∀ a ∈ J, ∀ b ∈ J, |a - b| ≤ ρ → ‖deriv c a - deriv c b‖ ≤ c0 / 40 := fun a ha b hb hab => by
    have h := huc a ha b hb (by rw [Real.dist_eq]; linarith [min_le_left (δ0 / 2) 1])
    rw [dist_eq_norm] at h; exact h.le
  set A : ℝ := (C1 + 1) * (40 / c0) + 1 with hA
  have hA0 : 0 < A := by positivity
  set ε0 : ℝ := min (c0 / 40) (min (c0 * ρ / 160) (1 / (4 * (Kb + 1) * A))) with hε0
  have hε0p : 0 < ε0 := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  -- admissibility of `ε ≤ ε₀`
  have hadm : ∀ ε, 0 < ε → ε ≤ ε0 → ε ≤ c0 / 40 ∧ 40 * ε / c0 ≤ ρ / 4 ∧
      Kb * (C1 * (40 * ε / c0) + ε) ≤ 1 / 4 := by
    intro ε hε hεle
    have e1 : ε ≤ c0 / 40 := hεle.trans (min_le_left _ _)
    have e2 : ε ≤ c0 * ρ / 160 := hεle.trans ((min_le_right _ _).trans (min_le_left _ _))
    have e3 : ε ≤ 1 / (4 * (Kb + 1) * A) := hεle.trans ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨e1, ?_, ?_⟩
    · rw [div_le_iff₀ hc0]; nlinarith
    · have h1 : C1 * (40 * ε / c0) + ε ≤ A * ε := by
        have : C1 * (40 * ε / c0) = C1 * (40 / c0) * ε := by ring
        rw [this, hA]; nlinarith [mul_nonneg (show (0 : ℝ) ≤ 40 / c0 by positivity) hε.le]
      have h2 : (Kb + 1) * (A * ε) ≤ 1 / 4 := by
        rw [le_div_iff₀ (by positivity)] at e3; nlinarith
      calc Kb * (C1 * (40 * ε / c0) + ε) ≤ (Kb + 1) * (A * ε) :=
            mul_le_mul (by linarith) h1 (by positivity) (by linarith)
        _ ≤ 1 / 4 := h2
  choose un θn hch using hGS
  -- the chart from an admissible `n`
  have hnear : ∀ ε, 0 < ε → ε ≤ ε0 → ∀ n, (Differentiable ℝ (cs n) ∧
      ∀ θ, ‖cs n θ - c θ‖ ≤ ε ∧ ‖deriv (cs n) θ - deriv c θ‖ ≤ ε) →
      ∃ u θ : ℝ → ℝ, IsTipChart S c XS u θ ∧ θ 0 = θtip ∧ (∀ x ∈ Ic, |S.k x * u x| < 1) ∧
        ∀ x ∈ Ic, |θ x - θn n x| ≤ 40 * ε / c0 ∧ |u x - un n x| ≤ C1 * (40 * ε / c0) + ε := by
    intro ε hε hεle n hn
    obtain ⟨e1, e2, e3⟩ := hadm ε hε hεle
    obtain ⟨h1, h2, h3, h4⟩ := hch n
    exact chart_near S hc htip hc0 hlow hKb' hρ0 hρ1 hC1' huc' hε e1 e2 e3 hn.1 hn.2 h1 h2 h3 h4
  obtain ⟨N, hN⟩ := (hconv ε0 hε0p).exists
  obtain ⟨us, θs, hchs, h0s, hkus, -⟩ := hnear ε0 hε0p le_rfl N hN
  have hclose : ∀ ε, 0 < ε → ε ≤ ε0 → ∀ᶠ n in atTop, ∀ x ∈ Ic,
      |θs x - θn n x| ≤ 40 * ε / c0 ∧ |us x - un n x| ≤ C1 * (40 * ε / c0) + ε := by
    intro ε hε hεle
    filter_upwards [hconv ε hε] with n hn
    obtain ⟨u', θ', hch', h0', -, hb⟩ := hnear ε hε hεle n hn
    intro x hx
    obtain ⟨eθ, eu⟩ := tipChart_unique S c XS us θs u' θ' hchs hch' (h0s.trans h0'.symm) hkus x hx
    rw [eθ, eu]; exact hb x hx
  -- pointwise limits
  have hsmall : ∀ η > 0, ∃ ε, 0 < ε ∧ ε ≤ ε0 ∧ 40 * ε / c0 < η ∧ C1 * (40 * ε / c0) + ε < η := by
    intro η hη
    set e := min ε0 (η / (2 * A)) with he
    have he0 : 0 < e := lt_min hε0p (by positivity)
    have hle : e ≤ η / (2 * A) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at hle
    set p := 40 / c0 * e with hp
    have hp0 : 0 ≤ p := by positivity
    have hC1p : 0 ≤ C1 * p := mul_nonneg hC10 hp0
    have hAe : A * e = C1 * p + p + e := by rw [hA, hp]; ring
    have h40 : 40 * e / c0 = p := by rw [hp]; ring
    refine ⟨e, he0, min_le_left _ _, ?_, ?_⟩
    · rw [h40]; nlinarith
    · rw [h40]; nlinarith
  have hulim : ∀ x ∈ Ic, Tendsto (fun n => un n x) atTop (𝓝 (us x)) := by
    intro x hx
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨ε, hε, hεle, -, h2⟩ := hsmall η hη
    filter_upwards [hclose ε hε hεle] with n hn
    rw [Real.dist_eq, abs_sub_comm]; exact lt_of_le_of_lt (hn x hx).2 h2
  have hθlim : ∀ x ∈ Ic, Tendsto (fun n => θn n x) atTop (𝓝 (θs x)) := by
    intro x hx
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨ε, hε, hεle, h1, -⟩ := hsmall η hη
    filter_upwards [hclose ε hε hεle] with n hn
    rw [Real.dist_eq, abs_sub_comm]; exact lt_of_le_of_lt (hn x hx).1 h1
  have hdlim : ∀ x ∈ Ic, Tendsto (fun n => deriv (cs n) (θn n x)) atTop (𝓝 (deriv c (θs x))) := by
    intro x hx
    have h1 : Tendsto (fun n => deriv c (θn n x)) atTop (𝓝 (deriv c (θs x))) :=
      (hdc.tendsto _).comp (hθlim x hx)
    have h2 : Tendsto (fun n => deriv (cs n) (θn n x) - deriv c (θn n x)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      filter_upwards [hconv (η / 2) (by positivity)] with n hn
      rw [dist_zero_right]; exact lt_of_le_of_lt (hn.2 _).2 (by linarith)
    simpa using h2.add h1
  refine ⟨us, θs, hchs, h0s, fun x hx => ?_, fun x hx => ?_⟩
  · exact le_of_tendsto ((continuous_abs.tendsto _).comp ((hulim x hx).const_mul (S.k x)))
      (Eventually.of_forall fun n => (hch n).2.2.1 x hx)
  · obtain ⟨hT, hform⟩ := uprime_eq S hchs hx (hkus x hx) (hcd (θs x)).hasDerivAt
    have hal : Tendsto (fun n => alG (S.k x) (un n x)) atTop (𝓝 (alG (S.k x) (us x))) := by
      unfold alG; exact tendsto_const_nhds.sub ((hulim x hx).const_mul _)
    have hin : ∀ v : ℂ, Tendsto (fun n => ⟪deriv (cs n) (θn n x), v⟫) atTop (𝓝 ⟪deriv c (θs x), v⟫) :=
      fun v => (hdlim x hx).inner tendsto_const_nhds
    have hlim : Tendsto (fun n => alG (S.k x) (un n x) * ⟪deriv (cs n) (θn n x), S.nu x⟫ /
        ⟪deriv (cs n) (θn n x), S.T x⟫) atTop (𝓝 (derivWithin us Ic x)) := by
      rw [hform]; exact (hal.mul (hin _)).div (hin _) hT
    have hev : ∀ᶠ n in atTop, |alG (S.k x) (un n x) * ⟪deriv (cs n) (θn n x), S.nu x⟫ /
        ⟪deriv (cs n) (θn n x), S.T x⟫| ≤ 1 := by
      filter_upwards [hconv ε0 hε0p] with n hn
      have hku : |S.k x * un n x| < 1 := lt_of_le_of_lt ((hch n).2.2.1 x hx) (by norm_num)
      rw [← (uprime_eq S (hch n).1 hx hku (hn.1 (θn n x)).hasDerivAt).2]
      exact (hch n).2.2.2 x hx
    exact le_of_tendsto ((continuous_abs.tendsto _).comp hlim) hev

/-- info: 'CWFlow.Hairclip.U1P.gs_limit_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gs_limit_curve

end CWFlow.Hairclip.U1P
