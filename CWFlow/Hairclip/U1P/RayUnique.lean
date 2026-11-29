import CWFlow.Hairclip.DefsChart

/-!
# WP-19d: uniqueness of the ray chart of the tip arc (U-1 (d), `U:lem:graph` ray half)

Records `writeup/lean_wp/WP19d/`. Text: `v44/U1_regularity_v44.tex:131` ("the same holds for the ray-graph height
`h = 𝓗(t, λ, ξ; y)` … under (G)"), `continuation_v44.tex:35–38` (Definition G: the arc `Γ_tip` that contains the tip
and continues along the arm is a normal graph over the `S₁` ray on `y ∈ [14, Y]`).

`S₁` self-crosses and the immersed curve may meet the line `{rayY = y}` many times, so the ray chart is unique only
as the chart **of the tip arc**: in the WP-9 form (`IsCharts`) it starts on the arm `x ∈ [0, L]` of the tip chart
(`link`) and runs in the direction of `θ` (`dir`). The proof is order-theoretic (intermediate values only):

* `ray_core`: two monotone sections `ϑ_a, ϑ_b` of `g = rayY ∘ c` over `[Y₀, Y₁]`, both starting on the arm
  `θ([0, L])`, coincide if `g < Y₁` on the arm. (If `ϑ_a(Y₀) < ϑ_b(Y₀)`, either `ϑ_b(Y₀)` is a value of `ϑ_a`, so
  `g = Y₀` forces equality, or `ϑ_a(Y₁)` lies between two arm parameters, so `g = Y₁` on the arm.)
* `rayChart_unique`: the same for two linked ray charts (`IsRayChart`), including `h`.
* `arm_rayY_lt`: the arm bound from (GS°)-type bounds: `rayY ≤ ‖Ψ(x, u)‖ ≤ ‖Γ(0)‖ + x + |u(0)| + 2x`.
-/

open Set Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.U1P

open CWFlow.Hairclip Step3

section core

variable {g θ ϑa ϑb : ℝ → ℝ} {Y₀ Y₁ L xa xb : ℝ}

theorem ray_base_not_lt (hY : Y₀ ≤ Y₁) (hac : ContinuousOn ϑa (Icc Y₀ Y₁))
    (ham : MonotoneOn ϑa (Icc Y₀ Y₁)) (hga : ∀ y ∈ Icc Y₀ Y₁, g (ϑa y) = y) (hgb0 : g (ϑb Y₀) = Y₀)
    (hθ : ContinuousOn θ (Icc 0 L)) (hxa : xa ∈ Icc 0 L) (hxb : xb ∈ Icc 0 L)
    (ha : ϑa Y₀ = θ xa) (hb : ϑb Y₀ = θ xb) (harm : ∀ x ∈ Icc 0 L, g (θ x) < Y₁) :
    ¬ ϑa Y₀ < ϑb Y₀ := by
  intro hlt
  have hY0 : Y₀ ∈ Icc Y₀ Y₁ := ⟨le_rfl, hY⟩
  have hY1 : Y₁ ∈ Icc Y₀ Y₁ := ⟨hY, le_rfl⟩
  by_cases h : ϑb Y₀ ≤ ϑa Y₁
  · obtain ⟨y, hy, hyv⟩ := intermediate_value_Icc hY hac ⟨hlt.le, h⟩
    have : y = Y₀ := by rw [← hga y hy, hyv, hgb0]
    rw [this] at hyv; exact lt_irrefl _ (hyv ▸ hlt)
  · push Not at h
    have hsub : uIcc xa xb ⊆ Icc 0 L := uIcc_subset_Icc hxa hxb
    have hmem : ϑa Y₁ ∈ uIcc (θ xa) (θ xb) := by
      rw [← ha, ← hb]
      exact Icc_subset_uIcc ⟨ham hY0 hY1 hY, h.le⟩
    obtain ⟨x, hx, hxv⟩ := intermediate_value_uIcc (hθ.mono hsub) hmem
    have := harm x (hsub hx)
    rw [hxv, hga Y₁ hY1] at this
    exact lt_irrefl _ this

/-- **Core uniqueness**: two monotone sections of `g` over `[Y₀, Y₁]` starting on the arm `θ([0, L])`, on which
`g < Y₁`, coincide. -/
theorem ray_core (hY : Y₀ ≤ Y₁) (hac : ContinuousOn ϑa (Icc Y₀ Y₁)) (hbc : ContinuousOn ϑb (Icc Y₀ Y₁))
    (ham : MonotoneOn ϑa (Icc Y₀ Y₁)) (hbm : MonotoneOn ϑb (Icc Y₀ Y₁))
    (hga : ∀ y ∈ Icc Y₀ Y₁, g (ϑa y) = y) (hgb : ∀ y ∈ Icc Y₀ Y₁, g (ϑb y) = y)
    (hθ : ContinuousOn θ (Icc 0 L)) (hxa : xa ∈ Icc 0 L) (hxb : xb ∈ Icc 0 L)
    (ha : ϑa Y₀ = θ xa) (hb : ϑb Y₀ = θ xb) (harm : ∀ x ∈ Icc 0 L, g (θ x) < Y₁) :
    ∀ y ∈ Icc Y₀ Y₁, ϑa y = ϑb y := by
  have hY0 : Y₀ ∈ Icc Y₀ Y₁ := ⟨le_rfl, hY⟩
  have hY1 : Y₁ ∈ Icc Y₀ Y₁ := ⟨hY, le_rfl⟩
  have h0 : ϑa Y₀ = ϑb Y₀ := by
    rcases lt_trichotomy (ϑa Y₀) (ϑb Y₀) with h | h | h
    · exact absurd h (ray_base_not_lt hY hac ham hga (hgb Y₀ hY0) hθ hxa hxb ha hb harm)
    · exact h
    · exact absurd h (ray_base_not_lt hY hbc hbm hgb (hga Y₀ hY0) hθ hxb hxa hb ha harm)
  -- a value of one section below the top of the other is a value of the other, at the same `y`
  have key : ∀ {p q : ℝ → ℝ}, ContinuousOn p (Icc Y₀ Y₁) → MonotoneOn q (Icc Y₀ Y₁) →
      (∀ y ∈ Icc Y₀ Y₁, g (p y) = y) → (∀ y ∈ Icc Y₀ Y₁, g (q y) = y) → p Y₀ = q Y₀ →
      ∀ y ∈ Icc Y₀ Y₁, q y ≤ p Y₁ → q y = p y := by
    intro p q hpc hqm hgp hgq hpq y hy hle
    have hlo : p Y₀ ≤ q y := hpq ▸ hqm hY0 hy hy.1
    obtain ⟨y', hy', hv⟩ := intermediate_value_Icc hY hpc ⟨hlo, hle⟩
    have : y' = y := by rw [← hgp y' hy', hv, hgq y hy]
    rw [← hv, this]
  intro y hy
  by_cases hle : ϑb y ≤ ϑa Y₁
  · exact (key hac hbm hga hgb h0 y hy hle).symm
  · push Not at hle
    have h1 : ϑa Y₁ ≤ ϑb Y₁ := hle.le.trans (hbm hy hY1 hy.2)
    have e := key hbc ham hgb hga h0.symm Y₁ hY1 h1
    have := hbm hy hY1 hy.2
    linarith

end core

/-- `rayY z ≤ ‖z‖` (`‖e^{iθ_∞}‖ = 1`). -/
theorem rayY_le_norm (S : Shrinker) (z : ℂ) : S.rayY z ≤ ‖z‖ := by
  have := Complex.re_le_norm (conj S.rayDir * z)
  simpa [Shrinker.rayY, norm_mul, Complex.norm_conj, S.norm_rayDir] using this

/-- The ray chart of the tip arc, in the witness form of `IsCharts` (`HandOff.lean`), on a general arm `[0, L]`. -/
structure LinkedRay (S : Shrinker) (c : ℝ → ℂ) (L Y₀ Y₁ : ℝ) (θ h ϑ : ℝ → ℝ) : Prop where
  ray : IsRayChart S c Y₀ Y₁ h ϑ
  link : ∃ x₀ ∈ Icc (0 : ℝ) L, ϑ Y₀ = θ x₀
  dir : 0 ≤ (θ L - θ 0) * (ϑ Y₁ - ϑ Y₀)

/-- `g(ϑ(y)) = y` for a ray chart, `g = rayY ∘ c`. -/
theorem rayY_eq_of_ray {S : Shrinker} {c : ℝ → ℂ} {Y₀ Y₁ : ℝ} {h ϑ : ℝ → ℝ}
    (hr : IsRayChart S c Y₀ Y₁ h ϑ) : ∀ y ∈ Icc Y₀ Y₁, S.rayY (c (ϑ y)) = y := fun y hy => by
  rw [hr.graph y hy, S.rayY_rayPt S.norm_rayDir]

/-- **Ray-chart uniqueness** (`U:lem:graph`, ray half): two linked ray charts of the tip arc on `[Y₀, Y₁]` coincide
(`ϑ` and `h`), provided `rayY < Y₁` on the arm. -/
theorem rayChart_unique (S : Shrinker) {c : ℝ → ℂ} {L Y₀ Y₁ : ℝ} (hL : 0 < L) (hY : Y₀ < Y₁)
    {u θ h₁ ϑ₁ h₂ ϑ₂ : ℝ → ℝ} (htip : IsTipChart S c L u θ)
    (harm : ∀ x ∈ Icc (0 : ℝ) L, S.rayY (c (θ x)) < Y₁)
    (h1 : LinkedRay S c L Y₀ Y₁ θ h₁ ϑ₁) (h2 : LinkedRay S c L Y₀ Y₁ θ h₂ ϑ₂) :
    ∀ y ∈ Icc Y₀ Y₁, ϑ₁ y = ϑ₂ y ∧ h₁ y = h₂ y := by
  have hsub : Icc (0 : ℝ) L ⊆ Icc (-L) L := Icc_subset_Icc_left (by linarith)
  have hθc : ContinuousOn θ (Icc 0 L) := (htip.θ_contDiffOn.continuousOn).mono hsub
  have hθi : InjOn θ (Icc 0 L) := htip.θ_injOn.mono hsub
  have hne : θ 0 ≠ θ L := fun e => by
    have := hθi ⟨le_rfl, hL.le⟩ ⟨hL.le, le_rfl⟩ e; linarith
  have hc1 : ContinuousOn ϑ₁ (Icc Y₀ Y₁) := h1.ray.ϑ_contDiffOn.continuousOn
  have hc2 : ContinuousOn ϑ₂ (Icc Y₀ Y₁) := h2.ray.ϑ_contDiffOn.continuousOn
  have hne1 : ϑ₁ Y₀ ≠ ϑ₁ Y₁ := fun e => by
    have := h1.ray.ϑ_injOn ⟨le_rfl, hY.le⟩ ⟨hY.le, le_rfl⟩ e; linarith
  have hne2 : ϑ₂ Y₀ ≠ ϑ₂ Y₁ := fun e => by
    have := h2.ray.ϑ_injOn ⟨le_rfl, hY.le⟩ ⟨hY.le, le_rfl⟩ e; linarith
  obtain ⟨xa, hxa, ha⟩ := h1.link
  obtain ⟨xb, hxb, hb⟩ := h2.link
  have hg1 := rayY_eq_of_ray h1.ray
  have hg2 := rayY_eq_of_ray h2.ray
  have hϑ : ∀ y ∈ Icc Y₀ Y₁, ϑ₁ y = ϑ₂ y := by
    rcases lt_or_gt_of_ne hne with hθlt | hθlt
    · -- `θ` increasing: both sections increasing
      have m1 : ϑ₁ Y₀ ≤ ϑ₁ Y₁ := by nlinarith [h1.dir]
      have m2 : ϑ₂ Y₀ ≤ ϑ₂ Y₁ := by nlinarith [h2.dir]
      exact ray_core (g := fun z => S.rayY (c z)) hY.le hc1 hc2
        (hc1.strictMonoOn_of_injOn_Icc hY.le m1 h1.ray.ϑ_injOn).monotoneOn
        (hc2.strictMonoOn_of_injOn_Icc hY.le m2 h2.ray.ϑ_injOn).monotoneOn hg1 hg2 hθc hxa hxb ha hb harm
    · -- `θ` decreasing: reflect the parameter
      have m1 : ϑ₁ Y₁ ≤ ϑ₁ Y₀ := by nlinarith [h1.dir]
      have m2 : ϑ₂ Y₁ ≤ ϑ₂ Y₀ := by nlinarith [h2.dir]
      have a1 := (hc1.strictAntiOn_of_injOn_Icc hY.le m1 h1.ray.ϑ_injOn).antitoneOn
      have a2 := (hc2.strictAntiOn_of_injOn_Icc hY.le m2 h2.ray.ϑ_injOn).antitoneOn
      have e := ray_core (g := fun z => S.rayY (c (-z))) (θ := fun x => -θ x)
        (ϑa := fun y => -ϑ₁ y) (ϑb := fun y => -ϑ₂ y) hY.le hc1.neg hc2.neg
        (fun x hx y hy hxy => neg_le_neg (a1 hx hy hxy)) (fun x hx y hy hxy => neg_le_neg (a2 hx hy hxy))
        (fun y hy => by simp only [neg_neg]; exact hg1 y hy) (fun y hy => by simp only [neg_neg]; exact hg2 y hy)
        hθc.neg hxa hxb (by simp [ha]) (by simp [hb]) (fun x hx => by simp only [neg_neg]; exact harm x hx)
      exact fun y hy => neg_inj.1 (e y hy)
  intro y hy
  refine ⟨hϑ y hy, ?_⟩
  have e1 := h1.ray.graph y hy
  have e2 := h2.ray.graph y hy
  rw [hϑ y hy, e2] at e1
  have := congrArg S.rayH e1
  rwa [S.rayH_rayPt S.norm_rayDir, S.rayH_rayPt S.norm_rayDir, eq_comm] at this

/-- **The arm bound.** For a tip chart with `|k(0)u(0)| < 1`, `|u′| ≤ 2`, `k(0) ≥ 3/2`, `‖S₁(0)‖ ≤ 3`:
`rayY(c(θ x)) ≤ 4 + 3x < Y₁` on `[0, L]` when `4 + 3L < Y₁`. -/
theorem arm_rayY_lt (S : Shrinker) {c : ℝ → ℂ} {L Y₁ : ℝ} (hL : 0 < L) {u θ : ℝ → ℝ}
    (htip : IsTipChart S c L u θ) (hk : |S.k 0 * u 0| < 1) (hk0 : 3 / 2 ≤ S.k 0)
    (hu' : ∀ x ∈ Icc (-L) L, |derivWithin u (Icc (-L) L) x| ≤ 2) (hD : ‖S.Γ 0‖ ≤ 3)
    (hLY : 4 + 3 * L < Y₁) : ∀ x ∈ Icc (0 : ℝ) L, S.rayY (c (θ x)) < Y₁ := by
  intro x hx
  have hxL : x ∈ Icc (-L) L := ⟨by linarith [hx.1], hx.2⟩
  have h0L : (0 : ℝ) ∈ Icc (-L) L := ⟨by linarith, hL.le⟩
  -- `|u(0)| < 2/3`
  have hu0 : |u 0| ≤ 1 := by
    have h1 : |S.k 0| * |u 0| < 1 := by rwa [← abs_mul]
    have h2 : (3 / 2 : ℝ) ≤ |S.k 0| := hk0.trans (le_abs_self _)
    nlinarith [abs_nonneg (u 0)]
  -- `|u(x) − u(0)| ≤ 2x`
  have hux : ‖u x - u 0‖ ≤ 2 * ‖x - 0‖ :=
    (convex_Icc (-L) L).norm_image_sub_le_of_norm_derivWithin_le
      (htip.u_contDiffOn.differentiableOn (by norm_num)) (fun y hy => by
        rw [Real.norm_eq_abs]; exact hu' y hy) h0L hxL
  -- `‖Γ(x) − Γ(0)‖ ≤ x`
  have hΓx : ‖S.Γ x - S.Γ 0‖ ≤ 1 * ‖x - 0‖ :=
    convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun y _ => S.differentiable_Γ y) (fun y _ => (S.unit y).le) (mem_univ _) (mem_univ _)
  simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1] at hux hΓx
  have hP : ‖S.Psi x (u x)‖ ≤ ‖S.Γ x‖ + |u x| := by
    unfold Shrinker.Psi
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, S.norm_nu, mul_one]
  have hΓ : ‖S.Γ x‖ ≤ ‖S.Γ 0‖ + x := by
    have := norm_le_insert' (S.Γ x) (S.Γ 0); linarith
  have hux' : |u x| ≤ |u 0| + 2 * x := by
    have := abs_sub_abs_le_abs_sub (u x) (u 0); linarith
  calc S.rayY (c (θ x)) ≤ ‖c (θ x)‖ := rayY_le_norm S _
    _ = ‖S.Psi x (u x)‖ := by rw [htip.graph x hxL]
    _ < Y₁ := by linarith [hx.2]

/-- info: 'CWFlow.Hairclip.U1P.ray_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ray_core

/-- info: 'CWFlow.Hairclip.U1P.rayChart_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rayChart_unique

/-- info: 'CWFlow.Hairclip.U1P.arm_rayY_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms arm_rayY_lt

end CWFlow.Hairclip.U1P
