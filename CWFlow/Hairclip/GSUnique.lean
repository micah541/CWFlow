import CWFlow.Hairclip.GSUniqueStatement

/-!
# WP-8: proof that the tip chart is unique

Proof of `Step3.tipChart_unique_statement` (`GSUniqueStatement.lean`).

1. Frenet: `T′ = k ν` for the unit-speed curve `S` (`Shrinker.hasDerivAt_T`).
2. For fixed `z`, `g(s) = ⟨z − S(s), T(s)⟩` has `g′ = −1 + k⟨z − S, ν⟩`
   (identity Y9c of `fix14_interface/C1_sym.py`, used in `GS_lemma_v44.tex:59`).
3. Local injectivity of `Ψ` in the first variable where `k n ≠ 1`: if `Ψ(x, n) = Ψ(x′, n′) = z` then `g(x) = g(x′) = 0`,
   and Rolle gives `s` between with `k(s)⟨z − S(s), ν(s)⟩ = 1`, impossible near `(x₀, n₀)` by continuity
   (`Shrinker.Psi_locInj`).
4. The set where the two parameter maps agree contains `0`, is closed, and is open at interior points (step 3 and the
   intermediate value theorem for the injective map `θ₂`); continuous induction on `[0, X]` and on `[−X, 0]`.
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip

open CWFlow.Curve

namespace Shrinker

variable (S : Shrinker)

theorem deriv_ne_zero (x : ℝ) : deriv S.Γ x ≠ 0 := fun h => by
  have := S.unit x
  rw [h, norm_zero] at this
  exact zero_ne_one this

theorem continuous_k : Continuous S.k := (contDiff_curv S.smooth S.deriv_ne_zero).continuous

theorem continuous_Γ : Continuous S.Γ := S.smooth.continuous

theorem continuous_T : Continuous S.T := S.contDiff_T.continuous

theorem continuous_nu : Continuous S.nu := continuous_const.mul S.continuous_T

/-- Frenet: `T′ = k ν`. -/
theorem hasDerivAt_T (x : ℝ) : HasDerivAt S.T ((S.k x : ℂ) * S.nu x) x := by
  have h := hasDerivAt_unitTangent S.smooth S.deriv_ne_zero x
  have hf : (fun y => deriv S.Γ y / ((‖deriv S.Γ y‖ : ℝ) : ℂ)) = S.T := by
    funext y; simp [T, S.unit y]
  rw [hf] at h
  refine h.congr_deriv ?_
  simp only [S.unit x, Complex.ofReal_one, div_one, mul_one, k, nu, T]
  ring

theorem inner_nu_nu (x : ℝ) : inner ℝ (S.nu x) (S.nu x) = 1 := by
  rw [real_inner_self_eq_norm_sq, S.norm_nu]; norm_num

theorem inner_T_T (x : ℝ) : inner ℝ (S.T x) (S.T x) = 1 := by
  rw [real_inner_self_eq_norm_sq, S.norm_T]; norm_num

theorem inner_nu_T (x : ℝ) : inner ℝ (S.nu x) (S.T x) = 0 := by
  simp only [nu, Complex.inner, map_mul, Complex.conj_I, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
  ring

/-- `Ψ(x, n) − S(x) = n ν(x)`. -/
theorem Psi_sub (x n : ℝ) : S.Psi x n - S.Γ x = n • S.nu x := by
  simp [Psi, Complex.real_smul]

/-- `⟨Ψ(x, n) − S(x), T(x)⟩ = 0`. -/
theorem inner_Psi_sub_T (x n : ℝ) : inner ℝ (S.Psi x n - S.Γ x) (S.T x) = 0 := by
  rw [Psi_sub, inner_smul_left, inner_nu_T]; simp

/-- `⟨Ψ(x, n) − S(x), ν(x)⟩ = n`. -/
theorem inner_Psi_sub_nu (x n : ℝ) : inner ℝ (S.Psi x n - S.Γ x) (S.nu x) = n := by
  rw [Psi_sub, inner_smul_left, inner_nu_nu]; simp

/-- `Ψ(x, ·)` is injective. -/
theorem Psi_right_inj {x n n' : ℝ} (h : S.Psi x n = S.Psi x n') : n = n' := by
  have h1 := S.inner_Psi_sub_nu x n
  rw [h, S.inner_Psi_sub_nu] at h1
  exact h1.symm

/-- `g(s) = ⟨z − S(s), T(s)⟩` has derivative `−1 + k(s)⟨z − S(s), ν(s)⟩`. -/
theorem hasDerivAt_foot (z : ℂ) (s : ℝ) :
    HasDerivAt (fun t => inner ℝ (z - S.Γ t) (S.T t))
      (-1 + S.k s * inner ℝ (z - S.Γ s) (S.nu s)) s := by
  have hf : HasDerivAt (fun t => z - S.Γ t) (-S.T s) s :=
    (S.differentiable_Γ s).hasDerivAt.const_sub z
  have h := HasDerivAt.inner ℝ hf (S.hasDerivAt_T s)
  refine h.congr_deriv ?_
  rw [← Complex.real_smul, inner_smul_right, inner_neg_left, S.inner_T_T]
  ring

/-- Local injectivity of `Ψ` in its first variable at a point with `k(x₀) n₀ ≠ 1`. -/
theorem Psi_locInj {x₀ n₀ : ℝ} (h : S.k x₀ * n₀ ≠ 1) :
    ∃ δ > 0, ∀ x x' n n' : ℝ, |x - x₀| < δ → |x' - x₀| < δ → ‖S.Psi x n - S.Psi x₀ n₀‖ < δ →
      S.Psi x n = S.Psi x' n' → x = x' := by
  set F : ℝ × ℂ → ℝ := fun y => S.k y.1 * inner ℝ (y.2 - S.Γ y.1) (S.nu y.1) with hF
  have hcont : Continuous F :=
    (S.continuous_k.comp continuous_fst).mul
      ((continuous_snd.sub (S.continuous_Γ.comp continuous_fst)).inner (S.continuous_nu.comp continuous_fst))
  have h0 : F (x₀, S.Psi x₀ n₀) ≠ 1 := by
    show S.k x₀ * inner ℝ (S.Psi x₀ n₀ - S.Γ x₀) (S.nu x₀) ≠ 1
    rw [S.inner_Psi_sub_nu]
    exact h
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.mp (hcont.continuousAt.eventually_ne h0)
  refine ⟨δ, hδ, ?_⟩
  -- the core: no two distinct feet `a < b` near `x₀`
  have core : ∀ a b : ℝ, ∀ z : ℂ, |a - x₀| < δ → |b - x₀| < δ → ‖z - S.Psi x₀ n₀‖ < δ →
      inner ℝ (z - S.Γ a) (S.T a) = 0 → inner ℝ (z - S.Γ b) (S.T b) = 0 → ¬ a < b := by
    intro a b z ha hb hz ga gb hab
    have hc : ContinuousOn (fun t => inner ℝ (z - S.Γ t) (S.T t)) (Icc a b) :=
      ((continuous_const.sub S.continuous_Γ).inner S.continuous_T).continuousOn
    obtain ⟨s, hs, hs0⟩ := exists_hasDerivAt_eq_zero hab hc (ga.trans gb.symm)
      (fun t _ => S.hasDerivAt_foot z t)
    have hsδ : |s - x₀| < δ := by
      rw [abs_lt] at ha hb ⊢
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hd : dist (s, z) (x₀, S.Psi x₀ n₀) < δ := by
      rw [Prod.dist_eq]
      exact max_lt (by simpa [Real.dist_eq] using hsδ) (by simpa [dist_eq_norm] using hz)
    have := H hd
    apply this
    simp only [hF]
    linarith
  intro x x' n n' hx hx' hz hΨ
  have gx : inner ℝ (S.Psi x n - S.Γ x) (S.T x) = 0 := S.inner_Psi_sub_T x n
  have gx' : inner ℝ (S.Psi x n - S.Γ x') (S.T x') = 0 := by rw [hΨ]; exact S.inner_Psi_sub_T x' n'
  rcases lt_trichotomy x x' with hlt | heq | hgt
  · exact absurd hlt (core x x' _ hx hx' hz gx gx')
  · exact heq
  · exact absurd hgt (core x' x _ hx' hx hz gx' gx)

/-- `x ↦ Ψ(x, u(x))` is continuous at an interior point of the interval where `u` is continuous. -/
theorem continuousAt_Psi_graph {u : ℝ → ℝ} {x₀ : ℝ} (hu : ContinuousAt u x₀) :
    ContinuousAt (fun x => S.Psi x (u x)) x₀ := by
  unfold Psi
  exact S.continuous_Γ.continuousAt.add
    ((Complex.continuous_ofReal.continuousAt.comp hu).mul S.continuous_nu.continuousAt)

end Shrinker

namespace Step3

/-- Openness: at an interior point where two tip charts have the same parameter, they have the same parameter
nearby. -/
theorem IsTipChart.eventually_eq {S : Shrinker} {c : ℝ → ℂ} {X : ℝ} {u₁ θ₁ u₂ θ₂ : ℝ → ℝ}
    (h₁ : IsTipChart S c X u₁ θ₁) (h₂ : IsTipChart S c X u₂ θ₂) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (-X) X)
    (heq : θ₁ x₀ = θ₂ x₀) (hk : |S.k x₀ * u₁ x₀| < 1) : {x | θ₁ x = θ₂ x} ∈ 𝓝 x₀ := by
  have hI : Icc (-X) X ∈ 𝓝 x₀ := Icc_mem_nhds hx₀.1 hx₀.2
  have hx₀I : x₀ ∈ Icc (-X) X := Ioo_subset_Icc_self hx₀
  have hu₁ : ContinuousAt u₁ x₀ := h₁.u_contDiffOn.continuousOn.continuousAt hI
  have hθ₁ : ContinuousAt θ₁ x₀ := h₁.θ_contDiffOn.continuousOn.continuousAt hI
  have hθ₂c : ContinuousOn θ₂ (Icc (-X) X) := h₂.θ_contDiffOn.continuousOn
  -- local injectivity radius
  have hne : S.k x₀ * u₁ x₀ ≠ 1 := fun h => by rw [h] at hk; simp at hk
  obtain ⟨δ, hδ, hinj⟩ := S.Psi_locInj hne
  -- a small closed interval around `x₀` inside `Icc (-X) X`, of radius `< δ`
  set η : ℝ := min (δ / 2) (min (x₀ + X) (X - x₀)) with hη
  have hη0 : 0 < η := lt_min (by linarith) (lt_min (by linarith [hx₀.1]) (by linarith [hx₀.2]))
  have hηδ : η < δ := (min_le_left _ _).trans_lt (by linarith)
  have hηl : η ≤ x₀ + X := (min_le_right _ _).trans (min_le_left _ _)
  have hηr : η ≤ X - x₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : Icc (x₀ - η) (x₀ + η) ⊆ Icc (-X) X := Icc_subset_Icc (by linarith) (by linarith)
  have hle : x₀ - η ≤ x₀ + η := by linarith
  -- `θ₂` is strictly monotone or antitone, so `θ₂ x₀` is strictly between the images of the ends
  have hmem : uIcc (θ₂ (x₀ - η)) (θ₂ (x₀ + η)) ∈ 𝓝 (θ₂ x₀) := by
    have ha : x₀ - η ∈ Icc (x₀ - η) (x₀ + η) := left_mem_Icc.2 hle
    have hb : x₀ + η ∈ Icc (x₀ - η) (x₀ + η) := right_mem_Icc.2 hle
    have hm : x₀ ∈ Icc (x₀ - η) (x₀ + η) := ⟨by linarith, by linarith⟩
    rcases (hθ₂c.mono hsub).strictMonoOn_of_injOn_Icc' hle (h₂.θ_injOn.mono hsub) with hmono | hanti
    · have l1 : θ₂ (x₀ - η) < θ₂ x₀ := hmono ha hm (by linarith)
      have l2 : θ₂ x₀ < θ₂ (x₀ + η) := hmono hm hb (by linarith)
      rw [uIcc_of_le (l1.trans l2).le]
      exact Icc_mem_nhds l1 l2
    · have l1 : θ₂ x₀ < θ₂ (x₀ - η) := hanti ha hm (by linarith)
      have l2 : θ₂ (x₀ + η) < θ₂ x₀ := hanti hm hb (by linarith)
      rw [uIcc_of_ge (l2.trans l1).le]
      exact Icc_mem_nhds l2 l1
  have E1 : ∀ᶠ x in 𝓝 x₀, θ₁ x ∈ uIcc (θ₂ (x₀ - η)) (θ₂ (x₀ + η)) := by
    have := hθ₁.preimage_mem_nhds (by rw [heq]; exact hmem)
    exact this
  have E2 : ∀ᶠ x in 𝓝 x₀, |x - x₀| < δ := by
    have : Ioo (x₀ - δ) (x₀ + δ) ∈ 𝓝 x₀ := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [this] with x hx
    rw [abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have E3 : ∀ᶠ x in 𝓝 x₀, ‖S.Psi x (u₁ x) - S.Psi x₀ (u₁ x₀)‖ < δ := by
    have hc := S.continuousAt_Psi_graph hu₁
    have := Metric.continuousAt_iff.mp hc δ hδ
    obtain ⟨ε, hε, hε'⟩ := this
    filter_upwards [Metric.ball_mem_nhds x₀ hε] with x hx
    simpa [dist_eq_norm] using hε' hx
  filter_upwards [E1, E2, E3, hI] with x e1 e2 e3 hxI
  -- a parameter `x'` near `x₀` with `θ₂ x' = θ₁ x`
  have hivt := intermediate_value_uIcc (f := θ₂) (a := x₀ - η) (b := x₀ + η)
    (by rw [uIcc_of_le hle]; exact hθ₂c.mono hsub)
  obtain ⟨x', hx', hx'eq⟩ := hivt e1
  rw [uIcc_of_le hle] at hx'
  have hx'δ : |x' - x₀| < δ := by
    rw [abs_lt]; exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  have hΨ : S.Psi x (u₁ x) = S.Psi x' (u₂ x') := by
    rw [← h₁.graph x hxI, ← h₂.graph x' (hsub hx'), hx'eq]
  have hxx' : x = x' := hinj x x' (u₁ x) (u₂ x') e2 hx'δ e3 hΨ
  show θ₁ x = θ₂ x
  rw [← hx'eq, hxx']

/-- **Uniqueness of the tip chart** (`tipChart_unique_statement`). -/
theorem tipChart_unique : tipChart_unique_statement := by
  intro S c X u₁ θ₁ u₂ θ₂ h₁ h₂ h0 hk
  have hc₁ : ContinuousOn θ₁ (Icc (-X) X) := h₁.θ_contDiffOn.continuousOn
  have hc₂ : ContinuousOn θ₂ (Icc (-X) X) := h₂.θ_contDiffOn.continuousOn
  have hd : ContinuousOn (fun x => θ₁ x - θ₂ x) (Icc (-X) X) := hc₁.sub hc₂
  -- right half
  have hR : Icc 0 X ⊆ {x | θ₁ x = θ₂ x} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ h0 ?_
    · have hsub : Icc 0 X ⊆ Icc (-X) X := fun x hx => ⟨by linarith [hx.1, hx.2], hx.2⟩
      have := (hd.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0 : ℝ)))
      convert this using 1
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff, sub_eq_zero]
      tauto
    · rintro x ⟨hx, hxI⟩
      have hxo : x ∈ Ioo (-X) X := ⟨by linarith [hxI.1, hxI.2], hxI.2⟩
      exact mem_nhdsWithin_of_mem_nhds
        (h₁.eventually_eq h₂ hxo hx (hk x (Ioo_subset_Icc_self hxo)))
  -- left half, reflected
  have hL : Icc 0 X ⊆ {x | θ₁ (-x) = θ₂ (-x)} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ (by simpa using h0) ?_
    · have hmaps : MapsTo (fun x : ℝ => -x) (Icc 0 X) (Icc (-X) X) := fun x hx =>
        ⟨by linarith [hx.2], by linarith [hx.1, hx.2]⟩
      have hd' : ContinuousOn (fun x => θ₁ (-x) - θ₂ (-x)) (Icc 0 X) :=
        hd.comp continuous_neg.continuousOn hmaps
      have := hd'.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0 : ℝ)))
      convert this using 1
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff, sub_eq_zero]
      tauto
    · rintro x ⟨hx, hxI⟩
      have hxo : -x ∈ Ioo (-X) X := ⟨by linarith [hxI.2], by linarith [hxI.1, hxI.2]⟩
      have hx' : θ₁ (-x) = θ₂ (-x) := hx
      have hn := h₁.eventually_eq h₂ hxo hx' (hk (-x) (Ioo_subset_Icc_self hxo))
      exact mem_nhdsWithin_of_mem_nhds (continuous_neg.continuousAt.preimage_mem_nhds hn)
  intro x hx
  have hθ : θ₁ x = θ₂ x := by
    rcases le_total 0 x with h | h
    · exact hR ⟨h, hx.2⟩
    · have hmem : -x ∈ Icc 0 X := ⟨by linarith, by linarith [hx.1]⟩
      have := hL hmem
      simpa using this
  refine ⟨hθ, S.Psi_right_inj (x := x) ?_⟩
  rw [← h₁.graph x hx, ← h₂.graph x hx, hθ]

/-- Under (GS°) (in particular under (GS)) the graph function `u` on `|x| ≤ 60` is determined by the curve and the
tip parameter: any two witnesses agree. This is what makes `w = u − α ψ̂₃ − α² ĥ₂` "defined through" (GS)
(`bootstrap_v44.tex:36`). -/
theorem GSo_unique {S : Shrinker} {c : ℝ → ℂ} {θ₀ : ℝ} {u₁ θ₁ u₂ θ₂ : ℝ → ℝ}
    (h₁ : IsTipChart S c XS u₁ θ₁) (h₁0 : θ₁ 0 = θ₀) (hk : ∀ x ∈ Icc (-XS) XS, |S.k x * u₁ x| < 1)
    (h₂ : IsTipChart S c XS u₂ θ₂) (h₂0 : θ₂ 0 = θ₀) :
    ∀ x ∈ Icc (-XS) XS, u₁ x = u₂ x := fun x hx =>
  (tipChart_unique S c XS u₁ θ₁ u₂ θ₂ h₁ h₂ (h₁0.trans h₂0.symm) hk x hx).2

/-- info: 'CWFlow.Hairclip.Step3.tipChart_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tipChart_unique

/-- info: 'CWFlow.Hairclip.Step3.GSo_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GSo_unique

end Step3

end CWFlow.Hairclip
