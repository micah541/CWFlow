import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ENNReal.Real
import Mathlib.Topology.Order.OrderClosed

/-!
# Endgame (M1), part 1: the scale `λ` and the centre `p` (Mathlib only)

Real-variable part of the endgame of step 3 (`writeup/lean_m1/M1_STATEMENT.md`;
`continuation_v44.tex` §5.1–5.2, `author_items.tex` Theorem 9 (a), input (S1)).

* `frameDom t₁ Tmax = [t₁, Tmax)` (real times with `ofReal t < Tmax`).
* Frame law, integrated form: `(1−4ā)(t−s) ≤ λ(s)⁴ − λ(t)⁴ ≤ (1+4ā)(t−s)` for `t₁ ≤ s ≤ t`.
  `FrameLaw` is the derivative form `λ' = −(¼ − a) λ⁻³`, `|a| ≤ ā`, `‖p'‖ ≤ C_b λ⁻³` (physical time; the paper's
  `λ_τ = −(¼−a)λ`, `|p_τ| ≤ C b̄ λ` with `dτ = λ⁻⁴ dt`); `FrameLaw.scale`, `FrameLaw.centre` give the integrated form.
* `frameDom_eq_Ico`: the frame law forces `Tmax < ∞` and `Tmax − t₁ ≤ λ(t₁)⁴/(1−4ā)`.
* `scale_lower`, `scale_upper_of_unbounded`, `scale_upper_of_small`: `λ⁴/(1+4ā) ≤ T − t ≤ λ⁴/(1−4ā)`; the upper
  bound on `λ` holds if `λ` is not bounded below on `[t₁, T)` (`scale_upper_of_small`), which in turn follows if an
  energy `E`, bounded wherever `λ ≥ δ > 0`, is unbounded on `[t₁, T)` (the blow-up criterion).
* `lam_small`, `lam_tendsto`, `exists_centre_limit`: `λ → 0`, `p → p⋆`, `‖p − p⋆‖ ≤ C_p λ`.
* `hairclip_rate_const` etc.: the paper's closed numbers, by `norm_num`.
-/

open Set Filter Topology
open scoped ENNReal

noncomputable section

namespace CWFlow.Curve

/-- The frame interval `[t₁, Tmax)`: the times at which the frame and the step-3 bounds are asserted. -/
def frameDom (t₁ : ℝ) (Tmax : ℝ≥0∞) : Set ℝ := {t | t₁ ≤ t ∧ ENNReal.ofReal t < Tmax}

theorem frameDom_ordConnected (t₁ : ℝ) (Tmax : ℝ≥0∞) : (frameDom t₁ Tmax).OrdConnected := by
  constructor
  intro s hs t ht x hx
  exact ⟨hs.1.trans hx.1, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hx.2) ht.2⟩

/-! ### From the frame law to a finite maximal time -/

/-- The frame law forces `Tmax < ∞`: `Tmax = ofReal T`, `t₁ < T`, `T − t₁ ≤ λ(t₁)⁴/(1−4ā)`, and the frame interval
is `[t₁, T)`. -/
theorem frameDom_eq_Ico {t₁ abar : ℝ} {Tmax : ℝ≥0∞} {lam : ℝ → ℝ} (ht₁ : ENNReal.ofReal t₁ < Tmax)
    (ha : 4 * abar < 1) (hpos : ∀ t ∈ frameDom t₁ Tmax, 0 < lam t)
    (hsc : ∀ s ∈ frameDom t₁ Tmax, ∀ t ∈ frameDom t₁ Tmax, s ≤ t →
      (1 - 4 * abar) * (t - s) ≤ lam s ^ 4 - lam t ^ 4 ∧ lam s ^ 4 - lam t ^ 4 ≤ (1 + 4 * abar) * (t - s)) :
    ∃ T : ℝ, Tmax = ENNReal.ofReal T ∧ t₁ < T ∧ T - t₁ ≤ lam t₁ ^ 4 / (1 - 4 * abar) ∧
      frameDom t₁ Tmax = Ico t₁ T := by
  have hd : 0 < 1 - 4 * abar := by linarith
  have h₁ : t₁ ∈ frameDom t₁ Tmax := ⟨le_rfl, ht₁⟩
  set X := lam t₁ ^ 4 / (1 - 4 * abar) with hX
  have hX0 : 0 < X := div_pos (pow_pos (hpos t₁ h₁) 4) hd
  have hle : Tmax ≤ ENNReal.ofReal (t₁ + X) := by
    by_contra hcon
    push_neg at hcon
    have hu : t₁ + X ∈ frameDom t₁ Tmax := ⟨by linarith, hcon⟩
    have h := (hsc t₁ h₁ (t₁ + X) hu (by linarith)).1
    have e : (1 - 4 * abar) * (t₁ + X - t₁) = lam t₁ ^ 4 := by
      rw [show t₁ + X - t₁ = X by ring, hX]
      field_simp [hd.ne']
    have := pow_pos (hpos _ hu) 4
    linarith
  have hne : Tmax ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  set T := Tmax.toReal with hT
  have hTeq : Tmax = ENNReal.ofReal T := (ENNReal.ofReal_toReal hne).symm
  have h1 : t₁ < T ∧ 0 < T := by
    have := ht₁; rw [hTeq] at this; exact ENNReal.ofReal_lt_ofReal_iff'.1 this
  have h2 : 0 < t₁ + X := (ENNReal.ofReal_lt_ofReal_iff'.1 (ht₁.trans_le hle)).2
  have h3 : T ≤ t₁ + X := ENNReal.toReal_le_of_le_ofReal h2.le hle
  refine ⟨T, hTeq, h1.1, by linarith, ?_⟩
  ext t
  simp only [frameDom, mem_setOf_eq, mem_Ico, hTeq]
  constructor
  · rintro ⟨ht1, ht2⟩; exact ⟨ht1, (ENNReal.ofReal_lt_ofReal_iff'.1 ht2).1⟩
  · rintro ⟨ht1, ht2⟩; exact ⟨ht1, (ENNReal.ofReal_lt_ofReal_iff h1.2).2 ht2⟩

/-! ### The scale on a real interval `[t₁, T)` -/

section Scale

variable {t₁ T abar : ℝ} {lam : ℝ → ℝ}
  (hpos : ∀ t ∈ Ico t₁ T, 0 < lam t) (ha0 : 0 ≤ abar) (ha : 4 * abar < 1)
  (hsc : ∀ s ∈ Ico t₁ T, ∀ t ∈ Ico t₁ T, s ≤ t →
    (1 - 4 * abar) * (t - s) ≤ lam s ^ 4 - lam t ^ 4 ∧ lam s ^ 4 - lam t ^ 4 ≤ (1 + 4 * abar) * (t - s))

include hpos ha hsc in
/-- `λ` is nonincreasing. -/
theorem lam_antitone {s t : ℝ} (hs : s ∈ Ico t₁ T) (ht : t ∈ Ico t₁ T) (hst : s ≤ t) : lam t ≤ lam s := by
  have h := (hsc s hs t ht hst).1
  have h0 : 0 ≤ (1 - 4 * abar) * (t - s) := mul_nonneg (by linarith) (by linarith)
  have h4 : lam t ^ 4 ≤ lam s ^ 4 := by linarith
  exact (pow_le_pow_iff_left₀ (hpos t ht).le (hpos s hs).le (by norm_num)).1 h4

include hpos ha hsc in
/-- `(1−4ā)(T − t) ≤ λ(t)⁴`, i.e. `T − t ≤ λ⁴/(1−4ā)`. -/
theorem scale_lower {t : ℝ} (ht : t ∈ Ico t₁ T) : (1 - 4 * abar) * (T - t) ≤ lam t ^ 4 := by
  by_contra hcon
  push_neg at hcon
  have hd : 0 < 1 - 4 * abar := by linarith
  have hl : 0 < lam t ^ 4 := pow_pos (hpos t ht) 4
  set u := lam t ^ 4 / (1 - 4 * abar) with hu
  have hu0 : 0 < u := div_pos hl hd
  have huT : u < T - t := by rw [hu, div_lt_iff₀ hd]; linarith
  have ht' : t + u ∈ Ico t₁ T := ⟨by linarith [ht.1], by linarith⟩
  have h := (hsc t ht (t + u) ht' (by linarith)).1
  have e : (1 - 4 * abar) * (t + u - t) = lam t ^ 4 := by
    rw [show t + u - t = u by ring, hu]
    field_simp [hd.ne']
  have := pow_pos (hpos _ ht') 4
  linarith

include hpos ha0 ha hsc in
/-- `λ(t)⁴ ≤ (1+4ā)(T − t)`, provided an energy `E` that is bounded wherever `λ ≥ δ > 0` is unbounded on `[t₁, T)`.
This is where the blow-up criterion enters: otherwise `λ` would stay bounded below. -/
theorem scale_upper_of_unbounded {E : ℝ → ℝ}
    (hE : ∀ δ > 0, ∃ K, ∀ t ∈ Ico t₁ T, δ ≤ lam t → E t ≤ K) (hunb : ∀ K, ∃ t ∈ Ico t₁ T, K < E t)
    {t : ℝ} (ht : t ∈ Ico t₁ T) : lam t ^ 4 ≤ (1 + 4 * abar) * (T - t) := by
  by_contra hcon
  push_neg at hcon
  set η := lam t ^ 4 - (1 + 4 * abar) * (T - t) with hη
  have hη0 : 0 < η := by linarith
  have hTt : 0 ≤ (1 + 4 * abar) * (T - t) := mul_nonneg (by linarith) (by linarith [ht.2])
  set δ := η ^ (((4 : ℕ) : ℝ)⁻¹) with hδ
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hη0 _
  have hδ4 : δ ^ 4 = η := Real.rpow_inv_natCast_pow hη0.le (by norm_num)
  obtain ⟨K, hK⟩ := hE δ hδ0
  obtain ⟨s, hs, hKs⟩ := hunb K
  have hδs : δ ≤ lam s := by
    apply (pow_le_pow_iff_left₀ hδ0.le (hpos s hs).le (by norm_num : (4 : ℕ) ≠ 0)).1
    rw [hδ4]
    rcases le_total s t with hst | hts
    · have := (hsc s hs t ht hst).1
      have h0 : 0 ≤ (1 - 4 * abar) * (t - s) := mul_nonneg (by linarith) (by linarith)
      linarith
    · have := (hsc t ht s hs hts).2
      have h1 : (1 + 4 * abar) * (s - t) ≤ (1 + 4 * abar) * (T - t) :=
        mul_le_mul_of_nonneg_left (by linarith [hs.2]) (by linarith)
      linarith
  linarith [hK s hs hδs]

include hpos ha0 ha hsc in
/-- `λ(t)⁴ ≤ (1+4ā)(T − t)`, provided `λ` is not bounded below on `[t₁, T)` (the frame lasts for infinite rescaled
time, `τ_mod = ∞`). No blow-up criterion is used. -/
theorem scale_upper_of_small (hsm : ∀ ε > 0, ∃ s ∈ Ico t₁ T, lam s ≤ ε) {t : ℝ} (ht : t ∈ Ico t₁ T) :
    lam t ^ 4 ≤ (1 + 4 * abar) * (T - t) := by
  by_contra hcon
  push_neg at hcon
  set η := lam t ^ 4 - (1 + 4 * abar) * (T - t) with hη
  have hη0 : 0 < η := by linarith
  set ε := min (η / 2) (1 / 2) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hε4 : ε ^ 4 < η := by
    have h1 : ε ^ 4 ≤ ε := by
      calc ε ^ 4 = ε * ε ^ 3 := by ring
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hε0.le hε1) hε0.le
        _ = ε := mul_one ε
    have h2 : ε ≤ η / 2 := min_le_left _ _
    linarith
  obtain ⟨s, hs, hls⟩ := hsm ε hε0
  set u := max s t with hu
  have huI : u ∈ Ico t₁ T := ⟨ht.1.trans (le_max_right _ _), max_lt hs.2 ht.2⟩
  have hlu : lam u ≤ ε := (lam_antitone hpos ha hsc hs huI (le_max_left _ _)).trans hls
  have hlu4 : lam u ^ 4 ≤ ε ^ 4 := pow_le_pow_left₀ (hpos u huI).le hlu 4
  have h3 := (hsc t ht u huI (le_max_right _ _)).2
  have h4 : (1 + 4 * abar) * (u - t) ≤ (1 + 4 * abar) * (T - t) :=
    mul_le_mul_of_nonneg_left (by linarith [huI.2]) (by linarith)
  linarith

include hpos ha0 in
/-- `λ` becomes small: for `ε > 0` there is `t₀ ∈ [t₁, T)` with `λ ≤ ε` on `[t₀, T)`. -/
theorem lam_small (hup : ∀ t ∈ Ico t₁ T, lam t ^ 4 ≤ (1 + 4 * abar) * (T - t)) (ht₁T : t₁ < T)
    {ε : ℝ} (hε : 0 < ε) : ∃ t₀ ∈ Ico t₁ T, ∀ t ∈ Ico t₀ T, lam t ≤ ε := by
  have hd : 0 < 1 + 4 * abar := by linarith
  have hq : 0 < ε ^ 4 / (1 + 4 * abar) := div_pos (pow_pos hε 4) hd
  refine ⟨max t₁ (T - ε ^ 4 / (1 + 4 * abar)), ⟨le_max_left _ _, max_lt ht₁T (by linarith)⟩,
    fun t ht => ?_⟩
  have ht' : t ∈ Ico t₁ T := ⟨(le_max_left _ _).trans ht.1, ht.2⟩
  have h2 : T - t ≤ ε ^ 4 / (1 + 4 * abar) := by
    have := (le_max_right t₁ (T - ε ^ 4 / (1 + 4 * abar))).trans ht.1; linarith
  have h3 : lam t ^ 4 ≤ ε ^ 4 := by
    calc lam t ^ 4 ≤ (1 + 4 * abar) * (T - t) := hup t ht'
      _ ≤ (1 + 4 * abar) * (ε ^ 4 / (1 + 4 * abar)) := mul_le_mul_of_nonneg_left h2 hd.le
      _ = ε ^ 4 := by field_simp [hd.ne']
  exact (pow_le_pow_iff_left₀ (hpos t ht').le hε.le (by norm_num)).1 h3

end Scale

/-- `λ → 0` as `t ↑ T`, from `lam_small`. -/
theorem lam_tendsto {t₁ T : ℝ} {lam : ℝ → ℝ} (hpos : ∀ t ∈ Ico t₁ T, 0 < lam t)
    (hsmall : ∀ ε > 0, ∃ t₀ ∈ Ico t₁ T, ∀ t ∈ Ico t₀ T, lam t ≤ ε) :
    Tendsto lam (𝓝[<] T) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨t₀, ht₀, h⟩ := hsmall (ε / 2) (by linarith)
  filter_upwards [Ico_mem_nhdsLT ht₀.2] with t ht
  have ht' : t ∈ Ico t₁ T := ⟨ht₀.1.trans ht.1, ht.2⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (hpos t ht')]
  linarith [h t ht]

/-- A bound `‖x‖ ≤ a` with `x ^ 4 ≤ A s` read as `x ≤ A^{1/4} s^{1/4}`. -/
theorem le_mul_rpow_quarter {x A s : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A) (hs : 0 ≤ s) (h : x ^ 4 ≤ A * s) :
    x ≤ A ^ (1 / 4 : ℝ) * s ^ (1 / 4 : ℝ) := by
  rw [← Real.mul_rpow hA hs]
  have e : (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ := by norm_num
  rw [e]
  calc x = (x ^ 4) ^ (((4 : ℕ) : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hx (by norm_num)).symm
    _ ≤ (A * s) ^ (((4 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg hx 4) h (by positivity)

/-- From `λ ≤ A s^{1/4}`: `Θ/(ℓ A) · s^{−1/4} ≤ Θ/(ℓ λ)`. -/
theorem rate_of_le {Θ ℓ A s x : ℝ} (hΘ : 0 ≤ Θ) (hℓ : 0 < ℓ) (hx : 0 < x) (hA : 0 < A) (hs : 0 < s)
    (h : x ≤ A * s ^ (1 / 4 : ℝ)) : Θ / (ℓ * A) * s ^ (-(1 / 4) : ℝ) ≤ Θ / (ℓ * x) := by
  rw [Real.rpow_neg hs.le]
  have hsq : 0 < s ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hs _
  calc Θ / (ℓ * A) * (s ^ (1 / 4 : ℝ))⁻¹ = Θ / (ℓ * (A * s ^ (1 / 4 : ℝ))) := by
        ring
    _ ≤ Θ / (ℓ * x) :=
        div_le_div_of_nonneg_left hΘ (mul_pos hℓ hx) (mul_le_mul_of_nonneg_left h hℓ.le)

/-! ### The centre -/

/-- The centre converges: `p → p⋆` as `t ↑ T`, with `‖p(t) − p⋆‖ ≤ C_p λ(t)`. -/
theorem exists_centre_limit {t₁ T abar Cp : ℝ} {lam : ℝ → ℝ} {p : ℝ → ℂ}
    (hpos : ∀ t ∈ Ico t₁ T, 0 < lam t) (ha : 4 * abar < 1)
    (hsc : ∀ s ∈ Ico t₁ T, ∀ t ∈ Ico t₁ T, s ≤ t →
      (1 - 4 * abar) * (t - s) ≤ lam s ^ 4 - lam t ^ 4 ∧ lam s ^ 4 - lam t ^ 4 ≤ (1 + 4 * abar) * (t - s))
    (hsmall : ∀ ε > 0, ∃ t₀ ∈ Ico t₁ T, ∀ t ∈ Ico t₀ T, lam t ≤ ε)
    (hcen : ∀ s ∈ Ico t₁ T, ∀ t ∈ Ico t₁ T, s ≤ t → ‖p t - p s‖ ≤ Cp * (lam s - lam t)) :
    ∃ pstar : ℂ, Tendsto p (𝓝[<] T) (𝓝 pstar) ∧ ∀ t ∈ Ico t₁ T, ‖p t - pstar‖ ≤ Cp * lam t := by
  set C := max Cp 0 with hC
  have hC0 : 0 ≤ C := le_max_right _ _
  -- increments are controlled by `λ` at the earlier time
  have hinc : ∀ s ∈ Ico t₁ T, ∀ t ∈ Ico t₁ T, s ≤ t → ‖p t - p s‖ ≤ C * lam s := by
    intro s hs t ht hst
    have hmon := lam_antitone hpos ha hsc hs ht hst
    calc ‖p t - p s‖ ≤ Cp * (lam s - lam t) := hcen s hs t ht hst
      _ ≤ C * (lam s - lam t) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      _ ≤ C * lam s := mul_le_mul_of_nonneg_left (by linarith [hpos t ht]) hC0
  have hcauchy : Cauchy ((𝓝[<] T).map p) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    have hC1 : 0 < 2 * (C + 1) := by linarith
    obtain ⟨t₀, ht₀, h⟩ := hsmall (ε / (2 * (C + 1))) (div_pos hε hC1)
    refine ⟨p '' Ico t₀ T, image_mem_map (Ico_mem_nhdsLT ht₀.2), ?_⟩
    have key : ∀ s ∈ Ico t₀ T, ∀ t ∈ Ico t₀ T, s ≤ t → ‖p t - p s‖ < ε := by
      intro s hs t ht hst
      have hs' : s ∈ Ico t₁ T := ⟨ht₀.1.trans hs.1, hs.2⟩
      have ht' : t ∈ Ico t₁ T := ⟨ht₀.1.trans ht.1, ht.2⟩
      calc ‖p t - p s‖ ≤ C * lam s := hinc s hs' t ht' hst
        _ ≤ C * (ε / (2 * (C + 1))) := mul_le_mul_of_nonneg_left (h s hs) hC0
        _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ hC1]
          nlinarith
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [dist_eq_norm]
    rcases le_total s t with hst | hts
    · rw [norm_sub_rev]; exact key s hs t ht hst
    · exact key t ht s hs hts
  obtain ⟨pstar, hp⟩ := cauchy_map_iff_exists_tendsto.1 hcauchy
  refine ⟨pstar, hp, fun t ht => ?_⟩
  have hl := lam_tendsto hpos hsmall
  have h1 : Tendsto (fun s => ‖p t - p s‖) (𝓝[<] T) (𝓝 ‖p t - pstar‖) :=
    (tendsto_const_nhds.sub hp).norm
  have h2 : Tendsto (fun s => Cp * (lam t - lam s)) (𝓝[<] T) (𝓝 (Cp * (lam t - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub hl)
  rw [sub_zero] at h2
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [Ico_mem_nhdsLT ht.2] with s hs
  rw [norm_sub_rev]
  exact hcen t ht s ⟨ht.1.trans hs.1, hs.2⟩ hs.1

/-! ### The frame law in derivative form -/

/-- **Frame law, derivative form** (physical time `t`): `λ' = −(¼ − a) λ⁻³` with `|a| ≤ ā`, and `‖p'‖ ≤ C_b λ⁻³`,
one-sided at the left end of `D`. This is the paper's `λ_τ = −(¼ − a) λ`, `|p_τ| ≤ C b̄ λ` (`dτ = λ⁻⁴ dt`;
`continuation_v44.tex` §5.1, gap item 6; `author_items.tex` (S1)), with `C_b = C b̄`. -/
structure FrameLaw (D : Set ℝ) (lam : ℝ → ℝ) (p : ℝ → ℂ) (abar Cb : ℝ) : Prop where
  pos : ∀ t ∈ D, 0 < lam t
  rate : ∃ a : ℝ → ℝ, ∀ t ∈ D, |a t| ≤ abar ∧ HasDerivWithinAt lam (-(1 / 4 - a t) / lam t ^ 3) D t
  drift : ∃ p' : ℝ → ℂ, ∀ t ∈ D, HasDerivWithinAt p (p' t) D t ∧ ‖p' t‖ ≤ Cb / lam t ^ 3

section FrameLawSec

variable {D : Set ℝ} {lam : ℝ → ℝ} {p : ℝ → ℂ} {abar Cb : ℝ}

/-- A derivative within an order-connected `D` is a right derivative at every point of `[s, t) ⊆ D`. -/
theorem hasDerivWithinAt_Ici_of_ordConnected {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hD : D.OrdConnected) {f : ℝ → F} {f' : F} {s t x : ℝ} (hs : s ∈ D) (ht : t ∈ D) (hx : x ∈ Ico s t)
    (h : HasDerivWithinAt f f' D x) : HasDerivWithinAt f f' (Ici x) x := by
  have hsub : Icc s t ⊆ D := hD.out hs ht
  exact h.mono_of_mem_nhdsWithin
    (mem_of_superset (Icc_mem_nhdsGE hx.2) fun y hy => hsub ⟨hx.1.trans hy.1, hy.2⟩)

/-- **(i) from the derivative form.** -/
theorem FrameLaw.scale (h : FrameLaw D lam p abar Cb) (hD : D.OrdConnected) :
    ∀ s ∈ D, ∀ t ∈ D, s ≤ t →
      (1 - 4 * abar) * (t - s) ≤ lam s ^ 4 - lam t ^ 4 ∧ lam s ^ 4 - lam t ^ 4 ≤ (1 + 4 * abar) * (t - s) := by
  intro s hs t ht hst
  obtain ⟨a, ha⟩ := h.rate
  have hsub : Icc s t ⊆ D := hD.out hs ht
  have hcont : ContinuousOn lam (Icc s t) := fun x hx =>
    ((ha x (hsub hx)).2.continuousWithinAt).mono hsub
  have h4 : ∀ x ∈ Ico s t, HasDerivWithinAt (fun y => lam y ^ 4) (-(1 - 4 * a x)) (Ici x) x := by
    intro x hx
    have hxD := hsub (Ico_subset_Icc_self hx)
    have hd := ((hasDerivWithinAt_Ici_of_ordConnected hD hs ht hx (ha x hxD).2).fun_pow 4)
    have hl : lam x ≠ 0 := (h.pos x hxD).ne'
    refine hd.congr_deriv ?_
    rw [show (4 : ℕ) - 1 = 3 from rfl]
    field_simp
    ring
  have hc4 : ContinuousOn (fun y => lam y ^ 4) (Icc s t) := hcont.pow 4
  have hlin : ∀ c : ℝ, ∀ x, HasDerivWithinAt (fun y => c * (y - s)) c (Ici x) x := by
    intro c x
    simpa using (((hasDerivAt_id' (x := x)).sub_const s).const_mul c).hasDerivWithinAt
  have habs : ∀ x ∈ Ico s t, -abar ≤ a x ∧ a x ≤ abar := fun x hx =>
    abs_le.1 (ha x (hsub (Ico_subset_Icc_self hx))).1
  constructor
  · -- lower: `(1 − 4ā)(x − s) ≤ λ(s)⁴ − λ(x)⁴`
    have := image_le_of_deriv_right_le_deriv_boundary (a := s) (b := t)
      (f := fun x => (1 - 4 * abar) * (x - s)) (f' := fun _ => 1 - 4 * abar)
      (B := fun x => lam s ^ 4 - lam x ^ 4) (B' := fun x => 1 - 4 * a x)
      (by fun_prop) (fun x _ => hlin _ x) (by simp)
      (continuousOn_const.sub hc4)
      (fun x hx => by simpa using (h4 x hx).const_sub (lam s ^ 4))
      (fun x hx => by linarith [(habs x hx).2]) ⟨hst, le_rfl⟩
    simpa using this
  · -- upper: `λ(s)⁴ − λ(x)⁴ ≤ (1 + 4ā)(x − s)`
    have := image_le_of_deriv_right_le_deriv_boundary (a := s) (b := t)
      (f := fun x => lam s ^ 4 - lam x ^ 4) (f' := fun x => 1 - 4 * a x)
      (B := fun x => (1 + 4 * abar) * (x - s)) (B' := fun _ => 1 + 4 * abar)
      (continuousOn_const.sub hc4)
      (fun x hx => by simpa using (h4 x hx).const_sub (lam s ^ 4)) (by simp)
      (by fun_prop) (fun x _ => hlin _ x)
      (fun x hx => by linarith [(habs x hx).1]) ⟨hst, le_rfl⟩
    simpa using this

/-- **(iv) from the derivative form**, with `C_p = C_b/(¼ − ā)`. -/
theorem FrameLaw.centre (h : FrameLaw D lam p abar Cb) (hD : D.OrdConnected) (ha4 : 4 * abar < 1) :
    ∀ s ∈ D, ∀ t ∈ D, s ≤ t → ‖p t - p s‖ ≤ Cb / (1 / 4 - abar) * (lam s - lam t) := by
  intro s hs t ht hst
  obtain ⟨a, ha⟩ := h.rate
  obtain ⟨p', hp⟩ := h.drift
  have hsub : Icc s t ⊆ D := hD.out hs ht
  have hq : 0 < 1 / 4 - abar := by linarith
  set Cp := Cb / (1 / 4 - abar) with hCp
  have hcont : ContinuousOn lam (Icc s t) := fun x hx =>
    ((ha x (hsub hx)).2.continuousWithinAt).mono hsub
  have hpcont : ContinuousOn p (Icc s t) := fun x hx =>
    ((hp x (hsub hx)).1.continuousWithinAt).mono hsub
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := s) (b := t)
    (f := fun x => p x - p s) (f' := p')
    (B := fun x => Cp * (lam s - lam x)) (B' := fun x => Cp * ((1 / 4 - a x) / lam x ^ 3))
    (hpcont.sub continuousOn_const)
    (fun x hx => (hasDerivWithinAt_Ici_of_ordConnected hD hs ht hx
      (hp x (hsub (Ico_subset_Icc_self hx))).1).sub_const (p s))
    (by simp)
    (continuousOn_const.mul (continuousOn_const.sub hcont))
    (fun x hx => by
      have hd := ((hasDerivWithinAt_Ici_of_ordConnected hD hs ht hx
        (ha x (hsub (Ico_subset_Icc_self hx))).2).const_sub (lam s)).const_mul Cp
      refine hd.congr_deriv ?_
      ring)
    (fun x hx => by
      have hxD := hsub (Ico_subset_Icc_self hx)
      have hl : 0 < lam x ^ 3 := pow_pos (h.pos x hxD) 3
      have hb := (hp x hxD).2
      have hCb : 0 ≤ Cb := by
        have : 0 ≤ Cb / lam x ^ 3 := (norm_nonneg _).trans hb
        have e : Cb = Cb / lam x ^ 3 * lam x ^ 3 := (div_mul_cancel₀ Cb hl.ne').symm
        rw [e]; exact mul_nonneg this hl.le
      have hax : a x ≤ abar := (abs_le.1 (ha x hxD).1).2
      have e : Cp * ((1 / 4 - a x) / lam x ^ 3) = Cb / lam x ^ 3 * ((1 / 4 - a x) / (1 / 4 - abar)) := by
        rw [hCp]; ring
      rw [e]
      refine hb.trans (le_mul_of_one_le_right (div_nonneg hCb hl.le) ?_)
      rw [one_le_div hq]
      linarith)
    ⟨hst, le_rfl⟩
  simpa using this

end FrameLawSec

/-! ### The paper's numbers (`author_items.tex` Theorem 9; `main_v3_v44.tex` Main Theorem (i)) -/

/-- `(1 + 4x)^{1/4} ≤ 1 + x` for `x ≥ 0`. -/
theorem one_add_four_mul_rpow_quarter_le {x : ℝ} (hx : 0 ≤ x) : (1 + 4 * x) ^ (1 / 4 : ℝ) ≤ 1 + x := by
  have h : 1 + 4 * x ≤ (1 + x) ^ 4 := by
    have e : (1 + x) ^ 4 - (1 + 4 * x) = x ^ 2 * (6 + 4 * x + x ^ 2) := by ring
    have : 0 ≤ x ^ 2 * (6 + 4 * x + x ^ 2) := by positivity
    linarith
  have e : (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ := by norm_num
  calc (1 + 4 * x) ^ (1 / 4 : ℝ) ≤ ((1 + x) ^ 4) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by linarith) h (by norm_num)
    _ = 1 + x := by rw [e]; exact Real.pow_rpow_inv_natCast (by linarith) (by norm_num)

/-- The rate constant of Theorem 9(b): with `ā ≤ 10⁻⁶` (the typed bound of the flux lemma; certified
`ā ≤ 2.14039·10⁻⁷`), `Θ = 6.782`, `ℓ = 20.53`: `Θ/(ℓ (1+4ā)^{1/4}) ≥ 0.33`. -/
theorem hairclip_rate_const {abar : ℝ} (h0 : 0 ≤ abar) (h1 : abar ≤ 1e-6) :
    (0.33 : ℝ) ≤ 6.782 / (20.53 * (1 + 4 * abar) ^ (1 / 4 : ℝ)) := by
  have hq := one_add_four_mul_rpow_quarter_le h0
  have hpos : 0 < (1 + 4 * abar) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  rw [le_div_iff₀ (mul_pos (by norm_num) hpos)]
  have hq' : (1 + 4 * abar) ^ (1 / 4 : ℝ) ≤ 1 + 1e-6 := by linarith
  norm_num at hq' ⊢
  linarith

/-- The tip-energy constant of Theorem 9(b): `Θ²/ℓ ≥ 2.24`. -/
theorem hairclip_energy_const : (2.24 : ℝ) ≤ 6.782 ^ 2 / 20.53 := by norm_num

/-- Main Theorem (i): `λ₁⁴/(1 − 4ā) ≤ 2.1·10⁻¹⁷` for `λ₁ ≤ 6.75·10⁻⁵`, `ā ≤ 10⁻⁶`. -/
theorem hairclip_time_const {abar lam1 : ℝ} (_h0 : 0 ≤ abar) (h1 : abar ≤ 1e-6) (hl0 : 0 ≤ lam1)
    (hl : lam1 ≤ 6.75e-5) : lam1 ^ 4 / (1 - 4 * abar) ≤ 2.1e-17 := by
  have h4 : lam1 ^ 4 ≤ (6.75e-5 : ℝ) ^ 4 := pow_le_pow_left₀ hl0 hl 4
  rw [div_le_iff₀ (by norm_num at h1 ⊢; linarith)]
  norm_num at h4 h1 ⊢
  linarith

end CWFlow.Curve
