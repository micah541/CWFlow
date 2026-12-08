import CWFlow.Tier3.LimitChartAuxAK

/-!
# The limit-chart auxiliaries with general radii (tier 3, P14l-c1)

Copies of `lcA_shift_bounds` and `lcA_ode_comp` (`LimitChartAuxAK.lean`) in which the radii `5, 3` and `3, 2` are
parameters (`lxA_` prefix): the jets of the graph function are controlled on `ball 0 R₃` (`R₃ ≤ R₅`, the graph is
defined on `ball 0 R₅`), the horizontal coordinate lives on `ball 0 R₂` and takes values in `ball 0 R₃`.
Time is normalized so that `∂ₜφ = potSymH d (jp 4 φ_t)` (an affine time change absorbs the speed).
-/

open Set Metric
open CWFlow.Interp CWFlow.Extension
open scoped ContDiff Topology RealInnerProductSpace

namespace CWFlow.AK

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕎" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

theorem lxA_ode_comp {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} (hd : IsDarboux d O) {R₂ R₃ : ℝ} {K : Set (QH n)} (hK : IsCompact K) (hKU : K ⊆ UH n O)
    {y₀ : 𝕎} {t₂ t₁ T : ℝ} (h21 : t₂ < t₁) (h1T : t₁ < T) {F : ℝ × 𝔼 → ℝ}
    (hF : ContDiffOn ℝ ∞ F (Ioo t₂ T ×ˢ ball (0 : 𝔼) R₃))
    (hlow : ∀ q ∈ Ioo t₂ T ×ˢ ball (0 : 𝔼) R₃, lowH (jp 4 (fun y => F (q.1, y)) q.2) ∈ K)
    (hGb : ∀ k : ℕ, ∃ C : ℝ, ∀ q ∈ Ioo t₂ T ×ˢ ball (0 : 𝔼) R₃, ‖iteratedFDeriv ℝ k F q‖ ≤ C)
    (hVb : ∀ (k : ℕ) (c : Fin n), ∃ C : ℝ, ∀ q ∈ Ioo t₂ T ×ˢ ball (0 : 𝔼) R₃,
      ‖iteratedFDeriv ℝ k (fun q : ℝ × 𝔼 => vSymH d (jp 5 (fun y => F (q.1, y)) q.2) c) q‖ ≤ C)
    {χ : ℝ × 𝔼 → 𝔼} (hχ : ContDiffOn ℝ ∞ χ (Ioo t₂ T ×ˢ ball (0 : 𝔼) R₂))
    (hmaps : ∀ q ∈ Ioo t₂ T ×ˢ ball (0 : 𝔼) R₂, (q.1, χ q) ∈ Ioo t₂ T ×ˢ ball (0 : 𝔼) R₃)
    (hode : ∀ q ∈ Ioo t₂ T ×ˢ ball (0 : 𝔼) R₂, ∀ c : Fin n,
      HasDerivAt (fun s => χ (s, q.2) c) (vSymH d (jp 5 (fun y => F (q.1, y)) (χ q)) c) q.1)
    (hinit : ∀ j : ℕ, ∃ C : ℝ, ∀ y ∈ ball (0 : 𝔼) R₂, ‖jet j (fun y' => χ (t₁, y')) y‖ ≤ C) :
    SmoothBdd (Ioo t₁ T ×ˢ ball (0 : 𝔼) R₂)
      (fun q : ℝ × 𝔼 => y₀ + graphH (fun y => F (q.1, y)) (χ q)) := by
  have hV := lcA_smoothBdd_V hd hK hKU hF hlow hVb
  have hS3 : IsOpen (Ioo t₂ T ×ˢ ball (0 : 𝔼) R₃) := isOpen_Ioo.prod isOpen_ball
  have hχb := ode_iteratedFDeriv_bounded (n := n) (t₁ := t₁) (b := T) h1T
    (B := ball (0 : 𝔼) R₂) isOpen_ball hS3 hV h21 hχ hmaps
    (fun q hq => lc_hasDerivAt_euclid (fun c => hode q hq c)) hinit
  have hSc : IsOpen (Ioo t₁ T ×ˢ ball (0 : 𝔼) R₂) := isOpen_Ioo.prod isOpen_ball
  have hScb : Bornology.IsBounded (Ioo t₁ T ×ˢ ball (0 : 𝔼) R₂) :=
    (Metric.isBounded_Ioo t₁ T).prod Metric.isBounded_ball
  have hχS : SmoothBdd (Ioo t₁ T ×ˢ ball (0 : 𝔼) R₂) χ :=
    ⟨hχ.mono (prod_mono (Ioo_subset_Ioo_left h21.le) subset_rfl), hχb⟩
  have hf : SmoothBdd (Ioo t₁ T ×ˢ ball (0 : 𝔼) R₂) (fun q : ℝ × 𝔼 => (q.1, χ q)) := by
    have e1 := gtw_smoothBdd_clm hScb
      ((ContinuousLinearMap.inl ℝ ℝ 𝔼).comp (ContinuousLinearMap.fst ℝ ℝ 𝔼))
    have e2 := tw_smoothBdd_clm_left hSc (ContinuousLinearMap.inr ℝ ℝ 𝔼) hχS
    refine lc_smoothBdd_congr hSc (fun q _ => ?_) (tw_smoothBdd_add hSc e1 e2)
    simp
  have hG := lc_smoothBdd_graph hF hGb (J0 (n := n)) U0 y₀
  have hG' : SmoothBdd (Ioo t₂ T ×ˢ ball (0 : 𝔼) R₃)
      (fun q : ℝ × 𝔼 => y₀ + graphH (fun y => F (q.1, y)) q.2) := by
    refine lc_smoothBdd_congr hS3 (fun q _ => ?_) hG
    have := graphX_J0_U0 y₀ (fun y => F (q.1, y)) q.2
    simpa [graphX] using this
  exact lc_smoothBdd_comp hSc hS3 hG' hf
    (fun q hq => hmaps q ⟨⟨by linarith [hq.1.1], hq.1.2⟩, hq.2⟩)


theorem lxA_shift_bounds {d : AKData (Fin n ⊕ Fin n)} {O : Set 𝕎} (hd : IsDarboux d O) {R₃ R₅ : ℝ} (hR3 : 0 < R₃) (hR35 : R₃ ≤ R₅) {K : Set (QH n)} (hK : IsCompact K) (hKU : K ⊆ UH n O)
    {t₀ T : ℝ} (hT : t₀ < T) {φ : ℝ × 𝔼 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (Ioo t₀ T ×ˢ ball (0 : 𝔼) R₅))
    (hder : ∀ t ∈ Ioo t₀ T, ∀ x ∈ ball (0 : 𝔼) R₅,
      HasDerivAt (fun s => φ (s, x)) (potSymH d (jp 4 (fun y => φ (t, y)) x)) t)
    (hK5 : ∀ t ∈ Ioo t₀ T, ∀ x ∈ ball (0 : 𝔼) R₅, lowH (jp 4 (fun y => φ (t, y)) x) ∈ K)
    (hCm : ∀ m : ℕ, ∃ C : ℝ, 1 ≤ m → ∀ t ∈ Ioo t₀ T, ∀ x ∈ ball (0 : 𝔼) R₃,
      ‖jet m (fun y => φ (t, y)) x‖ ≤ C) :
    ∃ t₂ ∈ Ioo t₀ T, ∃ c₂ : ℝ,
      (∀ q ∈ Ioo t₂ T ×ˢ ball (0 : 𝔼) R₃, lowH (jp 4 (fun y => φ (q.1, y) - c₂) q.2) ∈ K) ∧
      (∀ k : ℕ, ∃ C : ℝ, ∀ q ∈ Ioo t₂ T ×ˢ ball (0 : 𝔼) R₃,
        ‖iteratedFDeriv ℝ k (fun q : ℝ × 𝔼 => φ q - c₂) q‖ ≤ C) ∧
      (∀ (k : ℕ) (c : Fin n), ∃ C : ℝ, ∀ q ∈ Ioo t₂ T ×ˢ ball (0 : 𝔼) R₃,
        ‖iteratedFDeriv ℝ k (fun q : ℝ × 𝔼 =>
          vSymH d (jp 5 (fun y => φ (q.1, y) - c₂) q.2) c) q‖ ≤ C) := by
  classical
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open (isOpen_UH hd.isOpen) hKU
  have hB35 : ball (0 : 𝔼) R₃ ⊆ ball (0 : 𝔼) R₅ := ball_subset_ball hR35
  have hsl : ∀ t ∈ Ioo t₀ T, ContDiffOn ℝ ∞ (fun y => φ (t, y)) (ball (0 : 𝔼) R₅) :=
    fun t ht => tg_slice hφ ht
  choose Cm hCm' using hCm
  set Cj : ℕ → ℝ := fun m => max (Cm m) 0 with hCj
  have hAd := gtA_admH_Sp (O := O) hK hsub 4 (by norm_num) R₃ Cj
  have hsb := gtw_smoothBdd_symbol (isSymbol_potSymH hd.toIsAK hAd (le_refl 4)) (fun p hp => hp)
    (gtA_bdd_Sp n 4 R₃ Cj δ K)
  obtain ⟨Cp, hCp⟩ := hsb.2 0
  have hgraph : ∀ t ∈ Ioo t₀ T, ∀ x ∈ ball (0 : 𝔼) R₅, graphH (fun y => φ (t, y)) x ∈ O :=
    fun t ht x hx => (lcA_graphH_mem (by norm_num) _ x).2 (hKU (hK5 t ht x hx))
  have hdrift : ∀ t ∈ Ioo t₀ T, ∀ x ∈ ball (0 : 𝔼) R₃,
      |potSymH d (jp 4 (fun y => φ (t, y)) x)| ≤ Cp := by
    intro t ht x hx
    have hx5 := hB35 hx
    have hmem : jp 4 (fun y => φ (t, y) - φ (t, x)) x ∈ gtASp n 4 R₃ Cj δ K := by
      refine ⟨fun _ => ?_, mem_ball_zero_iff.1 hx, fun m => ?_⟩
      · show (lowH (jp 4 (fun y => φ (t, y) - φ (t, x)) x) : QH n) ∈ Metric.thickening δ K
        rw [lcA_lowH_jp_sub_const (by norm_num) isOpen_ball (hsl t ht) hx5]
        exact Metric.self_subset_thickening hδ K (hK5 t ht x hx5)
      · show ‖jet (m : ℕ) (fun y => φ (t, y) - φ (t, x)) x‖ < Cj m + 1
        by_cases hm0 : (m : ℕ) = 0
        · rw [hm0, norm_jet_zero]
          have h0 : 0 ≤ Cj 0 := le_max_right _ _
          simp only [sub_self, norm_zero]
          linarith
        · rw [lc_jet_sub_const isOpen_ball (hsl t ht) hx5 _ (by omega)]
          have h1 := hCm' (m : ℕ) (by omega) t ht x hx
          have h2' : Cm m ≤ Cj m := le_max_left _ _
          linarith
    have := hCp _ hmem
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    rw [← lcA_potSymH_sub_const hd isOpen_ball (hsl t ht) hx5 (φ (t, x)) (le_refl 4)
      (hgraph t ht x hx5)]
    exact this
  -- the choice of `t₂`
  set M : ℝ := |Cp| with hM
  have hM0 : 0 ≤ M := abs_nonneg _
  set t₂ : ℝ := (t₀ + T) / 2 with ht₂def
  have ht₂ : t₂ ∈ Ioo t₀ T := ⟨by linarith, by linarith⟩
  have hsubI : ∀ t ∈ Ioo t₂ T, t ∈ Ioo t₀ T := fun t ht => ⟨by linarith [ht.1, ht₂.1], ht.2⟩
  have htime : ∀ t ∈ Ioo t₂ T, |φ (t, 0) - φ (t₂, 0)| ≤ M * (T - t₀) := by
    intro t ht
    have h := (convex_Ioo t₀ T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => φ (s, 0)) (f' := fun s => potSymH d (jp 4 (fun y => φ (s, y)) 0)) (C := M)
      (fun s hs => (hder s hs 0 (mem_ball_self (hR3.trans_le hR35))).hasDerivWithinAt)
      (fun s hs => by
        rw [Real.norm_eq_abs]
        exact (hdrift s hs 0 (mem_ball_self hR3)).trans (le_abs_self _))
      ht₂ (hsubI t ht)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    calc |φ (t, 0) - φ (t₂, 0)| ≤ M * |t - t₂| := h
      _ ≤ M * (T - t₀) := by
          refine mul_le_mul_of_nonneg_left ?_ hM0
          rw [abs_of_pos (by linarith [ht.1])]
          linarith [ht.2, ht₂.1]
  have hspace : ∀ t ∈ Ioo t₀ T, ∀ x ∈ ball (0 : 𝔼) R₃, |φ (t, x) - φ (t, 0)| ≤ Cj 1 * R₃ := by
    intro t ht x hx
    have h := (convex_ball (0 : 𝔼) R₃).norm_image_sub_le_of_norm_fderiv_le
      (f := fun y => φ (t, y)) (C := Cj 1)
      (fun y hy => ((hsl t ht).contDiffAt (isOpen_ball.mem_nhds (hB35 hy))).differentiableAt
        (by simp))
      (fun y hy => by
        refine (cb_norm_fderiv_le _ _).trans ?_
        rw [← cb_norm_jet_one]
        exact (hCm' 1 le_rfl t ht y hy).trans (le_max_left _ _))
      (mem_ball_self hR3) hx
    simp only [Real.norm_eq_abs, sub_zero] at h
    have hxn : ‖x‖ < R₃ := by simpa using hx
    have h0 : 0 ≤ Cj 1 := le_max_right _ _
    nlinarith
  set c₂ : ℝ := φ (t₂, 0) with hc₂
  have hS3 : Ioo t₂ T ×ˢ ball (0 : 𝔼) R₃ ⊆ Ioo t₀ T ×ˢ ball (0 : 𝔼) R₅ :=
    prod_mono (Ioo_subset_Ioo_left ht₂.1.le) hB35
  have hF : ContDiffOn ℝ ∞ (fun q : ℝ × 𝔼 => φ q - c₂) (Ioo t₂ T ×ˢ ball (0 : 𝔼) R₃) :=
    (hφ.sub contDiffOn_const).mono hS3
  have heq : ∀ q ∈ Ioo t₂ T ×ˢ ball (0 : 𝔼) R₃,
      HasDerivAt (fun s => φ (s, q.2) - c₂)
        (potSymH d (jp 4 (fun y => φ (q.1, y) - c₂) q.2)) q.1 := by
    intro q hq
    have hqO := hS3 hq
    have := (hder q.1 hqO.1 q.2 hqO.2).sub_const c₂
    exact this.congr_deriv
      (lcA_potSymH_sub_const hd isOpen_ball (hsl q.1 hqO.1) hqO.2 c₂ (le_refl 4)
        (hgraph q.1 hqO.1 q.2 hqO.2)).symm
  have hlowS : ∀ q ∈ Ioo t₂ T ×ˢ ball (0 : 𝔼) R₃,
      lowH (jp 4 (fun y => φ (q.1, y) - c₂) q.2) ∈ K := by
    intro q hq
    have hqO := hS3 hq
    rw [lcA_lowH_jp_sub_const (by norm_num) isOpen_ball (hsl q.1 hqO.1) hqO.2]
    exact hK5 q.1 hqO.1 q.2 hqO.2
  have hbd : ∀ m : ℕ, ∃ C : ℝ, ∀ q ∈ Ioo t₂ T ×ˢ ball (0 : 𝔼) R₃,
      ‖jet m (fun y => φ (q.1, y) - c₂) q.2‖ ≤ C := by
    intro m
    by_cases hm : 1 ≤ m
    · refine ⟨Cm m, fun q hq => ?_⟩
      rw [lc_jet_sub_const isOpen_ball (hsl q.1 (hS3 hq).1) (hB35 hq.2) c₂ hm]
      exact hCm' m hm q.1 (hS3 hq).1 q.2 hq.2
    · have : m = 0 := by omega
      subst this
      refine ⟨Cj 1 * R₃ + M * (T - t₀), fun q hq => ?_⟩
      rw [norm_jet_zero, Real.norm_eq_abs]
      have e1 := hspace q.1 (hS3 hq).1 q.2 hq.2
      have e2 := htime q.1 hq.1
      calc |φ (q.1, q.2) - c₂| = |(φ (q.1, q.2) - φ (q.1, 0)) + (φ (q.1, 0) - φ (t₂, 0))| := by
            congr 1; ring
        _ ≤ |φ (q.1, q.2) - φ (q.1, 0)| + |φ (q.1, 0) - φ (t₂, 0)| := abs_add_le _ _
        _ ≤ Cj 1 * R₃ + M * (T - t₀) := add_le_add e1 e2
  obtain ⟨hGb, hVb⟩ := graph_iteratedFDeriv_boundedH hd hK hKU
    (F := fun q : ℝ × 𝔼 => φ q - c₂) hF heq hlowS hbd
  exact ⟨t₂, ht₂, c₂, hlowS, hGb, hVb⟩

end CWFlow.AK

/-- info: 'CWFlow.AK.lxA_ode_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.lxA_ode_comp

/-- info: 'CWFlow.AK.lxA_shift_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.AK.lxA_shift_bounds
