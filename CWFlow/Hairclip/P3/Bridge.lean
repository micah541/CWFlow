import CWFlow.Hairclip.P3.LimitSmooth
import CWFlow.Hairclip.LemmaO.Defs

/-!
# WP-27b (review RC4 F-2): bridge from Lemma O's graph CDF to the hypotheses of (P3′)

Lemma O (`LemmaO/Defs.lean` l.112–134) works with `GraphCDF X t₁ h` (smooth on the **closed** `[0, t₁] × [−X, X]`,
`h_t = −∂_x G(h)`, `G = a(h_x) h_xxx + b(h_x) h_xx²`, time derivative within `[0, t₁]`) and `HypA X t₁ K₂ K₃ h`.
Proposition 1 / Corollary 2 (A) (`P3Statement.lean` l.92–101) want a solution on the half-open `[t₀, T)` in the form
`h_t = −∂_x(v⁻¹ ∂_x κ)`, time derivative within `[t₀, T)`. Here:

* `vkap_eq_Gop`: on a slice smooth on `[−X, X]`, `v⁻¹ ∂_x κ = G(h)` pointwise (so the two equations agree);
* `P3Hyp_of_Gop`: the `G`-form equation on `[0, T)` plus (A)'s bounds give `P3Hyp (−X) X 0 T ¼ K₂ E` with
  `E = 2K₃² + (9/4) X K₂⁴` (via `P3_corA_holds`);
* `P3Hyp_of_graphCDF` (**the bridge**): `GraphCDF X t' h ∧ HypA X t' K₂ K₃ h` for every `t' ∈ (0, T)` (the way a
  solution up to a possibly singular time `T` is given by Lemma O objects) gives `P3Hyp (−X) X 0 T ¼ K₂ E h`;
* `P3Hyp_of_graphCDF_closed`: a single `GraphCDF X t₁ h ∧ HypA X t₁ K₂ K₃ h` (`0 < t₁`) gives `P3Hyp` on `[0, t₁)`;
* `P3_of_graphCDF`: the composite: Proposition 1's conclusions, and the smooth limit (F-1), on `[c, d] ⊂ (−X, X)`.

Every hypothesis of `P3Hyp` / `P3_corA_statement` is bridged; nothing is left open. Remarks: (1) `t₀ = 0` (Lemma O's
time origin); (2) `0 < X` is needed (`Params.Admissible` gives `1 < X`); (3) the half-open/closed time sets agree
near every `t < T`, so the two `derivWithin`s coincide there; at `t = T` nothing is claimed.
-/

open Set Real Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.P3

open CWFlow.Hairclip.LemmaO

variable {X T K₂ K₃ : ℝ} {h : ℝ × ℝ → ℝ}

/-- `v⁻¹ ∂_x κ = a(h_x) h_xxx + b(h_x) h_xx²` on a slice smooth on `[−X, X]` (`κ_s = G(h)`, cf. `Phi1_formula`). -/
theorem vkap_eq_Gop (hab : -X < X) {t : ℝ} (hs : ContDiffOn ℝ ∞ (fun y => h (t, y)) (Icc (-X) X)) {y : ℝ}
    (hy : y ∈ Icc (-X) X) :
    (gv (-X) X h t y)⁻¹ * derivWithin (fun z => kap (-X) X h t z) (Icc (-X) X) y = Gop X h t y := by
  set s := Icc (-X) X
  set F : ℕ → ℝ → ℝ := fun k => iteratedDerivWithin k (fun y => h (t, y)) s
  have hF : ∀ k : ℕ, HasDerivWithinAt (F k) (F (k + 1) y) s y := by
    intro k
    have hd := hs.differentiableOn_iteratedDerivWithin (m := k) (by exact_mod_cast ENat.natCast_lt_top k)
      (uniqueDiffOn_Icc hab)
    have := (hd y hy).hasDerivWithinAt
    simp only [F]
    rw [iteratedDerivWithin_succ]
    exact this
  have hpos : ∀ z, 0 < 1 + F 1 z ^ 2 := fun z => by positivity
  set V := √(1 + F 1 y ^ 2)
  have hV : 0 < V := Real.sqrt_pos.2 (hpos y)
  have hV2 : V ^ 2 = 1 + F 1 y ^ 2 := Real.sq_sqrt (hpos y).le
  have hgv : HasDerivWithinAt (fun z => √(1 + F 1 z ^ 2))
      ((↑2 * F 1 y ^ (2 - 1) * F (1 + 1) y) / (2 * V)) s y :=
    (((hF 1).pow 2).const_add 1).sqrt (hpos y).ne'
  have hV3 : V ^ 3 ≠ 0 := by positivity
  have hk : HasDerivWithinAt (fun z => kap (-X) X h t z)
      (F (2 + 1) y * (V ^ 3)⁻¹ +
        F 2 y * (-(↑3 * V ^ (3 - 1) * ((↑2 * F 1 y ^ (2 - 1) * F (1 + 1) y) / (2 * V))) / (V ^ 3) ^ 2)) s y :=
    (hF 2).mul ((hgv.pow 3).inv hV3)
  rw [hk.derivWithin ((uniqueDiffOn_Icc hab) y hy)]
  show V⁻¹ * _ = coefA (F 1 y) * F 3 y + coefB (F 1 y) * F 2 y ^ 2
  simp only [coefA, coefB]
  rw [← hV2]
  norm_num
  field_simp

/-- The two time-derivative sets agree near `t < t' ≤ T`. -/
theorem dth_eq_dt {t t' : ℝ} (htt : t < t') (ht'T : t' ≤ T) (x : ℝ) :
    dth 0 T h t x = dt t' h t x := by
  unfold dth dt
  apply derivWithin_congr_set
  filter_upwards [Iio_mem_nhds htt] with y hy
  have hy' : y < T := lt_of_lt_of_le hy ht'T
  simp only [eq_iff_iff]
  exact ⟨fun h1 => ⟨h1.1, le_of_lt hy⟩, fun h1 => ⟨h1.1, hy'⟩⟩

/-- The `G`-form equation and the bounds of (A) on `[0, T)` give `P3Hyp` (via Corollary 2 (A)). -/
theorem P3Hyp_of_Gop (hX : 0 < X) (hT : 0 < T) (hs : ContDiffOn ℝ ∞ h (Ico 0 T ×ˢ Icc (-X) X))
    (heq : ∀ t ∈ Ico 0 T, ∀ x ∈ Icc (-X) X, dth 0 T h t x = -derivWithin (fun y => Gop X h t y) (Icc (-X) X) x)
    (hslope : ∀ t ∈ Ico 0 T, ∀ x ∈ Icc (-X) X, |dx X h 1 t x| ≤ 1 / 4)
    (hcurv : ∀ t ∈ Ico 0 T, ∀ x ∈ Icc (-X) X, |dx X h 2 t x| ≤ K₂)
    (hl2 : ∀ t ∈ Ico 0 T, ∫ x in (-X)..X, dx X h 3 t x ^ 2 ≤ K₃ ^ 2) :
    P3Hyp (-X) X 0 T (1 / 4) K₂ (2 * K₃ ^ 2 + 9 / 4 * X * K₂ ^ 4) h := by
  have hab : -X < X := by linarith
  refine P3_corA_holds X 0 T K₂ K₃ h hX hT hs (fun t ht x hx => ?_) hslope hcurv hl2
  have hsl : ContDiffOn ℝ ∞ (fun y => h (t, y)) (Icc (-X) X) :=
    hs.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => ⟨ht, hy⟩)
  rw [heq t ht x hx]
  congr 1
  exact (derivWithin_congr (fun y hy => vkap_eq_Gop hab hsl hy) (vkap_eq_Gop hab hsl hx)).symm

/-- **F-2, the bridge**: Lemma O objects on every `[0, t']`, `t' < T`, give the hypotheses of Proposition 1 on
`[0, T)` with `Σ = ¼`, `K = K₂`, `E = 2K₃² + (9/4) X K₂⁴`. -/
theorem P3Hyp_of_graphCDF (hX : 0 < X) (hT : 0 < T)
    (hG : ∀ t' ∈ Ioo 0 T, GraphCDF X t' h ∧ HypA X t' K₂ K₃ h) :
    P3Hyp (-X) X 0 T (1 / 4) K₂ (2 * K₃ ^ 2 + 9 / 4 * X * K₂ ^ 4) h := by
  -- for `t ∈ [0, T)`, the midpoint `t' = (t + T)/2 ∈ (0, T)` has `t < t'`
  have mid : ∀ {t}, t ∈ Ico 0 T → (t + T) / 2 ∈ Ioo 0 T ∧ t < (t + T) / 2 := fun ht =>
    ⟨⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩, by linarith [ht.2]⟩
  have memI : ∀ {t}, (ht : t ∈ Ico 0 T) → t ∈ Icc 0 ((t + T) / 2) := fun ht => ⟨ht.1, (mid ht).2.le⟩
  refine P3Hyp_of_Gop hX hT ?_ (fun t ht x hx => ?_) (fun t ht x hx => ?_) (fun t ht x hx => ?_)
    (fun t ht => ?_)
  · refine contDiffOn_of_locally_contDiffOn fun q hq => ?_
    refine ⟨Iio ((q.1 + T) / 2) ×ˢ univ, isOpen_Iio.prod isOpen_univ, ⟨(mid hq.1).2, trivial⟩, ?_⟩
    refine ((hG _ (mid hq.1).1).1.smooth).mono fun r hr => ⟨⟨hr.1.1.1, le_of_lt hr.2.1⟩, hr.1.2⟩
  · rw [dth_eq_dt (mid ht).2 (mid ht).1.2.le x]
    exact (hG _ (mid ht).1).1.eqn t (memI ht) x hx
  · exact (hG _ (mid ht).1).2.slope t (memI ht) x hx
  · exact (hG _ (mid ht).1).2.curv t (memI ht) x hx
  · exact (hG _ (mid ht).1).2.l2 t (memI ht)

/-- **F-2, closed-interval form**: one Lemma O object on `[0, t₁]` gives `P3Hyp` on `[0, t₁)`. -/
theorem P3Hyp_of_graphCDF_closed {t₁ : ℝ} (hX : 0 < X) (ht₁ : 0 < t₁) (hG : GraphCDF X t₁ h)
    (hA : HypA X t₁ K₂ K₃ h) :
    P3Hyp (-X) X 0 t₁ (1 / 4) K₂ (2 * K₃ ^ 2 + 9 / 4 * X * K₂ ^ 4) h := by
  have memI : ∀ {t}, t ∈ Ico 0 t₁ → t ∈ Icc 0 t₁ := fun ht => Ico_subset_Icc_self ht
  refine P3Hyp_of_Gop hX ht₁ (hG.smooth.mono (prod_mono Ico_subset_Icc_self le_rfl))
    (fun t ht x hx => ?_) (fun t ht x hx => hA.slope t (memI ht) x hx)
    (fun t ht x hx => hA.curv t (memI ht) x hx) (fun t ht => hA.l2 t (memI ht))
  rw [dth_eq_dt ht.2 le_rfl x]
  exact hG.eqn t (memI ht) x hx

/-- **Composite**: Lemma O objects on every `[0, t']`, `t' < T`, give on `[c, d] ⊂ (−X, X)` all conclusions of
Proposition 1 and the smooth limit `G_0 ∈ C^∞([c, d])`, `G_0^{(j)} = G_j` (F-1). -/
theorem P3_of_graphCDF (hX : 0 < X) (hT : 0 < T)
    (hG : ∀ t' ∈ Ioo 0 T, GraphCDF X t' h ∧ HypA X t' K₂ K₃ h) {c d : ℝ} (hac : -X < c) (hcd : c < d)
    (hdb : d < X) :
    (∀ m : ℕ, ∃ C : ℝ, ∀ t ∈ Ico 0 T, ∀ x ∈ Icc c d, |phi (-X) X h m t x| ≤ C) ∧
    (∀ j : ℕ, 1 ≤ j → ∃ C : ℝ, ∀ t ∈ Ico 0 T, ∀ x ∈ Icc c d, |dxk (-X) X h j t x| ≤ C) ∧
    ∃ G : ℕ → ℝ → ℝ,
      (∀ j, TendstoUniformlyOn (fun t x => dxk (-X) X h j t x) (G j) (𝓝[<] T) (Icc c d)) ∧
      ContDiffOn ℝ ∞ (G 0) (Icc c d) ∧ ∀ j, ∀ x ∈ Icc c d, iteratedDerivWithin j (G 0) (Icc c d) x = G j x := by
  have H := P3Hyp_of_graphCDF hX hT hG
  obtain ⟨h1, h2, -, -⟩ := P3_holds _ _ _ _ _ _ _ h H c d hac hcd.le hdb
  exact ⟨h1, h2, P3_limit_smooth_of_P3 H hac hcd hdb⟩

/-- info: 'CWFlow.Hairclip.P3.vkap_eq_Gop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vkap_eq_Gop
/-- info: 'CWFlow.Hairclip.P3.P3Hyp_of_graphCDF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms P3Hyp_of_graphCDF
/-- info: 'CWFlow.Hairclip.P3.P3Hyp_of_graphCDF_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms P3Hyp_of_graphCDF_closed
/-- info: 'CWFlow.Hairclip.P3.P3_of_graphCDF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms P3_of_graphCDF

end CWFlow.Hairclip.P3
