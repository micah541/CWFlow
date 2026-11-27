import CWFlow.Hairclip.P3.Step7Conv

/-!
# WP-27: (P3′) — Proposition 1 and Corollary 2 (A) of `author_items.tex`, proved

* `P3_holds : P3_statement` (Proposition 1, l.52–57, general `t₀`, via the time shift);
* `P3_uniform_holds : P3_uniform_statement` (the dependence clause, l.56);
* `P3_corA_holds : P3_corA_statement` (Corollary 2 (A), l.99–100, its analytic content).
-/

open Set Real Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.P3

open CWFlow.Hairclip.LemmaO

theorem tendsto_sub_nhdsLT (T t₀ : ℝ) : Tendsto (fun t => t - t₀) (𝓝[<] T) (𝓝[<] (T - t₀)) :=
  tendsto_nhdsWithin_iff.2 ⟨((continuous_sub_right t₀).tendsto T).mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun t ht => sub_lt_sub_right (show t < T from ht) t₀⟩

/-- **Proposition 1** (`author_items.tex` l.52–57). -/
theorem P3_holds : P3_statement := by
  intro a b t₀ T Sg K E h H c d hac hcd hdb
  have H' := H.shift
  have mem : ∀ {t}, t ∈ Ico t₀ T → t - t₀ ∈ Ico 0 (T - t₀) := fun ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨fun m => ?_, fun j hj => ?_, fun j => ?_, fun j => ?_⟩
  · obtain ⟨C, hC⟩ := phi_bound0 (T := T - t₀) (Sg := Sg) (K := K) (E := E)
      (h₀ := fun x => shift t₀ h (0, x)) m hac hcd hdb
    refine ⟨C, fun t ht x hx => ?_⟩
    have := hC (shift t₀ h) ⟨H', fun _ _ => rfl⟩ (t - t₀) (mem ht) x hx
    rwa [phi_shift, sub_add_cancel] at this
  · obtain ⟨C, hC⟩ := dxk_bdd H' hac hcd hdb j hj
    refine ⟨C, fun t ht x hx => ?_⟩
    have := hC (t - t₀) (mem ht) x hx
    rwa [dxk_shift, sub_add_cancel] at this
  · obtain ⟨C, -, hC⟩ := dth_bdd H' hac hcd hdb j
    refine ⟨C, fun t ht x hx => ?_⟩
    have hx' : x ∈ Icc a b := ⟨hac.le.trans hx.1, hx.2.trans hdb.le⟩
    have e : iteratedDerivWithin j (fun y => dth t₀ T h t y) (Icc a b) x =
        iteratedDerivWithin j (fun y => dth 0 (T - t₀) (shift t₀ h) (t - t₀) y) (Icc a b) x :=
      iteratedDerivWithin_congr (fun y hy => by
        simp only [dth_shift H (mem ht) hy, sub_add_cancel]) hx'
    rw [e]; exact hC (t - t₀) (mem ht) x hx
  · obtain ⟨g, hg⟩ := dxk_conv H' hac hcd hdb j
    refine ⟨g, Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
    have := (tendsto_sub_nhdsLT T t₀).eventually (Metric.tendstoUniformlyOn_iff.1 hg ε hε)
    filter_upwards [this] with t ht x hx
    have := ht x hx
    rwa [dxk_shift, sub_add_cancel] at this

/-- **Proposition 1, dependence clause** (l.56). -/
theorem P3_uniform_holds : P3_uniform_statement := by
  intro a b t₀ T Sg K E h₀ c d hac hcd hdb m
  obtain ⟨C, hC⟩ := phi_bound0 (T := T - t₀) (Sg := Sg) (K := K) (E := E) (h₀ := h₀) m hac hcd hdb
  refine ⟨C, fun h H hinit t ht x hx => ?_⟩
  have := hC (shift t₀ h) ⟨H.shift, fun y hy => by simp only [shift, zero_add]; exact hinit y hy⟩
    (t - t₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x hx
  rwa [phi_shift, sub_add_cancel] at this

/-! ## Corollary 2 (A) -/

section corA
variable {X T K₂ K₃ : ℝ} {h : ℝ × ℝ → ℝ}

/-- `κ_s = v⁻⁴ h_xxx − 3 h_x h_xx² v⁻⁶` on a rectangle. -/
theorem Phi1_formula {t₁ a b : ℝ} (ht : 0 < t₁) (hab : a < b) (hh : Sm t₁ a b h) {t x : ℝ}
    (hq : (t, x) ∈ rect t₁ a b) :
    Phi t₁ a b h 1 (t, x) = pdx t₁ a b (pdx t₁ a b (Pf t₁ a b h)) (t, x) * Wf t₁ a b h (t, x) ^ 4 -
      3 * Pf t₁ a b h (t, x) * pdx t₁ a b (Pf t₁ a b h) (t, x) ^ 2 * Wf t₁ a b h (t, x) ^ 6 := by
  have hP := sm_P ht hab hh
  have hW := sm_W ht hab hh
  have d1 := (hx_of (hP.pdx ht hab) hq).mul ((hx_of hW hq).pow 3)
  have hK := pdx_eq (u := Kf t₁ a b h) hab (sm_K ht hab hh) hq d1
  show Wf t₁ a b h (t, x) * pdx t₁ a b (Kf t₁ a b h) (t, x) = _
  rw [hK, pdx_W ht hab hh hq]
  simp only [Kf, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have eWV := Wf_mul_Vf (t₁ := t₁) (a := a) (b := b) (h := h) (t, x)
  ring

/-- **Corollary 2 (A)** (l.99–100): the hypotheses (i)–(iii) of Proposition 1 on a Lemma O cylinder. -/
theorem P3_corA_holds : P3_corA_statement := by
  intro X t₀ T K₂ K₃ h hX hT hsmooth heqn hslope hcurv hl2
  have hab : -X < X := by linarith
  -- the shifted function and the rectangle through `t`
  have hs' : ContDiffOn ℝ ∞ (shift t₀ h) (Ico 0 (T - t₀) ×ˢ Icc (-X) X) := by
    have hmap : ContDiff ℝ ∞ (fun q : ℝ × ℝ => ((q.1 + t₀, q.2) : ℝ × ℝ)) := by fun_prop
    exact hsmooth.comp hmap.contDiffOn (fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩)
  refine ⟨hab, hT, hsmooth, heqn, hslope, fun t ht x hx => ?_, fun t ht => ?_⟩
  · -- (ii): `|κ| = |h_xx| v⁻³ ≤ K₂`
    have hg : 1 ≤ gv (-X) X h t x := one_le_gv t x
    have h3 : 0 < gv (-X) X h t x ^ 3 := by positivity
    have hi : (gv (-X) X h t x ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hg)
    rw [kap, abs_mul, abs_of_pos (inv_pos.2 h3)]
    calc |dxk (-X) X h 2 t x| * (gv (-X) X h t x ^ 3)⁻¹ ≤ |dxk (-X) X h 2 t x| * 1 :=
          mul_le_mul_of_nonneg_left hi (abs_nonneg _)
      _ ≤ K₂ := by rw [mul_one]; exact hcurv t ht x hx
  · -- (iii): `∫ κ_s² ≤ 2K₃² + (9/4) X K₂⁴`
    set s := t - t₀
    have hsI : s ∈ Ico 0 (T - t₀) := ⟨by simp only [s]; linarith [ht.1], by simp only [s]; linarith [ht.2]⟩
    set t₁ := (s + (T - t₀)) / 2
    have ht₁ : 0 < t₁ := by simp only [t₁]; linarith [hsI.1, hsI.2]
    have hT₁ : t₁ < T - t₀ := by simp only [t₁]; linarith [hsI.2]
    have hsub : rect t₁ (-X) X ⊆ Ico 0 (T - t₀) ×ˢ Icc (-X) X :=
      prod_mono (fun r hr => ⟨hr.1, hr.2.trans_lt hT₁⟩) le_rfl
    have hsm : Sm t₁ (-X) X (shift t₀ h) := hs'.mono hsub
    have hsI' : s ∈ Icc 0 t₁ := ⟨hsI.1, by simp only [t₁]; linarith [hsI.2]⟩
    have hts : s + t₀ = t := by simp only [s]; ring
    -- identifications on the slice
    have e1 : ∀ k : ℕ, ∀ y ∈ Icc (-X) X, dxk (-X) X h k t y = (pdx t₁ (-X) X)^[k] (shift t₀ h) (s, y) := by
      intro k y hy
      rw [← hts, ← dxk_shift]
      exact iteratedDerivWithin_eq_pdx_iterate hsm ht₁ hab hsI' k y hy
    have ephi : ∀ y ∈ Icc (-X) X, phi (-X) X h 1 t y = Phi t₁ (-X) X (shift t₀ h) 1 (s, y) := by
      intro y hy
      have hq : (s, y) ∈ rect t₁ (-X) X := ⟨hsI', hy⟩
      have e0 : ∀ z ∈ Icc (-X) X, phi (-X) X h 0 t z = Phi t₁ (-X) X (shift t₀ h) 0 (s, z) := by
        intro z hz
        simp only [phi, kap, gv, e1 1 z hz, e1 2 z hz, Phi, Kf, Wf, Vf, Pf, inv_pow]
        rfl
      show (gv (-X) X h t y)⁻¹ * derivWithin (fun z => phi (-X) X h 0 t z) (Icc (-X) X) y = _
      rw [derivWithin_congr (f := fun z => Phi t₁ (-X) X (shift t₀ h) 0 (s, z)) e0 (e0 y hy),
        derivWithin_eq_pdx (sm_Phi ht₁ hab hsm 0) hab hq]
      simp only [gv, e1 1 y hy, Phi, Wf, Vf, Pf]
      rfl
    have hint : ∀ y ∈ Icc (-X) X, phi (-X) X h 1 t y ^ 2 ≤ 2 * dxk (-X) X h 3 t y ^ 2 + 9 / 8 * K₂ ^ 4 := by
      intro y hy
      have hq : (s, y) ∈ rect t₁ (-X) X := ⟨hsI', hy⟩
      rw [ephi y hy, Phi1_formula ht₁ hab hsm hq]
      have h3 : dxk (-X) X h 3 t y = pdx t₁ (-X) X (pdx t₁ (-X) X (Pf t₁ (-X) X (shift t₀ h))) (s, y) := by
        rw [e1 3 y hy]; rfl
      have h2 : dxk (-X) X h 2 t y = pdx t₁ (-X) X (Pf t₁ (-X) X (shift t₀ h)) (s, y) := by rw [e1 2 y hy]; rfl
      have h1 : dxk (-X) X h 1 t y = Pf t₁ (-X) X (shift t₀ h) (s, y) := by rw [e1 1 y hy]; rfl
      rw [h3]
      have bP := h1 ▸ hslope t ht y hy
      have bK := h2 ▸ hcurv t ht y hy
      set P := Pf t₁ (-X) X (shift t₀ h) (s, y)
      set H2 := pdx t₁ (-X) X (Pf t₁ (-X) X (shift t₀ h)) (s, y)
      set H3 := pdx t₁ (-X) X (pdx t₁ (-X) X (Pf t₁ (-X) X (shift t₀ h))) (s, y)
      set W := Wf t₁ (-X) X (shift t₀ h) (s, y)
      have hW0 : 0 ≤ W := (Wf_pos _).le
      have hW1 : W ≤ 1 := Wf_le_one _
      have hP2 : P ^ 2 ≤ 1 / 16 := by
        have := sq_le_of_abs_le bP; norm_num at this ⊢; linarith
      have hH4 : H2 ^ 4 ≤ K₂ ^ 4 := by
        have := sq_le_of_abs_le bK
        calc H2 ^ 4 = (H2 ^ 2) ^ 2 := by ring
          _ ≤ (K₂ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) this 2
          _ = K₂ ^ 4 := by ring
      have w8 : W ^ 8 ≤ 1 := pow_le_one₀ hW0 hW1
      have w12 : W ^ 12 ≤ 1 := pow_le_one₀ hW0 hW1
      have q : (H3 * W ^ 4 - 3 * P * H2 ^ 2 * W ^ 6) ^ 2 ≤ 2 * (H3 ^ 2 * W ^ 8) + 2 * (9 * (P ^ 2 * H2 ^ 4) * W ^ 12) := by
        nlinarith [sq_nonneg (H3 * W ^ 4 + 3 * P * H2 ^ 2 * W ^ 6)]
      have q1 : H3 ^ 2 * W ^ 8 ≤ H3 ^ 2 := by nlinarith [sq_nonneg H3]
      have q2 : P ^ 2 * H2 ^ 4 ≤ 1 / 16 * K₂ ^ 4 :=
        mul_le_mul hP2 hH4 (by positivity) (by norm_num)
      have q3 : 9 * (P ^ 2 * H2 ^ 4) * W ^ 12 ≤ 9 * (P ^ 2 * H2 ^ 4) := by
        have : 0 ≤ 9 * (P ^ 2 * H2 ^ 4) := by positivity
        nlinarith
      linarith
    -- integrate
    have cs : ContinuousOn (fun y => Phi t₁ (-X) X (shift t₀ h) 1 (s, y) ^ 2) (Icc (-X) X) :=
      (slice_cont (sm_Phi ht₁ hab hsm 1) hsI' le_rfl le_rfl).pow 2
    have c3 : ContinuousOn (fun y => (pdx t₁ (-X) X)^[3] (shift t₀ h) (s, y) ^ 2) (Icc (-X) X) :=
      (slice_cont (contDiffOn_pdx_iterate hsm ht₁ hab 3) hsI' le_rfl le_rfl).pow 2
    have iL : IntervalIntegrable (fun y => phi (-X) X h 1 t y ^ 2) volume (-X) X :=
      (cs.congr fun y hy => by simp only [ephi y hy]).intervalIntegrable_of_Icc hab.le
    have i3 : IntervalIntegrable (fun y => dxk (-X) X h 3 t y ^ 2) volume (-X) X :=
      (c3.congr fun y hy => by simp only [e1 3 y hy]).intervalIntegrable_of_Icc hab.le
    have hmono := intervalIntegral.integral_mono_on hab.le iL ((i3.const_mul 2).add intervalIntegrable_const) hint
    rw [intervalIntegral.integral_add (i3.const_mul 2) intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at hmono
    have := hl2 t ht
    nlinarith

end corA

/-- info: 'CWFlow.Hairclip.P3.P3_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms P3_holds
/-- info: 'CWFlow.Hairclip.P3.P3_uniform_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms P3_uniform_holds
/-- info: 'CWFlow.Hairclip.P3.P3_corA_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms P3_corA_holds

end CWFlow.Hairclip.P3
