import CWFlow.Hairclip.P3.InductionA

/-!
# WP-27, Steps 4–6 and the induction `P(m)` (l.74–106), uniform over the class

`Good m`: on every window `a < α < β < b`, `SupW n` for `n ≤ m` and `IntW n` for `n ≤ m + 2` (this is `P(m)` of
l.87, with the dependence clause). `good_all : ∀ m ≥ 1, Good m`.
-/

open Set Real Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.P3

open CWFlow.Hairclip.LemmaO

variable {a b T Sg K E : ℝ} {h₀ : ℝ → ℝ}

def Good (a b T Sg K E : ℝ) (h₀ : ℝ → ℝ) (m : ℕ) : Prop :=
  ∀ α β, a < α → α < β → β < b →
    (∀ n ≤ m, SupW a b T Sg K E h₀ n α β) ∧ (∀ n ≤ m + 2, IntW a b T Sg K E h₀ n α β)

theorem P3Hyp.Sg_nonneg {h : ℝ × ℝ → ℝ} (H : P3Hyp a b 0 T Sg K E h) : 0 ≤ Sg :=
  (abs_nonneg _).trans (H.slope 0 ⟨le_rfl, H.hT⟩ a ⟨le_rfl, H.hab.le⟩)

theorem P3Hyp.K_nonneg {h : ℝ × ℝ → ℝ} (H : P3Hyp a b 0 T Sg K E h) : 0 ≤ K :=
  (abs_nonneg _).trans (H.curv 0 ⟨le_rfl, H.hT⟩ a ⟨le_rfl, H.hab.le⟩)

/-- The time `(t + T)/2` used to put `t ∈ [0, T)` inside a rectangle. -/
theorem mid_mem {t T : ℝ} (ht : t ∈ Ico 0 T) : (t + T) / 2 ∈ Ioo 0 T ∧ t ∈ Icc 0 ((t + T) / 2) :=
  ⟨⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩, ⟨ht.1, by linarith [ht.2]⟩⟩

/-- `SupW ⟹ IntW`. -/
theorem int_of_sup {n : ℕ} {α β : ℝ} (hα : a ≤ α) (hαβ : α ≤ β) (hβ : β ≤ b) (hS : SupW a b T Sg K E h₀ n α β) :
    IntW a b T Sg K E h₀ n α β := by
  obtain ⟨C, hC⟩ := hS
  refine ⟨max C 0 * T, fun h hh t₁ ht₁ => ?_⟩
  have Cx := hh.1.rctx ht₁.1 ht₁.2
  have hc : ContinuousOn (fun t => AnS a b h α β n t) (Icc 0 t₁) :=
    (Cx.cont_An hα hαβ hβ n).congr fun t ht => (hh.1.An_eq ht₁.1 ht₁.2 hα hαβ hβ n ht).symm
  calc ∫ t in (0 : ℝ)..t₁, AnS a b h α β n t ≤ ∫ t in (0 : ℝ)..t₁, max C 0 :=
        intervalIntegral.integral_mono_on ht₁.1.le (hc.intervalIntegrable_of_Icc ht₁.1.le) intervalIntegrable_const
          fun t ht => (hC h hh t ⟨ht.1, ht.2.trans_lt ht₁.2⟩).trans (le_max_left _ _)
    _ = max C 0 * t₁ := by simp; ring
    _ ≤ max C 0 * T := mul_le_mul_of_nonneg_left ht₁.2.le (le_max_right _ _)

theorem sup0 {α β : ℝ} (hα : a ≤ α) (hαβ : α ≤ β) (hβ : β ≤ b) : SupW a b T Sg K E h₀ 0 α β :=
  ⟨K ^ 2 * (β - α), fun h hh t ht => by
    obtain ⟨h1, h2⟩ := mid_mem ht
    rw [← hh.1.An_eq h1.1 h1.2 hα hαβ hβ 0 h2]
    exact (hh.1.rctx h1.1 h1.2).An0_le hα hαβ hβ h2⟩

theorem sup1 {α β : ℝ} (hα : a ≤ α) (hαβ : α ≤ β) (hβ : β ≤ b) : SupW a b T Sg K E h₀ 1 α β :=
  ⟨E, fun h hh t ht => by
    obtain ⟨h1, h2⟩ := mid_mem ht
    rw [← hh.1.An_eq h1.1 h1.2 hα hαβ hβ 1 h2]
    exact (hh.1.rctx h1.1 h1.2).An1_le hα hαβ hβ h2⟩

/-- The window `[c − 2δ, d + 2δ]`, `δ = min(c − a, b − d)/3`. -/
def dl (a b c d : ℝ) : ℝ := min (c - a) (b - d) / 3

theorem dl_spec {c d : ℝ} (hac : a < c) (hdb : d < b) :
    0 < dl a b c d ∧ a < c - 2 * dl a b c d ∧ d + 2 * dl a b c d < b := by
  have h1 : min (c - a) (b - d) ≤ c - a := min_le_left _ _
  have h2 : min (c - a) (b - d) ≤ b - d := min_le_right _ _
  have h3 : 0 < min (c - a) (b - d) := lt_min (by linarith) (by linarith)
  unfold dl; refine ⟨by positivity, by linarith, by linarith⟩

/-- Nonnegativity of the data, from any member of the class. -/
theorem data_nonneg {h : ℝ × ℝ → ℝ} (hh : Cls a b T Sg K E h₀ h) : 0 ≤ Sg ∧ 0 ≤ K ∧ 0 ≤ E := by
  have H := hh.1
  have hT := H.hT
  have C := H.rctx (t₁ := T / 2) (by linarith) (by linarith)
  refine ⟨H.Sg_nonneg, H.K_nonneg, (An_nonneg (t₁ := T / 2) (h := h) (a := a) (b := b) H.hab.le 1 0).trans
    (C.An1_le le_rfl H.hab.le le_rfl ⟨le_rfl, by linarith⟩)⟩

/-- **Step 4** at the statement level: `IntW 2` on every window. -/
theorem intW2 {c d : ℝ} (hac : a < c) (hcd : c ≤ d) (hdb : d < b) : IntW a b T Sg K E h₀ 2 c d := by
  by_cases hne : ∃ h, Cls a b T Sg K E h₀ h
  swap
  · exact ⟨0, fun h hh => absurd ⟨h, hh⟩ hne⟩
  obtain ⟨hs, hs_cls⟩ := hne
  obtain ⟨hSg, hK, hE⟩ := data_nonneg hs_cls
  obtain ⟨hδ, hα, hβ⟩ := dl_spec hac hdb
  set δ := dl a b c d
  have hαβ : c - 2 * δ < d + 2 * δ := by linarith
  obtain ⟨C0, hC0⟩ := int_of_sup hα.le hαβ.le hβ.le (sup0 (T := T) (Sg := Sg) (K := K) (E := E) (h₀ := h₀)
    hα.le hαβ.le hβ.le)
  obtain ⟨C1, hC1⟩ := int_of_sup hα.le hαβ.le hβ.le (sup1 (T := T) (Sg := Sg) (K := K) (E := E) (h₀ := h₀)
    hα.le hαβ.le hβ.le)
  have hcB : 0 ≤ cB4 Sg K E (S1 / δ) (S2 / δ ^ 2) (c - 2 * δ) (d + 2 * δ) := by
    unfold cB4; have : 0 ≤ d + 2 * δ - (c - 2 * δ) := by linarith
    have : 0 ≤ S1 / δ := by unfold S1; positivity
    positivity
  have := close_S (T := T) (Sg := Sg) (K := K) (E := E) (h₀ := h₀) hac hcd hdb hδ hα.le hβ.le 0 le_rfl hcB
    (I23 := 0) (Im := cB4 Sg K E (S1 / δ) (S2 / δ ^ 2) (c - 2 * δ) (d + 2 * δ) * (T + C0 + C1))
    (fun h hh t₁ ht₁ => step4 (hh.1.rctx ht₁.1 ht₁.2) hSg hα.le hαβ.le hβ.le (ctf_cut hcd hδ))
    (fun h hh t₁ ht₁ => by simp)
    (fun h hh t₁ ht₁ => hh.1.int_bound ht₁.1 ht₁.2 hα.le hαβ.le hβ.le hcB 0 1 (hC0 h hh t₁ ht₁) (hC1 h hh t₁ ht₁))
  exact this.2

/-- **Step 5** at the statement level: `IntW 3` on every window. -/
theorem intW3 {c d : ℝ} (hac : a < c) (hcd : c ≤ d) (hdb : d < b) : IntW a b T Sg K E h₀ 3 c d := by
  by_cases hne : ∃ h, Cls a b T Sg K E h₀ h
  swap
  · exact ⟨0, fun h hh => absurd ⟨h, hh⟩ hne⟩
  obtain ⟨hs, hs_cls⟩ := hne
  obtain ⟨hSg, hK, hE⟩ := data_nonneg hs_cls
  obtain ⟨hδ, hα, hβ⟩ := dl_spec hac hdb
  set δ := dl a b c d
  have hαβ : c - 2 * δ < d + 2 * δ := by linarith
  obtain ⟨C1, hC1⟩ := int_of_sup hα.le hαβ.le hβ.le (sup1 (T := T) (Sg := Sg) (K := K) (E := E) (h₀ := h₀)
    hα.le hαβ.le hβ.le)
  obtain ⟨C2, hC2⟩ := intW2 (T := T) (Sg := Sg) (K := K) (E := E) (h₀ := h₀) hα hαβ.le hβ
  have hcB : 0 ≤ cB5 Sg K E (S1 / δ) (S2 / δ ^ 2) (c - 2 * δ) (d + 2 * δ) := by
    unfold cB5
    have := Lw_nonneg hαβ Sg; have := vbar_nonneg Sg; have := th5_pos Sg
    have : 0 ≤ S1 / δ := by unfold S1; positivity
    have : 0 ≤ ka5 Sg E (c - 2 * δ) (d + 2 * δ) := by
      unfold ka5; have : 0 ≤ d + 2 * δ - (c - 2 * δ) := by linarith
      positivity
    positivity
  have := close_S (T := T) (Sg := Sg) (K := K) (E := E) (h₀ := h₀) hac hcd hdb hδ hα.le hβ.le 1 le_rfl hcB
    (I23 := 0) (Im := cB5 Sg K E (S1 / δ) (S2 / δ ^ 2) (c - 2 * δ) (d + 2 * δ) * (T + C1 + C2))
    (fun h hh t₁ ht₁ => step5 (hh.1.rctx ht₁.1 ht₁.2) hSg hα.le hαβ hβ.le (ctf_cut hcd hδ))
    (fun h hh t₁ ht₁ => by simp)
    (fun h hh t₁ ht₁ => hh.1.int_bound ht₁.1 ht₁.2 hα.le hαβ.le hβ.le hcB 1 2 (hC1 h hh t₁ ht₁) (hC2 h hh t₁ ht₁))
  exact this.2

/-- `P(1)` (l.87). -/
theorem good1 : Good a b T Sg K E h₀ 1 := by
  intro α β hα hαβ hβ
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact sup0 hα.le hαβ.le hβ.le
    · exact sup1 hα.le hαβ.le hβ.le
  · rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
    · exact int_of_sup hα.le hαβ.le hβ.le (sup0 hα.le hαβ.le hβ.le)
    · exact int_of_sup hα.le hαβ.le hβ.le (sup1 hα.le hαβ.le hβ.le)
    · exact intW2 hα hαβ.le hβ
    · exact intW3 hα hαβ.le hβ

/-- Finitely many `SupW` give one constant. -/
theorem sup_upto {α β : ℝ} (k : ℕ) (hS : ∀ n ≤ k, SupW a b T Sg K E h₀ n α β) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ h, Cls a b T Sg K E h₀ h → ∀ t ∈ Ico 0 T, ∀ n ≤ k, AnS a b h α β n t ≤ C₀ := by
  induction k with
  | zero =>
    obtain ⟨C, hC⟩ := hS 0 le_rfl
    exact ⟨max C 0, le_max_right _ _, fun h hh t ht n hn => by
      rw [Nat.le_zero.1 hn]; exact (hC h hh t ht).trans (le_max_left _ _)⟩
  | succ k ih =>
    obtain ⟨C₀, h0, hC₀⟩ := ih fun n hn => hS n (by omega)
    obtain ⟨C, hC⟩ := hS (k + 1) le_rfl
    refine ⟨max C₀ C, le_max_of_le_left h0, fun h hh t ht n hn => ?_⟩
    rcases (show n ≤ k ∨ n = k + 1 by omega) with h' | rfl
    · exact (hC₀ h hh t ht n h').trans (le_max_left _ _)
    · exact (hC h hh t ht).trans (le_max_right _ _)

/-- **Step 6** at the statement level: `P(m − 1) ⟹ P(m)`, `m ≥ 2`. -/
theorem good_succ {m : ℕ} (hm : 2 ≤ m) (hG : Good a b T Sg K E h₀ (m - 1)) : Good a b T Sg K E h₀ m := by
  intro c d hac hcd hdb
  by_cases hne : ∃ h, Cls a b T Sg K E h₀ h
  swap
  · exact ⟨fun n _ => ⟨0, fun h hh => absurd ⟨h, hh⟩ hne⟩, fun n _ => ⟨0, fun h hh => absurd ⟨h, hh⟩ hne⟩⟩
  obtain ⟨hs, hs_cls⟩ := hne
  obtain ⟨hSg, hK, hE⟩ := data_nonneg hs_cls
  obtain ⟨hδ, hα, hβ⟩ := dl_spec hac hdb
  set δ := dl a b c d
  have hαβ : c - 2 * δ < d + 2 * δ := by linarith
  obtain ⟨hGs, hGi⟩ := hG (c - 2 * δ) (d + 2 * δ) hα hαβ hβ
  obtain ⟨C₀, hC₀0, hC₀⟩ := sup_upto (m - 1) hGs
  obtain ⟨C2, hC2⟩ := hGi 2 (by omega)
  obtain ⟨C3, hC3⟩ := hGi 3 (by omega)
  obtain ⟨Cm, hCm⟩ := hGi m (by omega)
  obtain ⟨Cm1, hCm1⟩ := hGi (m + 1) (by omega)
  have hcA : 0 ≤ cA6 Sg K E (Nq m) (dq m) (c - 2 * δ) (d + 2 * δ) := by
    unfold cA6 La6
    have := Lw_nonneg hαβ Sg; have := vbar_nonneg Sg; have := Nq_nonneg m; have := dq_pos m
    positivity
  have hcB : 0 ≤ cB6 Sg K (S1 / δ) (S2 / δ ^ 2) (Nq m) C₀ (c - 2 * δ) (d + 2 * δ) m := by
    unfold cB6
    have := Lw_nonneg hαβ Sg; have := vbar_nonneg Sg; have := Nq_nonneg m
    have : 0 ≤ S1 / δ := by unfold S1; positivity
    positivity
  have hcd' := (close_S (T := T) (Sg := Sg) (K := K) (E := E) (h₀ := h₀) hac hcd.le hdb hδ hα.le hβ.le m hcA hcB
    (I23 := cA6 Sg K E (Nq m) (dq m) (c - 2 * δ) (d + 2 * δ) * (T + C2 + C3))
    (Im := cB6 Sg K (S1 / δ) (S2 / δ ^ 2) (Nq m) C₀ (c - 2 * δ) (d + 2 * δ) m * (T + Cm + Cm1))
    (fun h hh t₁ ht₁ => step6 (hh.1.rctx ht₁.1 ht₁.2) hSg hα.le hαβ hβ.le (ctf_cut hcd.le hδ) hm hC₀0
      (fun t ht n hn => by
        rw [hh.1.An_eq ht₁.1 ht₁.2 hα.le hαβ.le hβ.le n ht]
        exact hC₀ h hh t ⟨ht.1, ht.2.trans_lt ht₁.2⟩ n hn))
    (fun h hh t₁ ht₁ => hh.1.int_bound ht₁.1 ht₁.2 hα.le hαβ.le hβ.le hcA 2 3 (hC2 h hh t₁ ht₁) (hC3 h hh t₁ ht₁))
    (fun h hh t₁ ht₁ => hh.1.int_bound ht₁.1 ht₁.2 hα.le hαβ.le hβ.le hcB m (m + 1) (hCm h hh t₁ ht₁)
      (hCm1 h hh t₁ ht₁)))
  obtain ⟨hGs', hGi'⟩ := hG c d hac hcd hdb
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · rcases (show n ≤ m - 1 ∨ n = m by omega) with h' | rfl
    · exact hGs' n h'
    · exact hcd'.1
  · rcases (show n ≤ m - 1 + 2 ∨ n = m + 2 by omega) with h' | rfl
    · exact hGi' n h'
    · exact hcd'.2

/-- **`P(m)` for every `m ≥ 1`** (l.86–106). -/
theorem good_all : ∀ m, 1 ≤ m → Good a b T Sg K E h₀ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exact good1
    · exact good_succ (by omega) (by simpa using ih hpos)

end CWFlow.Hairclip.P3
