import CWFlow.Hairclip.Cells.Statement
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# WP-22: proof of the reflected-integral lemma (`flux2_lemma_v44.tex`, Lemma `F:lem:Z`)

`reflZ φ s τ₁ τ = 2 rsup f τ₁ τ`, `f = φ − s`, `rsup f τ₁ τ = sup_{σ ∈ [τ₁, τ]} ∫_σ^τ f`.
Continuity of `rsup` is by domination: `|rsup t′ − rsup t| ≤ F t′ − F t`, `F t = ∫_{τ₁}^t |f|`.
-/

open Set Real MeasureTheory intervalIntegral Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Cells

/-- `sup_{σ ∈ [τ₁, τ]} ∫_σ^τ f`. -/
def rsup (f : ℝ → ℝ) (τ₁ τ : ℝ) : ℝ := sSup ((fun σ => ∫ u in σ..τ, f u) '' Icc τ₁ τ)

theorem reflZ_eq (φ : ℝ → ℝ) (s τ₁ τ : ℝ) : reflZ φ s τ₁ τ = 2 * rsup (fun u => φ u - s) τ₁ τ := rfl

section rsup

variable {f : ℝ → ℝ} {τ₁ τ' : ℝ}

theorem ii_mono (hf : IntervalIntegrable f volume τ₁ τ') {a b : ℝ} (ha : a ∈ Icc τ₁ τ') (hb : b ∈ Icc τ₁ τ') :
    IntervalIntegrable f volume a b :=
  hf.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (ha.1.trans ha.2)]; exact ha)
    (by rw [uIcc_of_le (ha.1.trans ha.2)]; exact hb))

theorem integral_le_absTot {a b : ℝ} (hab : a ≤ b) : (∫ u in a..b, f u) ≤ ∫ u in a..b, |f u| :=
  (le_abs_self _).trans (abs_integral_le_integral_abs hab)

theorem rsup_bdd (hf : IntervalIntegrable f volume τ₁ τ') {τ : ℝ} (hτ : τ ∈ Icc τ₁ τ') :
    BddAbove ((fun σ => ∫ u in σ..τ, f u) '' Icc τ₁ τ) := by
  refine ⟨∫ u in τ₁..τ', |f u|, ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩
  refine (integral_le_absTot hσ.2).trans ?_
  exact integral_mono_interval hσ.1 hσ.2 hτ.2 (Eventually.of_forall fun _ => abs_nonneg _) hf.abs

theorem le_rsup (hf : IntervalIntegrable f volume τ₁ τ') {τ σ : ℝ} (hτ : τ ∈ Icc τ₁ τ') (hσ : σ ∈ Icc τ₁ τ) :
    (∫ u in σ..τ, f u) ≤ rsup f τ₁ τ :=
  le_csSup (rsup_bdd hf hτ) ⟨σ, hσ, rfl⟩

theorem rsup_le {τ C : ℝ} (hτ : τ₁ ≤ τ) (h : ∀ σ ∈ Icc τ₁ τ, (∫ u in σ..τ, f u) ≤ C) : rsup f τ₁ τ ≤ C :=
  csSup_le ⟨_, ⟨τ, ⟨hτ, le_rfl⟩, rfl⟩⟩ (by rintro _ ⟨σ, hσ, rfl⟩; exact h σ hσ)

theorem rsup_nonneg (hf : IntervalIntegrable f volume τ₁ τ') {τ : ℝ} (hτ : τ ∈ Icc τ₁ τ') : 0 ≤ rsup f τ₁ τ := by
  have := le_rsup hf hτ ⟨hτ.1, le_rfl⟩
  simpa using this

/-- `rsup t ≥ rsup t₀ + ∫_{t₀}^t f`. -/
theorem rsup_incr (hf : IntervalIntegrable f volume τ₁ τ') {t₀ t : ℝ} (h0 : τ₁ ≤ t₀) (h01 : t₀ ≤ t) (ht : t ≤ τ') :
    rsup f τ₁ t₀ + ∫ u in t₀..t, f u ≤ rsup f τ₁ t := by
  have hle : rsup f τ₁ t₀ ≤ rsup f τ₁ t - ∫ u in t₀..t, f u := by
    refine rsup_le h0 fun σ hσ => ?_
    have h1 := le_rsup hf ⟨h0.trans h01, ht⟩ (⟨hσ.1, hσ.2.trans h01⟩ : σ ∈ Icc τ₁ t)
    rw [← integral_add_adjacent_intervals (ii_mono hf ⟨hσ.1, hσ.2.trans (h01.trans ht)⟩ ⟨h0, h01.trans ht⟩)
      (ii_mono hf ⟨h0, h01.trans ht⟩ ⟨h0.trans h01, ht⟩)] at h1
    linarith
  linarith

/-- `rsup t′ ≤ rsup t + ∫_t^{t′} |f|`. -/
theorem rsup_upper (hf : IntervalIntegrable f volume τ₁ τ') {t t' : ℝ} (h0 : τ₁ ≤ t) (h01 : t ≤ t') (ht : t' ≤ τ') :
    rsup f τ₁ t' ≤ rsup f τ₁ t + ∫ u in t..t', |f u| := by
  have hnn := rsup_nonneg hf ⟨h0, h01.trans ht⟩
  refine rsup_le (h0.trans h01) fun σ hσ => ?_
  rcases le_total σ t with hσt | hσt
  · rw [← integral_add_adjacent_intervals (ii_mono hf ⟨hσ.1, hσt.trans (h01.trans ht)⟩ ⟨h0, h01.trans ht⟩)
      (ii_mono hf ⟨h0, h01.trans ht⟩ ⟨h0.trans h01, ht⟩)]
    have h1 := le_rsup hf ⟨h0, h01.trans ht⟩ ⟨hσ.1, hσt⟩
    have h2 := integral_le_absTot (f := f) h01
    linarith
  · have h1 := integral_le_absTot (f := f) hσ.2
    have h2 : (∫ u in σ..t', |f u|) ≤ ∫ u in t..t', |f u| :=
      integral_mono_interval hσt hσ.2 le_rfl (Eventually.of_forall fun _ => abs_nonneg _)
        (ii_mono hf ⟨h0, h01.trans ht⟩ ⟨h0.trans h01, ht⟩).abs
    linarith

theorem rsup_cont (hf : IntervalIntegrable f volume τ₁ τ') (hτ : τ₁ ≤ τ') :
    ContinuousOn (rsup f τ₁) (Icc τ₁ τ') := by
  set F : ℝ → ℝ := fun t => ∫ u in τ₁..t, |f u|
  have hFc : ContinuousOn F (Icc τ₁ τ') := by
    have := continuousOn_primitive_interval' hf.abs (left_mem_uIcc : τ₁ ∈ uIcc τ₁ τ')
    rwa [uIcc_of_le hτ] at this
  have hdiff : ∀ t ∈ Icc τ₁ τ', ∀ t' ∈ Icc τ₁ τ', t ≤ t' → (∫ u in t..t', |f u|) = F t' - F t := by
    intro t ht t' ht' _
    simp only [F]
    rw [integral_interval_sub_left (ii_mono hf ⟨le_rfl, hτ⟩ ht').abs (ii_mono hf ⟨le_rfl, hτ⟩ ht).abs]
  have hdom : ∀ t ∈ Icc τ₁ τ', ∀ t' ∈ Icc τ₁ τ', |rsup f τ₁ t' - rsup f τ₁ t| ≤ |F t' - F t| := by
    have key : ∀ t ∈ Icc τ₁ τ', ∀ t' ∈ Icc τ₁ τ', t ≤ t' →
        |rsup f τ₁ t' - rsup f τ₁ t| ≤ |F t' - F t| := by
      intro t ht t' ht' htt
      have h1 := rsup_incr hf ht.1 htt ht'.2
      have h2 := rsup_upper hf ht.1 htt ht'.2
      have h3 := integral_le_absTot (f := f) htt
      have h4 : -(∫ u in t..t', |f u|) ≤ ∫ u in t..t', f u := by
        have := neg_abs_le (∫ u in t..t', f u)
        have h5 := abs_integral_le_integral_abs (f := f) (μ := volume) htt
        linarith
      rw [hdiff t ht t' ht' htt] at h2 h4
      have hF : 0 ≤ F t' - F t := by
        rw [← hdiff t ht t' ht' htt]
        exact intervalIntegral.integral_nonneg htt fun _ _ => abs_nonneg _
      rw [abs_of_nonneg hF, abs_le]
      constructor <;> linarith
    intro t ht t' ht'
    rcases le_total t t' with h | h
    · exact key t ht t' ht' h
    · rw [abs_sub_comm, abs_sub_comm (F t')]; exact key t' ht' t ht h
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδF⟩ := Metric.continuousWithinAt_iff.1 (hFc t ht) ε hε
  refine ⟨δ, hδ, fun {t'} ht' hd => ?_⟩
  have := hδF ht' hd
  rw [Real.dist_eq] at this ⊢
  exact (hdom t ht t' ht').trans_lt this

end rsup

/-! ### The two statements -/

theorem reflected_integral : reflected_integral_statement := by
  intro φ s Cp Sp τ₁ τ' hτ hSp _ hφi hwin
  have hfi : IntervalIntegrable (fun u => φ u - s) volume τ₁ τ' := hφi.sub intervalIntegrable_const
  refine ⟨reflZ_self φ s τ₁, fun τ hτ' => ?_, ?_, fun t₀ t h0 h01 ht => ?_⟩
  · rw [reflZ_eq]
    refine ⟨by linarith [rsup_nonneg hfi hτ'], ?_⟩
    have : rsup (fun u => φ u - s) τ₁ τ ≤ Cp := by
      refine rsup_le hτ'.1 fun σ hσ => ?_
      have hw := hwin σ τ hσ.1 hσ.2 hτ'.2
      rw [intervalIntegral.integral_sub (ii_mono hφi ⟨hσ.1, hσ.2.trans hτ'.2⟩ hτ') intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      nlinarith [hσ.2]
    linarith
  · have := rsup_cont hfi hτ
    exact continuousOn_const.mul this
  · rw [reflZ_eq, reflZ_eq]
    have := rsup_incr hfi h0 h01 ht
    linarith

theorem reflected_Y : reflected_Y_statement := by
  intro Λ G φ s Cp Sp τ₁ τ' hτ hSp hφ0 hφi hwin hΛc hGi hE
  obtain ⟨_, hZb, hZc, hZi⟩ := reflected_integral φ s Cp Sp τ₁ τ' hτ hSp hφ0 hφi hwin
  refine ⟨hΛc.sub hZc, fun τ hτ' => ⟨by linarith [(hZb τ hτ').1], by linarith [(hZb τ hτ').2]⟩,
    fun t₀ t h0 h01 ht => ?_⟩
  have h1 := hE t₀ t h0 h01 ht
  have h2 := hZi t₀ t h0 h01 ht
  have hG := ii_mono hGi ⟨h0, h01.trans ht⟩ ⟨h0.trans h01, ht⟩
  have hφ := ii_mono hφi ⟨h0, h01.trans ht⟩ ⟨h0.trans h01, ht⟩
  have hsplit : (∫ u in t₀..t, (G u - s + φ u)) = (∫ u in t₀..t, G u) + ∫ u in t₀..t, (φ u - s) := by
    rw [← intervalIntegral.integral_add hG (hφ.sub intervalIntegrable_const)]
    congr 1; funext u; ring
  rw [hsplit] at h1
  linarith

/-- info: 'CWFlow.Hairclip.Cells.reflected_Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms reflected_Y

end CWFlow.Hairclip.Cells
