import CWFlow.Hairclip.P3.Step7Poly

/-!
# WP-27, Step 7 (l.108), last sentence: `∂_x^j h(t, ·)` converges uniformly on `[c, d]` as `t ↑ T`

`∂_t ∂_x^j h = ∂_x^j h_t` is bounded, so `t ↦ ∂_x^j h(t, x)` is uniformly Lipschitz on `[0, T)` (`dxk_lip`), and a
uniformly Lipschitz family converges uniformly as `t ↑ T` (`lip_unif`).
-/

open Set Real Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.P3

open CWFlow.Hairclip.LemmaO

/-- A uniformly Lipschitz family on `[0, T)` converges uniformly as `t ↑ T`. -/
theorem lip_unif {f : ℝ → ℝ → ℝ} {J : Set ℝ} {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (hl : ∀ s ∈ Ico 0 T, ∀ t ∈ Ico 0 T, ∀ x ∈ J, |f t x - f s x| ≤ C * |t - s|) :
    ∃ g : ℝ → ℝ, TendstoUniformlyOn f g (𝓝[<] T) J := by
  set r : ℕ → ℝ := fun n => T - T * (1 / ((n : ℝ) + 1))
  have hr : ∀ n, r n ∈ Ico 0 T := fun n => by
    have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; have := n.cast_nonneg (α := ℝ); linarith
    exact ⟨by nlinarith, by simp only [r]; nlinarith⟩
  have hr0 : Tendsto (fun n : ℕ => T * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul T
  have pt : ∀ x ∈ J, ∃ L : ℝ, ∀ t ∈ Ico 0 T, |f t x - L| ≤ C * (T - t) := by
    intro x hx
    have hc : CauchySeq fun n => f (r n) x := by
      rw [Metric.cauchySeq_iff']
      intro ε hε
      have hev := (hr0.const_mul C).eventually (gt_mem_nhds (show C * 0 < ε by simpa using hε))
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have h1 := hl (r N) (hr N) (r n) (hr n) x hx
      have hmono : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      have h2 : |r n - r N| ≤ T * (1 / ((N : ℝ) + 1)) := by
        simp only [r]
        rw [abs_le]; constructor <;> nlinarith [show 0 < 1 / ((n : ℝ) + 1) by positivity]
      have := hN N le_rfl
      calc |f (r n) x - f (r N) x| ≤ C * |r n - r N| := h1
        _ ≤ C * (T * (1 / ((N : ℝ) + 1))) := mul_le_mul_of_nonneg_left h2 hC
        _ < ε := this
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨L, fun t ht => ?_⟩
    have hb : ∀ n, |f t x - f (r n) x| ≤ C * (T - t) + C * (T * (1 / ((n : ℝ) + 1))) := by
      intro n
      have h1 := hl (r n) (hr n) t ht x hx
      have h2 : |t - r n| ≤ (T - t) + T * (1 / ((n : ℝ) + 1)) := by
        simp only [r]; rw [abs_le]; constructor <;> nlinarith [ht.2, show 0 < 1 / ((n : ℝ) + 1) by positivity]
      calc |f t x - f (r n) x| ≤ C * |t - r n| := h1
        _ ≤ C * ((T - t) + T * (1 / ((n : ℝ) + 1))) := mul_le_mul_of_nonneg_left h2 hC
        _ = _ := by ring
    have t1 : Tendsto (fun n => |f t x - f (r n) x|) atTop (𝓝 |f t x - L|) :=
      ((tendsto_const_nhds.sub hL).abs)
    have t2 : Tendsto (fun n : ℕ => C * (T - t) + C * (T * (1 / ((n : ℝ) + 1)))) atTop (𝓝 (C * (T - t) + C * 0)) :=
      tendsto_const_nhds.add (hr0.const_mul C)
    simpa using le_of_tendsto_of_tendsto' t1 t2 hb
  choose! g hg using pt
  refine ⟨g, Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
  have hεC : 0 < ε / (C + 1) := by positivity
  have hm : max 0 (T - ε / (C + 1)) < T := max_lt hT (by linarith)
  filter_upwards [Ioo_mem_nhdsLT hm] with t ht x hx
  have ht' : t ∈ Ico 0 T := ⟨(le_max_left _ _).trans ht.1.le, ht.2⟩
  rw [dist_comm, Real.dist_eq]
  have h1 := hg x hx t ht'
  have h2 : T - t < ε / (C + 1) := by have := (le_max_right 0 (T - ε / (C + 1))).trans_lt ht.1; linarith
  have h3 : C * (T - t) ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left h2.le hC
  have h4 : C * (ε / (C + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  linarith

variable {a b T Sg K E : ℝ} {h : ℝ × ℝ → ℝ}

/-- `∂_t ∂_x^j = ∂_x^j ∂_t` on the rectangle. -/
theorem pdt_pdx_iter {t₁ : ℝ} {u : ℝ × ℝ → ℝ} (hu : Sm t₁ a b u) (ht : 0 < t₁) (hab : a < b) (j : ℕ) :
    ∀ q ∈ rect t₁ a b, pdt t₁ a b ((pdx t₁ a b)^[j] u) q = (pdx t₁ a b)^[j] (pdt t₁ a b u) q := by
  induction j with
  | zero => intro q _; rfl
  | succ j ih =>
    intro q hq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      pdt_pdx (contDiffOn_pdx_iterate hu ht hab j) ht hab hq, pdx_congr' (fun q hq => ih q hq) hq]

/-- **Step 7**: `t ↦ ∂_x^j h(t, x)` is uniformly Lipschitz on `[0, T) × [c, d]`. -/
theorem dxk_lip (H : P3Hyp a b 0 T Sg K E h) {c d : ℝ} (hac : a < c) (hcd : c ≤ d) (hdb : d < b) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Ico 0 T, ∀ t ∈ Ico 0 T, ∀ x ∈ Icc c d,
      |dxk a b h j t x - dxk a b h j s x| ≤ C * |t - s| := by
  obtain ⟨C, hC0, hC⟩ := dth_bdd H hac hcd hdb j
  refine ⟨C, hC0, fun s hs t ht x hx => ?_⟩
  have hx' : x ∈ Icc a b := ⟨hac.le.trans hx.1, hx.2.trans hdb.le⟩
  set t₁ := (max s t + T) / 2
  have hm : max s t < T := max_lt hs.2 ht.2
  have ht₁ : 0 < t₁ := by have := hs.1.trans (le_max_left s t); simp only [t₁]; linarith
  have hT₁ : t₁ < T := by simp only [t₁]; linarith
  have hsm := H.sm ht₁ hT₁
  have hsI : s ∈ Icc 0 t₁ := ⟨hs.1, by simp only [t₁]; linarith [le_max_left s t]⟩
  have htI : t ∈ Icc 0 t₁ := ⟨ht.1, by simp only [t₁]; linarith [le_max_right s t]⟩
  set F : ℝ → ℝ := fun r => (pdx t₁ a b)^[j] h (r, x)
  have hF : ∀ r ∈ Icc 0 t₁, dxk a b h j r x = F r := fun r hr =>
    iteratedDerivWithin_eq_pdx_iterate hsm ht₁ H.hab hr j x hx'
  have hd : ∀ r ∈ Icc 0 t₁, HasDerivWithinAt F (pdt t₁ a b ((pdx t₁ a b)^[j] h) (r, x)) (Icc 0 t₁) r :=
    fun r hr => ht_of (contDiffOn_pdx_iterate hsm ht₁ H.hab j) ⟨hr, hx'⟩
  have hb : ∀ r ∈ Icc 0 t₁, ‖pdt t₁ a b ((pdx t₁ a b)^[j] h) (r, x)‖ ≤ C := by
    intro r hr
    have hq : (r, x) ∈ rect t₁ a b := ⟨hr, hx'⟩
    rw [pdt_pdx_iter hsm ht₁ H.hab j _ hq,
      ← iteratedDerivWithin_eq_pdx_iterate (hsm.pdt ht₁ H.hab) ht₁ H.hab hr j x hx', Real.norm_eq_abs]
    have e : iteratedDerivWithin j (fun y => pdt t₁ a b h (r, y)) (Icc a b) x =
        iteratedDerivWithin j (fun y => dth 0 T h r y) (Icc a b) x :=
      iteratedDerivWithin_congr (fun y hy => (H.dth_eq ht₁ hT₁ ⟨hr, hy⟩).symm) hx'
    rw [e]
    exact hC r ⟨hr.1, hr.2.trans_lt hT₁⟩ x hx
  have := (convex_Icc 0 t₁).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hsI htI
  rw [hF t htI, hF s hsI]
  simpa [Real.norm_eq_abs] using this

/-- **Step 7**: `∂_x^j h(t, ·)` converges uniformly on `[c, d]` as `t ↑ T`. -/
theorem dxk_conv (H : P3Hyp a b 0 T Sg K E h) {c d : ℝ} (hac : a < c) (hcd : c ≤ d) (hdb : d < b) (j : ℕ) :
    ∃ g : ℝ → ℝ, TendstoUniformlyOn (fun t x => dxk a b h j t x) g (𝓝[<] T) (Icc c d) := by
  obtain ⟨C, hC0, hC⟩ := dxk_lip H hac hcd hdb j
  exact lip_unif H.hT hC0 hC

end CWFlow.Hairclip.P3
