import CWFlow.Hairclip.LemmaO.CutoffEnergy
import CWFlow.Hairclip.LemmaO.Partials
import CWFlow.Hairclip.LemmaO.CutoffL2
import CWFlow.Hairclip.LemmaO.Interp
import CWFlow.Hairclip.LemmaO.OStatement

/-!
# Lemma O, Lemma 4 (weak/mean bound): proof of `mean_statement` (WP-4)

`lemmaO.tex` Lemma 4 (l.134–140), cylinder form (`lemmaO_v2.tex` l.24): for `θ = ζ_p`,
`|∫_{-X}^{X} θ g(·, t)| ≤ t ‖θ′‖ Γ`, `‖θ′‖ = √(2S₁₁/w)`, `Γ = K₃ + λB₀K₂²`.

Proof: `d/dt ∫ θ h = ∫ θ h_t = −∫ θ ∂ₓG = ∫ θ′ G` (`θ(±X) = 0`), `|∫θ′G| ≤ ‖θ′‖ ‖G‖ ≤ ‖θ′‖ Γ`
(`|a| ≤ 1`, `|b| ≤ B₀`, `|h_xx| ≤ K₂`, `‖h_xxx‖ ≤ K₃`); `g(0) = 0`.
The linear analogue `linEnergy_*` of WP-2's `cutoffEnergy_*` is proved here.

Not consumed by step 3 (R1 item 2.1); part of the paper's Theorem O.
-/

open Set Real MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.LemmaO

open CutoffEnergy

section Lin

variable {t₁ a b : ℝ} {u v : ℝ × ℝ → ℝ} {φ : ℝ → ℝ}

private theorem lin_eq_ext (hab : a ≤ b) {s : ℝ} (hs : s ∈ Icc 0 t₁) :
    ∫ x in a..b, φ x * u (s, x) = ∫ x in a..b, φ (clampI a b x) * ext2 t₁ a b u (s, x) := by
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hab] at hx
  simp only [clampI_of_mem hx, ext2_eq hs hx]

/-- Continuity of `s ↦ ∫ φ u(s, ·)` on `[0, t₁]`. -/
theorem linEnergy_continuousOn (hab : a ≤ b) (hφ : ContinuousOn φ (Icc a b))
    (hu : ContinuousOn u (Icc 0 t₁ ×ˢ Icc a b)) :
    ContinuousOn (fun s => ∫ x in a..b, φ x * u (s, x)) (Icc 0 t₁) := by
  rcases lt_or_ge t₁ 0 with ht | ht
  · rw [Icc_eq_empty (not_le.2 ht)]; exact continuousOn_empty _
  have hφ' : Continuous fun x => φ (clampI a b x) :=
    hφ.comp_continuous (continuous_clampI a b) (clampI_mem hab)
  have hu' := continuous_ext2 ht hab hu
  have hc : Continuous fun s => ∫ x in a..b, φ (clampI a b x) * ext2 t₁ a b u (s, x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s x => φ (clampI a b x) * ext2 t₁ a b u (s, x)) (by
        show Continuous fun q : ℝ × ℝ => φ (clampI a b q.2) * ext2 t₁ a b u (q.1, q.2)
        exact (hφ'.comp continuous_snd).mul (hu'.comp (continuous_fst.prodMk continuous_snd))) a b
  exact hc.continuousOn.congr fun s hs => lin_eq_ext hab hs

/-- `d/dt ∫ φ u = ∫ φ v` at interior times. -/
theorem linEnergy_hasDerivAt (hab : a ≤ b) (hφ : ContinuousOn φ (Icc a b))
    (hu : ContinuousOn u (Icc 0 t₁ ×ˢ Icc a b)) (hv : ContinuousOn v (Icc 0 t₁ ×ˢ Icc a b))
    (hd : ∀ s ∈ Ioo 0 t₁, ∀ x ∈ Icc a b, HasDerivAt (fun r => u (r, x)) (v (s, x)) s)
    {t : ℝ} (ht : t ∈ Ioo 0 t₁) :
    HasDerivAt (fun s => ∫ x in a..b, φ x * u (s, x)) (∫ x in a..b, φ x * v (t, x)) t := by
  have ht₁ : 0 ≤ t₁ := ht.1.le.trans ht.2.le
  set φ' : ℝ → ℝ := fun x => φ (clampI a b x)
  set u' := ext2 t₁ a b u
  set v' := ext2 t₁ a b v
  have hφ' : Continuous φ' := hφ.comp_continuous (continuous_clampI a b) (clampI_mem hab)
  have hu' : Continuous u' := continuous_ext2 ht₁ hab hu
  have hv' : Continuous v' := continuous_ext2 ht₁ hab hv
  set F : ℝ → ℝ → ℝ := fun s x => φ' x * u' (s, x)
  set F' : ℝ → ℝ → ℝ := fun s x => φ' x * v' (s, x)
  have hFc : Continuous fun q : ℝ × ℝ => F' q.1 q.2 := by
    show Continuous fun q : ℝ × ℝ => φ' q.2 * v' (q.1, q.2)
    exact (hφ'.comp continuous_snd).mul (hv'.comp (continuous_fst.prodMk continuous_snd))
  have hG : ContinuousOn (fun q : ℝ × ℝ => φ q.2 * v q) (Icc 0 t₁ ×ˢ Icc a b) :=
    (hφ.comp continuousOn_snd fun q hq => hq.2).mul hv
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hG
  have hbound : ∀ s x, ‖F' s x‖ ≤ C := by
    intro s x
    have := hC (clampI 0 t₁ s, clampI a b x) ⟨clampI_mem ht₁ s, clampI_mem hab x⟩
    simpa [F', φ', v', ext2] using this
  have hFs : ∀ s, Continuous (F s) := fun s => by
    show Continuous fun x => φ' x * u' (s, x)
    exact hφ'.mul (hu'.comp (continuous_const.prodMk continuous_id))
  have hF's : ∀ s, Continuous (F' s) := fun s => hFc.comp (continuous_const.prodMk continuous_id)
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := a) (b := b)
    (F := F) (F' := F') (x₀ := t) (s := Ioo 0 t₁) (bound := fun _ => C) (Ioo_mem_nhds ht.1 ht.2)
    (Eventually.of_forall fun s => (hFs s).aestronglyMeasurable)
    ((hFs t).intervalIntegrable _ _) (hF's t).aestronglyMeasurable
    (Eventually.of_forall fun x _ s _ => hbound s x) intervalIntegrable_const
    (Eventually.of_forall fun x hx s hs => by
      have hxI : x ∈ Icc a b := by
        rw [uIoc_of_le hab] at hx; exact ⟨hx.1.le, hx.2⟩
      have hsI : s ∈ Icc 0 t₁ := ⟨hs.1.le, hs.2.le⟩
      have h1 : HasDerivAt (fun r => u' (r, x)) (v' (s, x)) s := by
        rw [show v' (s, x) = v (s, x) from ext2_eq hsI hxI]
        refine (hd s hs x hxI).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
        exact ext2_eq ⟨hr.1.le, hr.2.le⟩ hxI
      exact h1.const_mul (φ' x))
  have e1 : (fun s => ∫ x in a..b, φ x * u (s, x)) =ᶠ[𝓝 t] fun s => ∫ x in a..b, F s x := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact lin_eq_ext hab ⟨hs.1.le, hs.2.le⟩
  have e2 : ∫ x in a..b, φ x * v (t, x) = ∫ x in a..b, F' t x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    have htI : t ∈ Icc 0 t₁ := ⟨ht.1.le, ht.2.le⟩
    simp only [F', φ', v', clampI_of_mem hx, ext2_eq htI hx]
  rw [e2]
  exact key.2.congr_of_eventuallyEq e1

/-- **Linear growth of a weighted mean.** If `|∫ φ v(s, ·)| ≤ L` on `(0, t₁)` then
`|∫ φ u(t, ·) − ∫ φ u(0, ·)| ≤ L t` on `[0, t₁]`. -/
theorem linEnergy_le (hab : a ≤ b) (hφ : ContinuousOn φ (Icc a b))
    (hu : ContinuousOn u (Icc 0 t₁ ×ˢ Icc a b)) (hv : ContinuousOn v (Icc 0 t₁ ×ˢ Icc a b))
    (hd : ∀ s ∈ Ioo 0 t₁, ∀ x ∈ Icc a b, HasDerivAt (fun r => u (r, x)) (v (s, x)) s)
    {L : ℝ} (hL : ∀ t ∈ Ioo 0 t₁, |∫ x in a..b, φ x * v (t, x)| ≤ L) :
    ∀ t ∈ Icc 0 t₁, |(∫ x in a..b, φ x * u (t, x)) - ∫ x in a..b, φ x * u (0, x)| ≤ L * t := by
  intro t ht
  set E := fun s => ∫ x in a..b, φ x * u (s, x)
  have hc := linEnergy_continuousOn hab hφ hu
  have h0 : (0 : ℝ) ∈ Icc 0 t₁ := ⟨le_rfl, ht.1.trans ht.2⟩
  have hD1 : ∀ s ∈ Ioo 0 t₁, HasDerivAt (fun s => E s - L * s)
      ((∫ x in a..b, φ x * v (s, x)) - L * 1) s := fun s hs =>
    (linEnergy_hasDerivAt hab hφ hu hv hd hs).sub ((hasDerivAt_id' s).const_mul L)
  have hD2 : ∀ s ∈ Ioo 0 t₁, HasDerivAt (fun s => E s + L * s)
      ((∫ x in a..b, φ x * v (s, x)) + L * 1) s := fun s hs =>
    (linEnergy_hasDerivAt hab hφ hu hv hd hs).add ((hasDerivAt_id' s).const_mul L)
  have hanti : AntitoneOn (fun s => E s - L * s) (Icc 0 t₁) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t₁)
    · exact hc.sub (continuousOn_const.mul continuousOn_id)
    · rw [interior_Icc]; intro s hs
      exact (hD1 s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro s hs
      rw [(hD1 s hs).deriv]
      linarith [le_abs_self (∫ x in a..b, φ x * v (s, x)), hL s hs]
  have hmono : MonotoneOn (fun s => E s + L * s) (Icc 0 t₁) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t₁)
    · exact hc.add (continuousOn_const.mul continuousOn_id)
    · rw [interior_Icc]; intro s hs
      exact (hD2 s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro s hs
      rw [(hD2 s hs).deriv]
      linarith [neg_abs_le (∫ x in a..b, φ x * v (s, x)), hL s hs]
  have h1 := hanti h0 ht ht.1
  have h2 := hmono h0 ht ht.1
  simp only [E, mul_zero, sub_zero, add_zero] at h1 h2
  rw [abs_le]; constructor <;> linarith

end Lin

section Slice

/-- Integration by parts with `u(α) = u(β) = 0`: `∫ u v′ = −∫ u′ v`. -/
theorem ibp_of_zero_ends {α β : ℝ} {f f' g g' : ℝ → ℝ} (hab : α ≤ β) (hu : C1On α β f f')
    (hv : C1On α β g g') (hα : f α = 0) (hβ : f β = 0) :
    ∫ x in α..β, f x * g' x = -∫ x in α..β, f' x * g x := by
  have hU : ∀ x ∈ Ioo (min α β) (max α β), HasDerivAt f (f' x) x := by
    intro x hx; rw [min_eq_left hab, max_eq_right hab] at hx; exact hu.hasDeriv x hx
  have hV : ∀ x ∈ Ioo (min α β) (max α β), HasDerivAt g (g' x) x := by
    intro x hx; rw [min_eq_left hab, max_eq_right hab] at hx; exact hv.hasDeriv x hx
  have cu := hu.cont; have cu' := hu.cont'; have cv := hv.cont; have cv' := hv.cont'
  rw [← uIcc_of_le hab] at cu cu' cv cv'
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt cu cv hU hV cu'.intervalIntegrable
    cv'.intervalIntegrable, hα, hβ]
  simp

variable {X : ℝ} {f : ℝ → ℝ}

private lemma inf_add_one : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := le_of_eq rfl

/-- All derivatives within `[-X, X]` of a smooth function are smooth there. -/
theorem contDiffOn_iteratedDerivWithin_Icc (hX : -X < X) (hf : ContDiffOn ℝ ∞ f (Icc (-X) X)) (k : ℕ) :
    ContDiffOn ℝ ∞ (iteratedDerivWithin k f (Icc (-X) X)) (Icc (-X) X) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [iteratedDerivWithin_succ]
    exact ih.derivWithin (uniqueDiffOn_Icc hX) inf_add_one

end Slice

/-- `Gop X h t` is smooth on `[-X, X]` at every time of `[0, t₁]`. -/
theorem contDiffOn_Gop {X t₁ t : ℝ} {h : ℝ × ℝ → ℝ} (hX : -X < X) (cdf : GraphCDF X t₁ h) (ht : t ∈ Icc 0 t₁) :
    ContDiffOn ℝ ∞ (fun y => Gop X h t y) (Icc (-X) X) := by
  have hf : ContDiffOn ℝ ∞ (fun y => h (t, y)) (Icc (-X) X) :=
    cdf.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hy => Set.mk_mem_prod ht hy
  have d1 := contDiffOn_iteratedDerivWithin_Icc hX hf 1
  have d2 := contDiffOn_iteratedDerivWithin_Icc hX hf 2
  have d3 := contDiffOn_iteratedDerivWithin_Icc hX hf 3
  exact ((contDiff_coefA.comp_contDiffOn d1).mul d3).add ((contDiff_coefB.comp_contDiffOn d1).mul (d2.pow 2))

/-- `‖G(h(t))‖_{L²(-X,X)} ≤ Γ = K₃ + λB₀K₂²` (`lemmaO.tex` (P), l.40; v2 l.24). -/
theorem l2_Gop_le {P : Params} {t₁ : ℝ} {h : ℝ × ℝ → ℝ} (hO : OHyp P t₁ h) {t : ℝ} (ht : t ∈ Icc 0 t₁) :
    l2 (-P.X) P.X (fun y => Gop P.X h t y) ≤ P.Gam := by
  have hX : -P.X < P.X := by linarith [hO.adm.1]
  have hf : ContDiffOn ℝ ∞ (fun y => h (t, y)) (Icc (-P.X) P.X) :=
    hO.cdf.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hy => Set.mk_mem_prod ht hy
  have c1 := (contDiffOn_iteratedDerivWithin_Icc hX hf 1).continuousOn
  have c2 := (contDiffOn_iteratedDerivWithin_Icc hX hf 2).continuousOn
  have c3 := (contDiffOn_iteratedDerivWithin_Icc hX hf 3).continuousOn
  have cA : ContinuousOn (fun y => coefA (dx P.X h 1 t y) * dx P.X h 3 t y) (Icc (-P.X) P.X) :=
    (contDiff_coefA.continuous.comp_continuousOn c1).mul c3
  have cB : ContinuousOn (fun y => coefB (dx P.X h 1 t y) * dx P.X h 2 t y ^ 2) (Icc (-P.X) P.X) :=
    (contDiff_coefB.continuous.comp_continuousOn c1).mul (c2.pow 2)
  have hK2 : 0 ≤ P.K2 := (abs_nonneg _).trans (hO.hA.curv t ht P.X ⟨hX.le, le_rfl⟩)
  have hB0 : (0 : ℝ) ≤ B0 := by unfold B0 rr; norm_num
  have e1 : l2 (-P.X) P.X (fun y => coefA (dx P.X h 1 t y) * dx P.X h 3 t y) ≤ P.K3 := by
    refine (l2_le_of_abs_le hX.le zero_le_one cA c3 fun y hy => ?_).trans ?_
    · have hc := coef_lemma (hO.hA.slope t ht y hy)
      rw [abs_mul, abs_of_pos ((by unfold aMin; norm_num : (0 : ℝ) < aMin).trans_le hc.1)]
      exact mul_le_mul_of_nonneg_right hc.2.1 (abs_nonneg _)
    · rw [one_mul]
      unfold l2
      calc √(∫ x in (-P.X)..P.X, dx P.X h 3 t x ^ 2) ≤ √(P.K3 ^ 2) := Real.sqrt_le_sqrt (hO.hA.l2 t ht)
        _ = P.K3 := Real.sqrt_sq hO.adm.2.2.2
  have e2 : l2 (-P.X) P.X (fun y => coefB (dx P.X h 1 t y) * dx P.X h 2 t y ^ 2) ≤ B0 * P.K2 ^ 2 * P.lam := by
    have := l2_le_const hX.le (by positivity : 0 ≤ B0 * P.K2 ^ 2) cB fun y hy => by
      rw [abs_mul, abs_pow]
      exact mul_le_mul ((coef_lemma (hO.hA.slope t ht y hy)).2.2.2.1)
        (pow_le_pow_left₀ (abs_nonneg _) (hO.hA.curv t ht y hy) 2) (by positivity) hB0
    rw [show P.X - -P.X = 2 * P.X by ring] at this
    exact this
  calc l2 (-P.X) P.X (fun y => Gop P.X h t y)
      ≤ l2 (-P.X) P.X (fun y => coefA (dx P.X h 1 t y) * dx P.X h 3 t y)
          + l2 (-P.X) P.X (fun y => coefB (dx P.X h 1 t y) * dx P.X h 2 t y ^ 2) := l2_add_le hX.le cA cB
    _ ≤ P.K3 + B0 * P.K2 ^ 2 * P.lam := add_le_add e1 e2
    _ = P.Gam := by unfold Params.Gam; ring

/-- **Lemma 4 of Lemma O** (`lemmaO.tex` l.134–140; v2 l.24): `|∫ ζ_p g| ≤ t √(2S₁₁/w) Γ`. -/
theorem mean_holds : mean_statement := by
  intro P t₁ h hO t ht
  obtain ⟨hX1, hw, hw2, -⟩ := hO.adm
  rcases le_or_gt t₁ 0 with ht₁ | ht₁
  · have : t = 0 := le_antisymm (ht.2.trans ht₁) ht.1
    subst this; simp
  have hX : -P.X < P.X := by linarith
  have hsm : ContDiffOn ℝ ∞ h (rect t₁ (-P.X) P.X) := hO.cdf.smooth
  have hwX : 1 + P.w ≤ P.X := by linarith
  have cθ : ContinuousOn (cutoff 1 P.w) (Icc (-P.X) P.X) := (contDiff_cutoff one_pos hw).continuous.continuousOn
  have hθ' : l2 (-P.X) P.X (cutoff1 1 P.w) = √(2 * S11 / P.w) := by
    unfold l2; rw [integral_zetaP_deriv_sq hw hwX]
  have key := linEnergy_le (t₁ := t₁) (a := -P.X) (b := P.X) (φ := (cutoff 1 P.w)) (u := h) (v := pdt t₁ (-P.X) P.X h)
    hX.le cθ hsm.continuousOn (contDiffOn_pdt hsm ht₁ hX).continuousOn
    (fun s hs x hx => hasDerivAt_pdt hsm hs hx) (L := √(2 * S11 / P.w) * P.Gam) (fun s hs => by
      have hsI : s ∈ Icc 0 t₁ := ⟨hs.1.le, hs.2.le⟩
      have sG := contDiffOn_Gop hX hO.cdf hsI
      have cG : C1On (-P.X) P.X (fun y => Gop P.X h s y) (derivWithin (fun y => Gop P.X h s y) (Icc (-P.X) P.X)) := by
        simpa using c1On_iteratedDerivWithin hX sG 0
      have e : ∫ x in (-P.X)..P.X, (cutoff 1 P.w) x * pdt t₁ (-P.X) P.X h (s, x) =
          -∫ x in (-P.X)..P.X, (cutoff 1 P.w) x * derivWithin (fun y => Gop P.X h s y) (Icc (-P.X) P.X) x := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le hX.le] at hx
        have := hO.cdf.eqn s hsI x hx
        rw [show dt t₁ h s x = pdt t₁ (-P.X) P.X h (s, x) from derivWithin_eq_pdt hsm ht₁ ⟨hsI, hx⟩] at this
        simp only [this]; ring
      have hθa : (cutoff 1 P.w) (-P.X) = 0 := cutoff_eq_zero hw (by rw [abs_neg, abs_of_pos (by linarith)]; exact hwX)
      have hθb : (cutoff 1 P.w) P.X = 0 := cutoff_eq_zero hw (by rw [abs_of_pos (by linarith)]; exact hwX)
      rw [e, ibp_of_zero_ends hX.le (c1On_cutoff one_pos hw) cG hθa hθb, neg_neg]
      refine (intervalIntegral.abs_integral_le_integral_abs hX.le).trans ?_
      refine (integral_abs_mul_le_l2 hX.le (continuous_cutoff1 one_pos hw).continuousOn cG.cont).trans ?_
      rw [hθ']
      exact mul_le_mul_of_nonneg_left (l2_Gop_le hO hsI) (Real.sqrt_nonneg _))
    t ht
  have hsub : ∫ x in (-P.X)..P.X, (cutoff 1 P.w) x * (h (t, x) - h (0, x)) =
      (∫ x in (-P.X)..P.X, (cutoff 1 P.w) x * h (t, x)) - ∫ x in (-P.X)..P.X, (cutoff 1 P.w) x * h (0, x) := by
    have h0I : (0 : ℝ) ∈ Icc 0 t₁ := ⟨le_rfl, ht₁.le⟩
    have ct : ContinuousOn (fun x => (cutoff 1 P.w) x * h (t, x)) (Icc (-P.X) P.X) :=
      cθ.mul (hsm.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hy => ⟨ht, hy⟩)
    have c0 : ContinuousOn (fun x => (cutoff 1 P.w) x * h (0, x)) (Icc (-P.X) P.X) :=
      cθ.mul (hsm.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hy => ⟨h0I, hy⟩)
    rw [← intervalIntegral.integral_sub (ct.intervalIntegrable_of_Icc hX.le) (c0.intervalIntegrable_of_Icc hX.le)]
    congr 1; funext x; ring
  show |∫ x in (-P.X)..P.X, (cutoff 1 P.w) x * (h (t, x) - h (0, x))| ≤ t * √(2 * S11 / P.w) * P.Gam
  rw [hsub]
  calc _ ≤ √(2 * S11 / P.w) * P.Gam * t := key
    _ = t * √(2 * S11 / P.w) * P.Gam := by ring

end CWFlow.Hairclip.LemmaO
