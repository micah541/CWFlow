import CWFlow.Hairclip.SAD1.Jets

/-!
# The jets of `SAD1/Jets.lean` under the regularity part of the hypotheses only (`SAReg`)

Records `writeup/lean_wp/CONV_FIX2/` (REVIEW_CONV R-2, route (a)). The lemmas of `Jets.lean` (unchanged) take
`h : SAHyp S D B τ' N2` but use only its fields `le`, `smooth`, `alpha_smooth` (checked: `grep 'h\.' Jets.lean`).
The true-reading hypothesis set `SAHypT` (`HypT.lean`) has these fields but not `SAHyp`'s Lean-reading chart, so the
lemmas are restated here for the structure `SAReg B τ'` of exactly those three fields. Every proof is the text of
`Jets.lean` with `h : SAHyp …` replaced by `h : SAReg B τ'` and each restated lemma `X` renamed `XR` (generated
mechanically by `CONV_FIX2/tools/gen_jetsR.py`). The definitions (`Fv`, `Gs`, `RA`, `RS`, `zeta`, `zetaT`, `wA`,
`EAd`) and the hypothesis-free lemmas are reused from `Jets.lean`. `SAHyp.toReg` shows `SAHyp → SAReg`.
-/

open Set Real MeasureTheory intervalIntegral Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.SA.D1

open LemmaO (rect pdx pdt)

/-- **The regularity part of `SAHyp`**: `τ₁ ≤ τ′` and (P1) for the ray graph and for `α` (`SAHyp.le`,
`SAHyp.smooth`, `SAHyp.alpha_smooth`, verbatim). -/
structure SAReg (B : BSData) (τ' : ℝ) : Prop where
  le : B.τ₁ ≤ τ'
  smooth : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2))
    (Icc B.τ₁ τ' ×ˢ Icc (Real.log 14) (Real.log 700))
  alpha_smooth : ContDiffOn ℝ ∞ B.alpha (Icc B.τ₁ τ')

theorem SAHyp.toReg {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}
    (h : SAHyp S D B τ' N2) : SAReg B τ' := ⟨h.le, h.smooth, h.alpha_smooth⟩

variable {B : BSData} {τ' : ℝ}

theorem Fv_smoothR (h : SAReg B τ') : ContDiffOn ℝ ∞ (Fv B) (RA B τ') := by
  have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => B.alpha q.1) (RA B τ') :=
    h.alpha_smooth.comp contDiff_fst.contDiffOn fun q hq => hq.1
  have h3 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => Real.exp (q.2 * pExp)) (RA B τ') :=
    (Real.contDiff_exp.comp (contDiff_snd.mul contDiff_const)).contDiffOn
  exact (h.smooth.sub ((contDiffOn_const.mul h2).mul h3)).congr fun q _ => Fv_eq B q

theorem Gs_smoothR (h : SAReg B τ') : ContDiffOn ℝ ∞ (Gs B) (RS B τ') := by
  refine (Fv_smoothR h).comp (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ => (B.τ₁ + q.1, q.2)).contDiffOn ?_
  intro q hq
  exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩

theorem zeta_continuousOnR (h : SAReg B τ') (hlt : B.τ₁ < τ') (k : ℕ) :
    ContinuousOn (zeta B τ' k) (RA B τ') :=
  (LemmaO.contDiffOn_pdx_iterate (Gs_smoothR h) (by linarith) log14_lt_log700 k).continuousOn.comp
    shift_continuous.continuousOn fun q hq => shift_mem (τ := q.1) (s := q.2) hq

theorem zetaT_continuousOnR (h : SAReg B τ') (hlt : B.τ₁ < τ') (k : ℕ) :
    ContinuousOn (zetaT B τ' k) (RA B τ') :=
  (LemmaO.contDiffOn_pdt (LemmaO.contDiffOn_pdx_iterate (Gs_smoothR h) (by linarith) log14_lt_log700 k)
    (by linarith) log14_lt_log700).continuousOn.comp shift_continuous.continuousOn
    fun q hq => shift_mem (τ := q.1) (s := q.2) hq

theorem slice_smoothR (h : SAReg B τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    ContDiffOn ℝ ∞ (fun s => B.vA τ (Real.exp s)) (Icc (Real.log 14) (Real.log 700)) := by
  have := (Fv_smoothR h).comp (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => ((τ, s) : ℝ × ℝ)).contDiffOn
    (s := Icc (Real.log 14) (Real.log 700)) fun s hs => ⟨hτ, hs⟩
  exact this

theorem sDer_eq_withinR (h : SAReg B τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') (k : ℕ) {s : ℝ}
    (hs : s ∈ Ioo (Real.log 14) (Real.log 700)) :
    sDer k (B.vA τ) s =
      iteratedDerivWithin k (fun s => B.vA τ (Real.exp s)) (Icc (Real.log 14) (Real.log 700)) s := by
  have hc : ContDiffAt ℝ k (fun s => B.vA τ (Real.exp s)) s :=
    ((slice_smoothR h hτ).contDiffAt (Icc_mem_nhds hs.1 hs.2)).of_le (by exact_mod_cast le_top)
  exact (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc log14_lt_log700) hc
    (Ioo_subset_Icc_self hs)).symm

theorem zeta_eqR (h : SAReg B τ') (hlt : B.τ₁ < τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') (k : ℕ) {s : ℝ}
    (hs : s ∈ Ioo (Real.log 14) (Real.log 700)) : sDer k (B.vA τ) s = zeta B τ' k (τ, s) := by
  rw [sDer_eq_withinR h hτ k hs]
  have hτ' : τ - B.τ₁ ∈ Icc 0 (τ' - B.τ₁) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have e : (fun s => B.vA τ (Real.exp s)) = fun y => Gs B (τ - B.τ₁, y) := by
    funext y; simp only [Gs, Fv, add_sub_cancel]
  rw [e]
  exact LemmaO.iteratedDerivWithin_eq_pdx_iterate (Gs_smoothR h) (by linarith) log14_lt_log700 hτ' k s
    (Ioo_subset_Icc_self hs)

theorem within_continuousOnR (h : SAReg B τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') (k : ℕ) :
    ContinuousOn (iteratedDerivWithin k (fun s => B.vA τ (Real.exp s)) (Icc (Real.log 14) (Real.log 700)))
      (Icc (Real.log 14) (Real.log 700)) :=
  (slice_smoothR h hτ).continuousOn_iteratedDerivWithin (by exact_mod_cast le_top)
    (uniqueDiffOn_Icc log14_lt_log700)

theorem zeta_hasDerivAt_sR (h : SAReg B τ') (hlt : B.τ₁ < τ') (k : ℕ) {τ s : ℝ}
    (hτ : τ ∈ Icc B.τ₁ τ') (hs : s ∈ Ioo (Real.log 14) (Real.log 700)) :
    HasDerivAt (fun s' => zeta B τ' k (τ, s')) (zeta B τ' (k + 1) (τ, s)) s := by
  have hu := LemmaO.contDiffOn_pdx_iterate (Gs_smoothR h) (by linarith) log14_lt_log700 k
  have hq : (τ - B.τ₁, s) ∈ RS B τ' := shift_mem ⟨hτ, Ioo_subset_Icc_self hs⟩
  have := (LemmaO.hasDerivWithinAt_pdx hu hq).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  simpa only [zeta, Function.iterate_succ_apply'] using this

theorem zeta_hasDerivAt_tR (h : SAReg B τ') (k : ℕ) {τ s : ℝ}
    (hτ : τ ∈ Ioo B.τ₁ τ') (hs : s ∈ Icc (Real.log 14) (Real.log 700)) :
    HasDerivAt (fun σ => zeta B τ' k (σ, s)) (zetaT B τ' k (τ, s)) τ := by
  have hlt : B.τ₁ < τ' := hτ.1.trans hτ.2
  have hu := LemmaO.contDiffOn_pdx_iterate (Gs_smoothR h) (by linarith) log14_lt_log700 k
  have ht : τ - B.τ₁ ∈ Ioo 0 (τ' - B.τ₁) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  exact (LemmaO.hasDerivAt_pdt hu ht hs).comp_sub_const τ B.τ₁

theorem zetaT_eq_pdx_pdtR (h : SAReg B τ') (hlt : B.τ₁ < τ') (k : ℕ) {q : ℝ × ℝ} (hq : q ∈ RA B τ') :
    zetaT B τ' k q =
      (pdx (τ' - B.τ₁) (Real.log 14) (Real.log 700))^[k]
        (pdt (τ' - B.τ₁) (Real.log 14) (Real.log 700) (Gs B)) (q.1 - B.τ₁, q.2) :=
  pdt_pdx_iterate (Gs_smoothR h) (by linarith) log14_lt_log700 k _ (shift_mem (τ := q.1) (s := q.2) hq)

theorem zetaT_hasDerivAt_sR (h : SAReg B τ') (hlt : B.τ₁ < τ') (k : ℕ) {τ s : ℝ}
    (hτ : τ ∈ Icc B.τ₁ τ') (hs : s ∈ Ioo (Real.log 14) (Real.log 700)) :
    HasDerivAt (fun s' => zetaT B τ' k (τ, s')) (zetaT B τ' (k + 1) (τ, s)) s := by
  have hT : 0 < τ' - B.τ₁ := by linarith
  have hv := LemmaO.contDiffOn_pdx_iterate (LemmaO.contDiffOn_pdt (Gs_smoothR h) hT log14_lt_log700) hT
    log14_lt_log700 k
  have hq : (τ - B.τ₁, s) ∈ RS B τ' := shift_mem ⟨hτ, Ioo_subset_Icc_self hs⟩
  have hd := (LemmaO.hasDerivWithinAt_pdx hv hq).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  rw [← Function.iterate_succ_apply' (pdx _ _ _)] at hd
  rw [zetaT_eq_pdx_pdtR h hlt (k + 1) (q := (τ, s)) ⟨hτ, Ioo_subset_Icc_self hs⟩]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with s' hs'
  exact zetaT_eq_pdx_pdtR h hlt k (q := (τ, s')) ⟨hτ, Ioo_subset_Icc_self hs'⟩

theorem vA_hasDerivAt_tR (h : SAReg B τ') {τ s : ℝ} (hτ : τ ∈ Ioo B.τ₁ τ')
    (hs : s ∈ Ioo (Real.log 14) (Real.log 700)) :
    HasDerivAt (fun σ => B.vA σ (Real.exp s)) (zetaT B τ' 0 (τ, s)) τ := by
  have hlt : B.τ₁ < τ' := hτ.1.trans hτ.2
  refine (zeta_hasDerivAt_tR h 0 hτ (Ioo_subset_Icc_self hs)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with σ hσ
  have := zeta_eqR h hlt ⟨hσ.1.le, hσ.2.le⟩ 0 hs
  simpa using this

theorem EA_eq_zetaR (h : SAReg B τ') (hlt : B.τ₁ < τ') (j : Fin 3) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    EA B j τ = ∫ s in Real.log 14..Real.log 700, wA s * zeta B τ' j (τ, s) ^ 2 := by
  unfold EA energyA
  refine intervalIntegral.integral_congr_Ioo_of_le log14_lt_log700.le fun s hs => ?_
  simp only [wA, zeta_eqR h hlt hτ j hs]

theorem EA_continuousOnR (h : SAReg B τ') (j : Fin 3) : ContinuousOn (EA B j) (Icc B.τ₁ τ') := by
  rcases h.le.lt_or_eq with hlt | heq
  · have hc : ContinuousOn (fun τ => ∫ s in Real.log 14..Real.log 700, wA s * zeta B τ' j (τ, s) ^ 2)
        (Icc B.τ₁ τ') :=
      continuousOn_paramIntegral (F := fun q => wA q.2 * zeta B τ' j q ^ 2) log14_lt_log700.le
        ((continuous_wA.comp continuous_snd).continuousOn.mul ((zeta_continuousOnR h hlt j).pow 2))
    exact hc.congr fun τ hτ => EA_eq_zetaR h hlt j hτ
  · rw [← heq, Icc_self]; exact continuousOn_singleton _ _

theorem EA_hasDerivAtR (h : SAReg B τ') (j : Fin 3) {τ : ℝ} (hτ : τ ∈ Ioo B.τ₁ τ') :
    HasDerivAt (EA B j) (EAd B τ' j τ) τ := by
  have hlt : B.τ₁ < τ' := hτ.1.trans hτ.2
  have hT : 0 < τ' - B.τ₁ := by linarith
  set u := (pdx (τ' - B.τ₁) (Real.log 14) (Real.log 700))^[(j : ℕ)] (Gs B)
  have hu := LemmaO.contDiffOn_pdx_iterate (Gs_smoothR h) hT log14_lt_log700 j
  have hv := LemmaO.contDiffOn_pdt hu hT log14_lt_log700
  have ht : τ - B.τ₁ ∈ Ioo 0 (τ' - B.τ₁) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have key := LemmaO.cutoffEnergy_hasDerivAt (u := u) (v := pdt _ _ _ u) (φ := wA) log14_lt_log700.le
    continuous_wA.continuousOn hu.continuousOn hv.continuousOn
    (fun s hs x hx => LemmaO.hasDerivAt_pdt hu hs hx) ht
  have key2 := key.comp_sub_const τ B.τ₁
  refine key2.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with σ hσ
  exact EA_eq_zetaR h hlt j ⟨hσ.1.le, hσ.2.le⟩

theorem EAd_continuousOnR (h : SAReg B τ') (hlt : B.τ₁ < τ') (j : Fin 3) :
    ContinuousOn (EAd B τ' j) (Icc B.τ₁ τ') :=
  continuousOn_paramIntegral (F := fun q => wA q.2 * (2 * zeta B τ' j q * zetaT B τ' j q))
    log14_lt_log700.le ((continuous_wA.comp continuous_snd).continuousOn.mul
      ((continuousOn_const.mul (zeta_continuousOnR h hlt j)).mul (zetaT_continuousOnR h hlt j)))

theorem EAd_intervalIntegrableR (h : SAReg B τ') (j : Fin 3) :
    IntervalIntegrable (EAd B τ' j) volume B.τ₁ τ' := by
  rcases h.le.lt_or_eq with hlt | heq
  · exact (EAd_continuousOnR h hlt j).intervalIntegrable_of_Icc h.le
  · rw [← heq]

theorem XA_continuousOnR (h : SAReg B τ') (j : Fin 3) : ContinuousOn (XA B j) (Icc B.τ₁ τ') := by
  rcases h.le.lt_or_eq with hlt | heq
  · have h28 : Real.log 28 ≤ Real.log 350 := Real.log_le_log (by norm_num) (by norm_num)
    have hsub : Icc (Real.log 28) (Real.log 350) ⊆ Ioo (Real.log 14) (Real.log 700) := fun s hs =>
      ⟨lt_of_lt_of_le (Real.log_lt_log (by norm_num) (by norm_num)) hs.1,
        lt_of_le_of_lt hs.2 (Real.log_lt_log (by norm_num) (by norm_num))⟩
    have hc : ContinuousOn (fun τ => ∫ s in Real.log 28..Real.log 350, epsOm s * zeta B τ' (j + 2) (τ, s) ^ 2)
        (Icc B.τ₁ τ') :=
      continuousOn_paramIntegral (F := fun q => epsOm q.2 * zeta B τ' (j + 2) q ^ 2) h28
        ((continuous_epsOm.comp continuous_snd).continuousOn.mul
          (((zeta_continuousOnR h hlt (j + 2)).mono fun q hq => ⟨hq.1, Ioo_subset_Icc_self (hsub hq.2)⟩).pow 2))
    refine hc.congr fun τ hτ => ?_
    unfold XA Xd
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le h28] at hs
    simp only [zeta_eqR h hlt hτ (j + 2) (hsub hs)]
  · rw [← heq, Icc_self]; exact continuousOn_singleton _ _

theorem XA_intervalIntegrableR (h : SAReg B τ') (j : Fin 3) :
    IntervalIntegrable (XA B j) volume B.τ₁ τ' :=
  (XA_continuousOnR h j).intervalIntegrable_of_Icc h.le

theorem weighted_intervalIntegrableR (h : SAReg B τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') (k : ℕ)
    {w : ℝ → ℝ} (hw : Continuous w) {a' b' : ℝ} (hab : a' ≤ b') (ha : Real.log 14 ≤ a')
    (hb : b' ≤ Real.log 700) :
    IntervalIntegrable (fun s => w s * sDer k (B.vA τ) s ^ 2) volume a' b' := by
  set g := iteratedDerivWithin k (fun s => B.vA τ (Real.exp s)) (Icc (Real.log 14) (Real.log 700))
  have hsub : Icc a' b' ⊆ Icc (Real.log 14) (Real.log 700) := Icc_subset_Icc ha hb
  have hi : IntervalIntegrable (fun s => w s * g s ^ 2) volume a' b' :=
    (hw.continuousOn.mul (((within_continuousOnR h hτ k).mono hsub).pow 2)).intervalIntegrable_of_Icc hab
  refine hi.congr_uIoo fun s hs => ?_
  rw [uIoo_of_le hab] at hs
  have hs' : s ∈ Ioo (Real.log 14) (Real.log 700) := ⟨lt_of_le_of_lt ha hs.1, lt_of_lt_of_le hs.2 hb⟩
  simp only [g, sDer_eq_withinR h hτ k hs']

theorem EA_datum_splitR (h : SAReg B τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') (j : Fin 3) :
    EA B j τ ≤ shellE (B.vA τ) j 14 60 + shellE (B.vA τ) j 60 700 := by
  have h14 : Real.log 14 ≤ Real.log 60 := Real.log_le_log (by norm_num) (by norm_num)
  have h60 : Real.log 60 ≤ Real.log 700 := Real.log_le_log (by norm_num) (by norm_num)
  have hab := log14_lt_log700.le
  have i1 := weighted_intervalIntegrableR h hτ j continuous_omega h14 le_rfl h60
  have i2 := weighted_intervalIntegrableR h hτ j continuous_omega h60 h14 le_rfl
  have i3 := weighted_intervalIntegrableR h hτ j continuous_omega hab le_rfl le_rfl
  have i4 := weighted_intervalIntegrableR h hτ j continuous_wA hab le_rfl le_rfl
  unfold shellE
  rw [intervalIntegral.integral_add_adjacent_intervals i1 i2]
  unfold EA energyA
  refine intervalIntegral.integral_mono_on hab (by simpa only [wA] using i4) i3 fun s _ => ?_
  have h0 : 0 ≤ 28 / Real.exp s * sDer j (B.vA τ) s ^ 2 :=
    mul_nonneg (div_nonneg (by norm_num) (Real.exp_pos s).le) (sq_nonneg _)
  have he : etaA (Real.exp s) ^ 2 ≤ 1 := by
    have := etaA_le_one (Real.exp s); have := etaA_nonneg (Real.exp s); nlinarith
  calc 28 / Real.exp s * etaA (Real.exp s) ^ 2 * sDer j (B.vA τ) s ^ 2
      = etaA (Real.exp s) ^ 2 * (28 / Real.exp s * sDer j (B.vA τ) s ^ 2) := by ring
    _ ≤ 1 * (28 / Real.exp s * sDer j (B.vA τ) s ^ 2) := mul_le_mul_of_nonneg_right he h0
    _ = _ := one_mul _

theorem core_contDiffOnR (h : SAReg B τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') :
    ContDiffOn ℝ 2 (fun s => B.vA τ (Real.exp s)) (Ioo (Real.log 14) (Real.log 700)) :=
  ((slice_smoothR h hτ).mono Ioo_subset_Icc_self).of_le (WithTop.coe_le_coe.2 le_top)

theorem core_energy_leR (h : SAReg B τ') {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ τ') (j : Fin 3) :
    (∫ s in Real.log 28..Real.log 60, 28 / Real.exp s * sDer j (B.vA τ) s ^ 2) ≤ EA B j τ := by
  have h1 : Real.log 14 ≤ Real.log 28 := Real.log_le_log (by norm_num) (by norm_num)
  have h2 : Real.log 28 ≤ Real.log 60 := Real.log_le_log (by norm_num) (by norm_num)
  have h3 : Real.log 60 ≤ Real.log 700 := Real.log_le_log (by norm_num) (by norm_num)
  have hab := log14_lt_log700.le
  have e : (∫ s in Real.log 28..Real.log 60, 28 / Real.exp s * sDer j (B.vA τ) s ^ 2) =
      ∫ s in Real.log 28..Real.log 60, wA s * sDer j (B.vA τ) s ^ 2 := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le h2] at hs
    have hy : Real.exp s ∈ Icc (28 : ℝ) 350 := by
      constructor
      · calc (28 : ℝ) = Real.exp (Real.log 28) := (Real.exp_log (by norm_num)).symm
          _ ≤ Real.exp s := Real.exp_le_exp.2 hs.1
      · calc Real.exp s ≤ Real.exp (Real.log 60) := Real.exp_le_exp.2 hs.2
          _ = 60 := Real.exp_log (by norm_num)
          _ ≤ 350 := by norm_num
    simp only [wA, etaA_of_mem hy, one_pow, mul_one]
  rw [e]
  unfold EA energyA
  have hi := weighted_intervalIntegrableR h hτ j continuous_wA hab le_rfl le_rfl
  refine intervalIntegral.integral_mono_interval h1 h2 h3 ?_ (by simpa only [wA] using hi)
  refine Filter.Eventually.of_forall fun s => ?_
  simp only [Pi.zero_apply, wA]
  exact mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (Real.exp_pos s).le) (sq_nonneg _)) (sq_nonneg _)

/-- info: 'CWFlow.Hairclip.Step3.SA.D1.EA_continuousOnR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EA_continuousOnR
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.EA_hasDerivAtR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EA_hasDerivAtR
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.EAd_intervalIntegrableR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EAd_intervalIntegrableR
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.XA_intervalIntegrableR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XA_intervalIntegrableR
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.EA_datum_splitR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EA_datum_splitR
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.core_contDiffOnR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms core_contDiffOnR
/-- info: 'CWFlow.Hairclip.Step3.SA.D1.core_energy_leR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms core_energy_leR

end CWFlow.Hairclip.Step3.SA.D1
